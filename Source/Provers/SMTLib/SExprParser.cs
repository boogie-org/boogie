using System;
using System.Collections.Generic;
using System.Text;
using System.Threading;
using System.Threading.Channels;
using System.Threading.Tasks;
using Microsoft.Boogie;

namespace SMTLib;

public class SExprParser
{
  private int linePos;
  private string currLine;
  private readonly Channel<(string Line, bool IsError)> sexpLines = Channel.CreateUnbounded<(string, bool)>();

  public event Action<string> ErrorHandler;

  public bool EndOfInput { get; private set; }

  public void AddLine(string line)
  {
    sexpLines.Writer.TryWrite((line, false));
  }

  public void EndInput()
  {
    sexpLines.Writer.TryWrite((null, false));
  }

  /// <summary>
  /// Lines the solver wrote to its error stream, handled by whoever reads its output, in the order they arrived.
  /// </summary>
  internal event Action<string> ErrorLine;

  internal void AddErrorLine(string line)
  {
    sexpLines.Writer.TryWrite((line, true));
  }

  /// <summary>
  /// Takes the error lines the solver has written ahead of whatever output comes next. Peeking before taking is safe
  /// only because nothing else reads this channel meanwhile: the prover reads one line at a time, and asks for these
  /// in between.
  /// </summary>
  internal void HandleErrorLines()
  {
    while (sexpLines.Reader.TryPeek(out var next) && next.IsError)
    {
      sexpLines.Reader.TryRead(out _);
      ErrorLine?.Invoke(next.Line);
    }
  }

  async Task<string> ReadLine()
  {
    while (!EndOfInput)
    {
      var (line, isError) = await sexpLines.Reader.ReadAsync();
      if (isError)
      {
        ErrorLine?.Invoke(line);
      }
      else if (line != null)
      {
        return line;
      }
      else
      {
        EndOfInput = true;
        // A dying solver's last error lines can arrive just behind the end of its output.
        HandleErrorLines();
      }
    }

    return null;
  }
  
  async Task<char> SkipWs()
  {
    while (true)
    {
      if (currLine == null)
      {
        currLine = await ReadLine();
        if (currLine == null)
        {
          return '\0';
        }
      }


      while (linePos < currLine.Length && char.IsWhiteSpace(currLine[linePos]))
      {
        linePos++;
      }

      if (linePos < currLine.Length && currLine[linePos] != ';')
      {
        return currLine[linePos];
      }
      else
      {
        currLine = null;
        linePos = 0;
      }
    }
  }

  void Shift()
  {
    linePos++;
  }

  async Task<string> ParseId()
  {
    var sb = new StringBuilder();

    var begin = await SkipWs();

    var quoted = begin == '"' || begin == '|';
    if (quoted)
    {
      Shift();
    }

    while (true)
    {
      if (linePos >= currLine.Length)
      {
        if (quoted)
        {
          do
          {
            sb.Append("\n");
            currLine = await ReadLine();
          } while (currLine == "");
          if (currLine == null)
          {
            break;
          }

          linePos = 0;
        }
        else
        {
          break;
        }
      }

      var c = currLine[linePos++];
      if (quoted && c == begin)
      {
        break;
      }

      if (!quoted && (char.IsWhiteSpace(c) || c == '(' || c == ')'))
      {
        linePos--;
        break;
      }

      if (quoted && c == '\\' && linePos < currLine.Length && currLine[linePos] == '"')
      {
        sb.Append('"');
        linePos++;
        continue;
      }

      sb.Append(c);
    }

    return sb.ToString();
  }

  void ParseError(string msg)
  {
    ErrorHandler?.Invoke(msg);
  }

  public async Task<List<SExpr>> ParseSExprs(bool top)
  {
    var exprs = new List<SExpr>();
    while (true)
    {
      var c = await SkipWs();
      if (c == '\0')
      {
        break;
      }

      if (c == ')')
      {
        if (top)
        {
          ParseError("stray ')'");
        }

        break;
      }

      string id;

      if (c == '(')
      {
        Shift();
        c = await SkipWs();
        if (c == '\0')
        {
          ParseError("expecting something after '('");
          break;
        }
        else if (c == '(')
        {
          id = "";
        }
        else
        {
          id = await ParseId();
        }

        var args = await ParseSExprs(false);

        c = await SkipWs();
        if (c == ')')
        {
          Shift();
        }
        else
        {
          ParseError("unclosed '(" + id + "'");
        }

        exprs.Add(new SExpr(id, args));
      }
      else
      {
        id = await ParseId();
        exprs.Add(new SExpr(id));
      }

      if (top)
      {
        break;
      }
    }

    return exprs;
  }
}