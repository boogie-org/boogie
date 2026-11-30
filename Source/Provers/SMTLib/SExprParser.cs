using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;

namespace SMTLib;

public class SExprParser
{
  private int linePos;
  private string currLine;
  // Not a Channel: up to .NET 10, a read from one can resume on the thread pool instead of the reader's scheduler on
  // ARM64 (dotnet/runtime#126373).
  private readonly ConcurrentQueue<string> sexpLines = new();
  private readonly SemaphoreSlim linesAvailable = new(0);

  public event Action<string> ErrorHandler;

  public bool EndOfInput { get; private set; }

  public void AddLine(string line)
  {
    sexpLines.Enqueue(line);
    linesAvailable.Release();
  }

  public void EndInput()
  {
    AddLine(null);
  }

  async Task<string> ReadLine()
  {
    if (EndOfInput)
    {
      return null;
    }

    await linesAvailable.WaitAsync();
    sexpLines.TryDequeue(out var line);
    if (line == null)
    {
      EndOfInput = true;
    }

    return line;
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