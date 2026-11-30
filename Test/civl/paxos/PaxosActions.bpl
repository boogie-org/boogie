function {:inline} JoinLt(r: Round, joinChannelPermissions: UnitMap (One Permission), usedPermissions: UnitMap (One Permission)): bool {
  (forall r': Round:: Round(r') && r' < r ==> Set_IsSubset(JoinPermissions(r'), Set_Union(joinChannelPermissions->dom, usedPermissions->dom)))
}

function {:inline} VoteLt(r: Round, voteChannelPermissions: UnitMap (One Permission), usedPermissions: UnitMap (One Permission)): bool {
  (forall r': Round:: Round(r') && r' < r ==> Set_IsSubset(VotePermissions(r'), Set_Union(voteChannelPermissions->dom, usedPermissions->dom)))
}

function {:inline} JoinLe(r: Round, joinChannelPermissions: UnitMap (One Permission), usedPermissions: UnitMap (One Permission)): bool {
  (forall r': Round:: Round(r') && r' <= r ==> Set_IsSubset(JoinPermissions(r'), Set_Union(joinChannelPermissions->dom, usedPermissions->dom)))
}

function {:inline} VoteLe(r: Round, voteChannelPermissions: UnitMap (One Permission), usedPermissions: UnitMap (One Permission)): bool {
  (forall r': Round:: Round(r') && r' <= r ==> Set_IsSubset(VotePermissions(r'), Set_Union(voteChannelPermissions->dom, usedPermissions->dom)))
}

invariant {:layer 2} JoinPre(r: Round);
preserves JoinLt(r, joinChannelPermissions, usedPermissions);
preserves VoteLt(r, voteChannelPermissions, usedPermissions);

invariant {:layer 2} JoinResponsePre(r: Round, {:linear} roundPermission: One Permission);
preserves roundPermission->val == RoundPerm(r);
preserves JoinLe(r, joinChannelPermissions, usedPermissions);
preserves VoteLt(r, voteChannelPermissions, usedPermissions);
preserves (exists joinPerm: Permission :: joinPerm->r == r && Node(joinPerm->n) && Set_Contains(joinChannelPermissions->dom, One(joinPerm)));

invariant {:layer 2} VotePre(r: Round);
preserves JoinLe(r, joinChannelPermissions, usedPermissions);
preserves VoteLt(r, voteChannelPermissions, usedPermissions);

invariant {:layer 2} VoteResponsePre(r: Round, {:linear} roundPermission: One Permission);
preserves roundPermission->val == RoundPerm(r);
preserves JoinLe(r, joinChannelPermissions, usedPermissions);
preserves VoteLe(r, voteChannelPermissions, usedPermissions);
preserves (exists n: Node :: Node(n) && Set_Contains(voteChannelPermissions->dom, One(VotePerm(r, n))));

left action {:layer 2} A_Join(r: Round, n: Node, {:linear_in} p: One Permission)
requires call JoinPre(r);
asserts Round(r) && Node(n);
asserts p->val == JoinPerm(r, n);
{
  assume
    {:add_to_pool "Round", r, r-1}
    {:add_to_pool "Node", n}
    true;

  if (*) {
    assume (forall r': Round :: Round(r') && joinInfo[r'][n] ==> r' < r);
    joinInfo[r][n] := true;
  }
  call One_Put(joinChannelPermissions, p);
}

left action {:layer 2} A_ProcessJoinResponse(r: Round, {:linear} roundPermission: One Permission, {:linear} votePermissions: UnitMap (One Permission))
returns (joinResponse: JoinResponse)
requires call JoinResponsePre(r, roundPermission);
asserts Round(r) && roundPermission->val == RoundPerm(r) && votePermissions->dom == VotePermissions(r);
{
  var {:pool "A"} n: Node;
  var joinPerm: One Permission;
  var {:pool "C"} lastVoteRound: int;
  var {:pool "B"} lastVoteValue: Value;

  joinPerm := One(JoinPerm(r, n));
  assume Node(n) && Set_Contains(joinChannelPermissions->dom, joinPerm);
  call One_Get(joinChannelPermissions, joinPerm);
  call One_Put(usedPermissions, joinPerm);
  if (*) {
    assume joinInfo[r][n];
    assume MaxRoundPredicate(r, n, voteInfo, lastVoteRound);
    if (lastVoteRound != 0) {
      assume !(status[lastVoteRound] is Inactive);
      lastVoteValue := status[lastVoteRound]->value;
    }
    joinResponse := JoinAccept(n, lastVoteRound, lastVoteValue);
  } else {
    joinResponse := JoinReject(n);
  }
}

left action {:layer 2} A_Vote(r: Round, n: Node, v: Value, {:linear_in} p: One Permission)
requires call VotePre(r);
asserts Round(r) && Node(n);
asserts p->val == VotePerm(r, n);
asserts IsActive(status[r], v);
asserts !voteInfo[r][n];
{
  assume
    {:add_to_pool "Round", r, r-1}
    {:add_to_pool "Node", n}
    true;

  if (*) {
    assume (forall r': Round :: Round(r') && joinInfo[r'][n] ==> r' <= r);
    voteInfo[r][n] := true;
    joinInfo[r][n] := true;
  }
  call One_Put(voteChannelPermissions, p);
}

left action {:layer 2} A_ProcessVoteResponse(r: Round, {:linear} roundPermission: One Permission) returns (voteResponse: VoteResponse)
requires call VoteResponsePre(r, roundPermission);
asserts Round(r) && roundPermission->val == RoundPerm(r);
{
  var {:pool "A"} n: Node;
  var votePerm: One Permission;

  votePerm := One(VotePerm(r, n));
  assume Node(n) && Set_Contains(voteChannelPermissions->dom, votePerm);
  call One_Get(voteChannelPermissions, votePerm);
  call One_Put(usedPermissions, votePerm);
  if (voteInfo[r][n]) {
    voteResponse := VoteAccept(n);
  } else {
    voteResponse := VoteReject(n);
  }
}
