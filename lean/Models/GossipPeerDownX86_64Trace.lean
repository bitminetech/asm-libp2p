import Models.GossipPeerDownX86_64Entry
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def lead (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,4,none,none⟩,
   ⟨c.base+8,5,none,some (c.frame+8,8)⟩,
   ⟨c.base+13,7,none,none⟩,
   ⟨c.base+20,5,none,some (c.frame+16,8)⟩,
   ⟨c.base+25,4,some (c.a.request+16,8),none⟩,
   ⟨c.base+29,5,none,some (c.frame+24,8)⟩,
   ⟨c.base+34,4,some (c.a.request+24,8),none⟩,
   ⟨c.base+38,3,none,none⟩,
   ⟨c.base+41,5,none,some (c.frame+32,8)⟩,
   ⟨c.base+46,4,some (c.a.request+32,8),none⟩,
   ⟨c.base+50,3,none,none⟩,
   ⟨c.base+53,5,none,some (c.frame+40,8)⟩,
   ⟨c.base+58,5,none,some (c.frame-8,8)⟩]

def testCount (c : Call) : List Observation :=
  [⟨c.base+63,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+68,3,none,none⟩,
   ⟨c.base+71,6,none,none⟩]

def testUsed (c : Call) (topic : Word) : List Observation :=
  [⟨c.base+77,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+82,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+87,3,some ((topic),8),none⟩,
   ⟨c.base+90,3,none,none⟩,
   ⟨c.base+93,2,none,none⟩]

def testJoined (c : Call) (cell : Word) : List Observation :=
  [⟨c.base+95,3,some ((cell),8),none⟩,
   ⟨c.base+98,4,none,none⟩,
   ⟨c.base+102,2,none,none⟩]

def prepareLeave (c : Call) : List Observation :=
  [⟨c.base+104,5,some ((c.frame+8),8),none⟩,
   ⟨c.base+109,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+114,5,none,some ((c.frame-8),8)⟩]

def reload (c : Call) : List Observation :=
  [⟨c.base+119,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+124,5,some ((c.frame+40),8),none⟩]

def subscriptions (c : Call) (cell : Word) (topic : Word) : List Observation :=
  [⟨c.base+129,3,some ((cell),8),none⟩,
   ⟨c.base+132,3,none,none⟩,
   ⟨c.base+135,4,none,none⟩,
   ⟨c.base+139,7,some ((topic+312),8),none⟩,
   ⟨c.base+146,3,none,none⟩,
   ⟨c.base+149,7,none,some ((topic+312),8)⟩]

def fanouts (c : Call) (cell : Word) (topic : Word) : List Observation :=
  [⟨c.base+156,4,none,none⟩,
   ⟨c.base+160,4,none,none⟩,
   ⟨c.base+164,7,some ((topic+296),8),none⟩,
   ⟨c.base+171,3,none,none⟩,
   ⟨c.base+174,7,none,some ((topic+296),8)⟩,
   ⟨c.base+181,2,none,none⟩,
   ⟨c.base+183,3,none,some ((cell),8)⟩]

def testRelease (c : Call) (topic : Word) : List Observation :=
  [⟨c.base+186,4,some ((topic+8),8),none⟩,
   ⟨c.base+190,7,some ((topic+288),8),none⟩,
   ⟨c.base+197,3,none,none⟩,
   ⟨c.base+200,3,none,none⟩,
   ⟨c.base+203,3,none,none⟩,
   ⟨c.base+206,2,none,none⟩]

def release (c : Call) (topic : Word) : List Observation :=
  [⟨c.base+208,3,none,some ((topic),8)⟩]

def countEvents (c : Call) (cell topic : Word) :=
  subscriptions c cell topic ++ fanouts c cell topic ++ testRelease c topic

def advance (c : Call) : List Observation :=
  [⟨c.base+211,4,none,none⟩,
   ⟨c.base+215,7,none,none⟩,
   ⟨c.base+222,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+227,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+232,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+237,4,none,none⟩,
   ⟨c.base+241,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+246,5,none,none⟩]

def restore (c : Call) : List Observation :=
  [⟨c.base+251,2,none,none⟩,
   ⟨c.base+253,4,none,none⟩,
   ⟨c.base+257,1,some ((c.stack),8),none⟩]

def flagsAfter (r : Row) (old : BitVec 32) :=
  ScoreMeshLeave.X86_64.finalFlags old r.leave.departure

def rowFlags (old : BitVec 32) (r : Row) :=
  if active r then if joined r then flagsAfter r old else old else old

end Libp2p.GossipPeerDown.X86_64
