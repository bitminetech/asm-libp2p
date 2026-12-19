import Models.PeerDownX86_64Entry
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def lead (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+9,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+14,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+19,4,some ((c.a.request+40),8),none⟩,
   ⟨c.base+23,3,none,none⟩,
   ⟨c.base+26,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+31,5,none,some ((c.frame-8),8)⟩]

def restore (c : Call) : List Observation :=
  [⟨c.base+316,2,none,none⟩,
   ⟨c.base+318,4,none,none⟩,
   ⟨c.base+322,1,some ((c.stack),8),none⟩]

def prepareActionEvents (c : Call) : List Observation :=
  [⟨c.base+36,8,none,some ((c.frame),8)⟩,
   ⟨c.base+44,9,none,some ((c.frame+8),8)⟩,
   ⟨c.base+53,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+58,3,none,none⟩,
   ⟨c.base+61,5,none,some ((c.frame-8),8)⟩]

def reserved (c : Call) (t : Cpu) :=
  ShellEvent.appendRecord (poke) c.a.actions c.a.q.action t.mem

def acceptedEvents (c : Call) : List Observation :=
  [⟨c.base+66,3,none,none⟩,
   ⟨c.base+69,2,none,none⟩]

def skippedEvents (c : Call) : List Observation :=
  [⟨c.base+66,3,none,none⟩,
   ⟨c.base+69,2,none,none⟩]

def publishEvents (c : Call) : List Observation :=
  [⟨c.base+71,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+76,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+81,4,some ((c.a.actions+16),8),none⟩,
   ⟨c.base+85,4,none,none⟩,
   ⟨c.base+89,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+94,3,some ((c.a.peer),8),none⟩,
   ⟨c.base+97,4,none,none⟩,
   ⟨c.base+101,3,some ((c.a.request),8),none⟩,
   ⟨c.base+104,4,none,some ((c.a.record+16),8)⟩,
   ⟨c.base+108,4,some ((c.a.peer+16),8),none⟩,
   ⟨c.base+112,4,none,some ((c.a.record+24),8)⟩]

def copyJobEvents (c : Call) : List Observation :=
  [⟨c.base+116,8,none,some ((c.frame),8)⟩,
   ⟨c.base+124,9,none,some ((c.frame+8),8)⟩,
   ⟨c.base+133,9,none,some ((c.frame+16),8)⟩,
   ⟨c.base+142,9,none,some ((c.frame+24),8)⟩,
   ⟨c.base+151,9,none,some ((c.frame+32),8)⟩,
   ⟨c.base+160,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+165,3,none,none⟩,
   ⟨c.base+168,4,none,none⟩,
   ⟨c.base+172,4,none,none⟩,
   ⟨c.base+176,5,none,some ((c.frame-8),8)⟩]

def unlinkEvents (c : Call) : List Observation :=
  [⟨c.base+181,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+186,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+191,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+196,8,none,some ((c.a.peer+8),8)⟩,
   ⟨c.base+204,8,none,some ((c.a.peer+80),8)⟩,
   ⟨c.base+212,8,none,some ((c.a.peer+88),8)⟩]

def disabledEvents (c : Call) : List Observation :=
  [⟨c.base+220,7,some ((c.a.state+920),8),none⟩,
   ⟨c.base+227,7,some ((c.a.state+984),8),none⟩,
   ⟨c.base+234,3,none,none⟩,
   ⟨c.base+237,2,none,none⟩]

def expiredEvents (c : Call) : List Observation :=
  [⟨c.base+220,7,some ((c.a.state+920),8),none⟩,
   ⟨c.base+227,7,some ((c.a.state+984),8),none⟩,
   ⟨c.base+234,3,none,none⟩,
   ⟨c.base+237,2,none,none⟩,
   ⟨c.base+239,3,none,none⟩,
   ⟨c.base+242,2,none,none⟩]

def preserveEvents (c : Call) : List Observation :=
  [⟨c.base+220,7,some ((c.a.state+920),8),none⟩,
   ⟨c.base+227,7,some ((c.a.state+984),8),none⟩,
   ⟨c.base+234,3,none,none⟩,
   ⟨c.base+237,2,none,none⟩,
   ⟨c.base+239,3,none,none⟩,
   ⟨c.base+242,2,none,none⟩]

def deadlineEvents (c : Call) : List Observation :=
  [⟨c.base+244,4,some ((c.a.request+8),8),none⟩,
   ⟨c.base+248,7,none,some ((c.a.peer+152),8)⟩,
   ⟨c.base+255,3,some ((c.a.peer),8),none⟩]

def advanceHeaderEvents (c : Call) : List Observation :=
  [⟨c.base+258,4,none,none⟩,
   ⟨c.base+262,4,none,none⟩,
   ⟨c.base+266,4,none,none⟩,
   ⟨c.base+270,7,none,none⟩,
   ⟨c.base+277,4,none,none⟩,
   ⟨c.base+281,3,none,none⟩]

def saveHeaderEvents (c : Call) : List Observation :=
  [⟨c.base+284,3,none,some ((c.a.peer),8)⟩,
   ⟨c.base+287,2,none,none⟩]

def retainEvents (c : Call) := deadlineEvents c ++ (advanceHeaderEvents c ++ saveHeaderEvents c)

def releaseJobEvents (c : Call) : List Observation :=
  [⟨c.base+289,4,some ((c.a.request+16),8),none⟩,
   ⟨c.base+293,4,none,none⟩,
   ⟨c.base+297,4,none,some ((c.frame),8)⟩,
   ⟨c.base+301,4,some ((c.a.request+24),8),none⟩,
   ⟨c.base+305,3,none,none⟩,
   ⟨c.base+308,3,none,none⟩,
   ⟨c.base+311,5,none,some ((c.frame-8),8)⟩]


end Libp2p.PeerDown.X86_64
