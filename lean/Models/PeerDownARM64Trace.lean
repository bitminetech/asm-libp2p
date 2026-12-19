import Models.PeerDownARM64Entry
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def lead (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8,.write (c.frame+24) 8]),
   (c.base+12,[.read (c.a.request+40) 8]),
   (c.base+16,[]),
   (c.base+20,[.write (c.frame+32) 8,.write (c.frame+40) 8]),
   (c.base+24,[])]

def restore (c : Call) : List Observation :=
  [(c.base+232,[]),
   (c.base+236,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+240,[])]

def prepareActionEvents (c : Call) : List Observation :=
  [(c.base+28,[]),
   (c.base+32,[]),
   (c.base+36,[.write (c.frame+48) 8,.write (c.frame+56) 8]),
   (c.base+40,[.read (c.frame+32) 8]),
   (c.base+44,[]),
   (c.base+48,[])]

def reserved (c : Call) (t : State) :=
  ShellEvent.appendRecord (poke) c.a.actions c.a.q.action t.mem

def acceptedEvents (c : Call) : List Observation :=
  [(c.base+52,[])]

def skippedEvents (c : Call) : List Observation :=
  [(c.base+52,[])]

def publishEvents (c : Call) : List Observation :=
  [(c.base+56,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+60,[.read (c.a.actions+16) 8]),
   (c.base+64,[]),
   (c.base+68,[]),
   (c.base+72,[.read (c.frame+24) 8]),
   (c.base+76,[.read (c.a.request) 8]),
   (c.base+80,[.read (c.a.peer) 8]),
   (c.base+84,[]),
   (c.base+88,[]),
   (c.base+92,[.read (c.a.peer+16) 8]),
   (c.base+96,[.write (c.a.record+16) 8,.write (c.a.record+24) 8])]

def copyJobEvents (c : Call) : List Observation :=
  [(c.base+100,[]),
   (c.base+104,[.write (c.frame+48) 8,.write (c.frame+56) 8]),
   (c.base+108,[.write (c.frame+64) 8,.write (c.frame+72) 8]),
   (c.base+112,[.write (c.frame+80) 8,.write (c.frame+88) 8]),
   (c.base+116,[]),
   (c.base+120,[]),
   (c.base+124,[]),
   (c.base+128,[])]

def unlinkEvents (c : Call) : List Observation :=
  [(c.base+132,[.read (c.frame+16) 8,.read (c.frame+24) 8]),
   (c.base+136,[.read (c.frame+40) 8]),
   (c.base+140,[]),
   (c.base+144,[.write (c.a.peer+8) 8]),
   (c.base+148,[.write (c.a.peer+80) 8,.write (c.a.peer+88) 8])]

def disabledEvents (c : Call) : List Observation :=
  [(c.base+152,[.read (c.a.state+920) 8]),
   (c.base+156,[.read (c.a.state+984) 8]),
   (c.base+160,[])]

def expiredEvents (c : Call) : List Observation :=
  [(c.base+152,[.read (c.a.state+920) 8]),
   (c.base+156,[.read (c.a.state+984) 8]),
   (c.base+160,[]),
   (c.base+164,[])]

def preserveEvents (c : Call) : List Observation :=
  [(c.base+152,[.read (c.a.state+920) 8]),
   (c.base+156,[.read (c.a.state+984) 8]),
   (c.base+160,[]),
   (c.base+164,[])]

def deadlineEvents (c : Call) : List Observation :=
  [(c.base+168,[.read (c.a.request+8) 8]),
   (c.base+172,[]),
   (c.base+176,[.write (c.a.peer+152) 8]),
   (c.base+180,[.read (c.a.peer) 8])]

def maskGenEvents (c : Call) : List Observation :=
  [(c.base+184,[]),
   (c.base+188,[])]

def markRetainedEvents (c : Call) : List Observation :=
  [(c.base+192,[]),
   (c.base+196,[])]

def advanceHeaderEvents (c : Call) := maskGenEvents c ++ markRetainedEvents c

def saveHeaderEvents (c : Call) : List Observation :=
  [(c.base+200,[.write (c.a.peer) 8]),
   (c.base+204,[])]

def retainEvents (c : Call) := deadlineEvents c ++ (advanceHeaderEvents c ++ saveHeaderEvents c)

def releaseJobEvents (c : Call) : List Observation :=
  [(c.base+208,[.read (c.a.request+16) 8,.read (c.a.request+24) 8]),
   (c.base+212,[]),
   (c.base+216,[.write (c.frame+48) 8]),
   (c.base+220,[]),
   (c.base+224,[]),
   (c.base+228,[])]


end Libp2p.PeerDown.ARM64
