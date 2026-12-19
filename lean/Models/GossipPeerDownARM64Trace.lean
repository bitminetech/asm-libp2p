import Models.GossipPeerDownARM64Entry
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def lead (c : Call) : List Observation :=
  [(c.base,[.write c.frame 8,.write (c.frame+8) 8]),(c.base+4,[]),
   (c.base+8,[]),(c.base+12,[]),(c.base+16,[.read (c.a.request+16) 8]),
   (c.base+20,[.read (c.a.request+24) 8]),(c.base+24,[.read (c.a.request+32) 8]),
   (c.base+28,[]),(c.base+32,[]),(c.base+36,[.write (c.frame+24) 8]),
   (c.base+40,[.write (c.frame+32) 8,.write (c.frame+40) 8]),
   (c.base+44,[.write (c.frame+48) 8,.write (c.frame+56) 8]),(c.base+48,[])]

def testCount (c : Call) : List Observation :=
  [(c.base+52,[.read (c.frame+40) 8]),
   (c.base+56,[])]

def testUsed (c : Call) (topic : Word) : List Observation :=
  [(c.base+60,[.read (c.frame+48) 8,.read (c.frame+56) 8]),
   (c.base+64,[.read (topic) 8]),
   (c.base+68,[])]

def testJoined (c : Call) (cell : Word) : List Observation :=
  [(c.base+72,[.read (cell) 8]),
   (c.base+76,[]),
   (c.base+80,[])]

def prepareLeave (c : Call) : List Observation :=
  [(c.base+84,[.read (c.frame+24) 8]),
   (c.base+88,[.read (c.frame+32) 8]),
   (c.base+92,[])]

def reload (c : Call) : List Observation :=
  [(c.base+96,[.read (c.frame+48) 8,.read (c.frame+56) 8])]

def subscriptions (c : Call) (cell : Word) (topic : Word) : List Observation :=
  [(c.base+100,[.read (cell) 8]),
   (c.base+104,[]),
   (c.base+108,[.read (topic+312) 8]),
   (c.base+112,[]),
   (c.base+116,[.write (topic+312) 8])]

def fanouts (c : Call) (cell : Word) (topic : Word) : List Observation :=
  [(c.base+120,[]),
   (c.base+124,[]),
   (c.base+128,[.read (topic+296) 8]),
   (c.base+132,[]),
   (c.base+136,[.write (topic+296) 8]),
   (c.base+140,[.write (cell) 8])]

def testRelease (c : Call) (topic : Word) : List Observation :=
  [(c.base+144,[.read (topic+8) 8]),
   (c.base+148,[.read (topic+288) 8]),
   (c.base+152,[]),
   (c.base+156,[]),
   (c.base+160,[]),
   (c.base+164,[])]

def release (c : Call) (topic : Word) : List Observation :=
  [(c.base+168,[.write (topic) 8])]

def countEvents (c : Call) (cell topic : Word) :=
  subscriptions c cell topic ++ fanouts c cell topic ++ testRelease c topic

def advance (c : Call) : List Observation :=
  [(c.base+172,[]),
   (c.base+176,[]),
   (c.base+180,[.write (c.frame+48) 8,.write (c.frame+56) 8]),
   (c.base+184,[.read (c.frame+40) 8]),
   (c.base+188,[]),
   (c.base+192,[.write (c.frame+40) 8]),
   (c.base+196,[])]

def restore (c : Call) : List Observation :=
  [(c.base+200,[]),
   (c.base+204,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+208,[])]

def flagsAfter (r : Row) (old : BitVec 32) :=
  ScoreMeshLeave.ARM64.finalFlags old r.leave.departure

def rowFlags (old : BitVec 32) (r : Row) :=
  if active r then if joined r then flagsAfter r old else old else old

end Libp2p.GossipPeerDown.ARM64
