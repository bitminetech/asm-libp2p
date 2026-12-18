import Reference.QuicEmit

namespace Libp2p.QuicEmit

inductive Phase where
  | entry
  | test
  | rst
  | syn
  | dead
  | resetRet
  | full
  | ok
  | send
  | openRet
  | handleRet
  | loop
  | finish
  | roomRet (h : Chunk) (rest : List Chunk)
  | writeRet (h : Chunk) (rest : List Chunk)
  | takeRet (h : Chunk) (rest : List Chunk)
  | mark
  | closeRet
  | out0
  | out1
  | done0
  | done1

structure Spot where
  phase : Phase
  cursor : Cursor

inductive Op where
  | start
  | resetting
  | normal
  | unbound
  | resetCall
  | resetFull
  | resetDone
  | kill
  | openedAlready
  | openCall
  | openFull
  | handleCall
  | tag
  | waitWire
  | ready
  | empty
  | stalled (h : Chunk) (rest : List Chunk)
  | roomCall (h : Chunk) (rest : List Chunk)
  | roomFull (h : Chunk) (rest : List Chunk)
  | writeCall (h : Chunk) (rest : List Chunk)
  | takeCall (h : Chunk) (rest : List Chunk)
  | advance (h : Chunk) (rest : List Chunk)
  | noFin
  | finSent
  | closeCall
  | closeFull
  | closeDone
  | both
  | one
  | success
  | blocked
  | returnOk
  | returnFull

structure Edge where
  op : Op
  cursor : Cursor

def Edge.src : Edge → Spot
  | ⟨.start, s⟩ => ⟨.entry, s⟩
  | ⟨.resetting, s⟩ => ⟨.test, s⟩
  | ⟨.normal, s⟩ => ⟨.test, s⟩
  | ⟨.unbound, s⟩ => ⟨.rst, s⟩
  | ⟨.resetCall, s⟩ => ⟨.rst, s⟩
  | ⟨.resetFull, s⟩ => ⟨.resetRet, s⟩
  | ⟨.resetDone, s⟩ => ⟨.resetRet, s⟩
  | ⟨.kill, s⟩ => ⟨.dead, s⟩
  | ⟨.openedAlready, s⟩ => ⟨.syn, s⟩
  | ⟨.openCall, s⟩ => ⟨.syn, s⟩
  | ⟨.openFull, s⟩ => ⟨.openRet, s⟩
  | ⟨.handleCall, s⟩ => ⟨.openRet, s⟩
  | ⟨.tag, s⟩ => ⟨.handleRet, s⟩
  | ⟨.waitWire, s⟩ => ⟨.send, s⟩
  | ⟨.ready, s⟩ => ⟨.send, s⟩
  | ⟨.empty, s⟩ => ⟨.loop, s⟩
  | ⟨.stalled _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.roomCall _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.roomFull h rest, s⟩ => ⟨.roomRet h rest, s⟩
  | ⟨.writeCall h rest, s⟩ => ⟨.roomRet h rest, s⟩
  | ⟨.takeCall h rest, s⟩ => ⟨.writeRet h rest, s⟩
  | ⟨.advance h rest, s⟩ => ⟨.takeRet h rest, s⟩
  | ⟨.noFin, s⟩ => ⟨.finish, s⟩
  | ⟨.finSent, s⟩ => ⟨.finish, s⟩
  | ⟨.closeCall, s⟩ => ⟨.finish, s⟩
  | ⟨.closeFull, s⟩ => ⟨.closeRet, s⟩
  | ⟨.closeDone, s⟩ => ⟨.closeRet, s⟩
  | ⟨.both, s⟩ => ⟨.mark, s⟩
  | ⟨.one, s⟩ => ⟨.mark, s⟩
  | ⟨.success, s⟩ => ⟨.ok, s⟩
  | ⟨.blocked, s⟩ => ⟨.full, s⟩
  | ⟨.returnOk, s⟩ => ⟨.out0, s⟩
  | ⟨.returnFull, s⟩ => ⟨.out1, s⟩

def Edge.dst (q : Request) : Edge → Spot
  | ⟨.start, s⟩ => ⟨.test, s⟩
  | ⟨.resetting, s⟩ => ⟨.rst, s⟩
  | ⟨.normal, s⟩ => ⟨.syn, s⟩
  | ⟨.unbound, s⟩ => ⟨.dead, s⟩
  | ⟨.resetCall, s⟩ => ⟨.resetRet, s⟩
  | ⟨.resetFull, s⟩ => ⟨.full, s⟩
  | ⟨.resetDone, s⟩ => ⟨.dead, s⟩
  | ⟨.kill, s⟩ => ⟨.ok, {s with flags := s.flags ||| 256}⟩
  | ⟨.openedAlready, s⟩ => ⟨.send, s⟩
  | ⟨.openCall, s⟩ => ⟨.openRet, s⟩
  | ⟨.openFull, s⟩ => ⟨.full, s⟩
  | ⟨.handleCall, s⟩ => ⟨.handleRet, s⟩
  | ⟨.tag, s⟩ => ⟨.send, opened s⟩
  | ⟨.waitWire, s⟩ => ⟨.ok, s⟩
  | ⟨.ready, s⟩ => ⟨.loop, s⟩
  | ⟨.empty, s⟩ => ⟨.finish, s⟩
  | ⟨.stalled _ _, s⟩ => ⟨.ok, s⟩
  | ⟨.roomCall h rest, s⟩ => ⟨.roomRet h rest, s⟩
  | ⟨.roomFull _ _, s⟩ => ⟨.full, s⟩
  | ⟨.writeCall h rest, s⟩ => ⟨.writeRet h rest, s⟩
  | ⟨.takeCall h rest, s⟩ => ⟨.takeRet h rest, s⟩
  | ⟨.advance h rest, s⟩ => ⟨.loop, afterWrite q s h rest⟩
  | ⟨.noFin, s⟩ => ⟨.mark, s⟩
  | ⟨.finSent, s⟩ => ⟨.mark, s⟩
  | ⟨.closeCall, s⟩ => ⟨.closeRet, s⟩
  | ⟨.closeFull, s⟩ => ⟨.full, s⟩
  | ⟨.closeDone, s⟩ => ⟨.mark, {s with flags := s.flags ||| 16}⟩
  | ⟨.both, s⟩ => ⟨.ok, {s with flags := s.flags ||| 256}⟩
  | ⟨.one, s⟩ => ⟨.ok, s⟩
  | ⟨.success, s⟩ => ⟨.out0, s⟩
  | ⟨.blocked, s⟩ => ⟨.out1, s⟩
  | ⟨.returnOk, s⟩ => ⟨.done0, s⟩
  | ⟨.returnFull, s⟩ => ⟨.done1, s⟩

def Edge.ok (q : Request) : Edge → Prop
  | ⟨.start, _⟩ => True
  | ⟨.resetting, s⟩ => bit s.flags 32
  | ⟨.normal, s⟩ => ¬bit s.flags 32
  | ⟨.unbound, _⟩ => q.wire = 0
  | ⟨.resetCall, _⟩ => q.wire ≠ 0
  | ⟨.resetFull, s⟩ => ¬(reset q s).fits
  | ⟨.resetDone, s⟩ => (reset q s).fits
  | ⟨.kill, _⟩ => True
  | ⟨.openedAlready, s⟩ => ¬bit s.flags 2
  | ⟨.openCall, s⟩ => bit s.flags 2
  | ⟨.openFull, s⟩ => ¬(opening s).enough
  | ⟨.handleCall, s⟩ => (opening s).enough
  | ⟨.tag, s⟩ => (opening s).enough
  | ⟨.waitWire, _⟩ => q.wire = 0
  | ⟨.ready, _⟩ => q.wire ≠ 0
  | ⟨.empty, s⟩ => s.queue = []
  | ⟨.stalled h rest, s⟩ => s.queue = h::rest ∧ q.window ≤ s.flight
  | ⟨.roomCall h rest, s⟩ => s.queue = h::rest ∧ ¬q.window ≤ s.flight
  | ⟨.roomFull h rest, s⟩ => s.queue = h::rest ∧ s.room ≤ 40
  | ⟨.writeCall h rest, s⟩ => s.queue = h::rest ∧ ¬s.room ≤ 40
  | ⟨.takeCall h rest, s⟩ => s.queue = h::rest ∧ ¬s.room ≤ 40 ∧ (writing q s h).enough
  | ⟨.advance h rest, s⟩ => s.queue = h::rest ∧ ¬s.room ≤ 40 ∧ (writing q s h).enough
  | ⟨.noFin, s⟩ => ¬bit s.flags 8
  | ⟨.finSent, s⟩ => bit s.flags 8 ∧ bit s.flags 16
  | ⟨.closeCall, s⟩ => needsClose s
  | ⟨.closeFull, s⟩ => ¬(closing s).enough
  | ⟨.closeDone, s⟩ => (closing s).enough
  | ⟨.both, s⟩ => s.flags &&& 80 = 80
  | ⟨.one, s⟩ => s.flags &&& 80 ≠ 80
  | ⟨.success, _⟩ => True
  | ⟨.blocked, _⟩ => True
  | ⟨.returnOk, _⟩ => True
  | ⟨.returnFull, _⟩ => True

def Edge.work (q : Request) : Edge → List Record
  | ⟨.start, _⟩ => []
  | ⟨.resetting, _⟩ => []
  | ⟨.normal, _⟩ => []
  | ⟨.unbound, _⟩ => []
  | ⟨.resetCall, _⟩ => []
  | ⟨.resetFull, _⟩ => []
  | ⟨.resetDone, s⟩ => [.reset (reset q s)]
  | ⟨.kill, _⟩ => []
  | ⟨.openedAlready, _⟩ => []
  | ⟨.openCall, _⟩ => []
  | ⟨.openFull, _⟩ => []
  | ⟨.handleCall, _⟩ => []
  | ⟨.tag, s⟩ => [.start (opening s) q.conn q.tag]
  | ⟨.waitWire, _⟩ => []
  | ⟨.ready, _⟩ => []
  | ⟨.empty, _⟩ => []
  | ⟨.stalled _ _, _⟩ => []
  | ⟨.roomCall _ _, _⟩ => []
  | ⟨.roomFull _ _, _⟩ => []
  | ⟨.writeCall _ _, _⟩ => []
  | ⟨.takeCall _ _, _⟩ => []
  | ⟨.advance h _, s⟩ => [.data (writing q s h) q.wire s.flight (take q s h)]
  | ⟨.noFin, _⟩ => []
  | ⟨.finSent, _⟩ => []
  | ⟨.closeCall, _⟩ => []
  | ⟨.closeFull, _⟩ => []
  | ⟨.closeDone, s⟩ => [.close (closing s) q.wire]
  | ⟨.both, _⟩ => []
  | ⟨.one, _⟩ => []
  | ⟨.success, _⟩ => []
  | ⟨.blocked, _⟩ => []
  | ⟨.returnOk, _⟩ => []
  | ⟨.returnFull, _⟩ => []


def success (s : Cursor) : List Edge := [⟨.success,s⟩,⟨.returnOk,s⟩]
def failed (s : Cursor) : List Edge := [⟨.blocked,s⟩,⟨.returnFull,s⟩]
def die (s : Cursor) : List Edge := ⟨.kill,s⟩ :: success {s with flags := s.flags ||| 256}

def mark (s : Cursor) : List Edge :=
  if s.flags &&& 80 = 80 then ⟨.both,s⟩ :: success {s with flags := s.flags ||| 256}
  else ⟨.one,s⟩ :: success s

def finalSteps (s : Cursor) : List Edge :=
  if needsClose s then ⟨.closeCall,s⟩ ::
    (if (closing s).enough then ⟨.closeDone,s⟩ :: mark {s with flags := s.flags ||| 16}
    else ⟨.closeFull,s⟩ :: failed s)
  else ⟨if bit s.flags 8 then .finSent else .noFin,s⟩ :: mark s

def loopSteps (q : Request) (s : Cursor) : Nat → List Edge
  | 0 => []
  | fuel+1 =>
    match s.queue with
    | [] => ⟨.empty,s⟩ :: finalSteps s
    | h::rest =>
      if q.window ≤ s.flight then ⟨.stalled h rest,s⟩ :: success s
      else ⟨.roomCall h rest,s⟩ ::
        (if s.room ≤ 40 then ⟨.roomFull h rest,s⟩ :: failed s
        else ⟨.writeCall h rest,s⟩ :: ⟨.takeCall h rest,s⟩ :: ⟨.advance h rest,s⟩ ::
          loopSteps q (afterWrite q s h rest) fuel)

def sendSteps (q : Request) (s : Cursor) : List Edge :=
  if q.wire = 0 then ⟨.waitWire,s⟩ :: success s
  else ⟨.ready,s⟩ :: loopSteps q s (s.room.toNat / 32 + 1)

def route (q : Request) (s : Cursor) : List Edge :=
  ⟨.start,s⟩ ::
  if bit s.flags 32 then ⟨.resetting,s⟩ ::
    if q.wire = 0 then ⟨.unbound,s⟩ :: die s
    else ⟨.resetCall,s⟩ ::
      if (reset q s).fits then ⟨.resetDone,s⟩ :: die s
      else ⟨.resetFull,s⟩ :: failed s
  else ⟨.normal,s⟩ ::
    if bit s.flags 2 then ⟨.openCall,s⟩ ::
      if (opening s).enough then ⟨.handleCall,s⟩ :: ⟨.tag,s⟩ :: sendSteps q (opened s)
      else ⟨.openFull,s⟩ :: failed s
    else ⟨.openedAlready,s⟩ :: sendSteps q s

def budget (s : Cursor) := 16 + 4*(s.room.toNat/32 + 1)

def Chain {S : Type} (piece : Edge → S → S → Prop) (s t : S) : List Edge → Prop
  | [] => s = t
  | e::es => ∃ u, piece e s u ∧ Chain piece u t es

end Libp2p.QuicEmit
