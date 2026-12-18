import Reference.YamuxEmit

namespace Libp2p.YamuxEmit

def resetCursor (s : Cursor) : Cursor := {s with flags := s.flags ||| 256, used := s.used+12}
def finCursor (s : Cursor) : Cursor := {s with flags := s.flags ||| 16, used := s.used+12}

inductive Phase where
  | entry
  | test
  | syn
  | out
  | resetRet
  | window
  | openRet
  | loop
  | updateRet
  | finish
  | takeRet (h : Chunk) (rest : List Chunk)
  | writeRet (h : Chunk) (rest : List Chunk)
  | mark
  | closeRet
  | done

structure Spot where
  phase : Phase
  cursor : Cursor

inductive Op where
  | start
  | normal
  | resetFull
  | resetCall
  | resetDone
  | ready
  | openFull
  | openCall
  | ack
  | synOnly
  | small
  | updateFull
  | updateCall
  | updateDone
  | empty
  | stalled (h : Chunk) (rest : List Chunk)
  | dataFull (h : Chunk) (rest : List Chunk)
  | takeCall (h : Chunk) (rest : List Chunk)
  | writeCall (h : Chunk) (rest : List Chunk)
  | advance (h : Chunk) (rest : List Chunk)
  | noFin
  | finSent
  | closeFull
  | closeCall
  | closeDone
  | both
  | one
  | leave

structure Edge where
  op : Op
  cursor : Cursor

def Edge.src : Edge → Spot
  | ⟨.start, s⟩ => ⟨.entry, s⟩
  | ⟨.normal, s⟩ => ⟨.test, s⟩
  | ⟨.resetFull, s⟩ => ⟨.test, s⟩
  | ⟨.resetCall, s⟩ => ⟨.test, s⟩
  | ⟨.resetDone, s⟩ => ⟨.resetRet, s⟩
  | ⟨.ready, s⟩ => ⟨.syn, s⟩
  | ⟨.openFull, s⟩ => ⟨.syn, s⟩
  | ⟨.openCall, s⟩ => ⟨.syn, s⟩
  | ⟨.ack, s⟩ => ⟨.openRet, s⟩
  | ⟨.synOnly, s⟩ => ⟨.openRet, s⟩
  | ⟨.small, s⟩ => ⟨.window, s⟩
  | ⟨.updateFull, s⟩ => ⟨.window, s⟩
  | ⟨.updateCall, s⟩ => ⟨.window, s⟩
  | ⟨.updateDone, s⟩ => ⟨.updateRet, s⟩
  | ⟨.empty, s⟩ => ⟨.loop, s⟩
  | ⟨.stalled _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.dataFull _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.takeCall _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.writeCall h rest, s⟩ => ⟨.takeRet h rest, s⟩
  | ⟨.advance h rest, s⟩ => ⟨.writeRet h rest, s⟩
  | ⟨.noFin, s⟩ => ⟨.finish, s⟩
  | ⟨.finSent, s⟩ => ⟨.finish, s⟩
  | ⟨.closeFull, s⟩ => ⟨.finish, s⟩
  | ⟨.closeCall, s⟩ => ⟨.finish, s⟩
  | ⟨.closeDone, s⟩ => ⟨.closeRet, s⟩
  | ⟨.both, s⟩ => ⟨.mark, s⟩
  | ⟨.one, s⟩ => ⟨.mark, s⟩
  | ⟨.leave, s⟩ => ⟨.out, s⟩

def Edge.dst (q : Request) : Edge → Spot
  | ⟨.start, s⟩ => ⟨.test, s⟩
  | ⟨.normal, s⟩ => ⟨.syn, s⟩
  | ⟨.resetFull, s⟩ => ⟨.out, s⟩
  | ⟨.resetCall, s⟩ => ⟨.resetRet, s⟩
  | ⟨.resetDone, s⟩ => ⟨.out, resetCursor s⟩
  | ⟨.ready, s⟩ => ⟨.window, s⟩
  | ⟨.openFull, s⟩ => ⟨.out, s⟩
  | ⟨.openCall, s⟩ => ⟨.openRet, s⟩
  | ⟨.ack, s⟩ => ⟨.window, opened s⟩
  | ⟨.synOnly, s⟩ => ⟨.window, opened s⟩
  | ⟨.small, s⟩ => ⟨.loop, s⟩
  | ⟨.updateFull, s⟩ => ⟨.out, s⟩
  | ⟨.updateCall, s⟩ => ⟨.updateRet, s⟩
  | ⟨.updateDone, s⟩ => ⟨.loop, granted s⟩
  | ⟨.empty, s⟩ => ⟨.finish, s⟩
  | ⟨.stalled _ _, s⟩ => ⟨.out, s⟩
  | ⟨.dataFull _ _, s⟩ => ⟨.out, s⟩
  | ⟨.takeCall h rest, s⟩ => ⟨.takeRet h rest, s⟩
  | ⟨.writeCall h rest, s⟩ => ⟨.writeRet h rest, s⟩
  | ⟨.advance h rest, s⟩ => ⟨.loop, afterWrite q s h rest⟩
  | ⟨.noFin, s⟩ => ⟨.mark, s⟩
  | ⟨.finSent, s⟩ => ⟨.mark, s⟩
  | ⟨.closeFull, s⟩ => ⟨.out, s⟩
  | ⟨.closeCall, s⟩ => ⟨.closeRet, s⟩
  | ⟨.closeDone, s⟩ => ⟨.mark, finCursor s⟩
  | ⟨.both, s⟩ => ⟨.out, {s with flags := s.flags ||| 256}⟩
  | ⟨.one, s⟩ => ⟨.out, s⟩
  | ⟨.leave, s⟩ => ⟨.done, s⟩

def Edge.ok (q : Request) : Edge → Prop
  | ⟨.start, _⟩ => True
  | ⟨.normal, s⟩ => ¬bit s.flags 32
  | ⟨.resetFull, s⟩ => bit s.flags 32 ∧ s.room q < 12
  | ⟨.resetCall, s⟩ => bit s.flags 32 ∧ ¬s.room q < 12
  | ⟨.resetDone, s⟩ => ¬s.room q < 12
  | ⟨.ready, s⟩ => ¬bit s.flags 6
  | ⟨.openFull, s⟩ => bit s.flags 6 ∧ s.room q < 12
  | ⟨.openCall, s⟩ => bit s.flags 6 ∧ ¬s.room q < 12
  | ⟨.ack, s⟩ => bit s.flags 4 ∧ ¬s.room q < 12
  | ⟨.synOnly, s⟩ => ¬bit s.flags 4 ∧ ¬s.room q < 12
  | ⟨.small, s⟩ => s.pending < 65536
  | ⟨.updateFull, s⟩ => ¬s.pending < 65536 ∧ s.room q < 12
  | ⟨.updateCall, s⟩ => ¬s.pending < 65536 ∧ ¬s.room q < 12
  | ⟨.updateDone, s⟩ => ¬s.room q < 12
  | ⟨.empty, s⟩ => s.queue = []
  | ⟨.stalled h rest, s⟩ => s.queue = h::rest ∧ s.credit = 0
  | ⟨.dataFull h rest, s⟩ => s.queue = h::rest ∧ s.credit ≠ 0 ∧ s.room q < 13
  | ⟨.takeCall h rest, s⟩ => s.queue = h::rest ∧ s.credit ≠ 0 ∧ ¬s.room q < 13
  | ⟨.writeCall h rest, s⟩ => s.queue = h::rest ∧ s.credit ≠ 0 ∧ ¬s.room q < 13
  | ⟨.advance h rest, s⟩ => s.queue = h::rest ∧ s.credit ≠ 0 ∧ ¬s.room q < 13
  | ⟨.noFin, s⟩ => ¬bit s.flags 8
  | ⟨.finSent, s⟩ => bit s.flags 8 ∧ bit s.flags 16
  | ⟨.closeFull, s⟩ => needsClose s ∧ s.room q < 12
  | ⟨.closeCall, s⟩ => needsClose s ∧ ¬s.room q < 12
  | ⟨.closeDone, s⟩ => ¬s.room q < 12
  | ⟨.both, s⟩ => s.flags &&& 80 = 80
  | ⟨.one, s⟩ => s.flags &&& 80 ≠ 80
  | ⟨.leave, _⟩ => True

def Edge.work (q : Request) : Edge → List Record
  | ⟨.start, _⟩ => []
  | ⟨.normal, _⟩ => []
  | ⟨.resetFull, _⟩ => []
  | ⟨.resetCall, _⟩ => []
  | ⟨.resetDone, s⟩ => [.reset (s.pos q)]
  | ⟨.ready, _⟩ => []
  | ⟨.openFull, _⟩ => []
  | ⟨.openCall, _⟩ => []
  | ⟨.ack, s⟩ => [opening q s]
  | ⟨.synOnly, s⟩ => [opening q s]
  | ⟨.small, _⟩ => []
  | ⟨.updateFull, _⟩ => []
  | ⟨.updateCall, _⟩ => []
  | ⟨.updateDone, s⟩ => [grant q s]
  | ⟨.empty, _⟩ => []
  | ⟨.stalled _ _, _⟩ => []
  | ⟨.dataFull _ _, _⟩ => []
  | ⟨.takeCall _ _, _⟩ => []
  | ⟨.writeCall _ _, _⟩ => []
  | ⟨.advance h _, s⟩ => [writing q s h]
  | ⟨.noFin, _⟩ => []
  | ⟨.finSent, _⟩ => []
  | ⟨.closeFull, _⟩ => []
  | ⟨.closeCall, _⟩ => []
  | ⟨.closeDone, s⟩ => [.finish (s.pos q)]
  | ⟨.both, _⟩ => []
  | ⟨.one, _⟩ => []
  | ⟨.leave, _⟩ => []

def leave (s : Cursor) : List Edge := [⟨.leave,s⟩]
def mark (s : Cursor) : List Edge :=
  if s.flags &&& 80 = 80 then ⟨.both,s⟩ :: leave {s with flags := s.flags ||| 256}
  else ⟨.one,s⟩ :: leave s

def finalSteps (q : Request) (s : Cursor) : List Edge :=
  if needsClose s then
    if s.room q < 12 then ⟨.closeFull,s⟩ :: leave s
    else ⟨.closeCall,s⟩ :: ⟨.closeDone,s⟩ :: mark (finCursor s)
  else ⟨if bit s.flags 8 then .finSent else .noFin,s⟩ :: mark s

def loopSteps (q : Request) (s : Cursor) : Nat → List Edge
  | 0 => []
  | fuel+1 =>
    match s.queue with
    | [] => ⟨.empty,s⟩ :: finalSteps q s
    | h::rest =>
      if s.credit = 0 then ⟨.stalled h rest,s⟩ :: leave s
      else if s.room q < 13 then ⟨.dataFull h rest,s⟩ :: leave s
      else ⟨.takeCall h rest,s⟩ :: ⟨.writeCall h rest,s⟩ :: ⟨.advance h rest,s⟩ ::
        loopSteps q (afterWrite q s h rest) fuel

def sendSteps (q : Request) (s : Cursor) := loopSteps q s ((s.room q).toNat/12+1)

def updateSteps (q : Request) (s : Cursor) : List Edge :=
  if s.pending < 65536 then ⟨.small,s⟩ :: sendSteps q s
  else if s.room q < 12 then ⟨.updateFull,s⟩ :: leave s
  else ⟨.updateCall,s⟩ :: ⟨.updateDone,s⟩ :: sendSteps q (granted s)

def openSteps (q : Request) (s : Cursor) : List Edge :=
  if bit s.flags 6 then
    if s.room q < 12 then ⟨.openFull,s⟩ :: leave s
    else ⟨.openCall,s⟩ :: ⟨if bit s.flags 4 then .ack else .synOnly,s⟩ :: updateSteps q (opened s)
  else ⟨.ready,s⟩ :: updateSteps q s

def route (q : Request) (s : Cursor) : List Edge :=
  ⟨.start,s⟩ ::
  if bit s.flags 32 then
    if s.room q < 12 then ⟨.resetFull,s⟩ :: leave s
    else ⟨.resetCall,s⟩ :: ⟨.resetDone,s⟩ :: leave (resetCursor s)
  else ⟨.normal,s⟩ :: openSteps q s

def budget (q : Request) := 11 + 3*(q.capacity.toNat/12+1)

def Chain {S : Type} (piece : Edge → S → S → Prop) (s t : S) : List Edge → Prop
  | [] => s = t
  | e::es => ∃ u, piece e s u ∧ Chain piece u t es

end Libp2p.YamuxEmit
