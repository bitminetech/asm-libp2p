import Reference.MplexEmit

namespace Libp2p.MplexEmit

def resetCursor (q : Request) (s : Cursor) : Cursor := {s with flags := s.flags ||| 256, used := s.used + Header.size q (resetHeader s)}
def finCursor (q : Request) (s : Cursor) : Cursor := {s with flags := s.flags ||| 16, used := s.used + Header.size q (closeHeader s)}

inductive Phase where
  | entry
  | test
  | syn
  | out
  | resetRet
  | loop
  | openRet
  | finish
  | writeRet (h : Chunk) (rest : List Chunk)
  | body (h : Chunk) (rest : List Chunk)
  | takeRet (h : Chunk) (rest : List Chunk)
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
  | openDone
  | empty
  | dataFull (h : Chunk) (rest : List Chunk)
  | writeCall (h : Chunk) (rest : List Chunk)
  | publish (h : Chunk) (rest : List Chunk)
  | takeCall (h : Chunk) (rest : List Chunk)
  | advance (h : Chunk) (rest : List Chunk)
  | noFin
  | finSent
  | closeFull
  | closeCall
  | closeDone
  | both
  | one
  | remote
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
  | ⟨.openDone, s⟩ => ⟨.openRet, s⟩
  | ⟨.empty, s⟩ => ⟨.loop, s⟩
  | ⟨.dataFull _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.writeCall _ _, s⟩ => ⟨.loop, s⟩
  | ⟨.publish h rest, s⟩ => ⟨.writeRet h rest, s⟩
  | ⟨.takeCall h rest, s⟩ => ⟨.body h rest, s⟩
  | ⟨.advance h rest, s⟩ => ⟨.takeRet h rest, s⟩
  | ⟨.noFin, s⟩ => ⟨.finish, s⟩
  | ⟨.finSent, s⟩ => ⟨.finish, s⟩
  | ⟨.closeFull, s⟩ => ⟨.finish, s⟩
  | ⟨.closeCall, s⟩ => ⟨.finish, s⟩
  | ⟨.closeDone, s⟩ => ⟨.closeRet, s⟩
  | ⟨.both, s⟩ => ⟨.mark, s⟩
  | ⟨.one, s⟩ => ⟨.mark, s⟩
  | ⟨.remote, s⟩ => ⟨.mark, s⟩
  | ⟨.leave, s⟩ => ⟨.out, s⟩

def Edge.dst (q : Request) : Edge → Spot
  | ⟨.start, s⟩ => ⟨.test, s⟩
  | ⟨.normal, s⟩ => ⟨.syn, s⟩
  | ⟨.resetFull, s⟩ => ⟨.out, s⟩
  | ⟨.resetCall, s⟩ => ⟨.resetRet, s⟩
  | ⟨.resetDone, s⟩ => ⟨.out, resetCursor q s⟩
  | ⟨.ready, s⟩ => ⟨.loop, s⟩
  | ⟨.openFull, s⟩ => ⟨.out, s⟩
  | ⟨.openCall, s⟩ => ⟨.openRet, s⟩
  | ⟨.openDone, s⟩ => ⟨.loop, opened q s⟩
  | ⟨.empty, s⟩ => ⟨.finish, s⟩
  | ⟨.dataFull _ _, s⟩ => ⟨.out, s⟩
  | ⟨.writeCall h rest, s⟩ => ⟨.writeRet h rest, s⟩
  | ⟨.publish h rest, s⟩ => ⟨.body h rest, s⟩
  | ⟨.takeCall h rest, s⟩ => ⟨.takeRet h rest, s⟩
  | ⟨.advance h rest, s⟩ => ⟨.loop, afterWrite q s h rest⟩
  | ⟨.noFin, s⟩ => ⟨.mark, s⟩
  | ⟨.finSent, s⟩ => ⟨.mark, s⟩
  | ⟨.closeFull, s⟩ => ⟨.out, s⟩
  | ⟨.closeCall, s⟩ => ⟨.closeRet, s⟩
  | ⟨.closeDone, s⟩ => ⟨.mark, finCursor q s⟩
  | ⟨.both, s⟩ => ⟨.out, {s with flags := s.flags ||| 256}⟩
  | ⟨.one, s⟩ => ⟨.out, s⟩
  | ⟨.remote, s⟩ => ⟨.out, s⟩
  | ⟨.leave, s⟩ => ⟨.done, s⟩

def Edge.ok (q : Request) : Edge → Prop
  | ⟨.start, _⟩ => True
  | ⟨.normal, s⟩ => ¬bit s.flags 32
  | ⟨.resetFull, s⟩ => bit s.flags 32 ∧ s.room q < 16
  | ⟨.resetCall, s⟩ => bit s.flags 32 ∧ ¬s.room q < 16
  | ⟨.resetDone, s⟩ => ¬s.room q < 16
  | ⟨.ready, s⟩ => ¬bit s.flags 2
  | ⟨.openFull, s⟩ => bit s.flags 2 ∧ s.room q < 48
  | ⟨.openCall, s⟩ => bit s.flags 2 ∧ ¬s.room q < 48
  | ⟨.openDone, s⟩ => ¬s.room q < 48
  | ⟨.empty, s⟩ => s.queue = []
  | ⟨.dataFull h rest, s⟩ => s.queue = h::rest ∧ s.room q < 17
  | ⟨.writeCall h rest, s⟩ => s.queue = h::rest ∧ ¬s.room q < 17
  | ⟨.publish h rest, s⟩ => s.queue = h::rest ∧ ¬s.room q < 17
  | ⟨.takeCall h rest, s⟩ => s.queue = h::rest ∧ ¬s.room q < 17
  | ⟨.advance h rest, s⟩ => s.queue = h::rest ∧ ¬s.room q < 17
  | ⟨.noFin, s⟩ => ¬bit s.flags 8
  | ⟨.finSent, s⟩ => bit s.flags 8 ∧ bit s.flags 16
  | ⟨.closeFull, s⟩ => needsClose s ∧ s.room q < 16
  | ⟨.closeCall, s⟩ => needsClose s ∧ ¬s.room q < 16
  | ⟨.closeDone, s⟩ => ¬s.room q < 16
  | ⟨.both, s⟩ => bit s.flags 64 ∧ bit s.flags 16
  | ⟨.one, s⟩ => ¬bit s.flags 64
  | ⟨.remote, s⟩ => bit s.flags 64 ∧ ¬bit s.flags 16
  | ⟨.leave, _⟩ => True

def Edge.work (q : Request) : Edge → List Record
  | ⟨.start, _⟩ => []
  | ⟨.normal, _⟩ => []
  | ⟨.resetFull, _⟩ => []
  | ⟨.resetCall, _⟩ => []
  | ⟨.resetDone, s⟩ => [reset q s]
  | ⟨.ready, _⟩ => []
  | ⟨.openFull, _⟩ => []
  | ⟨.openCall, _⟩ => []
  | ⟨.openDone, s⟩ => [opening q s]
  | ⟨.empty, _⟩ => []
  | ⟨.dataFull _ _, _⟩ => []
  | ⟨.writeCall _ _, _⟩ => []
  | ⟨.publish _ _, _⟩ => []
  | ⟨.takeCall _ _, _⟩ => []
  | ⟨.advance h _, s⟩ => [writing q s h]
  | ⟨.noFin, _⟩ => []
  | ⟨.finSent, _⟩ => []
  | ⟨.closeFull, _⟩ => []
  | ⟨.closeCall, _⟩ => []
  | ⟨.closeDone, s⟩ => [closing q s]
  | ⟨.both, _⟩ => []
  | ⟨.one, _⟩ => []
  | ⟨.remote, _⟩ => []
  | ⟨.leave, _⟩ => []

def leave (s : Cursor) : List Edge := [⟨.leave,s⟩]
def mark (s : Cursor) : List Edge :=
  if bit s.flags 64 ∧ bit s.flags 16 then ⟨.both,s⟩ :: leave {s with flags := s.flags ||| 256}
  else ⟨if bit s.flags 64 then .remote else .one,s⟩ :: leave s

def finalSteps (q : Request) (s : Cursor) : List Edge :=
  if needsClose s then
    if s.room q < 16 then ⟨.closeFull,s⟩ :: leave s
    else ⟨.closeCall,s⟩ :: ⟨.closeDone,s⟩ :: mark (finCursor q s)
  else ⟨if bit s.flags 8 then .finSent else .noFin,s⟩ :: mark s

def loopSteps (q : Request) (s : Cursor) : Nat → List Edge
  | 0 => []
  | fuel+1 =>
    match s.queue with
    | [] => ⟨.empty,s⟩ :: finalSteps q s
    | h::rest =>
      if s.room q < 17 then ⟨.dataFull h rest,s⟩ :: leave s
      else ⟨.writeCall h rest,s⟩ :: ⟨.publish h rest,s⟩ :: ⟨.takeCall h rest,s⟩ :: ⟨.advance h rest,s⟩ ::
        loopSteps q (afterWrite q s h rest) fuel

def sendSteps (q : Request) (s : Cursor) := loopSteps q s ((s.room q).toNat/2+1)

def openSteps (q : Request) (s : Cursor) : List Edge :=
  if bit s.flags 2 then
    if s.room q < 48 then ⟨.openFull,s⟩ :: leave s
    else ⟨.openCall,s⟩ :: ⟨.openDone,s⟩ :: sendSteps q (opened q s)
  else ⟨.ready,s⟩ :: sendSteps q s

def route (q : Request) (s : Cursor) : List Edge :=
  ⟨.start,s⟩ ::
  if bit s.flags 32 then
    if s.room q < 16 then ⟨.resetFull,s⟩ :: leave s
    else ⟨.resetCall,s⟩ :: ⟨.resetDone,s⟩ :: leave (resetCursor q s)
  else ⟨.normal,s⟩ :: openSteps q s

def budget (q : Request) := 11 + 4*(q.capacity.toNat/2+1)

def Chain {S : Type} (piece : Edge → S → S → Prop) (s t : S) : List Edge → Prop
  | [] => s = t
  | e::es => ∃ u, piece e s u ∧ Chain piece u t es

end Libp2p.MplexEmit
