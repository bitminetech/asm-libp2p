import Proofs.QuicEmitARM64Spills
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

def location (b : Word) : Phase → Word
  | .entry => b+0
  | .test => b+52
  | .rst => b+60
  | .resetRet => b+84
  | .dead => b+88
  | .syn => b+96
  | .openRet => b+136
  | .handleRet => b+200
  | .send => b+212
  | .loop => b+216
  | .roomRet _ _ => b+300
  | .writeRet _ _ => b+360
  | .takeRet _ _ => b+452
  | .finish => b+472
  | .closeRet => b+520
  | .mark => b+560
  | .ok => b+580
  | .full => b+588
  | .out0 => b+592
  | .out1 => b+592
  | _ => b

def extra (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  match z.phase with
  | .handleRet => t.readReg64 .x21 = (buffers s).pos q z.cursor
  | .roomRet h _ => t.readReg64 .x25 = available q z.cursor h
  | .writeRet h _ | .takeRet h _ => t.readReg64 .x25 = amount q z.cursor h
  | .out0 => t.readReg64 .x9 = 0
  | .out1 => t.readReg64 .x9 = 1
  | _ => True

def answer (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  let reserve := fun r : QEvent.Reservation =>
    t.readReg64 .x0 = QEvent.status r ∧ (r.enough → Memory.read64 t.mem (frame s+112) = word r.offset)
  match z.phase with
  | .handleRet => Memory.read64 t.mem (frame s+104) = q.tag
  | .roomRet _ _ => Memory.read64 t.mem (frame s+96) = z.cursor.room
  | .resetRet => t.readReg64 .x0 = QReset.status (reset q z.cursor)
  | .openRet => reserve (opening z.cursor)
  | .writeRet h _ => reserve (writing q z.cursor h)
  | .closeRet => reserve (closing z.cursor)
  | _ => True

def kept (s t : State) : Prop :=
  ambient t = ambient {s with sp := frame s} ∧
  t.readReg64 (.gpr 16) = s.readReg64 (.gpr 16) ∧
  t.readReg64 (.gpr 17) = s.readReg64 (.gpr 17) ∧
  t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
  t.readReg64 (.gpr 31) = s.readReg64 (.gpr 31)

def registers (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  t.readReg64 .x19 = q.conn ∧ t.readReg64 .x20 = (buffers s).stream q ∧
  t.readReg64 .x22 = dst s ∧ t.readReg64 .x23 = z.cursor.flags ∧
  t.readReg64 .x24 = q.wire ∧ t.readReg64 .x27 = ptr s ∧ t.readReg64 .x29 = frame s ∧
  extra s q t z

def Control (b : Word) (s : State) (q : Request) (z : Spot) (t : State) :=
  t.pc = location b z.phase ∧ t.sp = frame s ∧ t.status = .Running ∧ kept s t ∧
  registers s q t z ∧ answer s q t z

def Final (s : State) (q : Request) (t : State) :=
  t.readReg64 .x0 = 0 ∧ ChunkTake.ARM64.Preserved s t ∧ Footprint s t q

def Inv (b : Word) (s : State) (q : Request) (initial : Cursor) (rs : List Record) (z : Spot) (t : State) :=
  match z.phase with
  | .entry => s = t ∧ rs = [] ∧ z.cursor = initial
  | .done0 | .done1 => Final s q t ∧ Agree (scratch s) (model s q rs z) t.mem
  | _ => Stable (rest s q) (spills s) t.mem ∧
    Agree (scratch s) (model s q rs z) t.mem ∧ Control b s q z t

def Progress (b : Word) (s : State) (q : Request) (initial : Cursor) :=
  Step q initial (Inv b s q initial) (Piece b (frame s) (buffers s) q)

theorem foot (h : Stable (rest s q) (spills s) t.mem) : Footprint s t q :=
  ⟨(allChanges h).1,(allChanges h).2.2.2⟩

theorem modelMove (s : State) (q : Request) (rs : List Record) (e : Edge)
    (ok : e.ok q) (plain : e.job q = none) :
    model s q (rs ++ e.work q) (e.dst q) =
      edits (writer (buffers s)) (buffers s) q e (model s q rs e.src) :=
  move _ _ _ _ _ _ ok plain

theorem modelCall (s : State) (q : Request) (rs : List Record) (e : Edge) (j : Job)
    (ok : e.ok q) (call : e.job q = some j) :
    beforeCall s q rs e = setup (writer (buffers s)) (buffers s) q e (model s q rs e.src) :=
  prepare _ _ _ _ _ _ _ ok call

end Libp2p.QuicEmit.ARM64
