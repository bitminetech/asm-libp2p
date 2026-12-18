import Proofs.YamuxEmitARM64Spills
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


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
  | .test => b+72
  | .resetRet => b+148
  | .syn => b+184
  | .openRet => b+276
  | .window => b+328
  | .updateRet => b+408
  | .loop => b+456
  | .takeRet _ _ => b+544
  | .writeRet _ _ => b+608
  | .finish => b+652
  | .closeRet => b+736
  | .mark => b+768
  | .out => b+788
  | _ => b

def answer (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  let hdr := fun r : Record =>
    Memory.read64 t.mem ((buffers s).args+48) = (buffers s).pos q z.cursor ∧
    ∀ i < 12, t.mem.read8 ((buffers s).args+32+word i) = (Header.bytes q r.header)[i]!
  match z.phase with
  | .resetRet => hdr (.reset (z.cursor.pos q))
  | .openRet => hdr (opening q z.cursor)
  | .updateRet => hdr (YamuxEmit.grant q z.cursor)
  | .writeRet h _ => hdr (writing q z.cursor h)
  | .closeRet => hdr (.finish (z.cursor.pos q))
  | .takeRet h _ => Memory.read64 t.mem ((buffers s).args+8) = ChunkTake.count (take q z.cursor h)
  | _ => True

def kept (s t : State) : Prop :=
  ambient t = ambient {s with sp := frame s} ∧
  t.readReg64 (.gpr 16) = s.readReg64 (.gpr 16) ∧
  t.readReg64 (.gpr 17) = s.readReg64 (.gpr 17) ∧
  t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
  t.readReg64 (.gpr 31) = s.readReg64 (.gpr 31)

def registers (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  t.readReg64 .x19 = (buffers s).connection q ∧ t.readReg64 .x20 = (buffers s).stream q ∧
  t.readReg64 .x21 = (buffers s).pos q z.cursor ∧ t.readReg64 .x22 = dst s+q.skip+q.capacity ∧
  t.readReg64 .x23 = z.cursor.flags ∧ t.readReg64 .x24 = q.id ∧
  t.readReg64 .x26 = dst s+q.skip ∧ t.readReg64 .x27 = ptr s ∧
  t.readReg64 .x28 = receipt s ∧ t.readReg64 .x29 = frame s ∧
  match z.phase with
  | .writeRet h _ => t.readReg64 .x25 = ChunkTake.count (take q z.cursor h)
  | _ => True

def Control (b : Word) (s : State) (q : Request) (z : Spot) (t : State) :=
  t.pc = location b z.phase ∧ t.sp = frame s ∧ t.status = .Running ∧ kept s t ∧
  registers s q t z ∧ answer s q t z

def Final (s : State) (q : Request) (t : State) :=
  t.readReg64 .x0 = 0 ∧ ChunkTake.ARM64.Preserved s t ∧ Footprint s t q

def Inv (b : Word) (s : State) (q : Request) (initial : Cursor) (rs : List Record) (z : Spot) (t : State) :=
  match z.phase with
  | .entry => s = t ∧ rs = [] ∧ z.cursor = initial
  | .done => Final s q t ∧ Agree (scratch s) (model s q rs z) t.mem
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

theorem modelCall (s : State) (q : Request) (rs : List Record) (e : Edge) :
    beforeCall s q rs e = model s q rs e.src :=
  prepare _ _ _ _ _ _

end Libp2p.YamuxEmit.ARM64
