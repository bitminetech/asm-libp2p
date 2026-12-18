import Proofs.MplexEmitARM64Spills
namespace Libp2p.MplexEmit.ARM64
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
  | .test => b+68
  | .resetRet => b+344
  | .syn => b+104
  | .openRet => b+344
  | .loop => b+176
  | .writeRet _ _ => b+344
  | .body _ _ => b+456
  | .takeRet _ _ => b+504
  | .finish => b+240
  | .closeRet => b+344
  | .mark => b+284
  | .out => b+524
  | _ => b

def named (s : State) (q : Request) (t : State) : Prop :=
  ∀ j < (digits q.id 20).length,
    t.mem.read8 (frame s+96+word j) = (digits q.id 20)[j]!

def answer (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  let hdr := fun r : Record =>
    Memory.read64 t.mem ((buffers s).args+64) = (buffers s).pos q z.cursor ∧
    RecordOK (Memory.read64 t.mem) t.mem.read8 ((buffers s).args+16) (key q r.header) ∧
    RecordOK (Memory.read64 t.mem) t.mem.read8 ((buffers s).args+40) r.header.length
  match z.phase with
  | .resetRet => hdr (reset q z.cursor)
  | .openRet => hdr (opening q z.cursor) ∧ named s q t
  | .writeRet h _ => hdr (writing q z.cursor h)
  | .closeRet => hdr (closing q z.cursor)
  | .takeRet h _ => Memory.read64 t.mem ((buffers s).args+8) = ChunkTake.count (take q z.cursor h)
  | _ => True

def kept (s t : State) : Prop :=
  ambient t = ambient {s with sp := frame s} ∧
  t.readReg64 (.gpr 16) = s.readReg64 (.gpr 16) ∧
  t.readReg64 (.gpr 17) = s.readReg64 (.gpr 17) ∧
  t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
  t.readReg64 (.gpr 31) = s.readReg64 (.gpr 31)

def current (a : Addresses) (q : Request) (z : Spot) :=
  match z.phase with
  | .body h _ | .takeRet h _ => a.pos q z.cursor + Header.size q (dataHeader q z.cursor h)
  | _ => a.pos q z.cursor

def registers (s : State) (q : Request) (t : State) (z : Spot) : Prop :=
  t.readReg64 .x19 = dst s+q.skip ∧ t.readReg64 .x20 = (buffers s).stream q ∧
  t.readReg64 .x21 = current (buffers s) q z ∧ t.readReg64 .x22 = dst s+q.skip+q.capacity ∧
  t.readReg64 .x23 = z.cursor.flags ∧ t.readReg64 .x24 = q.id ∧
  t.readReg64 .x27 = ptr s ∧
  t.readReg64 .x28 = receipt s ∧ t.readReg64 .x29 = frame s ∧
  match z.phase with
  | .resetRet => t.readReg64 .x25 = (resetHeader z.cursor).kind ∧ t.readReg64 .x26 = (resetHeader z.cursor).length
  | .openRet => t.readReg64 .x25 = (openHeader q).kind ∧ t.readReg64 .x26 = (openHeader q).length
  | .writeRet h _ => t.readReg64 .x25 = (dataHeader q z.cursor h).kind ∧ t.readReg64 .x26 = (dataHeader q z.cursor h).length
  | .closeRet => t.readReg64 .x25 = (closeHeader z.cursor).kind ∧ t.readReg64 .x26 = (closeHeader z.cursor).length
  | .body h _ => t.readReg64 .x26 = amount q z.cursor h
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

end Libp2p.MplexEmit.ARM64
