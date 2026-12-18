import Proofs.YamuxEmitX86_64Spills
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

def location (b : Word) : Phase → Word
  | .entry => b+0
  | .test => b+69
  | .resetRet => b+175
  | .syn => b+217
  | .openRet => b+347
  | .window => b+398
  | .updateRet => b+501
  | .loop => b+546
  | .takeRet _ _ => b+659
  | .writeRet _ _ => b+742
  | .finish => b+790
  | .closeRet => b+906
  | .mark => b+940
  | .out => b+962
  | _ => b

def answer (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  let hdr := fun r : Record =>
    read t.mem ((buffers s).args+48) = (buffers s).pos q z.cursor ∧
    ∀ i < 12, t.mem.read ((buffers s).args+32+word i) = (Header.bytes q r.header)[i]!
  match z.phase with
  | .resetRet => hdr (.reset (z.cursor.pos q))
  | .openRet => hdr (opening q z.cursor)
  | .updateRet => hdr (grant q z.cursor)
  | .writeRet h _ => hdr (writing q z.cursor h)
  | .closeRet => hdr (.finish (z.cursor.pos q))
  | .takeRet h _ => read t.mem ((buffers s).args+8) = ChunkTake.count (take q z.cursor h)
  | _ => True

def kept (s t : Cpu) : Prop :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def registers (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  t.regs.rbx = (buffers s).connection q ∧ t.regs.rbp = (buffers s).stream q ∧
  t.regs.r12 = (buffers s).pos q z.cursor ∧ t.regs.r13 = dst s+q.skip+q.capacity ∧
  t.regs.r14 = receipt s ∧ t.regs.r15 = ptr s ∧
  read t.mem (frame s) = z.cursor.flags ∧ read t.mem (frame s+8) = q.id ∧
  read t.mem (frame s+24) = dst s+q.skip ∧
  match z.phase with
  | .writeRet h _ => read t.mem (frame s+16) = ChunkTake.count (take q z.cursor h)
  | _ => True

def Control (b : Word) (s : Cpu) (q : Request) (z : Spot) (t : Cpu) :=
  t.rip = location b z.phase ∧ t.regs.rsp = frame s ∧ t.ms = none ∧ kept s t ∧
  registers s q t z ∧ answer s q t z

def Final (s : Cpu) (q : Request) (t : Cpu) :=
  t.regs.rax = 0 ∧ ChunkTake.X86_64.Preserved s t ∧ Footprint s t q

def Inv (b : Word) (s : Cpu) (q : Request) (initial : Cursor) (rs : List Record) (z : Spot) (t : Cpu) :=
  match z.phase with
  | .entry => s = t ∧ rs = [] ∧ z.cursor = initial
  | .done => Final s q t ∧ Agree (scratch s) (model s q rs z) t.mem
  | _ => Stable (rest s q) (spills s) t.mem ∧
    Agree (scratch s) (model s q rs z) t.mem ∧ Control b s q z t

def Progress (r : Rights) (b : Word) (s : Cpu) (q : Request) (initial : Cursor) :=
  Step q initial (Inv b s q initial) (Piece r b (frame s) (buffers s) q)

theorem foot (h : Stable (rest s q) (spills s) t.mem) : Footprint s t q :=
  allChanges h

theorem modelMove (s : Cpu) (q : Request) (rs : List Record) (e : Edge)
    (ok : e.ok q) (plain : e.job q = none) :
    model s q (rs ++ e.work q) (e.dst q) =
      edits (writer (buffers s)) (buffers s) q e (model s q rs e.src) :=
  move _ _ _ _ _ _ ok plain

theorem modelCall (s : Cpu) (q : Request) (rs : List Record) (e : Edge) :
    beforeCall s q rs e = model s q rs e.src :=
  prepare _ _ _ _ _ _

end Libp2p.YamuxEmit.X86_64
