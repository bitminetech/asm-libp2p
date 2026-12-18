import Proofs.MplexEmitX86_64Spills
namespace Libp2p.MplexEmit.X86_64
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
  | .test => b+64
  | .resetRet => b+409
  | .syn => b+115
  | .openRet => b+409
  | .loop => b+192
  | .writeRet _ _ => b+409
  | .body _ _ => b+532
  | .takeRet _ _ => b+594
  | .finish => b+264
  | .closeRet => b+409
  | .mark => b+324
  | .out => b+617
  | _ => b

def named (s : Cpu) (q : Request) (t : Cpu) : Prop :=
  ∀ j < (digits q.id 20).length,
    t.mem.read (frame s+32+word j) = (digits q.id 20)[j]!

def answer (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  let hdr := fun r : Record =>
    RecordOK (read t.mem) t.mem.read ((buffers s).args+16) (key q r.header) ∧
    RecordOK (read t.mem) t.mem.read ((buffers s).args+40) r.header.length
  match z.phase with
  | .test | .syn => t.regs.rax = z.cursor.flags
  | .resetRet => hdr (reset q z.cursor)
  | .openRet => hdr (opening q z.cursor) ∧ named s q t
  | .writeRet h _ => hdr (writing q z.cursor h)
  | .closeRet => hdr (closing q z.cursor)
  | .takeRet h _ => read t.mem ((buffers s).args+8) = ChunkTake.count (take q z.cursor h)
  | _ => True

def kept (s t : Cpu) : Prop :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def current (a : Addresses) (q : Request) (z : Spot) :=
  match z.phase with
  | .body h _ | .takeRet h _ => a.pos q z.cursor + Header.size q (dataHeader q z.cursor h)
  | _ => a.pos q z.cursor

def registers (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  t.regs.rbx = dst s+q.skip ∧ t.regs.rbp = (buffers s).stream q ∧
  t.regs.r12 = current (buffers s) q z ∧ t.regs.r13 = dst s+q.skip+q.capacity ∧
  t.regs.r14 = receipt s ∧ t.regs.r15 = ptr s ∧
  read t.mem (frame s) = z.cursor.flags ∧ read t.mem (frame s+8) = q.id ∧
  match z.phase with
  | .resetRet => read t.mem (frame s+16) = (resetHeader z.cursor).kind ∧ read t.mem (frame s+24) = (resetHeader z.cursor).length
  | .openRet => read t.mem (frame s+16) = (openHeader q).kind ∧ read t.mem (frame s+24) = (openHeader q).length
  | .writeRet h _ => read t.mem (frame s+16) = (dataHeader q z.cursor h).kind ∧ read t.mem (frame s+24) = (dataHeader q z.cursor h).length
  | .closeRet => read t.mem (frame s+16) = (closeHeader z.cursor).kind ∧ read t.mem (frame s+24) = (closeHeader z.cursor).length
  | .body h _ => read t.mem (frame s+24) = amount q z.cursor h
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

end Libp2p.MplexEmit.X86_64
