import Proofs.QuicEmitX86_64Spills
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

def location (b : Word) : Phase → Word
  | .entry => b+0
  | .test => b+47
  | .rst => b+57
  | .resetRet => b+85
  | .dead => b+94
  | .syn => b+107
  | .openRet => b+166
  | .handleRet => b+236
  | .send => b+251
  | .loop => b+263
  | .roomRet _ _ => b+351
  | .writeRet _ _ => b+435
  | .takeRet _ _ => b+555
  | .finish => b+577
  | .closeRet => b+642
  | .mark => b+685
  | .ok => b+705
  | .full => b+709
  | .out0 => b+714
  | .out1 => b+714
  | _ => b

def extra (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  match z.phase with
  | .handleRet => t.regs.r12 = (buffers s).pos q z.cursor
  | .roomRet h _ => read t.mem (frame s+16) = available q z.cursor h
  | .writeRet h _ | .takeRet h _ => read t.mem (frame s+16) = amount q z.cursor h
  | .out0 => t.regs.rax = 0
  | .out1 => t.regs.rax = 1
  | _ => True

def answer (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  let reserve := fun r : QEvent.Reservation =>
    t.regs.rax = QEvent.status r ∧ (r.enough → read t.mem (frame s+48) = word r.offset)
  match z.phase with
  | .handleRet => read t.mem (frame s+48) = q.tag
  | .roomRet _ _ => read t.mem (frame s+32) = z.cursor.room
  | .resetRet => t.regs.rax = QReset.status (reset q z.cursor)
  | .openRet => reserve (opening z.cursor)
  | .writeRet h _ => reserve (writing q z.cursor h)
  | .closeRet => reserve (closing z.cursor)
  | _ => True

def kept (s t : Cpu) : Prop :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def registers (s : Cpu) (q : Request) (t : Cpu) (z : Spot) : Prop :=
  t.regs.rbx = q.conn ∧ t.regs.rbp = (buffers s).stream q ∧
  t.regs.r13 = dst s ∧ t.regs.r15 = ptr s ∧
  read t.mem (frame s) = z.cursor.flags ∧ read t.mem (frame s+8) = q.wire ∧
  extra s q t z

def Control (b : Word) (s : Cpu) (q : Request) (z : Spot) (t : Cpu) :=
  t.rip = location b z.phase ∧ t.regs.rsp = frame s ∧ t.ms = none ∧ kept s t ∧
  registers s q t z ∧ answer s q t z

def Final (s : Cpu) (q : Request) (t : Cpu) :=
  t.regs.rax = 0 ∧ ChunkTake.X86_64.Preserved s t ∧ Footprint s t q

def Inv (b : Word) (s : Cpu) (q : Request) (initial : Cursor) (rs : List Record) (z : Spot) (t : Cpu) :=
  match z.phase with
  | .entry => s = t ∧ rs = [] ∧ z.cursor = initial
  | .done0 | .done1 => Final s q t ∧ Agree (scratch s) (model s q rs z) t.mem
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

theorem modelCall (s : Cpu) (q : Request) (rs : List Record) (e : Edge) (j : Job)
    (ok : e.ok q) (call : e.job q = some j) :
    beforeCall s q rs e = setup (writer (buffers s)) (buffers s) q e (model s q rs e.src) :=
  prepare _ _ _ _ _ _ _ ok call

end Libp2p.QuicEmit.X86_64
