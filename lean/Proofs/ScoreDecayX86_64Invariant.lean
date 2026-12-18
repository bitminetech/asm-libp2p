import Proofs.ScoreDecayX86_64Memory
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

open X86.SoftFloat
private abbrev stickyOnly (flags : BitVec 32) : Prop := flags &&& 0xffc0 = 0

private theorem sticky_union {a b : BitVec 32} (ha : stickyOnly a) (hb : stickyOnly b) :
    stickyOnly (a ||| b) := by
  unfold stickyOnly at *
  rw [BitVec.and_or_distrib_right, ha, hb]
  rfl

private theorem sticky_round_choices (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    stickyOnly (if p then (if q then 0 else if r then 0x30 else 0x20) else 0x28) := by
  unfold stickyOnly
  split
  · split
    · decide
    · split <;> decide
  · decide

private theorem round_flags_sticky (f : Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) :
    stickyOnly (roundPack f rc neg m e).2 := by
  unfold roundPack
  change stickyOnly ((if _ then ((_ : Word), if _ then 0 else if _ then 0x30 else 0x20)
    else ((_ : Word), 0x28)).2)
  rw [apply_ite (fun p : Word × BitVec 32 => p.2)]
  exact sticky_round_choices _ _ _

private theorem product_flags_sticky (f : Fmt) (rc : Nat) (a b : Word) :
    stickyOnly (fmul f rc a b).2 := by
  have snan : stickyOnly (if f.isSNaN a || f.isSNaN b then fIE else 0) := by
    split <;> rfl
  have de : stickyOnly (if f.isDenormal a || f.isDenormal b then fDE else 0) := by
    split <;> rfl
  unfold fmul
  dsimp only
  split
  · exact snan
  · split
    · exact snan
    · split
      · split
        · change stickyOnly fIE
          unfold stickyOnly
          decide
        · exact de
      · split
        · exact de
        · generalize sig f a = sa
          generalize sig f b = sb
          cases sa
          cases sb
          exact sticky_union (round_flags_sticky _ _ _ _ _) de


theorem control {s t : Cpu} (entry : Decay.X86_64.fpEnvironment s)
    (h : t.mxcsr = Decay.X86_64.accruedFlags s) : Decay.X86_64.fpEnvironment t := by
  have hm : stickyOnly (Decay.X86_64.multiplicationFlags s) := product_flags_sticky _ _ _ _
  have hc : stickyOnly (Decay.X86_64.comparisonFlags s) := by
    unfold Decay.X86_64.comparisonFlags preFlags
    split <;> split <;> rfl
  unfold stickyOnly at hm hc
  unfold Decay.X86_64.fpEnvironment at *
  rw [h,Decay.X86_64.accruedFlags,BitVec.and_or_distrib_right,
    BitVec.and_or_distrib_right,hm,hc,entry]
  rfl

structure Frame (s : Cpu) (q : Request) (t : Cpu) (w : Store) : Prop where
  stable : Stable (Rest s q) (pair s) t.mem
  data : Snapshot q w (view s t.mem)
  running : t.ms = none
  kept : t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15
  fp : Decay.X86_64.fpEnvironment t
  vectors : Decay.X86_64.XmmKept s t

def location (b : Word) : Spot → Word
  | .outer _ => b+36
  | .inner _ _ => b+78
  | .first _ _ => b+120
  | .mesh _ _ => b+143
  | .fail _ _ => b+166
  | .invalid _ _ => b+189
  | .next _ _ => b+212
  | .after _ => b+258
  | .advance _ => b+274
  | _ => b

def cursor (s : Cpu) (q : Request) (t : Cpu) (i j : Nat) :=
  t.regs.r8 = ptr s ∧ t.regs.r9 = ptr s+word (peer q i) ∧
  t.regs.r10 = word (q.peerCount - i) ∧ t.regs.rbp = ptr s+word (row q i j)

def registers (s : Cpu) (q : Request) (t : Cpu) : Spot → Prop
  | .entry | .done => True
  | .outer i => cursor s q t i 0
  | .advance i | .after i => cursor s q t i q.topicCount
  | .inner i j | .first i j | .mesh i j | .fail i j | .invalid i j | .next i j =>
    cursor s q t i j ∧ t.regs.r11 = ptr s+word (topic q j) ∧
    t.regs.rbx = word (q.topicCount - j)

def Ready (b : Word) (s : Cpu) (q : Request) (t : Cpu) (z : Spot) :=
  t.rip = location b z ∧ t.regs.rsp = frame s ∧ registers s q t z

def Final (s : Cpu) (q : Request) (t : Cpu) (w : Store) :=
  t.regs.rax = 0 ∧ Preserved s t ∧ Footprint s t q ∧ Snapshot q w (view s t.mem)

def Inv (b : Word) (s : Cpu) (q : Request) (v : Store) (z : Spot) (t : Cpu) (w : Store) :=
  match z with
  | .entry => s = t ∧ w = v
  | .done => Final s q t w
  | _ => Frame s q t w ∧ Ready b s q t z

def Prepared (b : Word) (s : Cpu) (q : Request) (e : Edge) (j : Job) (t : Cpu) :=
  t.rip = decayBase b ∧ t.regs.rsp = link s ∧
  ret t = resume b e ∧
  t.regs.rdi = ptr s+word j.counter ∧
  t.regs.rsi = ptr s+word j.factor ∧
  t.regs.rdx = ptr s+976 ∧
  registers s q t (e.dst q)

theorem foot (d : Frame s q t w) : Footprint s t q :=
  allChanges d.stable

theorem readyCall {k : Edge} {j : Job} (d : Frame s q t w) (h : Prepared b s q k j t) :
    Args b s t q k j :=
  ⟨foot d,h.1,d.running,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,d.fp⟩

end Libp2p.ScoreDecay.X86_64
