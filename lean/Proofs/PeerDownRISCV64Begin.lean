import Models.PeerDownRISCV64Trace
import Proofs.PeerDownRISCV64Delta
import Proofs.PeerDownRISCV64Recorded
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem canRead {x : Address} (ok : c.writable x) : c.readable x 8 := by
  refine ⟨rfl,?_⟩
  rcases ok with h|h
  · exact .inl h
  · exact .inr (.inl (.inl h))

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 :=
  e.aligned _ (canRead ok)

theorem layout (i : Fin 75) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

variable {i : Fin 75}
structure At (c : Call) (p : Mapping) (s t : Machine) (i : Fin 75) (m : Machine) (f : Controls) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = m.mem
  ctl : controls t = f

def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+88) c.caller

theorem keepAdvance {b : Address} {i : Fin 75} {r : Register} {v : RegisterType r}
    (h : ScoreInvalid.RISCV64.Initialized t) :
    ScoreInvalid.RISCV64.Initialized (advanceRegister b i t r v) :=
  ((h.afterPut _ _).afterPut _ _).afterPut _ _

theorem keepStore {b a v : Address} {i : Fin 75}
    (h : ScoreInvalid.RISCV64.Initialized t) :
    ScoreInvalid.RISCV64.Initialized (storeAdvanced p b i t a v) := by
  have h1 : ScoreInvalid.RISCV64.Initialized (prepared b i t) := h.afterPut _ _
  have h2 : ScoreInvalid.RISCV64.Initialized (patchWord (prepared b i t) (p.physical a) v) := h1
  exact h2.afterPut _ _

theorem beginCall (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (prologue c) u ∧ At c p s u 2 (saved c p s) (controls s) ∧
      u.regs.get? .x10 = some c.a.state ∧ u.regs.get? .x11 = some c.a.request ∧ u.regs.get? .x12 = some c.a.actions ∧
      ScoreInvalid.RISCV64.Initialized u := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    rw [sitePC,layout];simpa using e.pc
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-96#12) input
  have adjust : c.stack + (-96#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r : Recorded c (event c.base 0) s m := h.recorded rfl
  have sp : m.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m,advance_other,e.returnPtr]
  have ok : c.writable (c.frame+88) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  let u := storeAdvanced p c.base 1 m (c.frame+88) c.caller
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 1) (.Regidx 2) 88 rfl ok (alignWrite e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) (read_x1 _ _ ((prepare_read (by decide)).trans link)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+88,8))) m u := by
    apply h1.recorded
    change event c.base 1 ((m.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [sp];rfl
  refine ⟨u,r (r1 (.done _)),⟨l2,?_,rfl,?_⟩,?_,?_,?_,keepStore (keepAdvance e.gprs)⟩
  all_goals simp (disch := decide) only [controls,u,m,advance_known,advance_other,store_other,
    e.statePtr,e.requestPtr,e.actionsPtr]

def gossipPC (b : Address) := b-38896
def enterGossip (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 8 s) .nextPC (gossipPC base)) .x1
    (sequentialTarget base 8)) .PC (gossipPC base)

theorem transferGossip (e : Boundary c p s) (l : Live c p s t 8) :
    Edge c 8 t (enterGossip c.base t) ∧ Stable p s (enterGossip c.base t) := by
  have prep : Stable p s (prepared c.base 8 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 8 t).regs.get? .PC = some (sitePC c.base 8) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 8 + (2058224#21).signExtend 64 = gossipPC c.base := by
    change c.base + 32#64 + (2058224#21).signExtend 64 = c.base -38896
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 8 + (2058224#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-38896) (by decide)
    unfold gossipPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 8 t) (sitePC c.base 8) (sequentialTarget c.base 8)
    (2058224#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkGossip (b : Address) : sequentialTarget b 8 = b+36 := by
  change b + 32#64 + 4#64 = b + 36#64
  rw [BitVec.add_assoc]; rfl

theorem enterGossip_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterGossip b s).regs.get? r = s.regs.get? r := by
  rw [enterGossip,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def actionPC (b : Address) := b-79920
def enterAction (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 15 s) .nextPC (actionPC base)) .x1
    (sequentialTarget base 15)) .PC (actionPC base)

theorem transferAction (e : Boundary c p s) (l : Live c p s t 15) :
    Edge c 15 t (enterAction c.base t) ∧ Stable p s (enterAction c.base t) := by
  have prep : Stable p s (prepared c.base 15 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 15 t).regs.get? .PC = some (sitePC c.base 15) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 15 + (2017172#21).signExtend 64 = actionPC c.base := by
    change c.base + 60#64 + (2017172#21).signExtend 64 = c.base -79920
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 15 + (2017172#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-79920) (by decide)
    unfold actionPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 15 t) (sitePC c.base 15) (sequentialTarget c.base 15)
    (2017172#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAction (b : Address) : sequentialTarget b 15 = b+64 := by
  change b + 60#64 + 4#64 = b + 64#64
  rw [BitVec.add_assoc]; rfl

theorem enterAction_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAction b s).regs.get? r = s.regs.get? r := by
  rw [enterAction,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def copyPC (b : Address) := b-81344
def enterCopy (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 40 s) .nextPC (copyPC base)) .x1
    (sequentialTarget base 40)) .PC (copyPC base)

theorem transferCopy (e : Boundary c p s) (l : Live c p s t 40) :
    Edge c 40 t (enterCopy c.base t) ∧ Stable p s (enterCopy c.base t) := by
  have prep : Stable p s (prepared c.base 40 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 40 t).regs.get? .PC = some (sitePC c.base 40) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 40 + (2015648#21).signExtend 64 = copyPC c.base := by
    change c.base + 160#64 + (2015648#21).signExtend 64 = c.base -81344
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 40 + (2015648#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-81344) (by decide)
    unfold copyPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 40 t) (sitePC c.base 40) (sequentialTarget c.base 40)
    (2015648#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCopy (b : Address) : sequentialTarget b 40 = b+164 := by
  change b + 160#64 + 4#64 = b + 164#64
  rw [BitVec.add_assoc]; rfl

theorem enterCopy_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCopy b s).regs.get? r = s.regs.get? r := by
  rw [enterCopy,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def releasePC (b : Address) := b-57904
def enterRelease (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 70 s) .nextPC (releasePC base)) .x1
    (sequentialTarget base 70)) .PC (releasePC base)

theorem transferRelease (e : Boundary c p s) (l : Live c p s t 70) :
    Edge c 70 t (enterRelease c.base t) ∧ Stable p s (enterRelease c.base t) := by
  have prep : Stable p s (prepared c.base 70 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 70 t).regs.get? .PC = some (sitePC c.base 70) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 70 + (2038968#21).signExtend 64 = releasePC c.base := by
    change c.base + 280#64 + (2038968#21).signExtend 64 = c.base -57904
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 70 + (2038968#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-57904) (by decide)
    unfold releasePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 70 t) (sitePC c.base 70) (sequentialTarget c.base 70)
    (2038968#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRelease (b : Address) : sequentialTarget b 70 = b+284 := by
  change b + 280#64 + 4#64 = b + 284#64
  rw [BitVec.add_assoc]; rfl

theorem enterRelease_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRelease b s).regs.get? r = s.regs.get? r := by
  rw [enterRelease,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

structure Slots (c : Call) (p : Mapping) (m : Machine) : Prop where
  link : loadWord p m (c.frame+88) = c.caller
  state : loadWord p m (c.frame+48) = c.a.state
  request : loadWord p m (c.frame+56) = c.a.request
  actions : loadWord p m (c.frame+64) = c.a.actions
  peer : loadWord p m (c.frame+72) = c.a.peer


end Libp2p.PeerDown.RISCV64
