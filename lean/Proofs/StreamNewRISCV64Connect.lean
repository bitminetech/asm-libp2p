import Proofs.StreamNewRISCV64Owner
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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



open SeenFind (AtByte)
theorem ownerPart (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1680)
    {x : Address} (h : AtByte (c.state+conn c.q+word i) 8 x) : c.stateMem.Contains x := by
  rw [←ownerAddr] at h
  exact statePart e (fixed e.valid (by have := ownerRange e.valid; omega)) h

def install (c : Call) (p : Mapping) (m : Machine) :=
  storeWord p (storeWord p m (c.state+conn c.q+1520) (index c.q))
    (c.state+conn c.q+1528) (c.q.count+1)

theorem nextCount (e : Boundary c p s) (f : Ready c p s t) :
    loadWord p (storeWord p t (c.state+conn c.q+1520) (index c.q)) (c.state+conn c.q+1528) = c.q.count := by
  refine (preserved e (connW e 1520 rfl (by decide))
    (fun _ a => .inr (.inl (ownerPart e 1528 (by decide) a))) ?_ _).trans
    ((f.ownerRead e 1528 (by decide)).trans e.inputs.live)
  change ∀ y, AtByte (c.state+conn c.q+word 1528) 8 y → ¬AtByte (c.state+conn c.q+word 1520) 8 y
  rw [←ownerAddr,←ownerAddr]
  have lim := ownerRange e.valid
  exact fun y h g => apart e.valid (by omega) (fixed e.valid (by omega)) _ y g h

theorem sentinel (x : Word) : x+1 = 0#64 ↔ x = -1 := by bv_omega

def connectPath (c : Call) : List Observation :=
  [event c.base 62 (some (c.state+conn c.q+1520,8)),
   event c.base 63 (some (c.state+conn c.q+1528,8)),
   event c.base 64,
   event c.base 65 (some (c.state+conn c.q+1528,8)),
   event c.base 66,
   event c.base 67]

theorem connect (e : Boundary c p s) (l62 : Live c p s t 62)
    (f : Ready c p s t)
    (sp : t.regs.get? .x2 = some (c.frame))
    (state : t.regs.get? .x10 = some (c.state))
    (idxR : t.regs.get? .x13 = some (index c.q))
    (owner : t.regs.get? .x17 = some (c.state+conn c.q))
    (hd : t.regs.get? .x14 = some (c.q.head))
    (baseR : t.regs.get? .x15 = some (word c.q.streams.offset)) :
    ∃ u, SegmentAt c t (connectPath c) u ∧ Live c p s u (if c.q.head = -1 then 73 else 68) ∧
      u.mem = (install c p t).mem ∧ Delta p c.rest (spills c p s) u ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (index c.q) ∧
      u.regs.get? .x14 = some (c.q.head) ∧
      u.regs.get? .x15 = some (word c.q.streams.offset) := by
  let m62 := t
  have ptr62 : m62.regs.get? .x17 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  have val62 : m62.regs.get? .x13 = some (index c.q) := by
    simp (disch := decide) only [m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  let m63 := storeAdvanced p c.base 62 m62 (c.state+conn c.q+1520) (index c.q)
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (word:=index c.q) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1520) e
    (.Regidx 13) (.Regidx 17) 1520 rfl (connW e 1520 rfl (by decide)) (alignWrite e (connW e 1520 rfl (by decide))) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr62))
    (reg13 _ _ ((prepare_read (by decide)).trans val62)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.state+conn c.q+1520,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x17).map (fun y => (y + (1520#64),8))) = _
    rw [ptr62]; rfl
  have ptr63 : m63.regs.get? .x17 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  have ok63 : c.readable (c.state+conn c.q+1528) 8 := ⟨rfl,.inl (connW e 1528 rfl (by decide))⟩
  have read63 : loadWord p m63 (c.state+conn c.q+1528) = c.q.count := by
    exact nextCount e (t:=t) f
  let m64 := advanceRegister c.base 63 m63 .x16 (c.q.count)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1528) (word:=c.q.count) e
    (.Regidx 17) (.Regidx 16) 1528 .x16 id rfl ok63 (alignRead e ok63) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr63))
    read63 put16 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.state+conn c.q+1528,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x17).map (fun y => (y + (1528#64),8))) = _
    rw [ptr63]; rfl
  have src64 : m64.regs.get? .x16 = some (c.q.count) := by
    simp (disch := decide) only [m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  have ex64 := Observed.RISCV64.execute_addi (prepared c.base 64 m64) _ (.Regidx 16) (.Regidx 16) 1 _
    (reg16 _ _ ((prepare_read (by decide)).trans src64)) (put16 _ _)
  let m65 := advanceRegister c.base 64 m64 .x16 (c.q.count+1)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x16 (c.q.count+1) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have ptr65 : m65.regs.get? .x17 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m65,m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  have val65 : m65.regs.get? .x16 = some (c.q.count+1) := by
    simp (disch := decide) only [m65,m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  let m66 := storeAdvanced p c.base 65 m65 (c.state+conn c.q+1528) (c.q.count+1)
  obtain ⟨h65,l66⟩ := l65.store (j:=66) (word:=c.q.count+1) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1528) e
    (.Regidx 16) (.Regidx 17) 1528 rfl (connW e 1528 rfl (by decide)) (alignWrite e (connW e 1528 rfl (by decide))) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr65))
    (reg16 _ _ ((prepare_read (by decide)).trans val65)) rfl
  have r65 : Recorded c (event c.base 65 (some (c.state+conn c.q+1528,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x17).map (fun y => (y + (1528#64),8))) = _
    rw [ptr65]; rfl
  have src66 : m66.regs.get? .x14 = some (c.q.head) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  have ex66 := Observed.RISCV64.execute_addi (prepared c.base 66 m66) _ (.Regidx 14) (.Regidx 16) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src66)) (put16 _ _)
  let m67 := advanceRegister c.base 66 m66 .x16 (c.q.head+1)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x16 (c.q.head+1) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have v67 : m67.regs.get? .x16 = some (c.q.head+1) := by
    simp (disch := decide) only [m67,m66,m65,m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]
  let m68 := go c.base 67 73 m67 (c.q.head+1 = 0#64)
  obtain ⟨h67,l68⟩ := l67.choose (j:=73) (k:=68) e rfl (c.q.head+1 = 0#64)
    (branch67 e l67 v67)
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  have st : Delta p c.rest (spills c p s) (install c p t) :=
    Delta.set e (Delta.set e f.rest (connW e 1520 rfl (by decide))
      (fun _ a => .inr (.inl (ownerPart e 1520 (by decide) a))) _)
      (connW e 1528 rfl (by decide)) (fun _ a => .inr (.inl (ownerPart e 1528 (by decide) a))) _
  have eq : m68.mem = (install c p t).mem := go_mem _ _ _ _ _
  have lv : Live c p s m68 (if c.q.head = -1 then 73 else 68) := by
    have eqn : (if c.q.head+1 = 0#64 then 73 else 68 : Fin 77) =
        (if c.q.head = -1 then 73 else 68 : Fin 77) := by simp only [sentinel]
    rw [← eqn]; exact l68
  refine ⟨m68,r62 (r63 (r64 (r65 (r66 (r67 (.done _)))))),lv,eq,st.same eq,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m68,m67,m66,m65,m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,owner,hd,baseR,BitVec.add_zero]

end Libp2p.StreamNew.RISCV64
