import Proofs.ScoreDeliveryRISCV64Nan
import Proofs.ScoreDeliveryRISCV64Ordered
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

theorem numericCap (e : Boundary c p s) (aok : c.counter a) (n : nan cap = false)
    (h : StateAt c p s t 49 (storeWord p m a (increase .riscv64 old).1) f mask)
    (addr : t.regs.get? .x10 = some a) (bound : t.regs.get? .x13 = some cap)
    (val : t.regs.get? .x14 = some (increase .riscv64 old).1)
    (inf : t.regs.get? .x15 = some 0xffe0000000000000) :
    ∃ u, Segment c.base c.caller t ([event c.base 49,event c.base 50] ++
      if nan (increase .riscv64 old).1 then [] else orderedPath c a (increase .riscv64 old).1 cap) u ∧
      StateAt c p s u 68 (storeWord p m a (capped .riscv64 old cap)) f mask := by
  obtain ⟨l49,sp,mem,ctl,slots⟩ := h
  let m49 := t
  have src49 : m49.regs.get? .x14 = some ((increase .riscv64 old).1) := by
    exact val
  let m50 := advanceRegister c.base 49 m49 .x16 (((increase .riscv64 old).1) <<< (1 : Nat))
  have ex49 := execute_slli (prepared c.base 49 m49)
    _ (.Regidx 14) (.Regidx 16) 1 _ (by decide)
    (reg14 _ _ ((prepare_read (by decide)).trans src49)) (put16 _ _)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x16 (((increase .riscv64 old).1) <<< (1 : Nat)) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl

  let v := go c.base 50 68 m50 (nan (increase .riscv64 old).1 = true)
  have lt : m50.regs.get? .x15 = some 0xffe0000000000000 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans inf
  have cond := test50 e l50 (x:=(increase .riscv64 old).1) lt (advance_known _ _ _ _ _ (by decide))
  obtain ⟨h50,live⟩ := l50.choose (j:=68) (k:=51) e rfl (nan (increase .riscv64 old).1 = true) cond
  have r50 : Recorded c (event c.base 50) m50 v := h50.recorded rfl
  have first : Segment c.base c.caller t [event c.base 49,event c.base 50] v := r49 (r50 (.done _))
  have eq : v.mem = t.mem := go_mem _ _ _ _ _
  have ready : StateAt c p s v (if nan (increase .riscv64 old).1 then 68 else 51)
      (storeWord p m a (increase .riscv64 old).1) f mask := by
    refine ⟨live,?_,mem.same eq,?_,slots.same eq⟩
    all_goals simp (disch := decide) only [v,go_other,controls,m50,m49,advance_other,sp] <;> exact ctl
  cases g : nan (increase .riscv64 old).1
  · rw [if_neg (by rw [g]; decide : ¬nan (increase .riscv64 old).1 = true)] at ready
    have regs : v.regs.get? .x10 = some a ∧ v.regs.get? .x13 = some cap ∧
        v.regs.get? .x14 = some (increase .riscv64 old).1 := by
      simp (disch := decide) only [v,go_other,m50,m49,advance_other,addr,bound,val,and_self]
    obtain ⟨u,tail,done⟩ := ordered e aok ready regs.1 regs.2.1 regs.2.2 g n
    exact ⟨u,first.append tail,done⟩
  rw [if_pos g] at ready
  have same : capped .riscv64 old cap = (increase .riscv64 old).1 := by
    unfold capped minimum
    rw [if_pos (by simp [g])]
    exact (canonical _ g).symm
  rw [same]
  exact ⟨v,by simpa using first,ready⟩

theorem clamp (e : Boundary c p s) (aok : c.counter a)
    (h : StateAt c p s t 48 (storeWord p m a (increase .riscv64 old).1) f mask)
    (addr : t.regs.get? .x10 = some a) (bound : t.regs.get? .x13 = some cap)
    (val : t.regs.get? .x14 = some (increase .riscv64 old).1)
    (inf : t.regs.get? .x15 = some 0xffe0000000000000)
    (mag : t.regs.get? .x16 = some (cap <<< (1 : Nat))) :
    ∃ u, Segment c.base c.caller t (path c a (increase .riscv64 old).1 cap) u ∧
      StateAt c p s u 68 (storeWord p m a (capped .riscv64 old cap))
        (if signaling cap then raised f 16 else f) mask := by
  obtain ⟨l,sp,mem,ctl,slots⟩ := h
  let v := go c.base 48 60 t (nan cap = true)
  have cond := test48 e l inf mag
  obtain ⟨edge,live⟩ := l.choose (j:=60) (k:=49) e rfl (nan cap = true) cond
  have r : Recorded c (event c.base 48) t v := edge.recorded rfl
  have eq : v.mem = t.mem := go_mem _ _ _ _ _
  have ready : StateAt c p s v (if nan cap then 60 else 49)
      (storeWord p m a (increase .riscv64 old).1) f mask := by
    refine ⟨live,?_,mem.same eq,?_,slots.same eq⟩
    all_goals simp (disch := decide) only [v,go_other,controls,sp] <;> exact ctl
  have reg : v.regs.get? .x10 = some a ∧ v.regs.get? .x13 = some cap ∧
      v.regs.get? .x14 = some (increase .riscv64 old).1 ∧ v.regs.get? .x15 = some 0xffe0000000000000 := by
    simp (disch := decide) only [v,go_other,addr,bound,val,inf,and_self]
  unfold path
  cases n : nan cap
  · rw [if_neg (by rw [n]; decide : ¬nan cap = true)] at ready
    obtain ⟨u,g,done⟩ := numericCap e aok n ready reg.1 reg.2.1 reg.2.2.1 reg.2.2.2
    exact ⟨u,r g,by simpa [signaling,n] using done⟩
  rw [if_pos n] at ready
  obtain ⟨u,g,done⟩ := nanCap e aok n ready reg.1 reg.2.1
  exact ⟨u,r g,by simpa [capped,minimum,n] using done⟩

end Libp2p.ScoreDelivery.RISCV64
