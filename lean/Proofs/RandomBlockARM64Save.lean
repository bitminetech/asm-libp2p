import Proofs.RandomBlockARM64Steps
import Proofs.RandomBlockLocals

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


def item (s : State) := lane s.mem (s.readReg64 .x0)

def spill (s : State) (p : Word) :=
  (s.mem.write64 (p+64) (s.readReg64 .x29)).write64 (p+72) (s.readReg64 .lr)

theorem savedMem (e : Entry b d s) :
    Stable (buffers b d s) s.mem (spill s (buffers b d s).pack) :=
  ((Stable.refl _ _).localStore e.valid _ 64 (by change 64+8 ≤ 80; decide)).localStore
    e.valid _ 72 (by change 72+8 ≤ 80; decide)

structure Progress (b : Word) (d : Relocation) (s t : State) (i n : Nat) (sp x y z : Word) : Prop where
  steps : Segment b d (buffers b d s) 0 s i t
  pc : t.pc = b + word (4*i)
  live : t.status = .Running
  preserve : kept s t
  stack : t.sp = sp
  dst : t.readReg64 .x1 = s.readReg64 .x1
  src : t.readReg64 .x0 = x
  lo : t.readReg64 .x9 = y
  hi : t.readReg64 .x10 = z
  mem : t.mem =
    if n = 9 then commit (buffers b d s) s.mem (fill (item s) (buffers b d s).pack (spill s (buffers b d s).pack) 8)
    else fill (item s) (buffers b d s).pack (spill s (buffers b d s).pack) n

theorem Progress.stable {i n : Nat} {p x y z : Word} (h : Progress b d s t i n p x y z)
    (e : Entry b d s) (ok : n ≤ 8) : Stable (buffers b d s) s.mem t.mem := by
  rw [h.mem, if_neg (by omega)]
  exact (savedMem e).fillStable e.valid _ n ok

theorem Progress.changed {i n : Nat} {p x y z : Word} (h : Progress b d s t i n p x y z)
    (e : Entry b d s) (ok : n = 9) : Rest (buffers b d s) s.mem t.mem := by
  rw [h.mem, if_pos ok]
  exact ((savedMem e).fillStable e.valid _ 8 (by decide)).update e.valid

theorem status_sp (s : State) (v : Word) : (s.writeReg64 .sp v).status = s.status := by
  cases s; rfl

set_option maxRecDepth 3000 in
theorem beginPack (e : Entry b d s) :
    ∃ t, Progress b d s t 1 0 ((buffers b d s).pack+64)
      (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10) := by
  have st := Stable.refl (buffers b d s) s.mem
  have eq : s.sp + 18446744073709551600#64 = (buffers b d s).pack+64 := by
    change _ = s.sp - 80 + 64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have eq' : s.sp + 18446744073709551600#64 + 8#64 = (buffers b d s).pack+72 := by
    rw [eq,BitVec.add_assoc]; rfl
  have f := fetch_step e 0 (by decide) (by simpa [word] using e.pc) e.running (text e st.rest) (by
    change pair true (s.sp + 18446744073709551600#64) = _
    rw [eq]; rfl)
  have eff := effect0 d s ((sp_alignment _).mpr e.aligned)
    (by rw [eq]; exact st.localWrite e.valid e.access 64 (by change 64+8 ≤ 80; decide))
    (by rw [eq']; exact st.localWrite e.valid e.access 72 (by change 72+8 ≤ 80; decide))
  refine ⟨retire d 0 s, .snoc .start f, ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_set_mem,e.pc]; rfl
  · simp only [eff,status_advance,status_sp,status_set_mem,e.running]
  · simp only [eff,kept,retStable_advance,retStable_sp,retStable_mem,nv_advance,nv_write_sp,nv_set_mem]
    exact ⟨trivial, fun _ => trivial⟩
  · simp only [eff,sp_advance,sp_write_sp,eq]
  · simp only [eff,reg_advance,Reg.x1,reg_write_sp,reg_set_mem]
  · simp only [eff,reg_advance,Reg.x0,reg_write_sp,reg_set_mem]
  · simp only [eff,reg_advance,Reg.x9,reg_write_sp,reg_set_mem]
  · simp only [eff,reg_advance,Reg.x10,reg_write_sp,reg_set_mem]
  · simp only [eff,mem_advance,mem_write_sp,mem_set_mem,eq,fill,spill,BitVec.add_assoc]
    rfl

end Libp2p.RandomBlock.ARM64
