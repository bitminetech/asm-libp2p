import Proofs.RandomBlockRISCV64Permissions

noncomputable section
namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

def item (s : CPU) := lane s.mem (s.reg 10)
def spill (s : CPU) (p : Addr) := s.mem.write64 (p+72) (s.reg 1)

structure Progress (b : Addr) (d : Relocation) (s : CPU) (m : Machine)
    (t : CPU) (n : Machine) (i count : Nat) (src tmp : Addr) : Prop where
  steps : Segment b d (buffers b d s) 0 s m i t n
  pc : t.pc = b + word (site d i).offset
  kept : preserved s t
  stack : t.reg 2 = (buffers b d s).pack
  dst : t.reg 11 = s.reg 11
  input : t.reg 10 = src
  tmpVal : t.reg 5 = tmp
  mem : t.mem =
    if count = 9 then commit (buffers b d s) s.mem (fill (item s) (buffers b d s).pack (spill s (buffers b d s).pack) 8)
    else fill (item s) (buffers b d s).pack (spill s (buffers b d s).pack) count

theorem Progress.stable {i k x v} (h : Progress b d s m t n i k x v)
    (e : Entry b d s m) (ok : k ≤ 8) : Stable (buffers b d s) s.mem t.mem := by
  rw [h.mem, if_neg (by omega)]
  have sp : Stable (buffers b d s) s.mem (spill s (buffers b d s).pack) :=
    (Stable.refl _ _).localStore e.valid _ 72 (by change 72+8 ≤ 80; decide)
  exact sp.fillStable e.valid _ k ok

theorem Progress.changed {i k x v} (h : Progress b d s m t n i k x v)
    (e : Entry b d s m) (ok : k = 9) : Rest (buffers b d s) s.mem t.mem := by
  rw [h.mem, if_pos ok]
  have sp : Stable (buffers b d s) s.mem (spill s (buffers b d s).pack) :=
    (Stable.refl _ _).localStore e.valid _ 72 (by change 72+8 ≤ 80; decide)
  exact (sp.fillStable e.valid _ 8 (by decide)).update e.valid

theorem beginPack (e : Entry b d s m) :
    ∃ t n, Progress b d s m t n 2 0 (s.reg 10) (s.reg 5) := by
  obtain ⟨a,fa⟩ := fetch_step e (t := s) (fun _ _ => rfl) e.board e.view 0 (by decide)
    (by change s.pc = b + word 0; simpa [word] using e.pc) rfl (by intro _ h; cases h)
  let u := retire d 0 s
  have ue : u = (s.advance 2).put 2 (s.reg 2 + (-80)) := rfl
  have pc : u.pc = b+2 := by rw [ue,pc_put,pc_advance,e.pc]; rfl
  have um : u.mem = s.mem := by rw [ue,memory_put,memory_advance]
  have st : Stable (buffers b d s) s.mem u.mem := by rw [um]; exact .refl _ _
  have sp : u.reg 2 = (buffers b d s).pack := by
    simp [ue,buffers,BitVec.sub_eq_add_neg]
  obtain ⟨n,fn⟩ := fetch_step e (text e st.rest) (e.board.of_system fa.system) fa.agrees 1
    (by decide) pc (by
      change [Access.write (u.reg 2+72) .double] = _
      rw [sp]; rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 72 (by decide) (by decide))
  have ve : retire d 1 u = (u.advance 2).write (u.mem.write64 (u.reg 2+72) (u.reg 1)) := rfl
  have ku : preserved s u := by
    rw [ue]
    exact preservePut _ _ _ _ _ (by decide) ⟨rfl,fun _ _ => rfl⟩
  refine ⟨retire d 1 u,n,.snoc (.snoc .start fa) fn,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ve,pc_write,pc_advance,pc,BitVec.add_assoc]; rfl
  · rw [ve]; exact ku
  · rw [ve,reg_write,reg_advance]; exact sp
  · rw [ve]; simp [ue]
  · rw [ve]; simp [ue]
  · rw [ve]; simp [ue]
  · rw [ve,memory_write,sp,um]
    simp [ue,fill,spill]

end Libp2p.RandomBlock.RISCV64
