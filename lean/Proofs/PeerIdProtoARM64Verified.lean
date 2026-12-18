import Proofs.PeerIdProtoARM64Hashed

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



theorem direct (e : Entry b d s) (size : (count s).toNat ≤ 42) :
    ∃ u v t, Run b d s u v t ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  obtain ⟨w,h⟩ := inlinePath e size
  have st := h.stable e (by decide)
  have f := fetch_step e 14 (by decide) h.pc h.live (text e st) (by rfl)
  let u := retire d 14 w
  have eff : u = w.setPC (w.pc+20) := effect14 _ _
  have pc : u.pc = b+76 := by
    rw [eff]; change w.pc + 20 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have st' : Stable (buffers b d s) s.mem u.mem := by rw [eff]; exact st
  have stack : u.sp = (buffers b d s).pack := by rw [eff]; simpa using h.stack
  have slots : restoredSlots s u (buffers b d s).pack := by
    have old := spillEntries s (buffers b d s).pack
    unfold restoredSlots
    have mem : u.mem = w.mem := by rw [eff]; rfl
    rw [mem,h.mem]
    exact ⟨(cell64 (afterFill e.valid _ _ 7 (by decide) 0 (by change 0+8 ≤ 16; decide))).trans old.1,
      (cell64 (afterFill e.valid _ _ 7 (by decide) 8 (by change 8+8 ≤ 16; decide))).trans old.2⟩
  have read (i : Nat) (fit : i + 8 ≤ 16) : u.mem.canRead ((buffers b d s).pack + word i) 8 = true :=
    st'.read _ _ (caller_region_read _ _ e.valid.localValid
      (fun a ha => e.access.stackRead a (e.valid.inLocal a ha)) i 8 fit)
  obtain ⟨z,post,mem,sp,ip,run,x0,nvs,platform⟩ := epilogue e (text e st')
    (by rw [eff]; exact h.live) pc stack (by rw [eff]; exact h.preserve) slots
    (read 0 (by decide)) (read 8 (by decide))
  refine ⟨u,u,z,⟨by rw [if_pos (by rw [length_eq]; exact size)]; exact ⟨.snoc h.steps f,rfl⟩,post⟩,
    ⟨x0.trans (by rw [eff]; exact h.src),?_⟩,⟨nvs,platform,sp,ip,run⟩,?_⟩
  · rw [mem]
    change Agreement _ _ w.mem.read8
    rw [h.mem]; exact inlineResult _ size
  · rw [mem]
    intro a _ ha hb
    unfold Memory.read8
    rw [st'.frame a ha hb]

theorem verified (e : Entry b d s) :
    ∃ u v t, Run b d s u v t ∧ Safe b d s u v ∧ (42 < (msg s).bytes.size → Ready b d s u) ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  by_cases short : (msg s).bytes.size ≤ 42
  · obtain ⟨u,v,t,ran,ok,abi,frame⟩ := direct e (by rwa [← length_eq])
    exact ⟨u,v,t,ran,by rw [Safe,if_pos short]; exact covered b d s,
      fun h => False.elim ((Nat.not_lt.mpr short) h),ok,abi,frame⟩
  · obtain ⟨u,v,t,ran,safe,ready,ok,abi,frame⟩ := hashed e (by rw [← length_eq]; omega)
    exact ⟨u,v,t,ran,by rw [Safe,if_neg short]; exact safe,fun _ => ready,ok,abi,frame⟩

end Libp2p.PeerIdProto.ARM64
