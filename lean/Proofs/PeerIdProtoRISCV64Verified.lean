import Proofs.PeerIdProtoRISCV64Hashed

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
theorem direct (e : Entry b d s m) (size : (count s).toNat ≤ 42) :
    ∃ u a v c t n, Run b d s m u a v c t n ∧
      Correct b d s t ∧ ABI s t m n ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  obtain ⟨w,j,h⟩ := inlinePath e size
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system) (h.steps.view e.view)
    20 (by decide) h.pc rfl (by intro _ ha; cases ha)
  let u := retire d 20 w
  have pc : u.pc = b+108 := by
    change w.pc + 32 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have link : u.mem.read64 ((buffers b d s).pack+8) = s.reg 1 := by
    change w.mem.read64 _ = _
    rw [h.mem]
    exact (cell64 (afterFill e.valid _ _ 7 (by decide) 8 (by change 8+8 ≤ 16; decide))).trans (store_load _ _ _)
  have allow : Allowed u (.read ((buffers b d s).pack+8) .double) := by
    have ram := localRAM e 8 (by decide) (by decide)
    exact ⟨ram,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr ram.2,
      st.read _ _ (Crypto.ARM64.Imported.caller_region_read _ _ e.valid.localValid
        (fun a ha => e.access.stackRead a (e.valid.inLocal a ha)) 8 8 (by change 8+8 ≤ 16; decide))⟩⟩
  have sys := h.steps.system.trans f.system
  obtain ⟨t,n,post,mem,sp,ip,ra,x0,nv⟩ := epilogue e (e.board.of_system sys) f.agrees
    (text e st) pc h.stack h.kept link allow
  refine ⟨u,a,u,a,t,n,⟨by rw [if_pos (by rw [length_eq];exact size)];exact ⟨.snoc h.steps f,rfl,rfl⟩,post⟩,
    ⟨x0.trans h.input,?_⟩,⟨nv,sp,ip,ra,sys.trans post.system,post.view f.agrees⟩,?_⟩
  · rw [mem]
    change Agreement _ _ w.mem.read8
    rw [h.mem]
    exact inlineResult _ size
  · rw [mem]
    intro a _ ha hb
    change w.mem.read8 a = _
    unfold Arm64.Memory.read8
    rw [st.frame a ha hb]

theorem verified (e : Entry b d s m) :
    ∃ u a v c t n, Run b d s m u a v c t n ∧ Safe b d s u a v c ∧ (42 < (msg s).bytes.size → Ready b d s u) ∧
      Correct b d s t ∧ ABI s t m n ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  by_cases short : (msg s).bytes.size ≤ 42
  · obtain ⟨u,a,v,c,t,n,ran,ok,abi,frame⟩ := direct e (by rwa [← length_eq])
    exact ⟨u,a,v,c,t,n,ran,by rw [Safe,if_pos short]; exact covered b d s,
      fun h => False.elim ((Nat.not_lt.mpr short) h),ok,abi,frame⟩
  · obtain ⟨u,a,v,c,t,n,ran,safe,ready,ok,abi,frame⟩ := hashed e (by rw [← length_eq]; omega)
    exact ⟨u,a,v,c,t,n,ran,by rw [Safe,if_neg short]; exact safe,fun _ => ready,ok,abi,frame⟩

end Libp2p.PeerIdProto.RISCV64
