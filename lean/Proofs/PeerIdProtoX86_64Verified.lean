import Proofs.PeerIdProtoX86_64Hashed

namespace Libp2p.PeerIdProto.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg sha256_data_within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {b : Val} {d : Relocation} {s u v t : Cpu}

theorem direct (e : Entry b d s) (size : (count s).toNat ≤ 42) :
    ∃ u v t, Run b d s u v t ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read t.mem.read := by
  obtain ⟨w,h⟩ := inlinePath e size
  have st := h.stable e (by decide)
  have f := fetch_step e 19 (by decide) h.pc h.live st (by rfl)
  let u := step ⟨.jmp (.rel 22),2⟩ w
  have can : canonical (w.rip+24#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _ e.valid.wrapper 95 (by decide : 95 < 100))
  obtain ⟨regs,mem,live,plat,pc⟩ := skip w h.live can
  have same : byteView u.mem = byteView w.mem := congrArg byteView mem
  have st' : Stable (buffers b d s) (byteView s.mem) (byteView u.mem) := by rw [same]; exact st
  have whole : Frame (buffers b d s) s.mem.read u.mem.read := by
    intro a _ ha hb
    change (byteView u.mem).read8 a = (byteView s.mem).read8 a
    unfold Arm64.Memory.read8
    rw [st'.frame a ha hb]
  have link : u.mem.readSize .q s.regs.rsp = returningTo s := by
    unfold returningTo
    rw [byteView_read64,byteView_read64,same,h.mem]
    have eq : s.regs.rsp = (buffers b d s).pack + word 8 := (BitVec.sub_add_cancel _ _).symm
    rw [eq]
    exact cell64 (afterFill e.valid _ _ 7 (by decide) 8 (by change 8+8 ≤ 16; decide))
  have usp : u.regs.rsp = (buffers b d s).pack := by rw [show u.regs = w.regs from regs,h.regs]
  have ip : u.rip = b + 95 := by rw [show u.rip = _ from pc,h.pc,BitVec.add_assoc]; rfl
  obtain ⟨t,post,mt,rt,ret,ok,platform⟩ := epilogue e ip live usp link whole
  have ur : u.regs = _ := regs.trans h.regs
  refine ⟨u,u,t,⟨by rw [if_pos (by rw [length_eq];exact size)];exact ⟨.snoc h.steps f,rfl⟩,post⟩,
    ⟨by rw [rt,ur],?_⟩,⟨⟨platform.trans (plat.trans h.platform),?_⟩,ret,by rw [rt],ok⟩,?_⟩
  · rw [mt]
    change Agreement _ _ (byteView u.mem).read8
    rw [same,h.mem]
    exact inlineResult _ size
  · intro i
    rw [rt,ur]
    exact preserved s (s.regs.rsp + 8) 0 s.regs.rsi i
  · rw [mt]; exact whole

theorem verified (e : Entry b d s) :
    ∃ u v t, Run b d s u v t ∧ Safe b d s u v ∧ (42 < (msg s).bytes.size → Ready b d s u) ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read t.mem.read := by
  by_cases short : (msg s).bytes.size ≤ 42
  · obtain ⟨u,v,t,ran,ok,abi,frame⟩ := direct e (by rwa [← length_eq])
    exact ⟨u,v,t,ran,by rw [Safe,if_pos short]; exact covered b d s,
      fun h => False.elim ((Nat.not_lt.mpr short) h),ok,abi,frame⟩
  · obtain ⟨u,v,t,ran,safe,ready,ok,abi,frame⟩ := hashed e (by rw [← length_eq]; omega)
    exact ⟨u,v,t,ran,by rw [Safe,if_neg short]; exact safe,fun _ => ready,ok,abi,frame⟩

end Libp2p.PeerIdProto.X86_64
