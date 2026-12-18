import Proofs.ReseedX86_64Tail
import Requirements.ReseedX86_64Equal

namespace Libp2p.Reseed.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg sha256_data_within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {b : Val} {d : Relocation} {s u v t : Cpu}

theorem covered (b : Val) (d : Relocation) (s : Cpu) (i : Fin 24) :
    Covered (buffers b d s) (touches (buffers b d s) i.val) := by
  interval_cases i
  · exact fun _ h => nomatch h
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .inl ⟨0, by change 0+8 ≤ 96; decide, rfl⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .inl ⟨8, by change 8+8 ≤ 96; decide, rfl⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .inl ⟨16, by change 16+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,0,by change 0+8 ≤ 32; decide,.inl (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨24, by change 24+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,8,by change 8+8 ≤ 32; decide,.inl (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨32, by change 32+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,16,by change 16+8 ≤ 32; decide,.inl (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨40, by change 40+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,24,by change 24+8 ≤ 32; decide,.inl (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨48, by change 48+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,0,by change 0+8 ≤ 32; decide,.inr (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨56, by change 56+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,8,by change 8+8 ≤ 32; decide,.inr (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨64, by change 64+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,16,by change 16+8 ≤ 32; decide,.inr (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨72, by change 72+8 ≤ 96; decide, rfl⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inr (.inr ⟨rfl,24,by change 24+8 ≤ 32; decide,.inr (by simp [word])⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact .inl ⟨80, by change 80+8 ≤ 96; decide, rfl⟩
  · exact fun _ h => nomatch h
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .inr (.inl ⟨rfl,rfl,by change 8 ≤ 512; decide⟩)
  · exact fun _ h => nomatch h
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .inl ⟨88, by change 88+8 ≤ 96; decide, rfl⟩

theorem callResult (h : Ready b d s u) (e : Entry b d s) :
    ∃ v, Safe b d s u v ∧ Correct b d s v ∧
      Crypto.Baseline.PreservedOutside u.mem.read v.mem.read (buffers b d s).state (buffers b d s).child := by
  have entry := prepare (h.grants e) h.prepared
  obtain ⟨out,ran,ok⟩ := invoke (h.grants e) h.prepared
  change Crypto.X86_64.CallerEntry _ _ (material _ u.regs.rsi _) _ at entry
  change Returned _ _ _ (material _ u.regs.rsi _) at ran
  change OutputMatches _ u.regs.rsi (blockAt _ u.regs.rsi) _ at ok
  rw [h.key] at entry ran ok
  refine ⟨out, ⟨entry, sha256_data_within entry, ran, covered b d s⟩, ⟨?_,ok⟩,?_⟩
  · have status := ran.2.1.status
    unfold material at status
    rw [(conformance _ _).1] at status
    exact status
  · have frame := ran.2.1.frame
    have outEq : Crypto.X86_64.outputRegion u = (buffers b d s).state := by
      change Crypto.Baseline.Region.mk u.regs.rsi 32 = _
      rw [h.key]; rfl
    have stack : Crypto.X86_64.stackRegion u = (buffers b d s).child := by
      change Crypto.Baseline.Region.mk (u.regs.rsp - 504) 512 = _
      rw [h.sp]
      change Crypto.Baseline.Region.mk ((buffers b d s).pack - 8 - 504) 512 =
        Crypto.Baseline.Region.mk ((buffers b d s).pack - 512) 512
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    rw [outEq,stack] at frame
    exact frame

theorem verified (e : Entry b d s) :
    ∃ u v t, Run b d s u v t ∧ Safe b d s u v ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read t.mem.read := by
  obtain ⟨u,pre,ready,kept,addr⟩ := reach e
  obtain ⟨v,safe,correct,frame⟩ := callResult ready e
  have whole : Frame (buffers b d s) s.mem.read v.mem.read := ready.stable.thenCall e.valid frame
  have ran := safe.2.2.1
  have res := ran.2.1
  have pc := res.pc.trans ready.link
  have sp : v.regs.rsp = (buffers b d s).pack := by
    refine res.stack.trans ?_
    change u.regs.rsp + 8 = _
    rw [ready.sp,BitVec.sub_add_cancel]
  have link : v.mem.readSize .q s.regs.rsp = returningTo s := by
    apply Eq.trans _ addr
    rw [byteView_read64,byteView_read64]
    apply same64
    intro i
    have site : (buffers b d s).localArea.Contains (s.regs.rsp + word i.val) := by
      have eq : s.regs.rsp = (buffers b d s).pack + word 88 := (BitVec.sub_add_cancel _ _).symm
      rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
      exact e.valid.localAt _ (by change 88+i.val < 96; omega)
    have free := e.valid.localFree _ site
    exact frame _ free.1 free.2
  obtain ⟨t,post,mem,regs,ip,live,plat⟩ := epilogue e pc res.live sp link whole
  refine ⟨u,v,t,⟨pre,ran.1,post⟩,safe,ready,⟨?_,?_⟩,
    ⟨⟨plat.trans (ran.2.2.erase.platform.trans kept.1),?_⟩,ip,?_,live⟩,?_⟩
  · rw [regs]; exact correct.1
  · rw [mem]; exact correct.2
  · intro i
    refine Eq.trans ?_ ((res.saved i).trans (kept.2 i))
    rw [regs]
    exact preserved v (s.regs.rsp + 8) v.regs.rax v.regs.rdi i
  · rw [regs]
  · rw [mem]; exact whole

end Libp2p.Reseed.X86_64
