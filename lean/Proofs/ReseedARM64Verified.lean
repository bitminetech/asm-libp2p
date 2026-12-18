import Proofs.ReseedARM64Strict
import Proofs.ReseedARM64Tail
import Requirements.ReseedARM64Equal

namespace Libp2p.Reseed.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



set_option linter.unusedSimpArgs false in
theorem covered (b : Word) (d : Relocation) (s : State) (i : Fin 21) :
    Covered (buffers b d s) (touches (buffers b d s) i.val) := by
  interval_cases i
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨96,by change 96+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨104,by change 104+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨0,by change 0+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨8,by change 8+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · exact fun _ h => nomatch h
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    subst a
    exact .inl ⟨16,by change 16+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr (.inr ⟨rfl,0,by change 0+8 ≤ 32; decide,.inl (by simp [word,BitVec.add_assoc])⟩)
    · exact .inr (.inr ⟨rfl,8,by change 8+8 ≤ 32; decide,.inl (by simp [word,BitVec.add_assoc])⟩)
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨24,by change 24+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨32,by change 32+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr (.inr ⟨rfl,16,by change 16+8 ≤ 32; decide,.inl (by simp [word,BitVec.add_assoc])⟩)
    · exact .inr (.inr ⟨rfl,24,by change 24+8 ≤ 32; decide,.inl (by simp [word,BitVec.add_assoc])⟩)
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨40,by change 40+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨48,by change 48+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr (.inr ⟨rfl,0,by change 0+8 ≤ 32; decide,.inr (by simp [word,BitVec.add_assoc])⟩)
    · exact .inr (.inr ⟨rfl,8,by change 8+8 ≤ 32; decide,.inr (by simp [word,BitVec.add_assoc])⟩)
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨56,by change 56+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨64,by change 64+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr (.inr ⟨rfl,16,by change 16+8 ≤ 32; decide,.inr (by simp [word,BitVec.add_assoc])⟩)
    · exact .inr (.inr ⟨rfl,24,by change 24+8 ≤ 32; decide,.inr (by simp [word,BitVec.add_assoc])⟩)
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨72,by change 72+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨80,by change 80+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨96,by change 96+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
    · exact .inl ⟨104,by change 104+8 ≤ 112; decide,by simp [word,BitVec.add_assoc]⟩
  · exact fun _ h => nomatch h

theorem msg_size (s : State) : (msg s).bytes.size = 64 := message_length _ _

theorem verified (e : Entry b d s) :
    ∃ u v t, Run b d s u v t ∧ Safe b d s u v ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  obtain ⟨u,pre,r,keptU,slots⟩ := reach e
  have entry := prepare (r.grants e) r.prepared
  obtain ⟨v,ran,ok⟩ := invoke (r.grants e) r.prepared
  unfold Input at entry
  rw [r.key] at entry ok
  have caller : CallerEntry (sha b d) u (msg s) 88 := entry
  obtain ⟨whole,code,pair,r0,r1⟩ := frameLink e u v r ran slots
  have safe : Safe b d s u v := by
    refine ⟨caller,ran,?_,covered b d s⟩
    intro obs h
    apply strict caller
    rw [msg_size]; exact h
  obtain ⟨exec,_,stable,nv,stack,pc,status,live,_⟩ := ran
  have keptV : kept s v :=
    ⟨stable.trans keptU.1,fun i => (congrFun nv _).trans (keptU.2 i)⟩
  obtain ⟨z,post,mem,sp,ip,run,x0,nvs,platform⟩ := epilogue e code live (pc.trans r.link)
    (stack.trans r.sp) keptV pair r0 r1
  refine ⟨u,v,z,⟨pre,exec,post⟩,safe,r,⟨x0.trans status,?_⟩,
    ⟨nvs,platform,sp,ip,run⟩,?_⟩
  · rw [mem]; exact ok
  · rw [mem]; exact whole

end Libp2p.Reseed.ARM64
