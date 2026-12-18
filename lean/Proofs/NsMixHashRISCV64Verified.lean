import Proofs.NsMixHashRISCV64Tail
import Requirements.NsMixHashRISCV64Equal

noncomputable section
namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
set_option linter.unusedSimpArgs false in
theorem covered (b : Addr) (d : Relocation) (s : CPU) (i : Fin 14) :
    ∀ x ∈ touches (buffers b d s) i.val, inBounds (buffers b d s) x := by
  interval_cases i
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,0,by change 0+8 ≤ 32; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,24,by decide,by change 24+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,8,by change 8+8 ≤ 32; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,32,by decide,by change 32+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,16,by change 16+8 ≤ 32; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,40,by decide,by change 40+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,24,by change 24+8 ≤ 32; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,48,by decide,by change 48+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha; cases ha

theorem verified (e : Entry b d s m) :
    ∃ u a v c t n, Run b d s m u a v c t n ∧ Safe b d s u a v c ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t m n ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 := by
  obtain ⟨u,a,pre,r,keep,slot⟩ := reach e
  have start := pre.view e.view
  have ab := e.board.of_system pre.system
  have h := prepare (r.grants e) r.prepared
  obtain ⟨c,v,symbolic,perms,ran,output⟩ :=
    invoke (r.grants e) r.prepared a (r.placement e) ab start
  unfold Input at h ran perms symbolic
  rw [r.key] at h ran perms symbolic output
  have entry : SailEntry (sha b d) u a (msg s) 65592 := ⟨h,r.placement e,ab,start⟩
  have placed := entry.placement.access_trace entry.caller
  have safe : Safe b d s u a v c := ⟨entry,ran,perms,placed,covered b d s⟩
  obtain ⟨actual,agrees,system,res,frame⟩ := ran
  obtain ⟨whole,previous,code,link,allowed⟩ := frameLink e u v r frame slot
  have status : v.reg 10 = 0 := by
    have eq := res.status
    unfold material at eq
    erw [sha_status _ _ r.packed.sizeBound] at eq
    exact eq
  have kept : preserved s v := by
    refine ⟨res.restored.trans keep.1,?_⟩
    intro reg hreg
    exact (res.untouched _ (List.mem_cons_of_mem _ hreg)).trans (keep.2 _ hreg)
  obtain ⟨t,n,post,mem,sp,pc,ra,x0,nv⟩ := epilogue e (ab.of_system system) agrees
    code (res.pc.trans r.link) (res.sp.trans r.sp) kept link allowed
  refine ⟨u,a,v,c,t,n,⟨pre,symbolic,actual,post⟩,safe,r,⟨x0.trans status,?_⟩,
    ⟨nv,sp,pc,ra,(pre.system.trans system).trans post.system,post.view agrees⟩,?_⟩
  · rw [mem]; exact ⟨output,previous⟩
  · rw [mem]; exact whole


end Libp2p.NsMixHash.RISCV64
