import Proofs.RpcMsgX86_64InvalidABI

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem penalize (e : Boundary rights c s) (env : InvalidEnvironment rights c s)
    (i : Nat) (hi : i < c.a.q.entries.length) (h : Held c s t) (site : InvalidSite c t)
    (data : ScoreInvalid.Inputs (view t.mem).read64 c.a.state (c.frame+96) (score c.a.q i)) :
    ∃ u es, InvalidRun rights c i t u es ∧ At c s u (c.base+661) ∧
      (view u.mem) = ScoreInvalid.reference .x86_64 Arm64.Memory.write64 c.a.state (score c.a.q i) (view t.mem) := by
  have entry := env i hi (scoreValid e.geometry hi) t h.frame h.live site (congrArg Prod.snd h.keep) data
  have edit := scoreCell e.geometry hi
  obtain ⟨u,run,abi,_,post,flags,_⟩ := ScoreInvalid.X86_64.verified entry
  have raw : u.mem = ScoreInvalid.reference .x86_64 poke c.a.state (score c.a.q i) t.mem := by
    rw [post,ScoreInvalid.X86_64.result,site.state];rfl
  have frame : Same c s u.mem := by
    rw [raw,ScoreInvalid.reference]
    split
    · exact Same.writeAt e h.frame (.inr edit) _
    · exact h.frame
  have mem : (view u.mem) = ScoreInvalid.reference .x86_64 Arm64.Memory.write64 c.a.state (score c.a.q i) (view t.mem) := by
    rw [raw]
    unfold ScoreInvalid.reference
    split <;> first | exact writeView _ _ _ | rfl
  have beyond : Beyond c (view t.mem) (view u.mem) := by
    rw [mem,ScoreInvalid.reference]
    split
    · exact fun x no => Except.store _ _ _ x (fun hx => no (.inr (edit _ hx)))
    · exact fun _ _ => rfl
  have saved := Slots.keep e h.saved beyond

  refine ⟨u,_,⟨entry,site,run,rfl⟩,?_,mem⟩
  have ctrl : u.mxcsr &&& 0xffc0#32 = t.mxcsr &&& 0xffc0#32 := by
    rw [flags]
    split
    · exact csrFixed _ _
    · rfl
  unfold ScoreInvalid.X86_64.ABI at abi
  split at abi
  · rename_i active
    obtain ⟨pc,sp,live,w,ready,regs,vec,fs,gs,mm,_⟩ := abi
    obtain ⟨_,_,_,_,_,_,a,b,d,g,j,k,f0,g0,xm,_,mm0⟩ := ready
    have eqhi := returnedUpper entry run active
    have eqx : (u.xmm.set .x0 0#128).set .x1 0#128 = (t.xmm.set .x0 0#128).set .x1 0#128 := by
      have v2 : u.xmm.xmm2 = t.xmm.xmm2 := (vec .x2 (by decide) (by decide)).trans (congrArg Xmms.xmm2 xm)
      have v3 : u.xmm.xmm3 = t.xmm.xmm3 := (vec .x3 (by decide) (by decide)).trans (congrArg Xmms.xmm3 xm)
      have v4 : u.xmm.xmm4 = t.xmm.xmm4 := (vec .x4 (by decide) (by decide)).trans (congrArg Xmms.xmm4 xm)
      have v5 : u.xmm.xmm5 = t.xmm.xmm5 := (vec .x5 (by decide) (by decide)).trans (congrArg Xmms.xmm5 xm)
      have v6 : u.xmm.xmm6 = t.xmm.xmm6 := (vec .x6 (by decide) (by decide)).trans (congrArg Xmms.xmm6 xm)
      have v7 : u.xmm.xmm7 = t.xmm.xmm7 := (vec .x7 (by decide) (by decide)).trans (congrArg Xmms.xmm7 xm)
      have v8 : u.xmm.xmm8 = t.xmm.xmm8 := (vec .x8 (by decide) (by decide)).trans (congrArg Xmms.xmm8 xm)
      have v9 : u.xmm.xmm9 = t.xmm.xmm9 := (vec .x9 (by decide) (by decide)).trans (congrArg Xmms.xmm9 xm)
      have v10 : u.xmm.xmm10 = t.xmm.xmm10 := (vec .x10 (by decide) (by decide)).trans (congrArg Xmms.xmm10 xm)
      have v11 : u.xmm.xmm11 = t.xmm.xmm11 := (vec .x11 (by decide) (by decide)).trans (congrArg Xmms.xmm11 xm)
      have v12 : u.xmm.xmm12 = t.xmm.xmm12 := (vec .x12 (by decide) (by decide)).trans (congrArg Xmms.xmm12 xm)
      have v13 : u.xmm.xmm13 = t.xmm.xmm13 := (vec .x13 (by decide) (by decide)).trans (congrArg Xmms.xmm13 xm)
      have v14 : u.xmm.xmm14 = t.xmm.xmm14 := (vec .x14 (by decide) (by decide)).trans (congrArg Xmms.xmm14 xm)
      have v15 : u.xmm.xmm15 = t.xmm.xmm15 := (vec .x15 (by decide) (by decide)).trans (congrArg Xmms.xmm15 xm)
      simp only [Xmms.set,eqhi,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]
    have same : kept u = kept t := by
      unfold kept ScoreMeshLeave.X86_64.saved
      have r0 : u.regs.rbx = w.regs.rbx := regs .rbx (by simp)
      have r1 : u.regs.rbp = w.regs.rbp := regs .rbp (by simp)
      have r2 : u.regs.r12 = w.regs.r12 := regs .r12 (by simp)
      have r3 : u.regs.r13 = w.regs.r13 := regs .r13 (by simp)
      have r4 : u.regs.r14 = w.regs.r14 := regs .r14 (by simp)
      have r5 : u.regs.r15 = w.regs.r15 := regs .r15 (by simp)
      rw [r0,r1,r2,r3,r4,r5,fs,gs,mm,a,b,d,g,j,k,f0,g0,mm0,ctrl,eqx]
    exact ⟨⟨live,frame,same.trans h.keep,saved⟩,pc.trans site.link,by rw [sp,site.stack];bv_omega⟩
  · obtain ⟨⟨a,b,d,g,j,k,fs,gs,xm,_,mm⟩,pc,sp,live⟩ := abi
    have same : kept u = kept t := by
      simp only [kept,ScoreMeshLeave.X86_64.saved,a,b,d,g,j,k,fs,gs,xm,mm,ctrl]
    exact ⟨⟨live,frame,same.trans h.keep,saved⟩,pc.trans site.link,by rw [sp,site.stack];bv_omega⟩

end Libp2p.RpcMsg.X86_64
