import Proofs.RpcPartialX86_64Invoke0
import Models.RpcPartialX86_64Digest
import Proofs.HashX86_64Equal
import Proofs.RpcPartialBytes

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem digestCall (e : Boundary rights c s) (env : DigestEnvironment c s)
    (h : Held c s t) (site : DigestSite c t) (bs : List UInt8) (lim : bs.length ≤ 256)
    (size : (view t.mem).read64 (c.frame+192) = word bs.length)
    (data : ∀ j < bs.length, (view t.mem).read8 (c.frame+208+word j) = (bs[j]?.getD 0).toBitVec) :
    ∃ u, DigestRun c bs t u ∧ At c s u (c.base+565) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+200) (Hash.digest bs) := by
  have entry := env bs lim t h.frame h.live site size data
  obtain ⟨u,run,post⟩ := Hash.X86_64.execute _ _ _ entry
  have raw : u.mem = poke t.mem (c.frame+200) (Hash.digest bs) := by
    rw [post.mem,Hash.X86_64.referenceMemory]

    rw [site.output];rfl
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _
  have eq := post.env
  have regs := post.gpr
  have same : kept u = kept t := by
    unfold VarintLength.X86_64.ambient at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨fs,gs,xm,mx,mm⟩ := eq
    have hrbx : u.regs.rbx = t.regs.rbx := regs .rbx (by simp [Hash.X86_64.preservedGprs])
    have hrbp : u.regs.rbp = t.regs.rbp := regs .rbp (by simp [Hash.X86_64.preservedGprs])
    have hr12 : u.regs.r12 = t.regs.r12 := regs .r12 (by simp [Hash.X86_64.preservedGprs])
    have hr13 : u.regs.r13 = t.regs.r13 := regs .r13 (by simp [Hash.X86_64.preservedGprs])
    have hr14 : u.regs.r14 = t.regs.r14 := regs .r14 (by simp [Hash.X86_64.preservedGprs])
    have hr15 : u.regs.r15 = t.regs.r15 := regs .r15 (by simp [Hash.X86_64.preservedGprs])
    simp only [kept,ScoreMeshLeave.X86_64.saved,hrbx,hrbp,hr12,hr13,hr14,hr15,fs,gs,xm,mx,mm]

  have sp : u.regs.rsp = c.frame := by rw [post.sp,site.stack];bv_omega
  refine ⟨u,⟨entry,site,run⟩,⟨⟨post.running,frame,same.trans h.keep,?_⟩,post.pc.trans site.link,sp⟩,
    by rw [raw,writeView]⟩
  rw [raw,writeView]
  exact Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) _

end Libp2p.RpcPartial.X86_64
