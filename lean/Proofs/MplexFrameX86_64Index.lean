import Proofs.MplexFrameX86_64Setup
import Proofs.MplexFrameX86_64Invoke1
import Models.MplexFrameX86_64Index
import Proofs.StreamIndexX86_64Equal

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem invokeIndex (e : Boundary rights c s) (env : IndexEnvironment c s)
    (h : Held c s t) (site : SlotIndexSite c t)
    (prev : preparedState c.a (view s.mem) (project c.a (view t.mem)))
    (key : (view t.mem).read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, IndexRun c t u ∧ At c s u (c.base+358) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+96) (index c.a.q) := by
  obtain ⟨entry,table⟩ := env t h.frame h.live site prev key
  obtain ⟨u,_,run,_,pc,stack,live,mem,regs,eq,_⟩ := StreamIndex.X86_64.executes _ _ entry
  change ((view t.mem).read64 (c.a.state+1312)).toNat = c.a.q.stream.streams.offset at table
  have value : StreamIndex.X86_64.resultIndex t = index c.a.q := by
    unfold StreamIndex.X86_64.resultIndex StreamIndex.X86_64.tableStart StreamIndex.X86_64.inputOffset StreamIndex.X86_64.tableField
    rw [site.state,site.request]
    change word (StreamIndex.slotIndex (peek t.mem (c.a.state+1312)).toNat (peek t.mem (c.frame+88)).toNat) = _
    rw [readView,readView]
    change word (StreamIndex.slotIndex ((view t.mem).read64 (c.a.state+1312)).toNat ((view t.mem).read64 (c.frame+88)).toNat) = _
    rw [key,table]
    rfl
  unfold StreamIndex.X86_64.referenceMemory at mem
  change u.mem = poke t.mem (t.regs.rdx) (StreamIndex.X86_64.resultIndex t) at mem
  rw [site.output,value] at mem
  have raw : u.mem = poke t.mem (c.frame+96) (index c.a.q) := mem
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _

  have same : kept u = kept t := by
    unfold VarintLength.X86_64.ambient at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨fs,gs,xm,mx,mm⟩ := eq
    have hrbx : u.regs.rbx = t.regs.rbx := regs .rbx (by simp)
    have hrbp : u.regs.rbp = t.regs.rbp := regs .rbp (by simp)
    have hr12 : u.regs.r12 = t.regs.r12 := regs .r12 (by simp)
    have hr13 : u.regs.r13 = t.regs.r13 := regs .r13 (by simp)
    have hr14 : u.regs.r14 = t.regs.r14 := regs .r14 (by simp)
    have hr15 : u.regs.r15 = t.regs.r15 := regs .r15 (by simp)
    simp only [kept,ScoreMeshLeave.X86_64.saved,hrbx,hrbp,hr12,hr13,hr14,hr15,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack];bv_omega
  refine ⟨u,⟨entry,site,key,run⟩,⟨⟨live,frame,same.trans h.keep,?_⟩,pc.trans site.link,sp⟩,
    by rw [raw,writeView]⟩
  rw [raw,writeView]
  exact Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) _

end Libp2p.MplexFrame.X86_64
