import Proofs.MplexFrameX86_64Setup
import Models.MplexFrameX86_64Reset
import Proofs.MuxRstX86_64Equal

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


theorem queueWithin (e : Boundary rights c s) {a : Word} (h : covers (c.a.connection+1632) 32 a) : c.a.writes a :=
  .inl ((h.slice (i:=1632) (m:=1680) (by decide)).slice e.geometry.valid)

theorem invokeReset (e : Boundary rights c s) {before : States c.a} (env : ResetEnvironment c s before)
    (h : Held c s t) (site : ResetSite c t)
    (prev : before (project c.a (view t.mem)))
    (key : (view t.mem).read64 (c.frame+64) = c.a.q.header+5) :
    ∃ u, ResetRun c t u ∧ At c s u (c.base+323) ∧
      resetState c c.a.q.resets (c.a.q.header+5) before (project c.a (view u.mem)) := by
  obtain ⟨entry,count⟩ := env t h.frame h.live site prev key
  obtain ⟨u,run,_,pc,stack,live,mem,eq,_,regs⟩ := MuxRst.X86_64.executes _ _ _ _ entry
  obtain ⟨w,_,written,_,cells⟩ := MuxRst.X86_64.equal.memorySafety _ _ _ _ entry
  have away (a : Word) (no : ¬c.a.writes a) : ¬MuxRst.X86_64.WriteAllowed t c.a.q.resets a := by
    rintro ⟨room,⟨j,eq⟩|⟨j,eq⟩⟩
    · apply no
      apply queueWithin e
      refine ⟨j.val,by omega,?_⟩
      simpa [MuxRst.X86_64.stateAddr,site.state,word] using eq
    · apply no
      apply queueWithin e
      have fit : MuxRst.slotOffset c.a.q.resets+4 ≤ 32 := (MuxRst.slot_fits room).2
      refine ⟨MuxRst.slotOffset c.a.q.resets+j.val,by omega,?_⟩
      simpa [MuxRst.X86_64.slotAddr,MuxRst.X86_64.stateAddr,site.state,word,BitVec.ofNat_add,BitVec.add_assoc] using eq
  have identical : u.mem = w.mem := mem.trans written.symm

  have unchanged : Beyond c (view t.mem) (view u.mem) := by
    intro a ha
    rw [identical]
    exact cells a (away a (fun g => ha (.inr g)))
  have frame : Same c s u.mem := by
    intro a no
    rw [identical]
    exact (cells a (away a (fun g => no (.inr g)))).trans (h.frame a no)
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

  refine ⟨u,⟨entry,site,key,run⟩,⟨⟨live,frame,same.trans h.keep,h.saved.keep e unchanged⟩,
    pc.trans site.link,sp⟩,t,prev,site,key,count,?_⟩
  rw [mem]
  rfl

end Libp2p.MplexFrame.X86_64
