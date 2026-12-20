import Proofs.MplexFrameARM64Setup
import Models.MplexFrameARM64Reset
import Proofs.MuxRstARM64Equal

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem queueWithin (e : Boundary c s) {a : Word} (h : covers (c.a.connection+1632) 32 a) : c.a.writes a :=
  .inl ((h.slice (i:=1632) (m:=1680) (by decide)).slice e.geometry.valid)

theorem invokeReset (e : Boundary c s) {before : States c.a} (env : ResetEnvironment c s before)
    (h : Held c s t) (site : ResetSite c t)
    (prev : before (project c.a t.mem))
    (key : t.mem.read64 (c.frame+64) = c.a.q.header+5) :
    ∃ u, ResetRun c t u ∧ At c s u (c.base+268) ∧
      resetState c c.a.q.resets (c.a.q.header+5) before (project c.a u.mem) := by
  obtain ⟨entry,count⟩ := env t h.frame h.live site prev key
  obtain ⟨u,run,_,pc,sp,live,_,mem,eq,regs⟩ := MuxRst.ARM64.executes _ _ _ _ entry
  obtain ⟨w,_,written,_,cells⟩ := MuxRst.ARM64.equal.memorySafety _ _ _ _ entry
  have away (a : Word) (no : ¬c.a.writes a) : ¬MuxRst.ARM64.WriteAllowed t c.a.q.resets a := by
    rintro ⟨room,⟨j,eq⟩|⟨j,eq⟩⟩
    · apply no
      apply queueWithin e
      refine ⟨j.val,by omega,?_⟩
      simpa [MuxRst.ARM64.stateAddr,site.state,word] using eq
    · apply no
      apply queueWithin e
      have fit : MuxRst.slotOffset c.a.q.resets+4 ≤ 32 := (MuxRst.slot_fits room).2
      refine ⟨MuxRst.slotOffset c.a.q.resets+j.val,by omega,?_⟩
      simpa [MuxRst.ARM64.slotAddr,MuxRst.ARM64.stateAddr,site.state,word,BitVec.ofNat_add,BitVec.add_assoc] using eq
  have identical : u.mem = w.mem := mem.trans written.symm

  have unchanged : Beyond c t.mem u.mem := by
    intro a ha
    simp only [Memory.read8,identical,cells a (away a (fun g => ha (.inr g)))]
  have perm : ∀ a, u.mem.perm a = t.mem.perm a := by
    rw [mem]
    intro a
    unfold MuxRst.ARM64.referenceMemory
    split <;> simp only [Memory.write64,Memory.write32,VarintLength.ARM64.write8_perm]
  have frame : Same c s u.mem := by
    refine ⟨?_,?_,?_⟩
    · intro a no
      rw [identical,cells a (away a (fun g => no (.inr g)))]
      exact h.frame.cells a no
    · intro a n ok
      rw [mem]
      unfold MuxRst.ARM64.referenceMemory
      split
      · apply PeerEvict.ARM64.writeWordReadable
        unfold Memory.write32
        repeat apply PeerEvict.ARM64.writeByteReadable
        exact h.frame.read a n ok
      exact h.frame.read a n ok
    · intro a n ok
      rw [Memory.canWrite,allPerm_congr perm]
      exact h.frame.write a n ok
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from eq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      exact (by decide : ∀ j : BitVec 5, 18 ≤ j.toNat → j ∉ ([0,1,2,3] : List (BitVec 5))) j lo
    · intro j lo hi
      have v := congrArg (fun a : State => a.readVReg128 j) eq
      exact v.trans (h.keep.2.2 j lo hi)

  refine ⟨u,⟨entry,site,key,run⟩,⟨⟨live.trans h.live,frame,keep,h.saved.keep e unchanged⟩,
    pc.trans site.link,sp.trans site.stack⟩,t,prev,site,key,count,?_⟩
  rw [mem]

end Libp2p.MplexFrame.ARM64
