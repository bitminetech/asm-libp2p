import Proofs.ShellFlushARM64Copy
import Proofs.OnOpenStreamARM64PathPrepareCopy
import Proofs.OnOpenStreamARM64CopyJob
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem copyCall (e : CallBoundary b s q) (sel : selected q) (d : Live s t (b+152))
    (mem : t.mem = allocate b s q) (dst : out t = allocation q) :
    ∃ u w, Part b s q prepareCopyPath t u ∧ Piece b s q u w .copy ∧
      Live s w (b+204) ∧ Copied b s q w.mem ∧
      Stable (Contains (ptr s) q.extent) (copyMem b s q) w.mem := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepPrepareCopy e d mem (allocatedSafe e sel.1) (heapSlot80 e sel.1) dst
  have passed : u.mem = copyMem b s q := memory
  have args : copyArgs b s u q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩
  have en := e.copyEntry sel u args
  have job := jobRead e sel.1 p0 passed
  obtain ⟨w,run,_,⟨site,status,same,reg⟩,⟨_,shadow⟩,_,perm,_⟩ := Copy.ARM64.serialExecution en
  have live : Live s w (b+204) := by
    have env : ambient w = ambient u := by
      simpa only [ambient,Copy.ARM64.Rest,State.setStatus,status,held.running] using same
    exact ⟨site.trans lr,status,(congrArg State.sp env).trans held.sp,
      (reg 29 (by decide)).trans held.fp,env.trans held.env,
      fun j hj ha hb hc => (reg j (by omega)).trans (held.regs j hj ha hb hc)⟩
  unfold Copy.ARM64.expected at shadow
  rw [job,p1,p2,passed] at shadow
  have change : Stable (Contains (ptr s) q.extent) (copyMem b s q) w.mem := by
    rw [← passed]
    apply ShellFlush.ARM64.localRun run
    intro ev he a ha write j hj
    obtain ⟨small,whereAt⟩ := Copy.ARM64.callAccess en he ha j hj
    rw [if_pos write,p2] at whereAt
    apply copyInside e.valid sel
    rw [BitVec.toNat_add a.address,ShellFlush.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt small]
    exact whereAt
  refine ⟨u,w,part,⟨sel,args,en,run⟩,live,⟨shadow,?_,change.2.1,change.2.2.2⟩,change⟩
  intro x
  rw [perm,passed]
  exact (allChanges (payloadSafe e sel.1)).1 x

end Libp2p.OnOpenStream.ARM64
