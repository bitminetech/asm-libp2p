import Proofs.ActionReserveARM64Equal
import Proofs.OnOpenStreamARM64PathRequest
import Proofs.OnOpenStreamARM64PathCheckRoom
import Proofs.OnOpenStreamARM64Action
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

theorem notifyCall (e : CallBoundary b s q) (d : Live s t (b+272)) (mem : t.mem = m)
    (st : Stable (Rest s q) (spilled s) m) (bad : failed q) (pending : Pending b s q m) :
    ∃ u w v, Part b s q requestPath t u ∧ Piece b s q u w .notify ∧
      Part b s q checkRoomPath w v ∧
      Live s v (if ShellEvent.Fits (action q) then (b+304) else (b+348)) ∧
      v.mem = reserved b s q m ∧ Memory.read64 (notice s m) (out s+8) = word q.offset := by
  obtain ⟨u,part,held,memory,p0,p1,lr⟩ := stepRequest e d mem st
  have passed : u.mem = notice s m := memory
  have args : notifyArgs b s u m := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩
  have en := e.notifyEntry bad u m pending args
  have offset := en.offsetWord
  rw [p0,passed] at offset
  let w := ShellEvent.ARM64.roll u (ShellEvent.ARM64.callSites (action q))
  obtain ⟨loc,site,status,mw,tr⟩ := ShellEvent.ARM64.call_execution en
  have run := loc.observed
  rw [tr] at run
  obtain ⟨env,keep⟩ := ShellEvent.ARM64.abi_roll u (ShellEvent.ARM64.callSites (action q))
  have live : Live s w (b+300) := by
    refine ⟨site.trans lr,(congrArg State.status env).trans held.running,(congrArg State.sp env).trans held.sp,
      (keep 29 (by decide)).trans held.fp,env.trans held.env,?_⟩
    intro j hj ha hb hc
    exact (keep j (by simp only [List.mem_cons,List.not_mem_nil]; rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|h) <;> first | contradiction | revert hj; decide)).trans (held.regs j hj ha hb hc)
  have result : w.mem = reserved b s q m := by
    rw [show w.mem = ShellEvent.ARM64.expected u (action q) from mw,ShellEvent.ARM64.expected,p0,passed]
    rfl
  obtain ⟨v,check,d',mv⟩ := stepCheckRoom e live result (reservedSafe e st) status
  exact ⟨u,w,v,part,⟨m,args,en,run⟩,check,d',mv,offset⟩

end Libp2p.OnOpenStream.ARM64
