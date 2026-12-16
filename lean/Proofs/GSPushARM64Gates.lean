import Proofs.GSPushARM64Size

namespace Libp2p.GSPush.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem checkGates (e : CallBoundary b s q) :
    ∃ u, Segment b s (gates b s q) u ∧
      Probe s u (if accept q then b+88 else b+156) ∧
      (accept q → Selected s u q) := by
  obtain ⟨t,st,ht,peer⟩ := runTag e
  unfold gates
  by_cases tag : q.tag >>> 32 = 1
  · rw [if_pos tag] at ht
    rw [if_neg (fun n => n tag)]
    obtain ⟨u,tu,hu,peer'⟩ := runFlags e ht peer
    by_cases flag : q.flags &&& 2#64 = 0#64
    · have no : ¬accept q := fun ok => ok.1.2.1 flag
      rw [if_pos flag] at hu
      rw [if_pos (show q.flags &&& 2#64 = 0 from flag),List.append_nil,if_neg no]
      exact ⟨_,st.append tu,hu,fun h => (no h).elim⟩
    rw [if_neg flag] at hu
    rw [if_neg (show q.flags &&& 2#64 ≠ 0 from flag)]
    obtain ⟨w,uw,hw,outbound⟩ := runPeer e hu peer'
    by_cases none : q.outbound = -1
    · have no : ¬accept q := fun ok => ok.1.2.2 none
      rw [if_pos (show q.outbound = 18446744073709551615#64 from none)] at hw
      rw [if_pos none,List.append_nil,if_neg no]
      exact ⟨_,st.append (tu.append uw),hw,fun h => (no h).elim⟩
    rw [if_neg (show q.outbound ≠ 18446744073709551615#64 from none)] at hw
    rw [if_neg none]
    have rdy : ready q := ⟨tag,flag,none⟩
    obtain ⟨y,wy,hy,chosen⟩ := runSize e hw outbound rdy
    refine ⟨_,st.append (tu.append (uw.append wy)),?_,fun _ => chosen⟩
    by_cases ok : q.queued ≤ q.limit
    · rw [if_neg (show ¬q.limit < q.queued by bv_omega)] at hy
      rw [if_pos (show accept q from ⟨rdy,ok⟩)]; exact hy
    rw [if_pos (show q.limit < q.queued by bv_omega)] at hy
    rw [if_neg (show ¬accept q from fun h => ok h.2)]; exact hy
  have no : ¬accept q := fun ok => tag ok.1.1
  rw [if_neg tag] at ht
  rw [if_pos tag,List.append_nil,if_neg no]
  exact ⟨_,st,ht,fun h => (no h).elim⟩

end Libp2p.GSPush.ARM64
