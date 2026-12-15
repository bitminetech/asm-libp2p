import Proofs.IdxDelARM64Traverse
import Proofs.IdxDelARM64Length
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨v,first,iv,mv⟩ := start e
  obtain ⟨w,y,hashed,iw,mw⟩ := hashEntry e (by simp) iv
    (by rw [mv]; exact initial s q) e.data.2.2.2.1
  obtain ⟨a,homeRun,ia,ma⟩ := foundHome e iw (by rw [mw,mv]; exact initial s q)
  rw [mw,mv] at ma
  rw [← pos_zero e.valid] at ia
  obtain ⟨d,h,j,loop,id',st,md⟩ := eraseLoop e (xs:=q.entries) ia
    (by rw [ma]; exact Intact.start s q) (by simp)
    (fun _ hx => List.mem_cons_of_mem _ hx) e.data.2.2.2.2
  obtain ⟨u,last,abi,value,mu⟩ := finish e id' st
  refine ⟨u,(((first.append hashed).append homeRun).append loop).append last,abi,value,?_,?_⟩
  · rw [mu,md,ma]
    rfl
  · unfold Footprint
    rw [mu]
    exact ⟨st.1,st.2.2.2⟩

end Libp2p.IdxDel.ARM64
