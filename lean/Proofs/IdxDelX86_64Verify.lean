import Proofs.IdxDelX86_64Traverse
import Proofs.IdxDelX86_64Length
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧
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
    exact st

end Libp2p.IdxDel.X86_64
