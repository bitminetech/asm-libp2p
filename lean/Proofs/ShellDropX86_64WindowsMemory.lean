import Proofs.ShellConnEventReference
import Proofs.ShellDropX86_64WindowsSegments
import Models.ShellDropX86_64WindowsTrace
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellDrop.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {l : Lease} {q : Request}
open ShellConnEvent

theorem loaded {n : Mem} (e : Boundary r b s l q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem initialOK (s : Cpu) (q : Request) : Stable (owned s q) s.mem (s.mem) :=
  fun _ _ => rfl

theorem preserve (ok : Fits q) (h : Stable (owned s q) s.mem m)
    {p v : Word} (whereTo : Output s q p) :
    Stable (owned s q) s.mem (m.writeSize .q p v) :=
  h.word (fun _ hp => .inr ⟨ok, p, whereTo, hp⟩)

theorem resultOK (e : Boundary r b s l q) : Stable (owned s q) s.mem (result s q) := by
  by_cases ok : Fits q
  · have h0 := initialOK s q
    have h1 := preserve (p:=(events s+16)) (v:=(word q.count+32)) ok h0 .w0
    have h2 := preserve (p:=(dest (events s) q)) (v:=32) ok h1 .w1
    have h3 := preserve (p:=(dest (events s) q+8)) (v:=6) ok h2 .w2
    have h4 := preserve (p:=(dest (events s) q+16)) (v:=q.handle) ok h3 .w3
    have h5 := preserve (p:=(dest (events s) q+24)) (v:=q.value) ok h4 .w4
    have h6 := preserve (p:=(entry s)) (v:=(-1)) ok h5 .w5
    have h7 := preserve (p:=(entry s+16)) (v:=0) ok h6 .w6
    have h8 := preserve (p:=(entry s+24)) (v:=0) ok h7 .w7
    simpa only [result, commit, appendRecord, ok, if_true, count_eq ok, record, Request.length,
      e.closed] using h8
  · simpa only [result, commit, ok, if_false] using initialOK s q

theorem retStable (e : Boundary r b s l q) (h : Stable (owned s q) s.mem m) :
    m.readSize .q s.regs.rsp = ret s :=
  h.read (fun _ here hit => (e.separate _ hit).2.1 here)

end Libp2p.ShellDrop.X86_64.Windows
