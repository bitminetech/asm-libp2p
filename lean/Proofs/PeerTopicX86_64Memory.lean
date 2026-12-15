import Proofs.PeerTopicX86_64Segments
import Proofs.PeerTopicReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.PeerTopic.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem initial (s : Cpu) (q : Request) : Stable (owned s q) s.mem s.mem :=
  fun _ _ => rfl

theorem storeStable (hf : fits q) (st : Stable (owned s q) s.mem n)
    {x : Word} (hx : x ∈ headerWords s q) (v : Word) :
    Stable (owned s q) s.mem (write n x v) :=
  st.word fun _ ha => ⟨hf,.inl ⟨x,hx,ha⟩⟩

theorem payloadStable (hf : fits q) (st : Stable (owned s q) s.mem n) {i : Nat} (hi : i < q.n) :
    Stable (owned s q) s.mem (Mem.write n (dest s.regs.rdi q+40+word i) (q.payload i)) := by
  let x := dest s.regs.rdi q+40+word i
  have inRange : owned s q x := ⟨hf,.inr ⟨i,hi,rfl⟩⟩
  intro a ha
  exact (Mem.read_write_ne _ _ _ _ (show a ≠ x from fun eq => ha (eq.symm ▸ inRange))).trans (st a ha)

theorem returnWord (e : Boundary r b s q) (st : Stable (owned s q) s.mem n) :
    n.readSize .q s.regs.rsp = ret s :=
  st.read fun _ reg hx => (e.separate _ hx).2.1 reg

theorem sourceByte (e : Boundary r b s q) (st : Stable (owned s q) s.mem n) {i : Nat} (hi : i < q.n) :
    n.read (s.regs.rsi+32+word i) = q.payload i := by
  have len := e.valid.name
  have outside : ¬owned s q (s.regs.rsi+32+word i) := by
    intro hit
    apply (e.borrowed _ hit).1
    exact ⟨32+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl⟩
  exact (st _ outside).trans (e.payload i hi)

theorem startStable (hf : fits q) :
    Stable (owned s q) s.mem (header write s.regs.rdi q s.mem) := by
  unfold header
  repeat' (apply storeStable hf _ (by simp [headerWords]))
  exact initial s q

theorem fillStable (hf : fits q) (st : Stable (owned s q) s.mem n)
    (i len : Nat) (bound : i + len = q.n) :
    Stable (owned s q) s.mem (fill q Mem.write (dest s.regs.rdi q+40) i n len) := by
  induction len generalizing i n with
  | zero => exact st
  | succ j ih =>
    rw [fill]
    exact ih (payloadStable hf st (by omega)) (i+1) (by omega)

theorem stableResult (s : Cpu) (q : Request) :
    Stable (owned s q) s.mem (result s q) := by
  unfold result reference
  split
  · rename_i hf
    exact fillStable hf (startStable hf) 0 q.n (by omega)
  · exact initial s q

end Libp2p.PeerTopic.X86_64
