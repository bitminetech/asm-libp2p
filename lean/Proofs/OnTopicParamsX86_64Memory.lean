import Proofs.OnTopicParamsX86_64Segments
import Proofs.OnTopicParamsReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.OnTopicParams.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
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

theorem returnWord (e : Boundary r b s q) (st : Stable (owned s q) s.mem n) :
    n.readSize .q s.regs.rsp = ret s :=
  st.read fun _ reg hx => (e.separate _ hx).2.1 reg

theorem storeStable (st : Stable (owned s q) s.mem n)
    {x : Word} (hx : writable s q x) (v : Word) :
    Stable (owned s q) s.mem (write n x v) :=
  st.word fun _ ha => .inr ⟨x,hx,ha⟩

theorem outStable (st : Stable (owned s q) s.mem n) (v : Word) :
    Stable (owned s q) s.mem (write n s.regs.rdx v) :=
  st.word fun _ ha => .inl ha

theorem available {i : Nat} (hi : i < q.entries.length) :
    writable s q (record s.regs.rdi q i) ∧ writable s q (record s.regs.rdi q i+8) ∧
    ∀ j < 55, writable s q (record s.regs.rdi q i+16+displacement j) :=
  ⟨⟨i,hi,.inl rfl⟩,⟨i,hi,.inr (.inl rfl)⟩,fun j hj => ⟨i,hi,.inr (.inr ⟨j,hj,rfl⟩)⟩⟩

theorem sourceWord (e : Boundary r b s q) (st : Stable (owned s q) s.mem n) {j : Nat} (hj : j < 55) :
    n.readSize .q (s.regs.rsi + displacement j) = keyWord q j :=
  (st.read (e.keyApart j hj)).trans (e.key j hj)

theorem payloadStable {i j : Nat} (hi : i < q.entries.length) (hj : j < 55)
    (st : Stable (owned s q) s.mem n) :
    Stable (owned s q) s.mem (write n (record s.regs.rdi q i+16+displacement j) (keyWord q j)) :=
  storeStable st ((available hi).2.2 j hj) _

theorem markedStable {i : Nat} (hi : i < q.entries.length) :
    Stable (owned s q) s.mem (write (write s.mem (record s.regs.rdi q i) 1) (record s.regs.rdi q i+8) 2) :=
  storeStable (storeStable (initial s q) (available (s := s) hi).1 1) (available (s := s) hi).2.1 2

end Libp2p.OnTopicParams.X86_64
