import Proofs.IdxDelBounds
import Models.IdxDelX86_64Schedule
import Proofs.IdxDelX86_64Segments
import Proofs.IdxDelReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.IdxDel.X86_64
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


theorem writeOutside (m : Mem) (p a : Val) (v : Cell)
    (apart : ∀ j < 4, a ≠ p + word j) : (write m p v).read a = m.read a :=
  VarintLength.X86_64.writeN_outside _ _ _ _ 4 apart

theorem storeStable (st : Stable (owned s q) s.mem n)
    {i : Nat} (hi : i < q.slots) (v : Cell) :
    Stable (owned s q) s.mem (write n (cell s.regs.rdi i) v) := by
  intro a ha
  refine Eq.trans (writeOutside _ _ _ _ ?_) (st a ha)
  intro j hj eq
  apply ha
  exact ⟨i*4+j,by omega,by simpa only [cell,word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩

structure Intact (s : Cpu) (q : Request) (i : Nat) (m : Mem) : Prop where
  stable : Stable (owned s q) s.mem m
  unread : ∀ j, i ≤ j → j ≤ q.entries.length →
    read32 m (cell s.regs.rdi (pos q j)) = read32 s.mem (cell s.regs.rdi (pos q j))

theorem Intact.start (s : Cpu) (q : Request) : Intact s q 0 s.mem :=
  ⟨initial s q,fun _ _ _ => rfl⟩

theorem Intact.skip {i : Nat} (h : Intact s q i n) : Intact s q (i+1) n :=
  ⟨h.stable, fun j hj => h.unread j (by omega)⟩

theorem Intact.store {i hole : Nat} (h : Intact s q i n) (e : Boundary r b s q)
    (hh : hole < i) (v : Cell) :
    Intact s q i (write n (cell s.regs.rdi (pos q hole)) v) := by
  refine ⟨storeStable h.stable (pos_lt e.valid _) _,?_⟩
  intro j hj bound
  have bl := e.valid.vacancy
  have ne := positions_distinct e.valid (by omega : hole < j) (by omega)
  refine Eq.trans ?_ (h.unread j hj bound)
  apply congrArg (fun w : Val => w.setWidth 32)
  apply Mem.readN_congr _ _ _ 4
  intro k hk
  exact writeOutside _ _ _ _ fun m hm =>
    cell_sep e.layout (pos_lt e.valid _) (pos_lt e.valid _) (Ne.symm ne) hk hm

theorem rowKept (e : Boundary r b s q)
    {x : Entry} (hx : x ∈ q.target :: q.entries) (j : Nat) (hj : j < 40) :
    ¬owned s q (row s.regs.rdx q x + word j) := by
  intro hit
  have avail := (row_fits e.valid hx).1
  apply (e.separate _ hit).2.2.2.1
  exact ⟨x.index*q.stride+j,by omega,by rw [row,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem readRow (e : Boundary r b s q) (st : Stable (owned s q) s.mem n)
    {x : Entry} (hx : x ∈ q.target :: q.entries) :
    n.readSize .q (row s.regs.rdx q x) = s.mem.readSize .q (row s.regs.rdx q x) := by
  apply st.read; rintro _ ⟨j,hj,rfl⟩; exact rowKept e hx j (by omega)

theorem readByte (e : Boundary r b s q) (st : Stable (owned s q) s.mem n)
    {x : Entry} (hx : x ∈ q.target :: q.entries) (j : Nat) (hj : j < 32) :
    n.read (row s.regs.rdx q x+8+word j) = s.mem.read (row s.regs.rdx q x+8+word j) := by
  apply st
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using rowKept e hx (8+j) (by omega)

end Libp2p.IdxDel.X86_64
