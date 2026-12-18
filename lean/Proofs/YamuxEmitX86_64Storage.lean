import Proofs.StreamQueueX86_64Memory
import Proofs.YamuxEmitFits
import Proofs.YamuxEmitX86_64Bridge
import Proofs.YamuxEmitX86_64Segments
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem loaded {n : Mem} (e : Boundary r b s q initial) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem chain {P : Word → Prop} {o : Mem} (x : Stable P m n) (y : Stable P n o) : Stable P m o :=
  fun a h => (y a h).trans (x a h)

theorem sub {p a : Word} {n w : Nat} (i : Nat) (hi : i+n ≤ w)
    (h : Region (p+word i) n a) : Region p w a := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨i+j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem wrote {P : Word → Prop} (st : Stable P m n) {p v : Word}
    (fit : ∀ a, Region p 8 a → P a) : Stable P m (write n p v) := st.word fit
theorem stored (m : Mem) (p v : Word) : read (write m p v) p = v := readStored _ _ _


theorem readAside {x : Word} (h : Agree P m n) (safe : ∀ a, Region x 8 a → ¬P a) :
    read n x = read m x := Stable.read h safe
theorem sameCells (h : Stable P m n) : Agree P m n := h

theorem readState (e : Boundary r b s q initial) (h : Agree (scratch s) m n) (k : Nat) (fit : Fits q k) :
    read n (ptr s+word k) = read m (ptr s+word k) :=
  readAside h fun _ ha g => e.stackApart _ g (.inl (sub k fit.2 ha))

theorem fields (e : Boundary r b s q initial) (path : Prefix q initial rs z) (go : BeforeFinish z.phase)
    (h : Agree (scratch s) (model s q rs z) n) :
    Metadata (read n) (buffers s) q z.cursor := by
  have md := e.view.cursors _ _ path go
  have eq := readState e h
  have head (c : Chunk) (xs : List Chunk) (he : z.cursor.queue = c::xs) :=
    (headFacts (e.valid _ _ path) he).2.2
  have v := e.valid _ _ path
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have got := (eq _ (backlogField v)).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.backlog : _ = z.cursor.backlog)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 64 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.credit : _ = z.cursor.credit)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 72 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.receive : _ = z.cursor.receive)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 80 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.pending : _ = z.cursor.pending)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 88 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.head : _ = z.cursor.head)
    simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · intro c xs he
    have got := (eq _ ((head c xs he).1)).trans (by simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.length c xs he : _ = c.length)
    simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · intro c xs he
    have got := (eq _ ((head c xs he).2)).trans (by simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.sent c xs he : _ = c.sent)
    simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got

theorem stackWord (s : Cpu) {a : Word} (k : Nat) (bound : k+8 ≤ 152)
    (loc : Region (frame s+word k) 8 a) : localBytes s a := sub k bound loc

theorem stateWord (s : Cpu) (q : Request) (k : Nat) (fit : Fits q k) :
    ∀ a, Region (ptr s+word k) 8 a → rest s q a :=
  fun _ h => .inr (.inr (.inl (sub k fit.2 h)))

theorem restOwned (s : Cpu) (q : Request) : ∀ a, rest s q a → owned s q a := by
  rintro a (h|h|h)
  · exact .inl (.inl (by obtain ⟨j,hj,eq⟩ := h; exact ⟨j,by omega,eq⟩))
  · exact .inl (.inr h)
  · exact .inr h

theorem childRest (s : Cpu) (q : Request) : ∀ a, working s q a → rest s q a := by
  rintro a (h|h|h|h)
  · exact .inl (sub 32 (by decide : 32+48 ≤ 104) h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

theorem stackStore (s : Cpu) (k : Nat) (fit : k+8 ≤ 152) :
    ∀ a, Region (frame s+word k) 8 a → scratch s a :=
  fun _ h => .inl (stackWord s k fit h)

theorem stackRest (s : Cpu) (q : Request) (k : Nat) (_lo : 0 ≤ k) (hi : k+8 ≤ 104) :
    ∀ a, Region (frame s+word k) 8 a → rest s q a := by
  intro a h
  apply Or.inl
  exact sub k hi h

end Libp2p.YamuxEmit.X86_64
