import Proofs.ConnOutX86_64Noise

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

set_option maxHeartbeats 650000

def delta (s : Cpu) (q : Request) (a : Val) :=
  Region (frame s+8) 8 a ∨ updates s q a

theorem inside {a : Val} (v : Valid q) (h : updates s q a) : connByte s a := by
  obtain ⟨f,x|⟨_,x⟩|x⟩ := h
  · exact asRegion.mp (subrange 152 (by decide) (asRegion.mpr x))
  · exact asRegion.mp (subrange 1624 (by decide) (asRegion.mpr x))
  · exact asRegion.mp (destWithin _ v f (asRegion.mpr x))

theorem area (s : Cpu) (q : Request) {a : Val} (h : delta s q a) : changed s q a :=
  h.imp (frameAt s 8 (by decide)) id

theorem altered (v : Valid q) (s : Cpu) :
    Stable (delta s q) (pending b s q) (booked b s q) := by
  have base := refl (delta s q) (pending b s q)
  unfold booked book MsPut.X86_64.store
  by_cases f : fits q
  · rw [reserved v f]
    dsimp only
    apply Stable.word
    · split
      · exact base.word (fun _ h => .inr ⟨f,.inl h⟩)
      · rename_i clear
        exact (base.word (fun _ h => .inr ⟨f,.inl h⟩)).word
          (fun _ h => .inr ⟨f,.inr (.inl ⟨Bool.eq_false_iff.mpr clear,h⟩)⟩)
    exact fun _ h => .inl h
  rw [rejected v f]
  exact base

theorem finalChanges (v : Valid q) (s : Cpu) :
    Stable (delta s q) (pending b s q) (expected b s q) := by
  unfold expected reference
  by_cases f : fits q
  · rw [reserved v f,(size v).1]
    let d := dest s.regs.rdi q
    have loop (m : Mem) (h : Stable (delta s q) (pending b s q) m) (i n : Nat) (lim : i+n = q.message.total) :
        Stable (delta s q) (pending b s q) (emit Mem.write d q i m n) := by
      induction n generalizing i m with
      | zero => exact h
      | succ n ih =>
        rw [emit]
        exact ih _ (byteStable h (.inr ⟨f,.inr (.inr (asRegion.mp (atAddr _ (by omega))))⟩) _) (i+1) (by omega)
    exact loop _ (altered (b := b) v s) 0 _ (Nat.zero_add _)
  rw [rejected v f]
  exact refl _ _

theorem mainStable (v : Valid q) {m : Mem} (h : Stable (delta s q) (pending b s q) m) :
    Stable (changed s q) s.mem m := by
  have top := pendingStable v b s
  have start : Stable (changed s q) s.mem (pending b s q) :=
    chain (refl _ _) top (fun _ => Or.inl)
  exact chain start h (fun _ => area s q)

theorem ordinary (v : Valid q) {a : Val} (h : changed s q a) :
    stackByte s a ∨ connByte s a := h.imp id (inside v)

theorem unchanged (e : Boundary r b s q) {m : Mem}
    (h : Stable (delta s q) (pending b s q) m) (k : Nat) (fit : k+8 ≤ 168)
    (away : k+8 ≤ 8 ∨ 16 ≤ k) :
    m.readSize .q (address (frame s) k) = (stage b s q).readSize .q (address (frame s) k) := by
  refine (h.read ?_).trans ((slotStable b s q).read ?_)
  · intro p hp
    rintro (x|x)
    · obtain ⟨j,hj,rfl⟩ := hp
      apply addrApart (p := frame s) (k := 8) (n := 8) (i := k+j) (by decide) (by omega) (by omega)
      rw [← addr_add]
      exact asRegion.mpr x
    exact e.privateStack _ (frameAt s k fit hp) (inside e.valid x)
  · exact fun _ hp => slotAway s (asRegion.mp (subrange k fit (asRegion.mpr hp)))

theorem fromStage (e : Boundary r b s q) {m : Mem}
    (h : Stable (delta s q) (pending b s q) m) (i : Nat) (hi : i < q.message.total) :
    m.read (address (frame s+24) i) = payload q i := by
  have bound := (size e.valid).2
  have shift : address (frame s+24) i = address (frame s+16) (8+i) := by
    simp [address,BitVec.ofNat_add,BitVec.add_assoc]; bv_omega
  have st : Region (frame s) 168 (address (frame s+24) i) :=
    asRegion.mp (subrange 24 (by decide : 24+136 ≤ 168) (atAddr _ (by omega)))
  refine (h _ ?_).trans (((slotStable b s q) _ (slotAway s st)).trans ?_)
  · rintro (x|x)
    · apply addrApart (p := frame s) (k := 8) (n := 8) (i := 24+i) (by decide) (by omega) (by omega)
      rw [← addr_add]
      exact asRegion.mpr x
    exact e.privateStack _ (.inl st) (inside e.valid x)
  rw [shift]
  exact (staged (laws _) e.valid (saved b s)).2 i hi

theorem offsetWord (v : Valid q) (b : Val) (s : Cpu) (f : fits q) :
    (booked b s q).readSize .q (frame s+8) = BitVec.ofNat 64 q.used := by
  rw [booked,book,reserved v f]
  exact readStored _ _ _

theorem sizeWord (e : Boundary r b s q) :
    (booked b s q).readSize .q (frame s+16) = BitVec.ofNat 64 q.message.total :=
  (unchanged e (altered e.valid s) 16 (by decide) (by decide)).trans
    (staged (laws _) e.valid (saved b s)).1

end Libp2p.ConnOut.X86_64
