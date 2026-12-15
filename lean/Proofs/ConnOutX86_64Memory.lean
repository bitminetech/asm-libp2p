import Proofs.ConnOutX86_64Stage
import Proofs.ConnOutX86_64Segments
import Proofs.ConnOutFrame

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

set_option maxHeartbeats 400000
variable {m n : Mem} {P Q : Val → Prop}

theorem byteStable (h : Stable P m n) {a : Val} (ha : P a) (x : Byte) :
    Stable P m (n.write a x) := fun p out =>
  (Mem.read_write_ne n a p x (fun e => out (e.symm ▸ ha))).trans (h _ out)

theorem chain {l : Mem} (h : Stable P m n) (g : Stable Q n l)
    (incl : ∀ a, Q a → P a) : Stable P m l :=
  fun _ u => (g _ (fun y => u (incl _ y))).trans (h _ u)

theorem frameAt (s : Cpu) (i : Nat) (bound : i+8 ≤ 168) {a : Val}
    (h : Region (address (frame s) i) 8 a) : stackByte s a :=
  .inl (asRegion.mp (subrange i bound (asRegion.mpr h)))

theorem top (s : Cpu) {a : Val} (ha : Region (frame s) 8 a) : stackByte s a := by
  apply frameAt s 0 (by decide)
  simpa [address] using ha

theorem stageByte (s : Cpu) {a : Val} (h : Region (frame s+16) 144 a) :
    stackByte s a := .inl (asRegion.mp (subrange 16 (by decide) (asRegion.mpr h)))

theorem slotAway (s : Cpu) {a : Val} (h : Region (frame s) 168 a) : ¬Region (slot s) 8 a := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro ⟨j,hj,bad⟩
  have eq : BitVec.ofNat 64 (8+i) = BitVec.ofNat 64 j := by
    unfold slot at bad
    rw [BitVec.ofNat_add]; bv_omega
  have := congrArg BitVec.toNat eq
  simp [BitVec.toNat_ofNat] at this; omega

theorem stackRW (e : Boundary r b s q) (i : Nat) (h : i+8 ≤ 168) :
    r.read (address (frame s) i) 8 ∧ r.write (address (frame s) i) 8 :=
  e.rw _ _ (fun j hj => .inl (frameAt s i h ⟨j,hj,rfl⟩))

theorem topRW (e : Boundary r b s q) : r.read (frame s) 8 ∧ r.write (frame s) 8 :=
  e.rw _ _ (fun j hj => .inl (top s ⟨j,hj,rfl⟩))

theorem slotRW (e : Boundary r b s q) : r.read (slot s) 8 ∧ r.write (slot s) 8 :=
  e.rw _ _ (fun j hj => .inl (.inr ⟨j,hj,rfl⟩))

theorem byteRW (e : Boundary r b s q) (a : Val) (h : stackByte s a ∨ connByte s a) :
    r.read a 1 ∧ r.write a 1 := by
  apply e.rw
  intro j hj
  simpa [address,show j = 0 by omega] using h

theorem refl (P : Val → Prop) (m : Mem) : Stable P m m := fun _ _ => rfl

theorem spillStable (s : Cpu) : Stable (stackByte s) s.mem (spill s) :=
  (refl (stackByte s) s.mem).word (p := frame s) (v := s.regs.rdi) (fun _ => top s)

theorem savedStable (b : Val) (s : Cpu) : Stable (stackByte s) s.mem (saved b s) :=
  (spillStable s).word (p := slot s) (v := b+24) (fun _ => Or.inr)

theorem stageStable (v : Valid q) (b : Val) (s : Cpu) :
    Stable (Region (frame s+16) 144) (saved b s) (stage b s q) := by
  apply stageChanges Mem.write MsPut.X86_64.store v (refl _ _)
  · exact fun _ h _ x a => byteStable h (asRegion.mp a) x
  exact fun _ h _ => h.word (fun _ ⟨j,hj,w⟩ => ⟨j,by omega,w⟩)

theorem stagedStable (v : Valid q) (b : Val) (s : Cpu) :
    Stable (stackByte s) s.mem (stage b s q) :=
  chain (savedStable b s) (stageStable v b s) (fun _ => stageByte s)

theorem slotStable (b : Val) (s : Cpu) (q : Request) :
    Stable (Region (slot s) 8) (stage b s q) (pending b s q) := (refl (Region (slot s) 8) (stage b s q)).word (p := slot s) (v := b+43) (fun _ => id)

theorem pendingStable (v : Valid q) (b : Val) (s : Cpu) :
    Stable (stackByte s) s.mem (pending b s q) :=
  chain (stagedStable v b s) (slotStable b s q) (fun _ => Or.inr)

theorem loaded (e : Boundary r b s q) (h : Stable P s.mem n)
    (incl : ∀ a, P a → stackByte s a ∨ connByte s a) : ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ (incl _ hz)).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem canon (e : Boundary r b s q) (k : Nat) (hk : k < 110) :
    canonical (address b k) = true := e.canon _ (.inl ⟨k,hk,rfl⟩)

theorem msTarget (e : Boundary r b s q) : canonical (b-1648) = true := by
  apply e.canon
  exact .inr (.inl ⟨0,by decide,by simp⟩)

theorem noiseTarget (e : Boundary r b s q) : canonical (b-15328) = true := by
  apply e.canon
  exact .inr (.inr (.inl ⟨0,by decide,by simp⟩))

theorem bounds (e : Boundary r b s q) :
    (slot s).toNat + 8 < 2^64 ∧ (slot s).toNat % 16 = 8 ∧
    (frame s).toNat + 168 < 2^64 ∧ (frame s).toNat % 16 = 0 := by
  have := e.space
  have := e.alignedStack
  have := e.retSlot
  simp [slot,frame,BitVec.toNat_sub]
  omega

end Libp2p.ConnOut.X86_64
