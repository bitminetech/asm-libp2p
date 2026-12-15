import Proofs.StreamResetRISCV64Nested

noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {n : Node} {xs : List Node} {v : Machine}

theorem preservedStack (e : Boundary c p s) (z : Member c.q n)
    (eq : u.mem = (saved c p t n xs).mem)
    (foot : HeapFree.RISCV64.Footprint (c.child n) p u v)
    (a : Address) (inside : ∀ i < 8, c.localMem.Contains (address a i))
    (ne : ∀ i < 8, ∀ j < 8, address a i ≠ address c.slot j) :
    loadWord p v a = loadWord p t a := by
  let m := storeWord p t (c.record+88) (head xs)
  have same : loadWord p v a = loadWord p (saved c p t n xs) a := by
    apply mapped_equal
    intro i hi
    have away (x : Address) (hx : (c.child n).owned x) :
        p.physical (address a i) ≠ p.physical x := by
      intro he
      have hx' := childOwned z hx
      have same := e.injective _ _ (.inr (inside i hi)) (.inl hx') he
      exact e.disjoint _ hx' (same ▸ inside i hi)
    change (v.mem[(p.physical (address a i)).toNat]?).getD 0 =
      ((saved c p t n xs).mem[(p.physical (address a i)).toNat]?).getD 0
    rw [foot _ away,eq]
  refine same.trans ((earlier e m (a:=c.slot) (.inr (.inl rfl)) inside n.offset ne).trans ?_)
  refine earlier e t (fieldWrite e 88 rfl (by decide)) inside (head xs) ?_
  intro i hi j hj same
  have insideHead := heapByte e (keptSlot e.valid) hj
  rw [frontAddr] at insideHead
  exact e.disjoint _ insideHead (same ▸ inside i hi)

theorem tailHead (e : Boundary c p s) (d : ReadyAt c p s t (n::xs)) :
    AtHead c.q c.state xs (loadWord p (HeapFree.expected (storeWord p) c.state n (saved c p t n xs))) := by
  apply (laws e).tail (m:=t) (h:=n) (n:=saved c p t n xs) e.valid d.atHead
  unfold saved marshal Call.record
  exact (scratch e (storeWord p t (record c.state c.q+88) (head xs)) (a:=c.slot)
      (.inr (.inl rfl)) (fun _ h => slotByte e h) n.offset)

theorem resultMem (eq : u.mem = (saved c p t n xs).mem)
    (mem : v.mem = (HeapFree.RISCV64.result (c.child n) p u).mem) :
    v.mem = (HeapFree.expected (storeWord p) c.state n (saved c p t n xs)).mem := by
  rw [mem]
  unfold HeapFree.RISCV64.result HeapFree.expected
  exact HeapFree.RISCV64.sameWrites p c.state eq (HeapFree.reference n)

theorem resumeEntry (e : Boundary c p s) (d : ReadyAt c p s t (n::xs))
    (a : Staged c p s u) (eq : u.mem = (saved c p t n xs).mem)
    (st : HeapFree.RISCV64.Stable p u v) (pc : v.regs.get? .PC = some c.leaf.caller)
    (mem : v.mem = (HeapFree.RISCV64.result (c.child n) p u).mem) :
    Live c p s v 15 ∧ loadWord p v c.frame = c.caller ∧ loadWord p v (c.frame+8) = c.state ∧ loadWord p v (c.frame+24) = c.record ∧
    v.mem = (HeapFree.expected (storeWord p) c.state n (saved c p t n xs)).mem ∧
    Footprint c p s v ∧ AtHead c.q c.state xs (loadWord p v) := by
  have z := d.atHead.1 n List.mem_cons_self
  have foot := HeapFree.RISCV64.footprint (boundary e d a eq) mem
  have all : Footprint c p s v := by
    intro x out
    rw [foot x (fun _ h => out _ (.inl (childOwned z h))),eq]
    exact savedFoot e d _ out
  have result := resultMem eq mem
  refine ⟨⟨a.stable.callee st,?_,pc⟩,?_,?_,?_,result,all,?_⟩
  · intro i hi
    have fit : image.length ≤ executableExtent := by decide +kernel
    have text := region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi fit)
    have same := all (p.physical (c.base+word i)) (fun _ z => e.apart _ z _ (.inl text))
    change (v.mem[(p.physical (c.base+word i)).toNat]?).getD 0 = _
    rw [same]
    exact e.image i hi
  · refine (preservedStack e z eq foot c.frame (fun _ h => frameByte e h) ?_).trans d.link
    intro i hi j hj
    unfold Call.slot address word HeapFree.word
    bv_omega
  · refine (preservedStack e z eq foot (c.frame+8) (fun _ h => ptrByte e h) ?_).trans d.ptr
    intro i hi j hj
    unfold Call.slot address word HeapFree.word
    bv_omega
  · refine (preservedStack e z eq foot (c.frame+24) (fun _ h => savedByte e h) ?_).trans d.stored
    intro i hi j hj
    unfold Call.slot address word HeapFree.word
    bv_omega
  rw [sameRead p result]
  exact tailHead e d

theorem back (e : Boundary c p s) (l : Live c p s v 15)
    (sp : v.regs.get? .x2 = some c.frame) (ptr : loadWord p v (c.frame+8) = c.state)
    (stored : loadWord p v (c.frame+24) = c.record) (lr : loadWord p v c.frame = c.caller) (f : Footprint c p s v)
    (ah : AtHead c.q c.state xs (loadWord p v)) :
    ∃ w, Segment c.base c.caller v (resume c) w ∧ ReadyAt c p s w xs ∧ w.mem = v.mem := by
  let t12 := advanceRegister c.base 15 v .x10 c.state
  obtain ⟨h11,l12⟩ := l.load (j:=16) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
    (aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) ptr put10 rfl (by decide) rfl
  have edge11 : Recorded c (event c.base 15 (some (c.frame+8,8))) v t12 := by
    apply h11.recorded
    change event c.base 15 ((v.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp]; rfl
  have sp12 : t12.regs.get? .x2 = some c.frame :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  let t17 := advanceRegister c.base 16 t12 .x12 c.record
  obtain ⟨h16,l17⟩ := l12.load (j:=17) (ptr:=c.frame) (a:=c.frame+24) (word:=c.record) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
    (aligned_offset _ 24 (frame_aligned e.stackAligned) (by decide)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp12)) stored put12 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.frame+24,8))) t12 t17 := by
    apply h16.recorded
    change event c.base 16 ((t12.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [sp12]; rfl
  obtain ⟨br,nxt⟩ := l17.taken (j:=6) e (branch17 e l17)
  let w := redirect c.base 17 6 t17
  have mm : w.mem = v.mem := rfl
  have rd := sameRead p mm
  refine ⟨w,edge11 (edge16 (br.recorded (data:=none) rfl (.done _))),⟨nxt,?_,?_,?_,?_,?_,?_,?_,?_⟩,mm⟩
  · rw [redirected _ _ _ _ _ (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  · rw [redirected _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  · rw [redirected _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp12
  · rw [rd]; exact ah
  · intro a ha; rw [mm]; exact f a ha
  · rw [rd]; exact lr
  · rw [rd]; exact ptr
  rw [rd]; exact stored

end Libp2p.StreamReset.RISCV64
