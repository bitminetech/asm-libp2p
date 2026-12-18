import Proofs.ShellAcceptPendingX86_64MacOSResult
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def Protected (s : Cpu) (x : Word) :=
  ∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x

def Workspace (s : Cpu) (x : Word) := stack s x ∧ ¬Protected s x

theorem saved.keep {P : Word → Prop} (h : saved s m) (st : Stable P m n)
    (sep : ∀ x, P x → ¬Protected s x) : saved s n := by
  have field (j : Nat) (lo : 248 ≤ j) (hi : j+8 ≤ 296) :
      n.readSize .q (frame s+word j) = m.readSize .q (frame s+word j) :=
    fixed st (fun x hit w => sep x w ⟨j,lo,hi,hit⟩)
  unfold saved
  rw [field 288 (by decide) (by decide),
      field 280 (by decide) (by decide),
      field 272 (by decide) (by decide),
      field 264 (by decide) (by decide),
      field 256 (by decide) (by decide),
      field 248 (by decide) (by decide)]
  exact h

theorem protectSlot (s : Cpu) (j : Nat) (hi : j+8 ≤ 296) :
    ∀ x, Region (frame s+word j) 8 x → stack s x :=
  stackSlot s j hi

theorem spaceSlot (s : Cpu) (j : Nat) (lo : 0 ≤ j) (hi : j+8 ≤ 248) :
    ∀ x, Region (frame s+word j) 8 x → Workspace s x := by
  intro x hit
  refine ⟨stackSlot s j (by omega) x hit,?_⟩
  rintro ⟨k,left,right,inside⟩
  exact apart (by omega : j+8 ≤ 320) (by omega : k+8 ≤ 320) (by omega) hit inside

theorem Good.temp {old : Mem} (h : Good s q old m) (st : Stable (Workspace s) m n) :
    Good s q old n :=
  ⟨thenWrite h.stable (widen st (fun _ hit => .inl hit.1)),
    fun x away => (st x (fun hit => away hit.1)).trans (h.same x away),
    h.save.keep st (fun _ hit => hit.2)⟩

theorem tempOnly (st : Stable (Workspace s) m n) : Stable (stack s) m n :=
  widen st (fun _ hit => hit.1)

theorem below (s : Cpu) : ∀ x, Region (low s) 8 x → Workspace s x := by
  intro x hit
  constructor
  · apply slice (p:=low s) (k:=0) (n:=8) (c:=304) (by decide)
    simpa [word] using hit
  · rintro ⟨j,hj,top,inside⟩
    have shift : frame s+word j = low s+word (8+j) := by
      simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [shift] at inside
    obtain ⟨m,hm,rfl⟩ := hit
    obtain ⟨n,hn,eq⟩ := inside
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

theorem linkInside (s : Cpu) : ∀ x, Region (link s) 8 x → Workspace s x := by
  intro x hit
  apply below
  have addr : link s = low s + word 0 := by simp [link,low,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [addr] at hit
  exact slice (k:=0) (by decide) hit

theorem push (s : Cpu) (m : Mem) (back : Word) :
    Stable (Workspace s) m (store m (link s) back) := by
  unfold store
  exact (reflStable (Workspace s) m).word (v:=back) (linkInside s)

variable {old : Mem} {p : Request}

theorem saved.output (e : Boundary r b s q) (h : saved s m)
    (st : Stable (output s q) m n) : saved s n := by
  apply h.keep st
  rintro x hit ⟨j,lo,hi,inside⟩
  exact e.stackFree _ (protectSlot s j (by omega) x inside) hit

theorem localGood (stable : Stable (stack s) s.mem m) (save : saved s m) : Good s q s.mem m :=
  ⟨localOnly stable,stable,save⟩

theorem Good.change (e : Boundary r b s q) (h : Good s q old m) (p v : Word)
    (inside : ∀ x, Region p 8 x → output s q x) :
    Good s q (store old p v) (store m p v) := by
  have changed : Stable (output s q) m (store m p v) := by
    unfold store
    exact (reflStable (output s q) m).word (v:=v) inside
  exact ⟨thenWrite h.stable (widen changed (fun _ hit => .inr (.inl hit))),h.same.word,h.save.output e changed⟩

theorem Good.recordWord (e : Boundary r b s q) (h : Good s q old m)
    (i : Nat) (hi : i+8 ≤ q.extent) (v : Word) :
    Good s q (store old (events s+word i) v) (store m (events s+word i) v) :=
  Good.change e h _ _ (fun _ hit => slice hi hit)

theorem far {a p : Word} {i j : Nat} (hi : i+8 ≤ 2^64) (hj : j+8 ≤ 2^64)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Region (p+word i) 8 a) : ¬Region (p+word j) 8 a := by
  obtain ⟨x,hx,rfl⟩ := h
  rintro ⟨y,hy,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega


theorem Header.frameStable (e : Boundary r b s q) (h : Header s p m)
    (st : Stable (stack s) m n) : Header s p n := by
  have lim := e.valid.bounded
  have pos := e.valid.header
  unfold Request.cursor at lim
  have rd (i : Nat) (hi : i+8 ≤ 24) :
      n.readSize .q (events s+word i) = m.readSize .q (events s+word i) :=
    fixed st (fun _ hit temp => e.stackFree _ temp (slice (by omega : i+8 ≤ q.extent) hit))
  have h0 := rd 0 (by decide)
  simp [word] at h0
  exact ⟨h0.trans h.1,(rd 8 (by decide)).trans h.2.1,(rd 16 (by decide)).trans h.2.2⟩

theorem Header.later (e : Boundary r b s q) (h : Header s p m)
    (i : Nat) (hi : i+8 ≤ q.extent) (v : Word) (after : 24 ≤ i) :
    Header s p (store m (events s+word i) v) := by
  have size := e.valid.limit
  have rd (j : Nat) (hj : j+8 ≤ 24) :
      (store m (events s+word i) v).readSize .q (events s+word j) = m.readSize .q (events s+word j) :=
    unchanged (fun _ hit => far (by omega : j+8 ≤ 2^64) (by omega : i+8 ≤ 2^64) (.inl (by omega)) hit)
  have h0 := rd 0 (by decide)
  simp [word] at h0
  exact ⟨h0.trans h.1,(rd 8 (by decide)).trans h.2.1,(rd 16 (by decide)).trans h.2.2⟩


theorem pendingChange (e : Boundary r b s q) (good : Good s q old m) (hdr : Header s q m)
    {j : Nat} (hj : j < 16) (fd : Word) :
    Good s q (store old (slotPtr s j) fd) (store m (slotPtr s j) fd) ∧
      Header s q (store m (slotPtr s j) fd) := by
  have inside (x : Word) (hit : Region (slotPtr s j) 8 x) : pending s x := by
    have addr : slotPtr s j = context s+136+word (8*j) := by
      simp [slotPtr,word,BitVec.ofNat_add,BitVec.add_assoc]
    rw [addr] at hit
    exact slice (by omega : 8*j+8 ≤ 128) hit
  have change : Stable (pending s) m (store m (slotPtr s j) fd) :=
    (reflStable (pending s) m).word (v:=fd) inside
  refine ⟨⟨thenWrite good.stable (widen change (fun _ hit => .inr (.inr (.inl hit)))),
    good.same.word,good.save.keep change ?_⟩,?_⟩
  · rintro x hit ⟨k,_,hk,ox⟩
    apply e.distinct x (.inl (protectSlot s k (by omega) x ox))
    exact slice (k:=136) (by decide) hit
  · have hi := e.valid.bounded
    have lo := e.valid.header
    unfold Request.cursor at hi
    have rd (i : Nat) (h : i+8 ≤ 24) :
        (store m (slotPtr s j) fd).readSize .q (events s+word i) = m.readSize .q (events s+word i) :=
      fixed change (fun x hit => (e.eventFree x (slice (by omega : i+8 ≤ q.extent) hit)).1)
    have front := rd 0 (by decide)
    simp [word] at front
    exact ⟨front.trans hdr.1,(rd 8 (by decide)).trans hdr.2.1,(rd 16 (by decide)).trans hdr.2.2⟩

theorem acceptWorkspace (s : Cpu) (q : Request) (m : Mem) (b : Word) :
    Stable (Workspace s) m (outgoing s (acceptMem s q m) (acceptRet b)) := by
  have ok := reflStable (Workspace s) m
  have ok := ok.word (v:=128) (spaceSlot s 176 (by decide) (by decide))
  have ok := ok.word (v:=q.listener) (spaceSlot s 184 (by decide) (by decide))
  have ok := ok.word (v:=4) (spaceSlot s 192 (by decide) (by decide))
  have ok := ok.word (v:=4) (spaceSlot s 200 (by decide) (by decide))
  have ok := ok.word (v:=2) (spaceSlot s 208 (by decide) (by decide))
  have ok := ok.word (v:=1) (spaceSlot s 216 (by decide) (by decide))
  exact thenWrite ok (push _ _ _)

theorem optionWorkspace (s : Cpu) (q : Request) (m : Mem) (b : Word) :
    Stable (Workspace s) m (outgoing s (optionMem s q m) (resume b)) := by
  have ok := reflStable (Workspace s) m
  have ok := ok.word (v:=1) (spaceSlot s 200 (by decide) (by decide))
  exact thenWrite ok (push _ _ _)

end Libp2p.ShellAcceptPending.X86_64.MacOS
