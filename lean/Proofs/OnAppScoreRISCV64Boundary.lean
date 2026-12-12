import Requirements.OnAppScoreRISCV64
import Proofs.OnAppScoreRISCV64Fetch
import Proofs.WakeAtRISCV64RAM
import Proofs.PeerRISCV64Equal

noncomputable section
namespace Libp2p.OnAppScore.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord patchByte applyPeerWrites applyPeerWrites_regs put_peers patchWord_commute_peers mappedBytes_peers)
open MplexHeader.RISCV64 (physicalApart Outside)
open ShellPollSet.RISCV64 (patchWord_outside)

variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

omit placement peerPlacement in
theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

omit placement peerPlacement in
theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

omit placement peerPlacement in
theorem Stable.put {p : Mapping} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
  intro eq
  subst other
  simp [allowed] at keep

omit placement peerPlacement in
theorem Stable.patch {p : Mapping} {s t : Machine} (h : Stable p s t) (a v : Address)
    (ordinary : ∀ i < 8, p.ordinary (a + BitVec.ofNat 64 i)) :
    Stable p s (patchWord t a v) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    · exact ⟨h.registers, h.tags, h.effects, h.cycles, h.choices,
        h.ordinary.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

omit peerPlacement in
theorem prepare_read {base : Address} {s : Machine} {i : Fin 17} {reg : Register}
    (other : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ other

omit peerPlacement in
def advanceRegister (base : Address) (i : Fin 17) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepare base i s) reg value) .PC (sequential base i)

omit peerPlacement in
theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 17) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

omit peerPlacement in
def storeAdvanced (p : Mapping) (base : Address) (i : Fin 17) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

omit placement peerPlacement in
theorem Stable.peers {p : Mapping} (s : Machine) (writes : List PeerWrite)
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w rest ih =>
    have head := ordinary w (by simp)
    have tail : ∀ v ∈ rest, p.ordinary v.1 := by intro v mem; exact ordinary v (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte s w.1 w.2) rest)
    have step : Stable p s (patchByte s w.1 w.2) :=
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.insert head w.2⟩
    exact step.trans (ih _ tail)

theorem Loaded.memory {c : Call} {p : Mapping} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, same]
  constructor <;> rw [maps]
  · exact h.wrapper
  · exact h.peer
  · exact h.slot

omit placement peerPlacement in
theorem span_subset {a : Address} {n m : Nat} (le : n ≤ m) :
    ∀ x, (⟨a,n⟩ : Region).Contains x → (⟨a,m⟩ : Region).Contains x := by
  intro x h
  have upper : x.toNat < a.toNat + n := h.2
  refine ⟨h.1,?_⟩
  change x.toNat < a.toNat + m
  omega

omit placement peerPlacement in
theorem byte_span (region : Region) (valid : region.Valid) (off n : Nat)
    (fit : off+n ≤ region.size) : Span region (region.base + BitVec.ofNat 64 off) n := by
  intro j hj
  rw [address_offset]
  exact region_contains_offset _ valid _ (by omega)

omit placement peerPlacement in
theorem frame_offset (c : Call) (i : Nat) :
    c.frame + BitVec.ofNat 64 i = c.stack.base + BitVec.ofNat 64 (64 + i) := by
  have same : c.frame = c.stack.base + 64#64 := by
    unfold Call.frame Call.stack
    simp only
    bv_omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, same]

omit placement peerPlacement in
theorem frame_word (c : Call) (i : Fin 4) :
    c.frameWord (c.frame + BitVec.ofNat 64 (8 * i.val)) := by
  refine ⟨⟨8 + i.val,by have := i.isLt; omega⟩,?_⟩
  rw [frame_offset]
  apply congrArg (fun n : Nat => c.stack.base + BitVec.ofNat 64 n)
  change 64 + 8 * i.val = 8 * (8 + i.val)
  omega

omit placement peerPlacement in
theorem aligned_word {c : Call} (aligned : c.sp.toNat % 16 = 0) {p} (word : c.frameWord p) :
    p.toNat % 8 = 0 := by
  obtain ⟨i,rfl⟩ := word
  have start : c.stack.base.toNat % 8 = 0 := by
    have rest : c.sp.toNat % 8 = 0 := by omega
    change (c.sp - 96#64).toNat % 8 = 0
    rw [BitVec.sub_eq_add_neg]
    exact Peer.RISCV64.aligned_offset c.sp 18446744073709551520 rest (by decide)
  exact Peer.RISCV64.aligned_offset _ _ start (by omega)

omit placement peerPlacement in
theorem stack_span {c : Call} (valid : c.stack.Valid) {a} (word : c.frameWord a) :
    Span c.stack a 8 := by
  obtain ⟨i,rfl⟩ := word
  exact byte_span c.stack valid _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem hit_bounds {c : Call} {p : Mapping} {s : Machine} (e : Boundary c p s)
    (hit : c.score p s ≠ 0#64) :
    ∃ off, off+8 ≤ c.extent ∧ off%8 = 0 ∧
      c.scoreAddress p s = c.node + BitVec.ofNat 64 off := by
  have present : Peer.lookup c.geometry (c.header p s) (c.handle p s) ≠ 0 := by
    intro absent
    exact hit (by simp [Call.score,absent])
  let i := Peer.lookup c.geometry (c.header p s) (c.handle p s) + fieldOffset
  have updateAt : update c.geometry (c.header p s) ⟨c.handle p s,c.bits p s⟩ = some (i,c.bits p s) := by
    simp [update,i,present]
  have ⟨align,fit,_⟩ := update_in_state e.geometry (c.header p s) ⟨c.handle p s,c.bits p s⟩ updateAt
  refine ⟨i,fit,align,?_⟩
  unfold Call.scoreAddress Call.score i fieldOffset
  rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem Boundary.writeSpan {c : Call} {p : Mapping} {s : Machine} (e : Boundary c p s)
    {a} (writable : c.writable p s a) :
    Span c.stack a 8 ∨ Span c.state a 8 := by
  rcases writable with frame | ⟨hit,rfl⟩
  · exact .inl (stack_span e.stackValid frame)
  · obtain ⟨i,fit,_,eq⟩ := hit_bounds e hit
    rw [eq]
    exact .inr (byte_span c.state e.stateValid i 8 fit)

theorem Boundary.readSpan {c : Call} {p : Mapping} {s : Machine} (e : Boundary c p s)
    {a} (read : c.readable a) :
    ∃ region ∈ c.loans, Span region a 8 := by
  rcases read with frame | rfl | rfl | ⟨i,hi,_,rfl⟩
  · exact ⟨c.stack,by simp [Call.loans],stack_span e.stackValid frame⟩
  · exact ⟨c.payload,by simp [Call.loans],fun i hi =>
      region_contains_offset _ e.payloadValid _ (by change i < 16; omega)⟩
  · exact ⟨c.payload,by simp [Call.loans],byte_span c.payload e.payloadValid 8 8 (show 8+8 ≤ 16 by decide)⟩
  · exact ⟨c.state,by simp [Call.loans],byte_span c.state e.stateValid i 8 hi⟩

theorem Boundary.ready {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 17)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have word : Span c.text (sitePC c.base i) 4 := code_span c.base e.textValid _ 4 bounds.1
  have lower : Span c.text (sitePC c.base i) 2 := code_span c.base e.textValid _ 2 (by omega)
  have upper : Span c.text (sitePC c.base i + 2#64) 2 := by
    change Span c.text (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base e.textValid _ 2 (by omega)
  have profile := e.profile t stable
  exact ⟨loaded.wrapper,e.textEven,⟨profile.1,profile.2.1⟩,pc,
    (e.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl lower)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl upper)).ordinary⟩

theorem Boundary.patchLoaded {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (loaded : Loaded c p t) {a : Address} (authorized : c.writable p s a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have unchanged (text : Region) (stackAway : physicalApart p c.stack text)
      (stateAway : physicalApart p c.state text) (address : Address) (isText : text.Contains address) :
      (p.view (patchWord t (p.physical a) value)).byteAt address = (p.view t).byteAt address := by
    change ((patchWord t (p.physical a) value).mem[(p.physical address).toNat]?).getD 0 =
      (t.mem[(p.physical address).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    have apart := (e.writeSpan authorized).elim
      (fun span => stackAway _ (span j hj) address isText)
      (fun span => stateAway _ (span j hj) address isText)
    exact apart ((e.contiguous a authorized j hj).trans eq.symm)
  constructor
  · intro i hi
    exact (unchanged c.text e.stackText e.stateText (c.base + BitVec.ofNat 64 i) (region_contains_offset _ e.textValid i (by
      rw [image_length] at hi; change i < 44; omega))).trans (loaded.wrapper i hi)
  · intro i hi
    exact (unchanged c.peerText e.stackPeer e.statePeer (leaf c.base + BitVec.ofNat 64 i) (region_contains_offset _ e.peerValid i (by
      rw [Peer.RISCV64.image_length] at hi; change i < 72; omega))).trans (loaded.peer i hi)
  · intro i hi
    have len : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    exact (unchanged c.slotText e.stackSlot e.stateSlot (Peer.RISCV64.leaf (leaf c.base) + BitVec.ofNat 64 i) (region_contains_offset _ e.slotValid i (by
      change i < Slot.RISCV64.executableExtent; omega))).trans (loaded.slot i hi)

end Libp2p.OnAppScore.RISCV64
