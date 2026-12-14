import Proofs.GossipInReadyRISCV64Fetch
import Requirements.GossipInReadyRISCV64
import Proofs.QEventRISCV64Support

namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open ShellPollSet.RISCV64 (patchWord_outside)
open MplexHeader.RISCV64 (mapped_equal)

structure Loaded (c : Call) (p : Mapping) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  stream : StreamIndex.RISCV64.ImageMapped (p.view s) (streamEntry c.base)
  peer : PeerAt.RISCV64.ImageMapped (p.view s) (peerEntry c.base)

theorem Loaded.memory {c : Call} {p : Mapping} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, same]
  constructor <;> rw [maps]
  · exact h.wrapper
  · exact h.stream
  · exact h.peer

theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

theorem Entry.retire {c : Call} {p : Mapping} {s t written : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (effect : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run (prepare c.base i t) =
      .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Step c.base t (put written .PC target) (observed c.base (siteAt i) t) := by
  have listed : siteAt i ∈ sites := List.getElem_mem i.isLt
  have bounds := site_bounds listed
  have word : Span c.text (sitePC c.base i) 4 := code_span c.base e.textValid _ 4 bounds.1
  have lower : Span c.text (sitePC c.base i) 2 := code_span c.base e.textValid _ 2 (by omega)
  have upper : Span c.text (sitePC c.base i + 2#64) 2 := by
    change Span c.text (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base e.textValid _ 2 (by omega)
  have profile := e.profile t stable
  have fetched := fetch_site loaded.wrapper e.textEven profile listed pc
    (e.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary
    (e.fetch t stable _ 2 (.inl rfl) (.inl lower)).ordinary
    (e.fetch t stable _ 2 (.inl rfl) (.inl upper)).ordinary
  exact .wrapper i pc fetched (decoded_with_extensions t profile.compressed profile.noLandingPads listed)
    (retire_site listed _ _ pc effect next)

theorem Entry.writeRegister {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (r : Register) (v : RegisterType r) (apart : .nextPC ≠ r)
    (effect : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run (prepare c.base i t) =
      .ok (.Retire_Success ()) (put (prepare c.base i t) r v)) :
    Step c.base t (put (put (prepare c.base i t) r v) .PC (sequential c.base i))
      (observed c.base (siteAt i) t) := by
  refine e.retire stable loaded i pc effect (sequential c.base i) ?_
  rw [read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem Stable.put {p : Mapping} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
  intro eq
  subst other
  simp [allowed] at keep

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

def advanceRegister (base : Address) (i : Fin 27) (s : Machine) (reg : Register)
    (val : RegisterType reg) : Machine := put (put (prepare base i s) reg val) .PC (sequential base i)

theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 27) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Mapping) (base : Address) (i : Fin 27) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

theorem Entry.writableSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (word : c.writable a) : Span c.frame a 8 ∨ Span c.state a 8 := by
  have stateValid : c.state.Valid := e.geometry.stateSpan
  rcases word with ⟨i, rfl⟩ | rfl | rfl
  · left
    intro j hj
    change c.frame.Contains (c.frameBase + BitVec.ofNat 64 (8 * Fin.val i) + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ e.frameValid _ (by have := i.isLt; change 8*(i : Nat) + j < 48; omega)
  · right
    intro j hj
    change c.state.Contains (c.request.state + BitVec.ofNat 64 (c.request.peerOffset + peerFlagsField) + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ stateValid _ (by have := (peerFieldsWithin e.geometry).1; change _ < c.request.bytes; omega)
  · right
    intro j hj
    change c.state.Contains (c.request.state + BitVec.ofNat 64 (c.request.peerOffset + peerInboundField) + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ stateValid _ (by have := (peerFieldsWithin e.geometry).2; change _ < c.request.bytes; omega)

theorem Entry.patchLoaded {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (loaded : Loaded c p t) {a : Address} (target : c.writable a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have unchanged (text : Region) (avoid : ∀ j < 8, ∀ x, text.Contains x →
      p.physical (a + BitVec.ofNat 64 j) ≠ p.physical x) (x : Address)
      (isText : text.Contains x) :
      (p.view (patchWord t (p.physical a) value)).byteAt x = (p.view t).byteAt x := by
    change ((patchWord t (p.physical a) value).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    exact avoid j hj x isText ((e.contiguous a target j hj).trans eq.symm)
  have sep := e.writableSpan target
  constructor
  · intro i hi
    rw [unchanged c.text (fun j hj x atText => sep.elim
      (fun frame => e.frameText _ (frame j hj) x atText)
      (fun state => e.stateText _ (state j hj) x atText)) (c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.textValid i (by
        have h : image.length ≤ executableExtent := by decide +kernel
        change i < executableExtent
        exact Nat.lt_of_lt_of_le hi h))]
    exact loaded.wrapper i hi
  · intro i hi
    rw [unchanged c.streamText (fun j hj x atText => sep.elim
      (fun frame => e.frameStream _ (frame j hj) x atText)
      (fun state => e.stateStream _ (state j hj) x atText)) (streamEntry c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.streamValid i (by
        have h : StreamIndex.RISCV64.image.length ≤ StreamIndex.RISCV64.executableExtent := by decide +kernel
        change i < StreamIndex.RISCV64.executableExtent
        omega))]
    exact loaded.stream i hi

  · intro i hi
    rw [unchanged c.peerText (fun j hj x atText => sep.elim
      (fun frame => e.framePeer _ (frame j hj) x atText)
      (fun state => e.statePeer _ (state j hj) x atText)) (peerEntry c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.peerValid i (by
        have h : PeerAt.RISCV64.image.length ≤ PeerAt.RISCV64.executableExtent := by decide +kernel
        change i < PeerAt.RISCV64.executableExtent
        omega))]
    exact loaded.peer i hi

theorem Entry.unchanged {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    {a b : Address} (writable : c.writable a) (value : Address)
    (avoid : ∀ i < 8, ∀ j < 8, p.physical (b + BitVec.ofNat 64 i) ≠ p.physical (a + BitVec.ofNat 64 j)) :
    mappedBytes (p.view (patchWord t (p.physical a) value)) b 8 = mappedBytes (p.view t) b 8 := by
  apply mapped_equal
  intro i hi
  change ((patchWord t (p.physical a) value).mem[(p.physical (b + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (t.mem[(p.physical (b + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [patchWord_outside]
  intro j hj
  change p.physical (address b i) ≠ address (p.physical a) j
  rw [← e.contiguous a writable j hj]
  exact avoid i hi j hj


theorem Entry.store {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (imm : BitVec 12) (word pointer address : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, dst, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok word (prepare c.base i t))
    (addressReg : (rX_bits dst).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (effective : pointer + imm.signExtend 64 = address)
    (access : c.writable address) (aligned : address.toNat % 8 = 0) :
    let next := storeAdvanced p c.base i t address word
    Step c.base t next (observed c.base (siteAt i) t) ∧ Stable p s next ∧ Loaded c p next := by
  have prep := stable.put .nextPC (sequential c.base i) rfl
  have ram := e.write (prepare c.base i t) prep address access
  have write := QEvent.RISCV64.output_vmem (value := word) imm effective ram aligned addressReg
  have effect := QEvent.RISCV64.execute_store_value _ _ word src dst imm known write
  refine ⟨e.retire stable loaded i pc (by rw [instruction]; exact effect)
    (sequential c.base i) ?_, (prep.patch _ _ (e.ordinary address access)).put .PC _ rfl, ?_⟩
  · change (prepare c.base i t).regs.get? .nextPC = some _
    exact read_put _ _ _
  · exact (e.patchLoaded (loaded.memory (s := t) (t := prepare c.base i t) rfl) access word).memory rfl

theorem Entry.load {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg) (imm : BitVec 12) (pointer address : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0)
    (write : ∀ value, (wX_bits dst value).run (prepare c.base i t) = .ok () (put (prepare c.base i t) reg (castWord value)))
    (notNext : .nextPC ≠ reg) (volatileReg : volatile reg = true) :
    let word := mappedBytes (p.view t) address 8
    let next := advanceRegister c.base i t reg (castWord word)
    Step c.base t next (observed c.base (siteAt i) t) ∧ Stable p s next ∧ Loaded c p next := by
  have prep := stable.put .nextPC (sequential c.base i) rfl
  obtain ⟨status, mode, atStatus, mp, user, modeRun⟩ := e.dataProfile _ prep
  have ram := (e.read _ prep address allowed).ordinary
  have unmasked := e.unmasked _ prep address allowed
  have read := WakeAt.RISCV64.input_vmem_from_RAM status mode atStatus mp user modeRun
    ram aligned src known effective unmasked
  change (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run
    (prepare c.base i t) = .ok (.Ok (mappedBytes (p.view t) address 8)) (prepare c.base i t) at read
  have sem := QEvent.RISCV64.execute_load _ imm src dst _ _ (write _) read
  refine ⟨e.retire stable loaded i pc (by rw [instruction]; exact sem) (sequential c.base i) ?_,
    advance_stable stable _ i reg _ volatileReg, loaded.memory rfl⟩
  rw [read_put_other _ _ _ _ notNext]
  exact read_put _ _ _

end Libp2p.GossipInReady.RISCV64
