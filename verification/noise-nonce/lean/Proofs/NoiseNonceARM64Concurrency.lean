import Proofs.NoiseNonceARM64

namespace Libp2p.NoiseNonce.ARM64
open Arm64

private theorem store_patch (base : BitVec 64) (s : State) (a off : BitVec 64)
    (b : BitVec 8) (r : Reg) (grant : accessGranted s (.str .X64 r (.Offset .x1 off)))
    (apart : DataApart a (observe s (.str .X64 r (.Offset .x1 off)))) :
    accessGranted (patch s a b) (.str .X64 r (.Offset .x1 off)) ∧
    (program base).evalInst (.str .X64 r (.Offset .x1 off)) (patch s a b) =
      patch ((program base).evalInst (.str .X64 r (.Offset .x1 off)) s) a b := by
  have writable : s.mem.canWrite (s.readReg64 .x1 + off) 8 = true := grant
  have writablePatch : (patch s a b).mem.canWrite ((patch s a b).readReg64 .x1 + off) 8 = true := by
    simpa [patch, Libp2p.VarintLength.ARM64.patchState, State.setMem, State.readReg64, Memory.canWrite,
      Libp2p.VarintLength.ARM64.write8_allPerm] using writable
  refine ⟨writablePatch, ?_⟩
  have separate (k : Fin 8) : a ≠ s.readReg64 .x1 + off + BitVec.ofNat 64 k.val :=
    (apart (.write64 (s.readReg64 .x1 + off)) rfl k).symm
  rw [store_effect _ _ _ _ writablePatch, store_effect _ _ _ _ writable]
  change ((s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x1 + off) (s.readReg64 r))).advancePC) = _
  rw [Libp2p.VarintLength.ARM64.write64_commute_patch _ _ _ _ _ separate]
  rfl

private theorem exec_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : DataApart a (observe s inst)) :
    accessGranted (patch s a b) inst ∧
    (program base).evalInst inst (patch s a b) = patch ((program base).evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have readable : s.mem.canRead (s.readReg64 .x0) 8 = true := by
      simpa [accessGranted, observe, evalAddrMode] using grant
    have separate (i : Fin 8) : s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a :=
      apart (.read64 (s.readReg64 .x0)) (by simp [observe, evalAddrMode]) i
    have readablePatch : (patch s a b).mem.canRead ((patch s a b).readReg64 .x0) 8 = true := by
      change (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true
      rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ separate]
      exact readable
    refine ⟨by simpa [accessGranted, observe, evalAddrMode] using readablePatch, ?_⟩
    have load_effect (s : State) (h : s.mem.canRead (s.readReg64 .x0) 8 = true) :
        (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s =
          (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC :=
      Libp2p.VarintLength.ARM64.load_effect base s h
    rw [load_effect _ readablePatch, load_effect _ readable]
    have same := Libp2p.VarintLength.ARM64.read64_patch s.mem (s.readReg64 .x0) a b separate
    change ((s.setMem (s.mem.write8 a b)).writeReg64 .x2 ((s.mem.write8 a b).read64 (s.readReg64 .x0))).advancePC = _
    rw [same]
    rfl
  · exact ⟨True.intro, rfl⟩
  · exact store_patch base s a 0 b .x3 grant apart
  · exact ⟨True.intro, rfl⟩
  · exact store_patch base s a 8 b .x2 grant apart
  · exact ⟨True.intro, rfl⟩
  · exact ⟨True.intro, rfl⟩

private theorem observe_patch (s : State) (a : BitVec 64) (b : BitVec 8) (i : Instr)
    (leaf : i ∈ instructions) : observe (patch s a b) i = observe s i := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retires_patch {base : BitVec 64} {s t : State} {events : List Event}
    (run : Retires (program base) s events t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ events, CodeApart a event) (data : ∀ event ∈ events, DataApart a event) :
    Retires (program base) (patch s a b) events (patch t a b) := by
  induction run with
  | done => exact .done _
  | @next s final i trace running fetched leaf grant tail ih =>
    have actual : (program base).fetchMem (patch s a b).mem (patch s a b).pc =
        (program base).fetchMem s.mem s.pc :=
      Libp2p.VarintLength.ARM64.fetch_patch base s a b (code (observe s i) (by simp))
    have ⟨allowed, commute⟩ := exec_patch base s a b i leaf grant (data (observe s i) (by simp))
    rw [← observe_patch s a b i leaf]
    exact .next running (actual.trans fetched) leaf allowed (commute.symm ▸
      ih (fun event member => code event (by simp [member])) (fun event member => data event (by simp [member])))

theorem retires_patches {base : BitVec 64} {s t : State} {events : List Event}
    (run : Retires (program base) s events t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ ev ∈ events, CodeApart w.1 ev)
    (data : ∀ w ∈ writes, ∀ ev ∈ events, DataApart w.1 ev) :
    Retires (program base) (applyWrites s writes) events (applyWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {base : BitVec 64} {s t : State} {events : List Event}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ ev ∈ events, CodeApart w.1 ev)
    (data : ∀ w ∈ writes, ∀ ev ∈ events, DataApart w.1 ev)
    (run : Interleaves (program base) (applyWrites s writes) events t) :
    Interleaves (program base) s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (code w (by simp)) (data w (by simp))
    apply ih
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])
    · exact run

theorem retires_schedule {base : BitVec 64} {s t : State} {events : List Event}
    (run : Retires (program base) s events t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ ev ∈ events, CodeApart w.1 ev)
    (data : ∀ w ∈ slots.flatten, ∀ ev ∈ events, DataApart w.1 ev) :
    Interleaves (program base) s events (applyWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first tail =>
        have tailNil : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => simp at size
        subst tail
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply peers_before first
        · intro w member ev impossible; cases impossible
        · intro w member ev impossible; cases impossible
        · exact .done _
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstCode : ∀ w ∈ first, ∀ e ∈ event :: rest, CodeApart w.1 e := by
        intro w member; apply code w; simp [member]
      have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, DataApart w.1 e := by
        intro w member; apply data w; simp [member]
      have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, CodeApart w.1 e := by
        intro w member e eMember; apply code w <;> simp [member, eMember]
      have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, DataApart w.1 e := by
        intro w member e eMember; apply data w <;> simp [member, eMember]
      have replay := retires_patches run first firstCode firstData
      cases replay with
      | next running fetched leaf grant restSteps =>
        have scheduled := ih restSteps later laterSize laterCode laterData
        have all := Interleaves.cpu running fetched leaf grant scheduled
        have combined := peers_before first firstCode firstData all
        simpa [List.flatten_cons, Libp2p.VarintLength.ARM64.applyStateWrites_append] using combined

end Libp2p.NoiseNonce.ARM64
