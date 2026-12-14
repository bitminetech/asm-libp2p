import Proofs.PromiseDropPeerARM64Path

namespace Libp2p.PromiseDropPeer.ARM64
open Arm64

theorem capacitySeparation (cursor : Word) : RowsApart cursor capacity := by
  intro left right ordered bound j k equality
  have offsets : BitVec.ofNat 64 (right * recordBytes + j.val) =
      BitVec.ofNat 64 (left * recordBytes + k.val) := by
    simp only [record, BitVec.add_assoc, ← BitVec.ofNat_add] at equality
    have rotation (x : Word) : cursor + x - cursor = x := by
      rw [BitVec.add_comm cursor, BitVec.add_sub_cancel]
    simpa only [rotation] using congrArg (fun x : Word => x - cursor) equality
  have offsetBound : right * recordBytes + j.val < 2^64 := by
    have hj := j.isLt
    unfold recordBytes capacity at *
    omega
  have leftBound : left * recordBytes + k.val < 2^64 := by
    have hk := k.isLt
    unfold recordBytes capacity at *
    omega
  have equalNaturals := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt leftBound] at equalNaturals
  have apart := separated_fields ordered
  have hk := k.isLt
  unfold recordBytes peerBytes at *
  omega

theorem execute (base : Word) (s : State) (extent offset : Nat)
    (_geometry : Geometry (s.readReg64 .x0) (s.readReg64 .x1) extent offset)
    (pc : s.pc = base) (live : s.status = .Running) (image : HasImage base s.mem)
    (query : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (header : s.mem.canRead (s.readReg64 .x0 + 1440) 8 = true)
    (storedOffset : s.mem.read64 (s.readReg64 .x0 + 1440) = BitVec.ofNat 64 offset)
    (grant : ScanGrant base (s.readReg64 .x0 + BitVec.ofNat 64 offset) capacity s.mem) :
    let table := s.readReg64 .x0 + BitVec.ofNat 64 offset
    let peer := s.mem.read64 (s.readReg64 .x1)
    let events := entryTrace base (s.readReg64 .x0) (s.readReg64 .x1) ++
      scanTrace s.mem base peer table capacity
    ∃ final, ObservedRun base s events final ∧ final.pc = s.readReg64 .lr ∧
      final.readReg64 .x0 = status ∧ final.mem = sweep s.mem peer table capacity s.mem ∧
      events.length ≤ 8 * capacity + 8 ∧
      ∃ path, Located base s path ∧ observePath s path = events ∧ roll s path = final := by
  let front := [0,1,2,3,4]
  let t := roll s front
  obtain ⟨here, atPC, running, mem, cursor, count, sentinel, key, link, trace⟩ :=
    enter base s pc live image query header
  change t.mem = _ at mem
  change t.readReg64 .x1 = _ at cursor
  change t.readReg64 .x5 = _ at key
  rw [storedOffset] at cursor
  have timage : HasImage base t.mem := by rwa [mem]
  have tgrant : ScanGrant base (t.readReg64 .x1) capacity t.mem := by
    rwa [mem, cursor]
  have same : RowsSame s.mem t.mem (t.readReg64 .x1) capacity := by
    rw [mem]
    intro row bound
    rfl
  obtain ⟨path, located, returnPC, out, scan, final, bound⟩ :=
    scan_complete base s.mem t capacity atPC running timage count (by decide) sentinel
      tgrant (capacitySeparation _) same
  have full := Located.append here located
  have events : observePath s (front ++ path) =
      entryTrace base (s.readReg64 .x0) (s.readReg64 .x1) ++
        scanTrace s.mem base (s.mem.read64 (s.readReg64 .x1))
          (s.readReg64 .x0 + BitVec.ofNat 64 offset) capacity := by
    rw [observe_append, trace]
    change observePath t path = _ at scan
    rw [scan, cursor, key]
  have fullRun := full.observed
  rw [events, roll_append] at fullRun
  refine ⟨roll t path, fullRun, returnPC.trans link, out, ?_, ?_, front ++ path, full, events, roll_append _ _ _⟩
  · rw [final, key, cursor, mem]
  · rw [← events]
    have eq : ∀ (s : State) (path : List Nat), (observePath s path).length = path.length := by
      intro st p
      induction p generalizing st with
      | nil => rfl
      | cons i rest ih => simp only [observePath, List.length_cons, ih]
    rw [eq, List.length_append]
    change 5 + path.length ≤ 8 * capacity + 8
    omega

end Libp2p.PromiseDropPeer.ARM64
