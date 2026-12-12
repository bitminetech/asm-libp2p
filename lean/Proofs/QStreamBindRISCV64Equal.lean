import Requirements.QStreamBindRISCV64Equal
import Proofs.QStreamBindRISCV64
import Proofs.QStreamBindRISCV64Interleavings

namespace Libp2p.QStreamBind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord applyPeerWrites view_patch_peer patchWord_byte)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private theorem return_pc {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem deterministic {base stop : Address} {s t : Machine} {trace : List Observation}
    (a : FirstReturn base stop s trace t) {u : Machine} {other : List Observation}
    (b : FirstReturn base stop s other u) : u = t ∧ other = trace := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      obtain ⟨ret, obs⟩ := ih tail'
      refine ⟨ret, ?_⟩
      rw [obs]
      have offsetPC := Option.some.inj (pc.symm.trans ‹_ = some (base + BitVec.ofNat 64 alternate.offset)›)
      have sameWord := congrArg (fun x => x - base) offsetPC
      dsimp only at sameWord
      rw [BitVec.add_comm base, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at sameWord
      have sameOffset := congrArg BitVec.toNat sameWord
      have first := (site_bounds member).1
      have second := (site_bounds ‹alternate ∈ sites›).1
      have boundFirst : site.offset < 2 ^ 64 := by
        change site.offset + 4 ≤ 60 at first
        omega
      have boundSecond : alternate.offset < 2 ^ 64 := by
        change alternate.offset + 4 ≤ 60 at second
        omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundFirst, Nat.mod_eq_of_lt boundSecond] at sameOffset
      simp only [observe, sameOffset, sameEncoding]
private theorem outside_memory (c : Call) (p : Placement) (s : Machine) (a : Address)
    (outside : ¬ ByteWritten c p a) : (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have handle : ∀ i < 8, a ≠ p.physical c.handleAddress + BitVec.ofNat 64 i :=
    fun i bound hit => outside (.inl ⟨i, bound, hit⟩)
  unfold resultState
  split
  · rename_i within
    rw [patchU32_outside _ _ _ _ (fun i bound hit => outside (.inr ⟨within, i, bound, hit⟩))]
    exact patchWord_outside _ _ _ _ handle
  · exact patchWord_outside _ _ _ _ handle

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem data_access (c : Call) {event : Observation} (member : event ∈ callTrace c)
    {direction : Bool} {address : Address} {size : Nat}
    (known : event.data = some (direction, address, size)) :
    (direction = false ∧ Readable c address size) ∨ Writable c direction address size := by
  have within : ∀ i ∈ path c, i.val = 18 → c.binding.key < c.binding.geometry.count := by
    intro i member atMap
    apply Classical.byContradiction
    intro outside
    have disabled : c.binding.writesMap = false := by simp [Binding.writesMap, outside]
    have impossible : 18 ∈ ((path c).map Fin.val) := atMap ▸ List.mem_map_of_mem member
    rw [path, disabled] at impossible
    change 18 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 19, 20] : List Nat) at impossible
    exact (by decide : 18 ∉ ([0, 1, 2, 3, 4, 5, 6, 7, 19, 20] : List Nat)) impossible
  obtain ⟨site, present, rfl⟩ := List.mem_map.mp member
  have kind : (match site.val with
    | 0 => some (false, c.input, 8)
    | 1 => some (false, c.input + 8#64, 8)
    | 3 => some (true, c.handleAddress, 8)
    | 6 => some (false, c.countAddress, 8)
    | 8 => some (false, c.startAddress, 8)
    | 14 => some (false, c.mapFieldAddress, 8)
    | 18 => some (true, c.mapAddress, 4)
    | _ => none) = some (direction, address, size) := known
  split at kind
  all_goals clear known
  all_goals cases kind
  all_goals first
    | exact .inl ⟨rfl, rfl, .inl rfl⟩
    | exact .inl ⟨rfl, rfl, .inr (.inl rfl)⟩
    | exact .inl ⟨rfl, rfl, .inr (.inr (.inl rfl))⟩
    | exact .inl ⟨rfl, rfl, .inr (.inr (.inr (.inl rfl)))⟩
    | exact .inl ⟨rfl, rfl, .inr (.inr (.inr (.inr rfl)))⟩
    | exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | exact .inr ⟨rfl, .inr ⟨within site present (by assumption), rfl, rfl⟩⟩
    | contradiction

private theorem public_events (c d : Call)
    (base : c.base = d.base) (state : c.state = d.state) (input : c.input = d.input)
    (start : c.binding.geometry.start = d.binding.geometry.start)
    (count : c.binding.geometry.count = d.binding.geometry.count)
    (mapping : c.binding.map = d.binding.map) (slot : c.binding.index = d.binding.index)
    (key : c.binding.key = d.binding.key) :
    callTrace c = callTrace d := by
  have branch : c.binding.writesMap = d.binding.writesMap := by
    unfold Binding.writesMap
    simp only [count, key]
  have stateWord : c.handleAddress = d.handleAddress := by
    unfold Call.handleAddress handleOffset
    simp only [state, slot, start]
  have mapWord : c.mapAddress = d.mapAddress := by
    unfold Call.mapAddress mapOffset
    change c.state + BitVec.ofNat 64 (c.binding.map + c.binding.key * 4) =
      d.state + BitVec.ofNat 64 (d.binding.map + d.binding.key * 4)
    rw [state, mapping, key]
  have equalPath : path c = path d := by simp only [path, branch]
  unfold callTrace
  rw [equalPath]
  apply List.map_congr_left
  intro i _
  unfold expectedEvent Call.countAddress Call.startAddress Call.mapFieldAddress
  simp only [base, state, input, stateWord, mapWord]

private theorem trace_length (c : Call) :
    (callTrace c).length = if c.binding.writesMap then 21 else 10 := by
  cases h : c.binding.writesMap <;> simp [callTrace, path, h]

theorem equal : Equal requirements := by
  have execution (c p s) (entry : Entry c p s) := closed_refinement entry.boundary entry.loaded entry.pc entry.link
  constructor
  · intro c p s entry
    obtain ⟨f, run, _, status, mem⟩ := execution c p s entry
    exact ⟨f, run.serial, mem, status⟩
  · intro c p s entry
    obtain ⟨f, run, stable, _, _⟩ := execution c p s entry
    exact ⟨f, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro c p s entry
    obtain ⟨f, run, stable, _, mem⟩ := execution c p s entry
    refine ⟨f, run.serial, stable.2, ?_, ?_⟩
    · intro a outside
      rw [mem]
      exact outside_memory c p s a outside
    · intro event observed direction address size access
      exact data_access c observed access
  · intro c p s entry
    obtain ⟨f, run, _, _, _⟩ := execution c p s entry
    exact ⟨f, run.serial, return_pc run.serial, fun _ _ => deterministic run.serial⟩
  · intro c p s entry slots length allowed
    obtain ⟨f, run, _, status, mem⟩ := execution c p s entry
    exact ⟨f, run.serial, mem, status, run.schedule slots length allowed⟩
  · intro c d p q s t u v base state input start count mapping slot key
    obtain ⟨f, lr, _, _, _⟩ := execution c p s u
    obtain ⟨g, rr, _, _, _⟩ := execution d q t v
    exact ⟨f, g, lr.serial, rr.serial, public_events c d base state input start count mapping slot key⟩
  · intro c p s entry
    obtain ⟨f, run, stable, status, mem⟩ := execution c p s entry
    exact ⟨f, run.serial, mem, status, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro c p s entry
    obtain ⟨f, run, _, _, _⟩ := execution c p s entry
    exact ⟨f, run.serial, trace_length c⟩
  · intro c p s entry
    obtain ⟨f, run, stable, _, _⟩ := execution c p s entry
    exact ⟨f, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

end Libp2p.QStreamBind.RISCV64
