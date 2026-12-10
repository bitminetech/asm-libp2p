import Models.MplexHeaderRISCV64
import Equal.VarintPutRISCV64

noncomputable section

namespace Libp2p.MplexHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.VarintLength.RISCV64 (Encoding Site Machine DecodeProfile)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem zca_enabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := profile.compressed

private theorem landing_pads_disabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := profile.noLandingPads

/-- Scalar relative jumps follow the sign-extended immediate from the current PC. -/
private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem decoded_at (m : Machine) (profile : DecodeProfile m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m :=
  decoded_with_extensions m (zca_enabled m profile) (landing_pads_disabled m profile) member

theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem linked_site {site : Site} (member : site ∈ sites) :
    (image.drop site.offset).take site.encoding.width = site.encoding.bytes := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

namespace Writer
open Libp2p.VarintPut.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem deterministic {base stop : Address} {s t u : VarintPut.RISCV64.Machine}
    {sites : List Libp2p.VarintPut.RISCV64.Site}
    (a : FirstReturn base stop s sites t) (b : FirstReturn base stop s sites u) : t = u := by
  induction a generalizing u with
  | done _ _ =>
    cases b
    rfl
  | next site beforeReturn listed pc fetched decoded retired run ih =>
    cases b with
    | next _ _ _ _ _ _ retired' rest =>
      have agree := EStateM.Result.ok.inj (retired.symm.trans retired')
      have state := agree.2
      subst_vars
      exact ih rest

theorem call (p : Placement) (s : VarintPut.RISCV64.Machine) (base input out target : Address)
    (inputs : List Region) (output : Region) (entry : Entry p s base input out target inputs output) :
    ∃ final, Run p s final base input out target ∧ outputBytes p s final input out ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧
      final.regs.get? .x10 = some 0#64 ∧ (trace p s input).length ≤ 67 := by
  obtain ⟨mem, run, frame, bytes⟩ := equal.memorySafety p s base input out target inputs output entry
  obtain ⟨abi, abiRun, ret, zero, _⟩ := equal.abi p s base input out target inputs output entry
  obtain ⟨_, _, bound, _⟩ := equal.termination p s base input out target inputs output entry
  have agree := deterministic abiRun run
  subst abi
  exact ⟨mem, run, bytes, frame, ret, zero, bound⟩

end Writer
end Libp2p.MplexHeader.RISCV64
