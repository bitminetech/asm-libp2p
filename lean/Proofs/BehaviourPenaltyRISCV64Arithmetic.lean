import Proofs.BehaviourPenaltyRISCV64RoundLeaf

noncomputable section
namespace Libp2p.BehaviourPenalty.RISCV64
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- The carry case shifts the padded sum by one and merges the lost bit. -/
def carryWord (n : Word) : Word := (n >>> (1 : Nat)) ||| (n &&& 1)

theorem add_path (s : ScalarState) (fuel : Nat) (add : s.read (.Regidx 7) = 0) :
    let n := s.read (.Regidx 6) + s.read (.Regidx 17)
    let carry := n >>> (56 : Nat) ≠ 0
    ∃ out path, runUntil 290 (fuel+9) 234 s = some (path,out) ∧ 332 ∉ path ∧
      out.read (.Regidx 6) = (if carry then carryWord n else n) ∧
      out.read (.Regidx 15) = (if carry then s.read (.Regidx 15) + 1 else s.read (.Regidx 15)) ∧
      out.read (.Regidx 28) = s.read (.Regidx 28) ∧ out.read (.Regidx 12) = s.read (.Regidx 12) := by
  dsimp only
  let n := s.read (.Regidx 6) + s.read (.Regidx 17)
  let carry := n >>> (56 : Nat)
  let s1 := s.write (.Regidx 6) n
  let s2 := s1.write (.Regidx 5) carry
  let s3 := s2.write (.Regidx 5) (n &&& 1)
  let s4 := s3.write (.Regidx 6) (n >>> (1 : Nat))
  let s5 := s4.write (.Regidx 6) (carryWord n)
  let s6 := s5.write (.Regidx 15) (s.read (.Regidx 15) + 1)
  let at234 := scalarSites[75]'(by decide +kernel)
  have fetch234 : siteAt 234 = some at234 := rfl
  have step234 : scalarStep at234 s = some (.offset (if s.read (.Regidx 7) != 0 then 264 else 238), s) := rfl
  let at238 := scalarSites[76]'(by decide +kernel)
  have fetch238 : siteAt 238 = some at238 := rfl
  have step238 : scalarStep at238 s = some (.offset 240, s1) := rfl
  let at240 := scalarSites[77]'(by decide +kernel)
  have fetch240 : siteAt 240 = some at240 := rfl
  have step240 : scalarStep at240 s1 = some (.offset 244, s2) := rfl
  let at244 := scalarSites[78]'(by decide +kernel)
  have fetch244 : siteAt 244 = some at244 := rfl
  have step244 : scalarStep at244 s2 = some (.offset (if carry == 0 then 290 else 248), s2) := rfl
  let at248 := scalarSites[79]'(by decide +kernel)
  have fetch248 : siteAt 248 = some at248 := rfl
  have step248 : scalarStep at248 s2 = some (.offset 252, s3) := rfl
  let at252 := scalarSites[80]'(by decide +kernel)
  have fetch252 : siteAt 252 = some at252 := rfl
  have step252 : scalarStep at252 s3 = some (.offset 256, s4) := rfl
  let at256 := scalarSites[81]'(by decide +kernel)
  have fetch256 : siteAt 256 = some at256 := rfl
  have step256 : scalarStep at256 s4 = some (.offset 260, s5) := rfl
  let at260 := scalarSites[82]'(by decide +kernel)
  have fetch260 : siteAt 260 = some at260 := rfl
  have step260 : scalarStep at260 s5 = some (.offset 262, s6) := rfl
  let at262 := scalarSites[83]'(by decide +kernel)
  have fetch262 : siteAt 262 = some at262 := rfl
  have step262 : scalarStep at262 s6 = some (.offset 290, s6) := rfl

  rw [if_neg (fun h => (bne_iff_ne.mp h) add)] at step234
  rw [runUntil_step (by decide) fetch234 step234, runUntil_step (by decide) fetch238 step238,
    runUntil_step (by decide) fetch240 step240]
  by_cases h : carry = 0
  · rw [if_pos (beq_iff_eq.mpr h)] at step244
    rw [runUntil_step (by decide) fetch244 step244, runUntil_done, if_neg (show ¬ carry ≠ 0 from fun hn => hn h), if_neg (show ¬ carry ≠ 0 from fun hn => hn h)]
    exact ⟨s2, [234,238,240,244], rfl, by decide, rfl, rfl, rfl, rfl⟩
  · rw [if_neg (fun hb => h (beq_iff_eq.mp hb))] at step244
    rw [runUntil_step (by decide) fetch244 step244, runUntil_step (by decide) fetch248 step248,
      runUntil_step (by decide) fetch252 step252, runUntil_step (by decide) fetch256 step256,
      runUntil_step (by decide) fetch260 step260, runUntil_step (by decide) fetch262 step262,
      runUntil_done, if_pos (show carry ≠ 0 from h), if_pos (show carry ≠ 0 from h)]
    exact ⟨s6, [234,238,240,244,248,252,256,260,262], rfl, by decide, rfl, rfl, rfl, rfl⟩

theorem subtract_path (s : ScalarState) (fuel : Nat) (sub : s.read (.Regidx 7) ≠ 0) :
    let n := s.read (.Regidx 6) - s.read (.Regidx 17)
    ∃ out path, runUntil (if n = 0 then 332 else 272) (fuel+5) 234 s = some (path,out) ∧
      332 ∉ path ∧ out.read (.Regidx 6) = n ∧
      out.read (.Regidx 15) = s.read (.Regidx 15) ∧ out.read (.Regidx 28) = s.read (.Regidx 28) ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ∧ (n = 0 → out.read (.Regidx 13) = 0) := by
  dsimp only
  let n := s.read (.Regidx 6) - s.read (.Regidx 17)
  let s1 := s.write (.Regidx 6) n
  let s2 := s1.write (.Regidx 13) 0
  let at234 := scalarSites[75]'(by decide +kernel)
  have fetch234 : siteAt 234 = some at234 := rfl
  have step234 : scalarStep at234 s = some (.offset (if s.read (.Regidx 7) != 0 then 264 else 238), s) := rfl
  let at264 := scalarSites[84]'(by decide +kernel)
  have fetch264 : siteAt 264 = some at264 := rfl
  have step264 : scalarStep at264 s = some (.offset 268, s1) := rfl
  let at268 := scalarSites[85]'(by decide +kernel)
  have fetch268 : siteAt 268 = some at268 := rfl
  have step268 : scalarStep at268 s1 = some (.offset (if n == 0 then 286 else 272), s1) := rfl
  let at286 := scalarSites[91]'(by decide +kernel)
  have fetch286 : siteAt 286 = some at286 := rfl
  have step286 : scalarStep at286 s1 = some (.offset 288, s2) := rfl
  let at288 := scalarSites[92]'(by decide +kernel)
  have fetch288 : siteAt 288 = some at288 := rfl
  have step288 : scalarStep at288 s2 = some (.offset 332, s2) := rfl

  rw [if_pos (bne_iff_ne.mpr sub)] at step234
  by_cases h : n = 0
  · rw [if_pos h]
    rw [if_pos (beq_iff_eq.mpr h)] at step268
    rw [runUntil_step (by decide) fetch234 step234, runUntil_step (by decide) fetch264 step264,
      runUntil_step (by decide) fetch268 step268, runUntil_step (by decide) fetch286 step286,
      runUntil_step (by decide) fetch288 step288, runUntil_done]
    exact ⟨s2, [234,264,268,286,288], rfl, by decide, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [if_neg h]
    rw [if_neg (fun hb => h (beq_iff_eq.mp hb))] at step268
    rw [runUntil_step (by decide) fetch234 step234, runUntil_step (by decide) fetch264 step264,
      runUntil_step (by decide) fetch268 step268, runUntil_done]
    exact ⟨s1, [234,264,268], rfl, by decide, rfl, rfl, rfl, rfl, fun hz => False.elim (h hz)⟩

end Libp2p.BehaviourPenalty.RISCV64
#print axioms Libp2p.BehaviourPenalty.RISCV64.add_path
#print axioms Libp2p.BehaviourPenalty.RISCV64.subtract_path
