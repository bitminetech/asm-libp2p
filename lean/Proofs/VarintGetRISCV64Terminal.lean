import Proofs.VarintGetRISCV64Loop

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem truncate_path {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (ctx : Context p initial s base) (pc : atPC base 26 s)
    (out : s.regs.get? .x12 = some output) (ret : s.regs.get? .x1 = some stop) :
    ∃ events final, Path p base stop s final events ∧ Finish final base output stop (0, 0) ∧
      events.length = 2 ∧ accesses events = [] ∧ fetches events = fetchTrace base [26, 27] := by
  let t := registerStep base 26 s .x15 0
  have first := register_path boundary ctx.stable ctx.image 26 .x15 0 rfl pc (retire26 base s pc)
  have middle : Context p initial t base := ctx.after first
  have pcT : atPC base 27 t := packed_pc base 26 27 s .x15 0 (by decide +kernel)
  let final := registerStep base 27 t .x13 0
  have second := register_path boundary middle.stable middle.image 27 .x13 0 rfl pcT (retire27 base t pcT)
  refine ⟨_, final, first.append second, ⟨packed_pc base 27 28 t .x13 0 (by decide +kernel),
    ?_, ?_, ?_, register_read _ _ _ _ _ (by decide)⟩, rfl, rfl, rfl⟩
  · dsimp only [final, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact out
  · dsimp only [final, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact ret
  · dsimp only [final, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]

theorem malformed_path {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (ctx : Context p initial s base) (pc : atPC base 23 s)
    (out : s.regs.get? .x12 = some output) (ret : s.regs.get? .x1 = some stop) :
    ∃ events final, Path p base stop s final events ∧ Finish final base output stop (0, -1) ∧
      events.length = 3 ∧ accesses events = [] ∧ fetches events = fetchTrace base [23, 24, 25] := by
  let t := registerStep base 23 s .x15 0
  have first := register_path boundary ctx.stable ctx.image 23 .x15 0 rfl pc (retire23 base s pc)
  have middle : Context p initial t base := ctx.after first
  have pcT : atPC base 24 t := packed_pc base 23 24 s .x15 0 (by decide +kernel)
  let u := registerStep base 24 t .x13 (-1)
  have second := register_path boundary middle.stable middle.image 24 .x13 (-1) rfl pcT (retire24 base t pcT)
  have ctxU : Context p initial u base := middle.after second
  have pcU : atPC base 25 u := packed_pc base 24 25 t .x13 (-1) (by decide +kernel)
  have jump := branch_path boundary ctxU.stable ctxU.image 25 (sitePC base 28) pcU
    (retire25 base u pcU (boundary.profile _ (ctxU.stable.prepare base 25)).1 (jump_aligned boundary 28))
  refine ⟨_, _, first.append (second.append jump), ⟨branchPC base 25 28 u, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · rw [branch_other _ _ _ _ _ (by decide) (by decide)]
    dsimp only [u, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact out
  · rw [branch_other _ _ _ _ _ (by decide) (by decide)]
    dsimp only [u, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact ret
  · rw [branch_other _ _ _ _ _ (by decide) (by decide)]
    dsimp only [u, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans (register_read _ _ _ _ _ (by decide))

private theorem zero_bit (b : BitVec 8) : (b.zeroExtend 64 = 0) ↔ b = 0 := by
  decide +revert +kernel

private theorem tenth_mask (b : BitVec 8) : (b.zeroExtend 64 &&& 254 = 128) ↔ b = 128 ∨ b = 129 := by
  decide +revert +kernel

private theorem eighth_eq (b a : UInt8) : b.toBitVec = a.toBitVec ↔ b = a :=
  ⟨congrArg UInt8.ofBitVec, congrArg UInt8.toBitVec⟩

def tenthSites (remaining : Nat) (byte : UInt8) : List Index :=
  if byte = 0 then [18]
  else if byte = 128 ∨ byte = 129 then
    [18, 19, 20, 21, 22] ++ if remaining = 1 then [26, 27] else [23, 24, 25]
  else [18, 19, 20, 21, 23, 24, 25]

set_option maxHeartbeats 500000 in
theorem tenth_path {p : Placement} {initial s : Machine} {base source extent output stop : Address} {len : Nat}
    (boundary : Boundary p initial base source extent output stop len) (ctx : Context p initial s base)
    (pc : atPC base 18 s) (byte : UInt8) (acc original : Address) (remaining : Nat)
    (byteIn : s.regs.get? .x5 = some (byte.toBitVec.zeroExtend 64)) (value : s.regs.get? .x15 = some acc)
    (count : s.regs.get? .x13 = some 10) (ten : s.regs.get? .x16 = some 10)
    (origin : s.regs.get? .x17 = some original) (exactLen : original = 10 ↔ remaining = 1)
    (out : s.regs.get? .x12 = some output) (ret : s.regs.get? .x1 = some stop) (rest : List UInt8) :
    ∃ events final, Path p base stop s final events ∧
      Finish final base output stop (stagedLoop 0 9 acc remaining (byte :: rest)) ∧
        events.length ≤ 9 ∧ accesses events = [] ∧ fetches events = fetchTrace base (tenthSites remaining byte) := by
  have branch := retire18 base s _ byteIn pc
    (boundary.profile _ (ctx.stable.prepare base 18)).1 (jump_aligned boundary 28)
  have nz : (byte.toBitVec.zeroExtend 64 = 0) ↔ byte = 0 := (zero_bit _).trans (eighth_eq byte 0)
  by_cases zero : byte = 0
  · have tail := branch_path boundary ctx.stable ctx.image 18 (sitePC base 28) pc
      (by simpa only [if_pos (nz.mpr zero)] using branch)
    refine ⟨_, _, tail, ?_, by simp, rfl, by simp [tenthSites, zero]; rfl⟩
    simp only [stagedLoop, if_pos zero]
    exact ⟨branchPC base 18 28 s, (branch_other _ _ _ _ _ (by decide) (by decide)).trans out,
      (branch_other _ _ _ _ _ (by decide) (by decide)).trans ret,
      (branch_other _ _ _ _ _ (by decide) (by decide)).trans value,
      (branch_other _ _ _ _ _ (by decide) (by decide)).trans count⟩
  · let t := retireNext base 18 s
    have first := next_path boundary ctx.stable ctx.image 18 pc
      (by simpa only [if_neg (fun h => zero (nz.mp h))] using branch)
    have ctxT : Context p initial t base := ctx.after first
    have pcT : atPC base 19 t := nextPC base 18 19 s (sequential_next base 18 19 (by decide +kernel))
    have byteT := (next_other base 18 s .x5 (by decide) (by decide)).trans byteIn
    let masked := byte.toBitVec.zeroExtend 64 &&& 254
    let u := registerStep base 19 t .x5 masked
    have mask := register_path boundary ctxT.stable ctxT.image 19 .x5 masked rfl pcT (retire19 base t _ byteT pcT)
    have ctxU : Context p initial u base := ctxT.after mask
    have pcU : atPC base 20 u := packed_pc base 19 20 t .x5 masked (by decide +kernel)
    let v := registerStep base 20 u .x6 128
    have cmp := register_path boundary ctxU.stable ctxU.image 20 .x6 128 rfl pcU (retire20 base u pcU)
    have ctxV : Context p initial v base := ctxU.after cmp
    have pcV : atPC base 21 v := packed_pc base 20 21 u .x6 128 (by decide +kernel)
    have maskedV : v.regs.get? .x5 = some masked :=
      (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (register_read _ _ _ _ _ (by decide))
    have kV : v.regs.get? .x6 = some 128 := register_read _ _ _ _ _ (by decide)
    have maskBranch := retire21 base v _ _ maskedV kV pcV
      (boundary.profile _ (ctxV.stable.prepare base 21)).1 (jump_aligned boundary 23)
    have continuation : masked = 128 ↔ byte = 128 ∨ byte = 129 :=
      (tenth_mask _).trans (or_congr (eighth_eq byte 128) (eighth_eq byte 129))
    have keptV : ∀ r, DataReg r → r ≠ .x5 → r ≠ .x6 → v.regs.get? r = s.regs.get? r := by
      intro r hr five six
      dsimp only [v, u, t]
      rw [register_other _ _ _ _ _ _ six hr.1 hr.2, register_other _ _ _ _ _ _ five hr.1 hr.2,
        next_other _ _ _ _ hr.1 hr.2]
    have pre := first.append (mask.append cmp)
    by_cases kind : byte = 128 ∨ byte = 129
    · let w := retireNext base 21 v
      have skipBad := next_path boundary ctxV.stable ctxV.image 21 pcV
        (by simpa only [not_not_intro (continuation.mpr kind), if_false] using maskBranch)
      have ctxW : Context p initial w base := ctxV.after skipBad
      have pcW : atPC base 22 w := nextPC base 21 22 v (sequential_next base 21 22 (by decide +kernel))
      have keptW : ∀ r, DataReg r → r ≠ .x5 → r ≠ .x6 → w.regs.get? r = s.regs.get? r :=
        fun r hr five six => (next_other _ _ _ _ hr.1 hr.2).trans (keptV r hr five six)
      have originW := (keptW .x17 ⟨by decide, by decide⟩ (by decide) (by decide)).trans origin
      have tenW := (keptW .x16 ⟨by decide, by decide⟩ (by decide) (by decide)).trans ten
      have cmpExtent := retire22 base w _ _ originW tenW pcW
        (boundary.profile _ (ctxW.stable.prepare base 22)).1 (jump_aligned boundary 26)
      by_cases only : remaining = 1
      · let q := branchStep base 22 w (sitePC base 26)
        have jump := branch_path boundary ctxW.stable ctxW.image 22 (sitePC base 26) pcW
          (by simpa only [if_pos (exactLen.mpr only)] using cmpExtent)
        have outQ : q.regs.get? .x12 = some output :=
          (branch_other _ _ _ _ _ (by decide) (by decide)).trans
            ((keptW .x12 ⟨by decide, by decide⟩ (by decide) (by decide)).trans out)
        have retQ : q.regs.get? .x1 = some stop :=
          (branch_other _ _ _ _ _ (by decide) (by decide)).trans
            ((keptW .x1 ⟨by decide, by decide⟩ (by decide) (by decide)).trans ret)
        obtain ⟨tail, final, path, finish, length, trace, code⟩ :=
          truncate_path boundary (ctxW.after jump) (branchPC base 22 26 w) outQ retQ
        have finish' : Finish final base output stop (stagedLoop 0 9 acc remaining (byte :: rest)) := by
          simpa only [stagedLoop, zero, if_false, kind, only, and_self, if_true] using finish
        refine ⟨_, final, (pre.append (skipBad.append jump)).append path, finish', ?_, ?_, ?_⟩
        · simp [length]
        · rw [accesses_append, trace]
          rfl
        · rw [fetches_append, code, tenthSites, if_neg zero, if_pos kind, if_pos only, fetchTrace_append]
          rfl
      · let q := retireNext base 22 w
        have jump := next_path boundary ctxW.stable ctxW.image 22 pcW
          (by simpa only [if_neg (fun h => only (exactLen.mp h))] using cmpExtent)
        have outQ : q.regs.get? .x12 = some output :=
          (next_other _ _ _ _ (by decide) (by decide)).trans
            ((keptW .x12 ⟨by decide, by decide⟩ (by decide) (by decide)).trans out)
        have retQ : q.regs.get? .x1 = some stop :=
          (next_other _ _ _ _ (by decide) (by decide)).trans
            ((keptW .x1 ⟨by decide, by decide⟩ (by decide) (by decide)).trans ret)
        obtain ⟨tail, final, path, finish, length, trace, code⟩ := malformed_path boundary (ctxW.after jump)
          (nextPC base 22 23 w (sequential_next base 22 23 (by decide +kernel))) outQ retQ
        have finish' : Finish final base output stop (stagedLoop 0 9 acc remaining (byte :: rest)) := by
          simpa only [stagedLoop, zero, if_false, kind, only, and_false] using finish
        refine ⟨_, final, (pre.append (skipBad.append jump)).append path, finish', ?_, ?_, ?_⟩
        · simp [length]
        · rw [accesses_append, trace]
          rfl
        · rw [fetches_append, code, tenthSites, if_neg zero, if_pos kind, if_neg only, fetchTrace_append]
          rfl
    · let w := branchStep base 21 v (sitePC base 23)
      have jump := branch_path boundary ctxV.stable ctxV.image 21 (sitePC base 23) pcV
        (by simpa only [if_pos (fun h => kind (continuation.mp h))] using maskBranch)
      have outW : w.regs.get? .x12 = some output :=
        (branch_other _ _ _ _ _ (by decide) (by decide)).trans
          ((keptV .x12 ⟨by decide, by decide⟩ (by decide) (by decide)).trans out)
      have retW : w.regs.get? .x1 = some stop :=
        (branch_other _ _ _ _ _ (by decide) (by decide)).trans
          ((keptV .x1 ⟨by decide, by decide⟩ (by decide) (by decide)).trans ret)
      obtain ⟨tail, final, path, finish, length, trace, code⟩ :=
        malformed_path boundary (ctxV.after jump) (branchPC base 21 23 v) outW retW
      have finish' : Finish final base output stop (stagedLoop 0 9 acc remaining (byte :: rest)) := by
        simpa only [stagedLoop, zero, if_false, kind, false_and] using finish
      refine ⟨_, final, (pre.append jump).append path, finish', ?_, ?_, ?_⟩
      · simp [length]
      · rw [accesses_append, trace]
        rfl
      · rw [fetches_append, code, tenthSites, if_neg zero, if_neg kind]
        rfl

end Libp2p.VarintGet.RISCV64
