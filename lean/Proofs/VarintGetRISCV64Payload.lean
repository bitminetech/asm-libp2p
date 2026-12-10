import Proofs.VarintGetRISCV64Loop

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure PayloadResult (base : Address) (s t : Machine) (byte : UInt8) (index : Nat)
    (acc : Address) : Prop where
  pc : atPC base (if byte.toNat < 128 then 28 else 6) t
  acc : t.regs.get? .x15 = some (addGroup byte index acc)
  shift : t.regs.get? .x14 = some (BitVec.ofNat 64 (7 * (index + 1)))
  unchanged : ∀ r : Register, DataReg r → r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
    t.regs.get? r = s.regs.get? r

private theorem high_clear (byte : BitVec 8) :
    (byte.zeroExtend 64 &&& 128 = 0) ↔ byte.toNat < 128 := by
  decide +revert +kernel

private theorem shift_fits (index : Nat) (fit : index < 9) :
    (BitVec.ofNat 64 (7 * index)).toNat % 64 = 7 * index := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 7 * index < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 7 * index < 64)]

def payloadSites (byte : UInt8) : List Index :=
  if byte.toNat < 128 then [11, 12, 13, 14, 15, 16, 17] else [11, 12, 13, 14, 15, 16]

theorem payload_group {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (ctx : Context p initial s base) (pc : atPC base 11 s) (byte : UInt8) (index : Nat)
    (acc : Address) (fit : index < 9) (byteIn : s.regs.get? .x5 = some (byte.toBitVec.zeroExtend 64))
    (shiftIn : s.regs.get? .x14 = some (BitVec.ofNat 64 (7 * index))) (accIn : s.regs.get? .x15 = some acc) :
    ∃ events final, Path p base stop s final events ∧ PayloadResult base s final byte index acc ∧
      events.length ≤ 7 ∧ accesses events = [] ∧ fetches events = fetchTrace base (payloadSites byte) := by
  let lo := lowGroup byte
  let t := registerStep base 11 s .x6 lo
  have mask := register_path boundary ctx.stable ctx.image 11 .x6 lo rfl pc
    (retire11 base s _ byteIn pc)
  have ctxT : Context p initial t base := ctx.after mask
  have pcT : atPC base 12 t := packed_pc base 11 12 s .x6 lo (by decide +kernel)
  have lowT : t.regs.get? .x6 = some lo := register_read _ _ _ _ _ (by decide)
  have shiftT : t.regs.get? .x14 = some (BitVec.ofNat 64 (7 * index)) :=
    (register_other base 11 s .x6 .x14 lo (by decide) (by decide) (by decide)).trans shiftIn
  let lifted := lo <<< (7 * index)
  let u := registerStep base 12 t .x6 lifted
  have shiftRet := retire12 base t _ _ lowT shiftT pcT
  rw [shift_fits index fit] at shiftRet
  have shift := register_path boundary ctxT.stable ctxT.image 12 .x6 lifted rfl pcT shiftRet
  have ctxU : Context p initial u base := ctxT.after shift
  have pcU : atPC base 13 u := packed_pc base 12 13 t .x6 lifted (by decide +kernel)
  have lowU : u.regs.get? .x6 = some lifted := register_read _ _ _ _ _ (by decide)
  have accU : u.regs.get? .x15 = some acc := by
    dsimp only [u, t]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact accIn
  let nextAcc := addGroup byte index acc
  let v := registerStep base 13 u .x15 nextAcc
  have add := register_path boundary ctxU.stable ctxU.image 13 .x15 nextAcc rfl pcU
    (retire13 base u acc lifted accU lowU pcU)
  have ctxV : Context p initial v base := ctxU.after add
  have pcV : atPC base 14 v := packed_pc base 13 14 u .x15 nextAcc (by decide +kernel)
  have shiftV : v.regs.get? .x14 = some (BitVec.ofNat 64 (7 * index)) := by
    dsimp only [v, u]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact shiftT
  let amount := BitVec.ofNat 64 (7 * (index + 1))
  have incRet := retire14 base v _ shiftV pcV
  have incAmount : BitVec.ofNat 64 (7 * index) + 7 = amount := by
    change BitVec.ofNat 64 (7 * index) + BitVec.ofNat 64 7 = _
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [incAmount] at incRet
  let w := registerStep base 14 v .x14 amount
  have inc := register_path boundary ctxV.stable ctxV.image 14 .x14 amount rfl pcV incRet
  have ctxW : Context p initial w base := ctxV.after inc
  have pcW : atPC base 15 w := packed_pc base 14 15 v .x14 amount (by decide +kernel)
  have byteW : w.regs.get? .x5 = some (byte.toBitVec.zeroExtend 64) := by
    dsimp only [w, v, u, t]
    repeat rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact byteIn
  let high := byte.toBitVec.zeroExtend 64 &&& 128
  let z := registerStep base 15 w .x5 high
  have test := register_path boundary ctxW.stable ctxW.image 15 .x5 high rfl pcW
    (retire15 base w _ byteW pcW)
  have ctxZ : Context p initial z base := ctxW.after test
  have pcZ : atPC base 16 z := packed_pc base 15 16 w .x5 high (by decide +kernel)
  have highZ : z.regs.get? .x5 = some high := register_read _ _ _ _ _ (by decide)
  have accZ : z.regs.get? .x15 = some nextAcc := by
    dsimp only [z, w, v]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  have shiftZ : z.regs.get? .x14 = some amount := by
    dsimp only [z, w]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  have others : ∀ r, DataReg r → r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
      z.regs.get? r = s.regs.get? r := by
    intro r hr five six fourteen fifteen
    dsimp only [z, w, v, u, t]
    rw [register_other _ _ _ _ _ _ five hr.1 hr.2, register_other _ _ _ _ _ _ fourteen hr.1 hr.2,
      register_other _ _ _ _ _ _ fifteen hr.1 hr.2, register_other _ _ _ _ _ _ six hr.1 hr.2,
      register_other _ _ _ _ _ _ six hr.1 hr.2]
  have prefixPath := mask.append (shift.append (add.append (inc.append test)))
  have jump := retire16 base z high highZ pcZ
    (boundary.profile _ (ctxZ.stable.prepare base 16)).1 (jump_aligned boundary 6)
  have low : high = 0 ↔ byte.toNat < 128 := (high_clear byte.toBitVec).trans (by rw [UInt8.toNat_toBitVec])
  by_cases done : byte.toNat < 128
  · have step := next_path boundary ctxZ.stable ctxZ.image 16 pcZ
      (by simpa only [not_not_intro (low.mpr done), if_false] using jump)
    let n := retireNext base 16 z
    have nCtx := ctxZ.after step
    have nPC : atPC base 17 n := nextPC base 16 17 z (sequential_next base 16 17 (by decide +kernel))
    have jumpOut := branch_path boundary nCtx.stable nCtx.image 17 (sitePC base 28) nPC
      (retire17 base n nPC (boundary.profile _ (nCtx.stable.prepare base 17)).1 (jump_aligned boundary 28))
    refine ⟨_, _, prefixPath.append (step.append jumpOut), ⟨?_, ?_, ?_, ?_⟩, by simp, rfl, ?_⟩
    · rw [if_pos done]
      exact branchPC base 17 28 n
    · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
        ((next_other _ _ _ _ (by decide) (by decide)).trans accZ)
    · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
        ((next_other _ _ _ _ (by decide) (by decide)).trans shiftZ)
    · intro r hr a b c d
      exact (branch_other _ _ _ _ _ hr.1 hr.2).trans
        ((next_other _ _ _ _ hr.1 hr.2).trans (others r hr a b c d))
    · rw [payloadSites, if_pos done]
      rfl
  · have step := branch_path boundary ctxZ.stable ctxZ.image 16 (sitePC base 6) pcZ
      (by simpa only [if_pos (fun eq => done (low.mp eq))] using jump)
    refine ⟨_, _, prefixPath.append step, ⟨?_, ?_, ?_, ?_⟩, by simp, rfl, ?_⟩
    · rw [if_neg done]
      exact branchPC base 16 6 z
    · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans accZ
    · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans shiftZ
    · intro r hr a b c d
      exact (branch_other _ _ _ _ _ hr.1 hr.2).trans (others r hr a b c d)
    · rw [payloadSites, if_neg done]
      rfl

end Libp2p.VarintGet.RISCV64
