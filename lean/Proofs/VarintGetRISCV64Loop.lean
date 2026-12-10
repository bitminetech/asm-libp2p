import Proofs.VarintGetRISCV64Replay

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Context (p : Placement) (initial current : Machine) (base : Address) : Prop where
  stable : Stable p initial current
  image : ImageMapped (p.view current) base

theorem Context.after {p : Placement} {initial s t : Machine} {base stop : Address}
    {events : List Observation} (before : Context p initial s base) (path : Path p base stop s t events) :
    Context p initial t base := ⟨before.stable.trans path.stable, memory_image path.memory before.image⟩

def view_eq {p : Placement} {s t : Machine} (same : t.mem = s.mem) : p.view t = p.view s := by
  simp only [Placement.view, same]

structure LoopInput (p : Placement) (s : Machine) (base source output stop : Address)
    (stagedCount index original : Nat) (acc : Address) (rest : List UInt8) : Prop where
  pc : atPC base 6 s
  srcReg : s.regs.get? .x10 = some source
  staged : s.regs.get? .x11 = some (BitVec.ofNat 64 stagedCount)
  out : s.regs.get? .x12 = some output
  count : s.regs.get? .x13 = some (BitVec.ofNat 64 index)
  shift : s.regs.get? .x14 = some (BitVec.ofNat 64 (7 * index))
  acc : s.regs.get? .x15 = some acc
  ten : s.regs.get? .x16 = some 10
  origReg : s.regs.get? .x17 = some (BitVec.ofNat 64 original)
  ret : s.regs.get? .x1 = some stop
  bytes : ∀ i : Fin rest.length,
    (p.view s).byteAt (source + BitVec.ofNat 64 (index + i.val)) = rest[i].toBitVec
  exactExtent : index + rest.length = stagedCount
  fit : stagedCount ≤ 10
  originalFit : original < 2 ^ 64
  beforeOriginal : stagedCount ≤ original

structure Finish (s : Machine) (base output stop : Address) (words : OutputWords) : Prop where
  pc : atPC base 28 s
  out : s.regs.get? .x12 = some output
  ret : s.regs.get? .x1 = some stop
  value : s.regs.get? .x15 = some words.1
  count : s.regs.get? .x13 = some words.2

def prefixAccesses (source : Address) : Nat → Nat → List Access
  | _, 0 => []
  | i, n + 1 => ⟨source + BitVec.ofNat 64 i, 1, false⟩ :: prefixAccesses source (i + 1) n

theorem packed_pc (base : Address) (i j : Index) (s : Machine) (r : Register) (value : RegisterType r)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    atPC base j (registerStep base i s r value) :=
  writePC base i j s r value (sequential_next base i j next)

theorem extent_head (p : Placement) (initial s : Machine) (base source extent output stop : Address)
    (bound count original : Nat) (acc : Address) (rest : List UInt8)
    (boundary : Boundary p initial base source extent output stop bound)
    (ctx : Context p initial s base) (call : LoopInput p s base source output stop bound count original acc rest) :
    let t := if bound ≤ count then branchStep base 6 s (sitePC base 26) else retireNext base 6 s
    Path p base stop s t [observe base 6 s] ∧
      (if bound ≤ count then atPC base 26 t else atPC base 7 t) ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → t.regs.get? reg = s.regs.get? reg := by
  have step := retire6 base s _ _ call.count call.staged call.pc
    (boundary.profile _ (ctx.stable.prepare base 6)).1 (jump_aligned boundary 26)
  have same : (BitVec.ofNat 64 bound).toNat = bound := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := call.fit; omega)]
  have countFits : (BitVec.ofNat 64 count).toNat = count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := call.fit; have := call.exactExtent; omega)]
  rw [same, countFits] at step
  by_cases exhausted : bound ≤ count
  · simp only [if_pos exhausted] at step ⊢
    exact ⟨branch_path boundary ctx.stable ctx.image 6 _ call.pc step,
      branchPC base 6 26 s, branch_other base _ 6 s⟩
  · simp only [if_neg exhausted] at step ⊢
    exact ⟨next_path boundary ctx.stable ctx.image 6 call.pc step,
      nextPC base 6 7 s (sequential_next base 6 7 (by decide +kernel)), next_other base 6 s⟩

theorem exhausted_path (p : Placement) (initial s : Machine) (base source extent output stop : Address)
    (bound index original : Nat) (acc : Address)
    (boundary : Boundary p initial base source extent output stop bound)
    (ctx : Context p initial s base) (call : LoopInput p s base source output stop bound index original acc []) :
    ∃ events final, Path p base stop s final events ∧ Finish final base output stop (0, 0) ∧
      events.length = 3 ∧ accesses events = [] ∧ fetches events = fetchTrace base [6, 26, 27] := by
  have exhausted : bound ≤ index := by have h := call.exactExtent; simp at h; omega
  obtain ⟨path, pc, same⟩ := extent_head p initial s base source extent output stop bound index original acc [] boundary ctx call
  simp only [if_pos exhausted] at path pc same
  let t := branchStep base 6 s (sitePC base 26)
  have ctxT : Context p initial t base := ctx.after path
  let next := registerStep base 26 t .x15 0
  have write := register_path boundary ctxT.stable ctxT.image 26 .x15 0 rfl pc (retire26 base t pc)
  have ctxN : Context p initial next base := ctxT.after write
  have pcN : atPC base 27 next := packed_pc base 26 27 t .x15 0 (by decide +kernel)
  let final := registerStep base 27 next .x13 0
  have rest := register_path boundary ctxN.stable ctxN.image 27 .x13 0 rfl pcN (retire27 base next pcN)
  have pcF : atPC base 28 final := packed_pc base 27 28 next .x13 0 (by decide +kernel)
  have outT : t.regs.get? .x12 = some output := (same _ (by decide) (by decide)).trans call.out
  have linkT : t.regs.get? .x1 = some stop := (same _ (by decide) (by decide)).trans call.ret
  refine ⟨_, final, path.append (write.append rest), ⟨pcF, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · dsimp only [final, next]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outT
  · dsimp only [final, next]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact linkT
  · dsimp only [final, next]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  · exact register_read _ _ _ _ _ (by decide)

def DataReg (r : Register) : Prop := r ≠ .PC ∧ r ≠ .nextPC

def ReadKept (s t : Machine) : Prop :=
  ∀ r : Register, DataReg r → r ≠ .x5 → r ≠ .x13 → t.regs.get? r = s.regs.get? r

structure ReadResult (s t : Machine) (base : Address) (i : Nat) (byte : UInt8) : Prop where
  pc : atPC base (if i = 9 then 18 else 11) t
  count : t.regs.get? .x13 = some (BitVec.ofNat 64 (i + 1))
  byte : t.regs.get? .x5 = some (byte.toBitVec.zeroExtend 64)
  kept : ReadKept s t

set_option maxHeartbeats 500000 in
theorem read_prefix (p : Placement) (initial s : Machine) (base source extent output stop : Address)
    (bound index original : Nat) (acc : Address) (byte : UInt8) (rest : List UInt8)
    (boundary : Boundary p initial base source extent output stop bound)
    (ctx : Context p initial s base) (call : LoopInput p s base source output stop bound index original acc (byte :: rest)) :
    ∃ events final, Path p base stop s final events ∧ ReadResult s final base index byte ∧
      events.length = 5 ∧ accesses events = prefixAccesses source index 1 ∧
      fetches events = fetchTrace base [6, 7, 8, 9, 10] := by
  have boundEq := call.exactExtent
  have inside : index < bound := by simp at boundEq; omega
  have room : ¬bound ≤ index := by omega
  obtain ⟨head, pcT, headSame⟩ := extent_head p initial s base source extent output stop bound index original acc
    (byte :: rest) boundary ctx call
  simp only [if_neg room] at head pcT headSame
  let t := retireNext base 6 s
  have ctxT : Context p initial t base := ctx.after head
  have sourceT : t.regs.get? .x10 = some source :=
    (headSame _ (by decide) (by decide)).trans call.srcReg
  have countT : t.regs.get? .x13 = some (BitVec.ofNat 64 index) :=
    (headSame _ (by decide) (by decide)).trans call.count
  let start := source + BitVec.ofNat 64 index
  let u := registerStep base 7 t .x5 start
  have add := register_path boundary ctxT.stable ctxT.image 7 .x5 start rfl pcT
    (retire7 base t _ _ sourceT countT pcT)
  have pcU : atPC base 8 u := packed_pc base 7 8 t .x5 start (by decide +kernel)
  have addrU : u.regs.get? .x5 = some start := register_read _ _ _ _ _ (by decide)
  have ctxU : Context p initial u base := ctxT.after add
  have access := source_access boundary ctxU.stable index inside addrU
  have sameMem : u.mem = s.mem := add.memory.trans head.memory
  have value : (p.view u).byteAt start = byte.toBitVec := by
    rw [view_eq (p := p) sameMem]
    exact call.bytes ⟨0, by simp⟩
  rw [show (p.view u).byteAt (source + BitVec.ofNat 64 index) = byte.toBitVec from value] at access
  let v := registerStep base 8 u .x5 (byte.toBitVec.zeroExtend 64)
  have load := register_path boundary ctxU.stable ctxU.image 8 .x5 _ rfl pcU
    (retire8 base u byte.toBitVec pcU access)
  have ctxV : Context p initial v base := ctxU.after load
  have pcV : atPC base 9 v := packed_pc base 8 9 u .x5 _ (by decide +kernel)
  have countV : v.regs.get? .x13 = some (BitVec.ofNat 64 index) := by
    dsimp only [v, u]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact countT
  let count := BitVec.ofNat 64 (index + 1)
  have succCount : BitVec.ofNat 64 index + 1 = count := (BitVec.ofNat_add index 1).symm
  have incSail := retire9 base v _ countV pcV
  rw [succCount] at incSail
  let w := registerStep base 9 v .x13 count
  have inc := register_path boundary ctxV.stable ctxV.image 9 .x13 count rfl pcV incSail
  have ctxW : Context p initial w base := ctxV.after inc
  have pcW : atPC base 10 w := packed_pc base 9 10 v .x13 count (by decide +kernel)
  have countW : w.regs.get? .x13 = some count := register_read _ _ _ _ _ (by decide)
  have tenW : w.regs.get? .x16 = some 10 := by
    dsimp only [w, v, u]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      headSame _ (by decide) (by decide)]
    exact call.ten
  have branch := retire10 base w count 10 countW tenW pcW
    (boundary.profile _ (ctxW.stable.prepare base 10)).1 (jump_aligned boundary 18)
  have tenth : count = 10 ↔ index = 9 := by
    constructor
    · intro h
      have n := congrArg BitVec.toNat h
      have within : index + 1 < 2 ^ 64 := by have := call.fit; omega
      change (BitVec.ofNat 64 (index + 1)).toNat = _ at n
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt within] at n
      change index + 1 = 10 at n
      omega
    · intro h
      change BitVec.ofNat 64 (index + 1) = _
      rw [h]
      rfl
  have phase : ∀ r, DataReg r → r ≠ .x5 → r ≠ .x13 → w.regs.get? r = s.regs.get? r := by
    intro r dr byteAway countAway
    dsimp only [w, v, u]
    rw [register_other _ _ _ _ _ _ countAway dr.1 dr.2,
      register_other _ _ _ _ _ _ byteAway dr.1 dr.2,
      register_other _ _ _ _ _ _ byteAway dr.1 dr.2,
      headSame _ dr.1 dr.2]
  have byteW : w.regs.get? .x5 = some (byte.toBitVec.zeroExtend 64) := by
    dsimp only [w, v]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  have prefixPath := head.append (add.append (load.append inc))
  have data : (observe base 8 u).access = some ⟨start, 1, false⟩ := by
    simp only [observe, dataAt, show (8 : Index) ≠ 0 from by decide, if_false,
      show (8 : Index) ≠ 1 from by decide, if_true, addrU, Option.map_some]
  by_cases late : index = 9
  · have jump := branch_path boundary ctxW.stable ctxW.image 10 (sitePC base 18) pcW
      (by simpa only [if_pos (tenth.mpr late)] using branch)
    refine ⟨_, _, prefixPath.append jump, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
    · rw [if_pos late]
      exact branchPC base 10 18 w
    · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans countW
    · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans byteW
    · intro r hr a b
      exact (branch_other _ _ _ _ _ hr.1 hr.2).trans (phase r hr a b)
    · change accesses [observe base 6 s, observe base 7 t, observe base 8 u, observe base 9 v, observe base 10 w] = _
      simp only [accesses, List.filterMap_cons, List.filterMap_nil, data]
      rfl
  · have jump := next_path boundary ctxW.stable ctxW.image 10 pcW
      (by simpa only [if_neg (fun eq => late (tenth.mp eq))] using branch)
    refine ⟨_, _, prefixPath.append jump, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
    · rw [if_neg late]
      exact nextPC base 10 11 w (sequential_next base 10 11 (by decide +kernel))
    · exact (next_other _ _ _ _ (by decide) (by decide)).trans countW
    · exact (next_other _ _ _ _ (by decide) (by decide)).trans byteW
    · intro r hr a b
      exact (next_other _ _ _ _ hr.1 hr.2).trans (phase r hr a b)
    · change accesses [observe base 6 s, observe base 7 t, observe base 8 u, observe base 9 v, observe base 10 w] = _
      simp only [accesses, List.filterMap_cons, List.filterMap_nil, data]
      rfl

end Libp2p.VarintGet.RISCV64
