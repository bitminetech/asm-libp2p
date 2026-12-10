import Proofs.VarintGetRISCV64Steps
import Proofs.ShellSizeRISCV64Steps
import Proofs.VarintGetLoop
import Proofs.VarintPutRISCV64RAM

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open ShellSize.RISCV64 (execute_add execute_addi execute_andi)
open VarintPut.RISCV64 (execute_relative_jump execute_return patchWord patchWord_regs)

abbrev Address := BitVec 64

def atPC (base : Address) (i : Index) (s : Machine) : Prop :=
  s.regs.get? .PC = some (sitePC base i)

def Retired (i : Index) (s t : Machine) : Prop :=
  (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t

def Compressed (s : Machine) : Prop := (currentlyEnabled .Ext_Zca).run s = .ok true s

def LandingOff (s : Machine) : Prop := (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

theorem prepared_other (base : Address) (i : Index) (s : Machine) (r : Register) (away : r ≠ .nextPC) :
    (prepared base i s).regs.get? r = s.regs.get? r :=
  read_put_other s .nextPC r _ away

theorem prepared_next (base : Address) (i : Index) (s : Machine) :
    (prepared base i s).regs.get? .nextPC = some (sequential base i) := read_put _ _ _

theorem prepared_pc (base : Address) (i : Index) (s : Machine) (pc : atPC base i s) :
    (prepared base i s).regs.get? .PC = some (sitePC base i) :=
  (prepared_other base i s .PC (by decide)).trans pc

theorem registerPC (base : Address) (i : Index) (s : Machine) (r : Register) (value : RegisterType r) :
    (registerStep base i s r value).regs.get? .PC = some (sequential base i) :=
  read_put _ _ _

theorem register_read (base : Address) (i : Index) (s : Machine) (r : Register) (value : RegisterType r)
    (regular : r ≠ .PC) :
    (registerStep base i s r value).regs.get? r = some value := by
  unfold registerStep
  rw [read_put_other _ _ _ _ regular, read_put]

theorem register_other (base : Address) (i : Index) (s : Machine) (r q : Register)
    (value : RegisterType r) (other : q ≠ r) (park : q ≠ .PC) (visible : q ≠ .nextPC) :
    (registerStep base i s r value).regs.get? q = s.regs.get? q := by
  unfold registerStep
  rw [read_put_other _ _ _ _ park, read_put_other _ _ _ _ other, prepared_other _ _ _ _ visible]

theorem register_retire (base : Address) (i : Index) (s : Machine) (r : Register)
    (v : RegisterType r) (pc : atPC base i s) (away : r ≠ .nextPC)
    (effect : (VarintPut.RISCV64.executeScalar (lower (siteAt i).instr)).run (prepared base i s) =
      .ok (.Retire_Success ()) (put (prepared base i s) r v)) :
    Retired i s (registerStep base i s r v) := by
  apply retire_effect base i s _ _ pc effect
  rw [read_put_other _ _ _ _ (Ne.symm away), prepared_next]

theorem branch_retire (base : Address) (i : Index) (s : Machine) (target : Address)
    {taken : Prop} [Decidable taken] (pc : atPC base i s)
    (effect : (VarintPut.RISCV64.executeScalar (lower (siteAt i).instr)).run (prepared base i s) =
      .ok (.Retire_Success ()) (if taken then put (prepared base i s) .nextPC target else prepared base i s)) :
    Retired i s (if taken then branchStep base i s target else retireNext base i s) := by
  by_cases branch : taken
  · rw [if_pos branch] at effect ⊢
    exact retire_effect base i s _ _ pc effect (read_put _ _ _)
  · rw [if_neg branch] at effect ⊢
    exact retire_effect base i s _ _ pc effect (prepared_next _ _ _)

theorem retireReturn (base target : Address) (s : Machine) (pc : atPC base 31 s)
    (link : s.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : Compressed (prepared base 31 s)) (landing : LandingOff (prepared base 31 s)) :
    Retired 31 s (branchStep base 31 s target) := by
  let t := prepared base 31 s
  have known : t.regs.get? .x1 = some target :=
    (prepared_other base 31 s .x1 (by decide)).trans link
  exact retire_effect base 31 s _ _ pc
    (execute_return t target _ known (prepared_next _ _ _) aligned
      compressed landing) (read_put _ _ _)

theorem retire0 (base : Address) (s : Machine) (word : BitVec 64) (pc : atPC base 0 s)
    (input : (vmem_read (.Regidx 11) 8 8 (.Load .Data) false false false).run (prepared base 0 s) =
      .ok (.Ok word) (prepared base 0 s)) :
    Retired 0 s (registerStep base 0 s .x17 (word)) := by
  apply register_retire base 0 s .x17 _ pc (by decide)
  have widen : extend_value false word = (word) := by
    change word.signExtend 64 = word; simp
  exact execute_load_value _ _ (.Regidx 11) (.Regidx 17) 8 false word (by decide)
    (widen.symm ▸ write_x17 (prepared base 0 s) _) input

theorem retire1 (base : Address) (s : Machine) (word : BitVec 64) (pc : atPC base 1 s)
    (input : (vmem_read (.Regidx 11) 0 8 (.Load .Data) false false false).run (prepared base 1 s) =
      .ok (.Ok word) (prepared base 1 s)) :
    Retired 1 s (registerStep base 1 s .x11 (word)) := by
  apply register_retire base 1 s .x11 _ pc (by decide)
  have widen : extend_value false word = (word) := by
    change word.signExtend 64 = word; simp
  exact execute_load_value _ _ (.Regidx 11) (.Regidx 11) 0 false word (by decide)
    (widen.symm ▸ write_x11 (prepared base 1 s) _) input

theorem retire2 (base : Address) (s : Machine) (pc : atPC base 2 s) :
    Retired 2 s (registerStep base 2 s .x13 (0)) := by
  apply register_retire base 2 s .x13 _ pc (by decide)
  let t := prepared base 2 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 13) (0 : BitVec 12) 0
    (read_zero t) (write_x13 t (0))

theorem retire3 (base : Address) (s : Machine) (pc : atPC base 3 s) :
    Retired 3 s (registerStep base 3 s .x14 (0)) := by
  apply register_retire base 3 s .x14 _ pc (by decide)
  let t := prepared base 3 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 14) (0 : BitVec 12) 0
    (read_zero t) (write_x14 t (0))

theorem retire4 (base : Address) (s : Machine) (pc : atPC base 4 s) :
    Retired 4 s (registerStep base 4 s .x15 (0)) := by
  apply register_retire base 4 s .x15 _ pc (by decide)
  let t := prepared base 4 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 15) (0 : BitVec 12) 0
    (read_zero t) (write_x15 t (0))

theorem retire5 (base : Address) (s : Machine) (pc : atPC base 5 s) :
    Retired 5 s (registerStep base 5 s .x16 (10)) := by
  apply register_retire base 5 s .x16 _ pc (by decide)
  let t := prepared base 5 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 16) (10 : BitVec 12) 0
    (read_zero t) (write_x16 t (10))

theorem retire6 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x13 = some x) (right : s.regs.get? .x11 = some y)
    (pc : atPC base 6 s) (compressed : Compressed (prepared base 6 s))
    (aligned : Sail.BitVec.access (sitePC base 26) 0 = 0#1) :
    Retired 6 s (if y.toNat ≤ x.toNat then branchStep base 6 s (sitePC base 26) else retireNext base 6 s) := by
  apply branch_retire base 6 s (sitePC base 26) pc
  let t := prepared base 6 s
  have address : sitePC base 6 + sign_extend (m := 64) (66 : BitVec 13) = sitePC base 26 := by
    change base + 14 + sign_extend (m := 64) (66 : BitVec 13) = base + 80
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact execute_bgeu t _ x y (.Regidx 13) (.Regidx 11) (66 : BitVec 13) _
    (prepared_pc base 6 s pc) (read_x13 t x ((prepared_other base 6 s .x13 (by decide)).trans left))
    (read_x11 t y ((prepared_other base 6 s .x11 (by decide)).trans right)) address aligned compressed

theorem retire7 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x10 = some x)
    (right : s.regs.get? .x13 = some y) (pc : atPC base 7 s) :
    Retired 7 s (registerStep base 7 s .x5 (x + y)) := by
  apply register_retire base 7 s .x5 _ pc (by decide)
  let t := prepared base 7 s
  exact execute_add t (.Regidx 10) (.Regidx 13) (.Regidx 5) x y _
    (read_x10 t x ((prepared_other base 7 s .x10 (by decide)).trans left))
    (read_x13 t y ((prepared_other base 7 s .x13 (by decide)).trans right)) (write_x5 t (x + y))

theorem retire8 (base : Address) (s : Machine) (word : BitVec 8) (pc : atPC base 8 s)
    (input : (vmem_read (.Regidx 5) 0 1 (.Load .Data) false false false).run (prepared base 8 s) =
      .ok (.Ok word) (prepared base 8 s)) :
    Retired 8 s (registerStep base 8 s .x5 (word.zeroExtend 64)) := by
  apply register_retire base 8 s .x5 _ pc (by decide)
  have widen : extend_value true word = (word.zeroExtend 64) := by
    rfl
  exact execute_load_value _ _ (.Regidx 5) (.Regidx 5) 0 true word (by decide)
    (widen.symm ▸ write_x5 (prepared base 8 s) _) input

theorem retire9 (base : Address) (s : Machine) (x : Address) (source : s.regs.get? .x13 = some x) (pc : atPC base 9 s) :
    Retired 9 s (registerStep base 9 s .x13 (x + 1)) := by
  apply register_retire base 9 s .x13 _ pc (by decide)
  let t := prepared base 9 s
  exact execute_addi t _ (.Regidx 13) (.Regidx 13) (1 : BitVec 12) x
    (read_x13 t x ((prepared_other base 9 s .x13 (by decide)).trans source)) (write_x13 t (x + 1))

theorem retire10 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x13 = some x) (right : s.regs.get? .x16 = some y)
    (pc : atPC base 10 s) (compressed : Compressed (prepared base 10 s))
    (aligned : Sail.BitVec.access (sitePC base 18) 0 = 0#1) :
    Retired 10 s (if x = y then branchStep base 10 s (sitePC base 18) else retireNext base 10 s) := by
  apply branch_retire base 10 s (sitePC base 18) pc
  let t := prepared base 10 s
  have address : sitePC base 10 + sign_extend (m := 64) (26 : BitVec 13) = sitePC base 18 := by
    change base + 28 + sign_extend (m := 64) (26 : BitVec 13) = base + 54
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact execute_beq t _ x y (.Regidx 13) (.Regidx 16) (26 : BitVec 13) _
    (prepared_pc base 10 s pc) (read_x13 t x ((prepared_other base 10 s .x13 (by decide)).trans left))
    (read_x16 t y ((prepared_other base 10 s .x16 (by decide)).trans right)) address aligned compressed

theorem retire11 (base : Address) (s : Machine) (x : Address) (source : s.regs.get? .x5 = some x) (pc : atPC base 11 s) :
    Retired 11 s (registerStep base 11 s .x6 (x &&& 127)) := by
  apply register_retire base 11 s .x6 _ pc (by decide)
  let t := prepared base 11 s
  exact execute_andi t _ (.Regidx 5) (.Regidx 6) (127 : BitVec 12) x
    (read_x5 t x ((prepared_other base 11 s .x5 (by decide)).trans source)) (write_x6 t (x &&& 127))

theorem retire12 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x6 = some x)
    (right : s.regs.get? .x14 = some y) (pc : atPC base 12 s) :
    Retired 12 s (registerStep base 12 s .x6 (x <<< (y.toNat % 64))) := by
  apply register_retire base 12 s .x6 _ pc (by decide)
  let t := prepared base 12 s
  exact execute_sll t _ (.Regidx 14) (.Regidx 6) (.Regidx 6) x y
    (read_x6 t x ((prepared_other base 12 s .x6 (by decide)).trans left))
    (read_x14 t y ((prepared_other base 12 s .x14 (by decide)).trans right)) (write_x6 t (x <<< (y.toNat % 64)))

theorem retire13 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x15 = some x)
    (right : s.regs.get? .x6 = some y) (pc : atPC base 13 s) :
    Retired 13 s (registerStep base 13 s .x15 (x + y)) := by
  apply register_retire base 13 s .x15 _ pc (by decide)
  let t := prepared base 13 s
  exact execute_add t (.Regidx 15) (.Regidx 6) (.Regidx 15) x y _
    (read_x15 t x ((prepared_other base 13 s .x15 (by decide)).trans left))
    (read_x6 t y ((prepared_other base 13 s .x6 (by decide)).trans right)) (write_x15 t (x + y))

theorem retire14 (base : Address) (s : Machine) (x : Address) (source : s.regs.get? .x14 = some x) (pc : atPC base 14 s) :
    Retired 14 s (registerStep base 14 s .x14 (x + 7)) := by
  apply register_retire base 14 s .x14 _ pc (by decide)
  let t := prepared base 14 s
  exact execute_addi t _ (.Regidx 14) (.Regidx 14) (7 : BitVec 12) x
    (read_x14 t x ((prepared_other base 14 s .x14 (by decide)).trans source)) (write_x14 t (x + 7))

theorem retire15 (base : Address) (s : Machine) (x : Address) (source : s.regs.get? .x5 = some x) (pc : atPC base 15 s) :
    Retired 15 s (registerStep base 15 s .x5 (x &&& 128)) := by
  apply register_retire base 15 s .x5 _ pc (by decide)
  let t := prepared base 15 s
  exact execute_andi t _ (.Regidx 5) (.Regidx 5) (128 : BitVec 12) x
    (read_x5 t x ((prepared_other base 15 s .x5 (by decide)).trans source)) (write_x5 t (x &&& 128))

theorem retire16 (base : Address) (s : Machine) (x : Address) (left : s.regs.get? .x5 = some x)
    (pc : atPC base 16 s) (compressed : Compressed (prepared base 16 s))
    (aligned : Sail.BitVec.access (sitePC base 6) 0 = 0#1) :
    Retired 16 s (if x ≠ 0 then branchStep base 16 s (sitePC base 6) else retireNext base 16 s) := by
  apply branch_retire base 16 s (sitePC base 6) pc
  let t := prepared base 16 s
  have address : sitePC base 16 + sign_extend (m := 64) (-34 : BitVec 13) = sitePC base 6 := by
    change base + 48 + sign_extend (m := 64) (-34 : BitVec 13) = base + 14
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact execute_bne t _ x 0 (.Regidx 5) (.Regidx 0) (-34 : BitVec 13) _
    (prepared_pc base 16 s pc) (read_x5 t x ((prepared_other base 16 s .x5 (by decide)).trans left))
    (read_zero t) address aligned compressed

theorem retire17 (base : Address) (s : Machine) (pc : atPC base 17 s)
    (compressed : Compressed (prepared base 17 s))
    (aligned : Sail.BitVec.access (sitePC base 28) 0 = 0#1) :
    Retired 17 s (branchStep base 17 s (sitePC base 28)) := by
  let t := prepared base 17 s
  have address : sitePC base 17 + sign_extend (m := 64) (32 : BitVec 21) = sitePC base 28 := by
    rw [sitePC, sitePC, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact retire_effect base 17 s _ _ pc
    (execute_relative_jump t _ _ _ 32 (prepared_pc _ _ _ pc) (prepared_next _ _ _) address aligned compressed)
    (read_put _ _ _)

theorem retire18 (base : Address) (s : Machine) (x : Address) (left : s.regs.get? .x5 = some x)
    (pc : atPC base 18 s) (compressed : Compressed (prepared base 18 s))
    (aligned : Sail.BitVec.access (sitePC base 28) 0 = 0#1) :
    Retired 18 s (if x = 0 then branchStep base 18 s (sitePC base 28) else retireNext base 18 s) := by
  apply branch_retire base 18 s (sitePC base 28) pc
  let t := prepared base 18 s
  have address : sitePC base 18 + sign_extend (m := 64) (30 : BitVec 13) = sitePC base 28 := by
    change base + 54 + sign_extend (m := 64) (30 : BitVec 13) = base + 84
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact execute_beq t _ x 0 (.Regidx 5) (.Regidx 0) (30 : BitVec 13) _
    (prepared_pc base 18 s pc) (read_x5 t x ((prepared_other base 18 s .x5 (by decide)).trans left))
    (read_zero t) address aligned compressed

theorem retire19 (base : Address) (s : Machine) (x : Address) (source : s.regs.get? .x5 = some x) (pc : atPC base 19 s) :
    Retired 19 s (registerStep base 19 s .x5 (x &&& 254)) := by
  apply register_retire base 19 s .x5 _ pc (by decide)
  let t := prepared base 19 s
  exact execute_andi t _ (.Regidx 5) (.Regidx 5) (254 : BitVec 12) x
    (read_x5 t x ((prepared_other base 19 s .x5 (by decide)).trans source)) (write_x5 t (x &&& 254))

theorem retire20 (base : Address) (s : Machine) (pc : atPC base 20 s) :
    Retired 20 s (registerStep base 20 s .x6 (128)) := by
  apply register_retire base 20 s .x6 _ pc (by decide)
  let t := prepared base 20 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 6) (128 : BitVec 12) 0
    (read_zero t) (write_x6 t (128))

theorem retire21 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y)
    (pc : atPC base 21 s) (compressed : Compressed (prepared base 21 s))
    (aligned : Sail.BitVec.access (sitePC base 23) 0 = 0#1) :
    Retired 21 s (if x ≠ y then branchStep base 21 s (sitePC base 23) else retireNext base 21 s) := by
  apply branch_retire base 21 s (sitePC base 23) pc
  let t := prepared base 21 s
  have address : sitePC base 21 + sign_extend (m := 64) (8 : BitVec 13) = sitePC base 23 := by
    change base + 66 + sign_extend (m := 64) (8 : BitVec 13) = base + 74
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact execute_bne t _ x y (.Regidx 5) (.Regidx 6) (8 : BitVec 13) _
    (prepared_pc base 21 s pc) (read_x5 t x ((prepared_other base 21 s .x5 (by decide)).trans left))
    (read_x6 t y ((prepared_other base 21 s .x6 (by decide)).trans right)) address aligned compressed

theorem retire22 (base : Address) (s : Machine) (x y : Address) (left : s.regs.get? .x17 = some x) (right : s.regs.get? .x16 = some y)
    (pc : atPC base 22 s) (compressed : Compressed (prepared base 22 s))
    (aligned : Sail.BitVec.access (sitePC base 26) 0 = 0#1) :
    Retired 22 s (if x = y then branchStep base 22 s (sitePC base 26) else retireNext base 22 s) := by
  apply branch_retire base 22 s (sitePC base 26) pc
  let t := prepared base 22 s
  have address : sitePC base 22 + sign_extend (m := 64) (10 : BitVec 13) = sitePC base 26 := by
    change base + 70 + sign_extend (m := 64) (10 : BitVec 13) = base + 80
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact execute_beq t _ x y (.Regidx 17) (.Regidx 16) (10 : BitVec 13) _
    (prepared_pc base 22 s pc) (read_x17 t x ((prepared_other base 22 s .x17 (by decide)).trans left))
    (read_x16 t y ((prepared_other base 22 s .x16 (by decide)).trans right)) address aligned compressed

theorem retire23 (base : Address) (s : Machine) (pc : atPC base 23 s) :
    Retired 23 s (registerStep base 23 s .x15 (0)) := by
  apply register_retire base 23 s .x15 _ pc (by decide)
  let t := prepared base 23 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 15) (0 : BitVec 12) 0
    (read_zero t) (write_x15 t (0))

theorem retire24 (base : Address) (s : Machine) (pc : atPC base 24 s) :
    Retired 24 s (registerStep base 24 s .x13 (-1)) := by
  apply register_retire base 24 s .x13 _ pc (by decide)
  let t := prepared base 24 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 13) (-1 : BitVec 12) 0
    (read_zero t) (write_x13 t (-1))

theorem retire25 (base : Address) (s : Machine) (pc : atPC base 25 s)
    (compressed : Compressed (prepared base 25 s))
    (aligned : Sail.BitVec.access (sitePC base 28) 0 = 0#1) :
    Retired 25 s (branchStep base 25 s (sitePC base 28)) := by
  let t := prepared base 25 s
  have address : sitePC base 25 + sign_extend (m := 64) (6 : BitVec 21) = sitePC base 28 := by
    rw [sitePC, sitePC, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  exact retire_effect base 25 s _ _ pc
    (execute_relative_jump t _ _ _ 6 (prepared_pc _ _ _ pc) (prepared_next _ _ _) address aligned compressed)
    (read_put _ _ _)

theorem retire26 (base : Address) (s : Machine) (pc : atPC base 26 s) :
    Retired 26 s (registerStep base 26 s .x15 (0)) := by
  apply register_retire base 26 s .x15 _ pc (by decide)
  let t := prepared base 26 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 15) (0 : BitVec 12) 0
    (read_zero t) (write_x15 t (0))

theorem retire27 (base : Address) (s : Machine) (pc : atPC base 27 s) :
    Retired 27 s (registerStep base 27 s .x13 (0)) := by
  apply register_retire base 27 s .x13 _ pc (by decide)
  let t := prepared base 27 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 13) (0 : BitVec 12) 0
    (read_zero t) (write_x13 t (0))

theorem retire30 (base : Address) (s : Machine) (pc : atPC base 30 s) :
    Retired 30 s (registerStep base 30 s .x10 (0)) := by
  apply register_retire base 30 s .x10 _ pc (by decide)
  let t := prepared base 30 s
  exact execute_addi t _ (.Regidx 0) (.Regidx 10) (0 : BitVec 12) 0
    (read_zero t) (write_x10 t (0))

def storeStep (base physical value : Address) (i : Index) (s : Machine) : Machine :=
  put (patchWord (prepared base i s) physical value) .PC (sequential base i)

theorem retire28 (base physical word : Address) (s : Machine) (pc : atPC base 28 s)
    (known : s.regs.get? .x15 = some word)
    (access : (vmem_write (.Regidx 12) 0 8 word (.Store .Data) false false false).run (prepared base 28 s) =
      .ok (.Ok true) (patchWord (prepared base 28 s) physical word)) :
    Retired 28 s (storeStep base physical word 28 s) := by
  refine retire_effect base 28 s _ _ pc (execute_store_value _ _ (.Regidx 12) (.Regidx 15) 0 word
    (read_x15 _ word ((prepared_other _ _ _ _ (by decide)).trans known)) access) ?_
  rw [patchWord_regs, prepared_next]

theorem retire29 (base physical word : Address) (s : Machine) (pc : atPC base 29 s)
    (known : s.regs.get? .x13 = some word)
    (access : (vmem_write (.Regidx 12) 8 8 word (.Store .Data) false false false).run (prepared base 29 s) =
      .ok (.Ok true) (patchWord (prepared base 29 s) physical word)) :
    Retired 29 s (storeStep base physical word 29 s) := by
  refine retire_effect base 29 s _ _ pc (execute_store_value _ _ (.Regidx 12) (.Regidx 13) 8 word
    (read_x13 _ word ((prepared_other _ _ _ _ (by decide)).trans known)) access) ?_
  rw [patchWord_regs, prepared_next]

end Libp2p.VarintGet.RISCV64
