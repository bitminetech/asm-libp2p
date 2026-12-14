import Proofs.DecayRISCV64Boundary
import Proofs.DecayRISCV64Registers

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset aligned_offset)

inductive ArithmeticEffect (s : ScalarState) : instruction → regidx → Word → Prop
  | registers (lhs rhs dst : regidx) (op : rop) :
    ArithmeticEffect s (.RTYPE (rhs, lhs, dst, op)) dst (registerResult op (s.read lhs) (s.read rhs))
  | immediate (src dst : regidx) (imm : BitVec 12) (op : iop) :
    ArithmeticEffect s (.ITYPE (imm, src, dst, op)) dst (immediateResult op (s.read src) imm)
  | shift (src dst : regidx) (imm : BitVec 6) (op : sop) :
    ArithmeticEffect s (.SHIFTIOP (imm, src, dst, op)) dst (shiftResult op (s.read src) imm)
  | upper (dst : regidx) (imm : BitVec 20) :
    ArithmeticEffect s (.UTYPE (imm, dst, .LUI)) dst (sign_extend (m := 64) (imm ++ 0#12))
  | mulhi (lhs rhs dst : regidx) :
    ArithmeticEffect s (.MUL (rhs, lhs, dst, ⟨.High, .Unsigned, .Unsigned⟩)) dst
      (BitVec.ofNat 64 ((s.read lhs).toNat * (s.read rhs).toNat / 2^64))
  | mullo (lhs rhs dst : regidx) :
    ArithmeticEffect s (.MUL (rhs, lhs, dst, ⟨.Low, .Signed, .Signed⟩)) dst (s.read lhs * s.read rhs)

theorem ArithmeticEffect.execute {s : ScalarState} {i : instruction} {dst : regidx} {word : Word}
    (effect : ArithmeticEffect s i dst word) (m : Machine) (view : RegisterView m s) :
    (executeScalar i).run m = .ok (.Retire_Success ()) (replaceReg m word dst) := by
  cases effect with
  | registers lhs rhs dst op =>
    exact execute_register m _ lhs rhs dst op _ _ (view.read lhs) (view.read rhs) (write_a_gpr m dst _)
  | immediate src dst imm op =>
    exact execute_immediate m _ src dst op _ imm (view.read src) (write_a_gpr m dst _)
  | shift src dst imm op =>
    exact execute_shift m _ src dst op _ imm (view.read src) (write_a_gpr m dst _)
  | upper dst imm =>
    exact execute_upper m _ dst imm (write_a_gpr m dst _)
  | mulhi lhs rhs dst =>
    exact execute_mulhi m _ lhs rhs dst _ _ (view.read lhs) (view.read rhs) (write_a_gpr m dst _)
  | mullo lhs rhs dst =>
    exact execute_mullo m _ lhs rhs dst _ _ (view.read lhs) (view.read rhs) (write_a_gpr m dst _)

theorem ArithmeticEffect.scalar {s : ScalarState} {site : Site} {dst : regidx} {word : Word}
    (effect : ArithmeticEffect s site.scalar dst word) :
    scalarStep site s = some (.offset (site.offset + site.encoding.width), s.write dst word) := by
  generalize shape : site.scalar = i at effect
  unfold scalarStep
  rw [shape]
  cases effect <;> rfl

theorem retire_arithmetic {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} {dst : regidx} {word : Word}
    (view : RegisterView m s) (effect : ArithmeticEffect s site.scalar dst word) :
    let final := put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)
    Single c site m final ∧ RegisterView final (s.write dst word) := by
  let before := prepared c site m
  have setup : RegisterView before s := view.set_next_pc _
  have after := (setup.write dst word).set_pc (nextAddress c site)
  refine ⟨single entry stable member rom pc ?_, after⟩
  apply retire_site member _ _ pc (effect.execute before setup)
  rw [read_replace_next_pc]
  exact read_put _ _ _

theorem successor_aligned {c : Call} {p : Placement} {s : Machine} {site : Site} {offset : Nat}
    (entry : Entry c p s) (member : site ∈ sites) (next : offset ∈ successorOffsets site) :
    Sail.BitVec.access (addressAt c.base offset) 0 = 0#1 := by
  obtain ⟨destination, listed, rfl⟩ := (successor_rank member next).1
  exact aligned_offset c.base entry.codeAligned _ (site_bounds listed).2.1

theorem retire_branch {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s) (lhs rhs : regidx) (imm : BitVec 13) (op : bop)
    (kind : site.scalar = .BTYPE (imm, rhs, lhs, op)) :
    let next := if branchTaken op (s.read lhs) (s.read rhs) then
      (Int.ofNat site.offset + imm.toInt).toNat else site.offset + site.encoding.width
    let stage := if branchTaken op (s.read lhs) (s.read rhs) then
      put (prepared c site m) .nextPC (addressAt c.base next) else prepared c site m
    let final := put stage .PC (addressAt c.base next)
    Single c site m final ∧ RegisterView final s := by
  let address := addressAt c.base site.offset
  let branch := (Int.ofNat site.offset + imm.toInt).toNat
  let before := prepared c site m
  have branchPC : address + sign_extend (m := 64) imm = addressAt c.base branch :=
    branch_address member c.base imm rhs lhs op kind
  have fallPC : nextAddress c site = addressAt c.base (site.offset + site.encoding.width) := by
    unfold nextAddress addressAt
    exact address_offset _ _ _
  have beforePC : before.regs.get? .PC = some address :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc
  have aligned : Sail.BitVec.access (address + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [branchPC]
    exact successor_aligned entry member (by simp [successorOffsets, kind, branch])
  let beforeView := view.set_next_pc (nextAddress c site)
  let actual := execute_branch before lhs rhs op (s.read lhs) (s.read rhs) address imm beforePC
    (beforeView.read lhs) (beforeView.read rhs) aligned (entry.profile _ (stable.prepare site)).compressed
  dsimp only
  by_cases taken : (branchTaken op (s.read lhs) (s.read rhs)) = true
  · simp only [if_pos taken]
    refine ⟨single entry stable member rom pc ?_, (beforeView.set_next_pc _).set_pc _⟩
    apply retire_site member _ _ pc
    · change (executeScalar site.scalar).run before = _
      rw [kind, executeScalar]
      simpa only [if_pos taken, branchPC] using actual
    · exact read_put _ _ _
  · simp only [if_neg taken]
    rw [← fallPC]
    refine ⟨single entry stable member rom pc ?_, beforeView.set_pc _⟩
    apply retire_site member _ _ pc
    · change (executeScalar site.scalar).run before = _
      rw [kind, executeScalar]
      simpa only [if_neg taken] using actual
    · exact read_put _ _ _

theorem retire_jump {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s) (imm : BitVec 21)
    (kind : site.scalar = .JAL (imm, zreg)) :
    let next := addressAt c.base (Int.ofNat site.offset + imm.toInt).toNat
    let final := put (put (prepared c site m) .nextPC next) .PC next
    Single c site m final ∧ RegisterView final s := by
  let address := addressAt c.base site.offset
  let target := addressAt c.base (Int.ofNat site.offset + imm.toInt).toNat
  let before := prepared c site m
  have jumpPC : address + sign_extend (m := 64) imm = target :=
    jump_address member c.base imm zreg kind
  have beforePC : before.regs.get? .PC = some address :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc
  have aligned : Sail.BitVec.access (address + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [jumpPC]
    exact successor_aligned entry member (by simp [successorOffsets, kind])
  let beforeView := view.set_next_pc (nextAddress c site)
  refine ⟨single entry stable member rom pc ?_, (beforeView.set_next_pc _).set_pc _⟩
  apply retire_site member _ _ pc
  · change (executeScalar site.scalar).run before = _
    rw [kind, executeScalar]
    have actual := execute_unlinked_jump before address (nextAddress c site) imm beforePC
      (read_put _ _ _) aligned (entry.profile _ (stable.prepare site)).compressed
    simpa only [jumpPC] using actual
  · exact read_put _ _ _

theorem retire_load {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s) (src dst : regidx)
    (kind : site.scalar = .LOAD (0, src, dst, false, 8))
    (input : s.read src ∈ c.buffers)
    (agrees : mappedBytes (p.view m) (s.read src) 8 = s.readWord (s.read src)) :
    let value := s.readWord (s.read src)
    let final := put (replaceReg (prepared c site m) value dst) .PC (nextAddress c site)
    Single c site m final ∧ RegisterView final (s.write dst value) := by
  let before := prepared c site m
  let value := s.readWord (s.read src)
  let beforeView := view.set_next_pc (nextAddress c site)
  refine ⟨single entry stable member rom pc ?_, (beforeView.write dst value).set_pc _⟩
  apply retire_site member _ _ pc
  · change (executeScalar site.scalar).run before = _
    rw [kind, executeScalar]
    have data := load_grant entry (stable.prepare site) input (beforeView.read src)
    change (vmem_read src 0#64 8 (.Load .Data) false false false).run before =
      .ok (.Ok (mappedBytes (p.view m) (s.read src) 8)) before at data
    rw [agrees] at data
    exact execute_load before _ src dst value data (write_a_gpr before dst value)
  · rw [read_replace_next_pc]
    exact read_put _ _ _

theorem retire_back {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s)
    (kind : site.scalar = .JALR (0, .Regidx 1, zreg)) :
    let final := put (put (prepared c site m) .nextPC c.back) .PC c.back
    Single c site m final ∧ RegisterView final s := by
  let before := prepared c site m
  let profile := entry.profile before (stable.prepare site)
  let beforeView := view.set_next_pc (nextAddress c site)
  have link : before.regs.get? .x1 = some c.back :=
    ((stable.prepare site).1.registers .x1 rfl).trans entry.link
  refine ⟨single entry stable member rom pc ?_, (beforeView.set_next_pc _).set_pc _⟩
  apply retire_site member _ _ pc
  · change (executeScalar site.scalar).run before = _
    rw [kind, executeScalar]
    exact execute_return before c.back (nextAddress c site) link (read_put _ _ _)
      entry.backAligned profile.compressed profile.noLandingPads
  · exact read_put _ _ _

end Libp2p.Decay.RISCV64
