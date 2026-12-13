import Models.BehaviourPenaltyRISCV64
import Reference.BehaviourPenalty

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

abbrev Site := YamuxHeader.RISCV64.Site

def lower (i : instruction) : instruction :=
  match expand i with
  | some (.ExecuteAs scalar) => scalar
  | _ => i

def scalarSites : List Site :=
  sites.map fun (offset, encoding, i) => ⟨offset, encoding, i, lower i⟩

structure ScalarState where
  regs : regidx → Word
  readWord : Word → Word
  store : Option (Word × Word) := none
  flags : BitVec 5 := 0

def ScalarState.read (s : ScalarState) (r : regidx) : Word :=
  if r == zreg then 0 else s.regs r

def ScalarState.write (s : ScalarState) (r : regidx) (value : Word) : ScalarState :=
  {s with regs := fun q => if r == q then value else s.regs q}

def registerResult (op : rop) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .ADD => a + b
  | .SUB => a - b
  | .SLT => zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b))
  | .SLTU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b))
  | .AND => a &&& b
  | .OR => a ||| b
  | .XOR => a ^^^ b
  | .SLL => Sail.shift_bits_left a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRL => Sail.shift_bits_right a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRA => shift_bits_right_arith a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)

def immediateResult (op : iop) (a : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  let b := sign_extend (m := 64) imm
  match op with
  | .ADDI => a + b
  | .SLTI => zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b))
  | .SLTIU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b))
  | .ANDI => a &&& b
  | .ORI => a ||| b
  | .XORI => a ^^^ b

def shiftResult (op : sop) (a : BitVec 64) (imm : BitVec 6) : BitVec 64 :=
  match op with
  | .SLLI => Sail.shift_bits_left a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRLI => Sail.shift_bits_right a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRAI => shift_bits_right_arith a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)

def branchTaken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLT => zopz0zI_s a b
  | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b
  | .BGEU => zopz0zKzJ_u a b

inductive StepTarget where
  | offset (offset : Nat)
  | link (address : Word)

def scalarStep (site : Site) (s : ScalarState) : Option (StepTarget × ScalarState) :=
  let fall := site.offset + site.encoding.width
  let advance := fun t => some (.offset fall, t)
  match site.scalar with
  | .RTYPE (rhs, lhs, dst, op) =>
    advance (s.write dst (registerResult op (s.read lhs) (s.read rhs)))
  | .ITYPE (imm, src, dst, op) => advance (s.write dst (immediateResult op (s.read src) imm))
  | .SHIFTIOP (imm, src, dst, op) => advance (s.write dst (shiftResult op (s.read src) imm))
  | .UTYPE (imm, dst, .LUI) => advance (s.write dst (sign_extend (m := 64) (imm ++ 0#12)))
  | .BTYPE (imm, rhs, lhs, op) =>
    some (.offset (if branchTaken op (s.read lhs) (s.read rhs) then
      (Int.ofNat site.offset + imm.toInt).toNat else fall), s)
  | .JAL (imm, dst) =>
    if dst == zreg then some (.offset (Int.ofNat site.offset + imm.toInt).toNat, s) else none
  | .LOAD (imm, src, dst, false, 8) =>
    if imm = 0 then advance (s.write dst (s.readWord (s.read src))) else none
  | .STORE (imm, src, dst, 8) =>
    if imm = 0 then advance {s with store := some (s.read dst, s.read src)} else none
  | .CSRReg (selector, src, dst, .CSRRS) =>
    if selector = 1#12 ∧ dst == zreg then
      advance {s with flags := s.flags ||| (s.read src).setWidth 5}
    else none
  | .JALR (imm, src, dst) =>
    if imm = 0 ∧ dst == zreg then some (.link (s.read src &&& ~~~1#64), s)
    else none
  | _ => none

def siteAt (offset : Nat) : Option Site := scalarSites.find? (fun site => site.offset == offset)

def runUntil (stop : Nat) : Nat → Nat → ScalarState → Option (List Nat × ScalarState)
  | remaining, offset, s =>
    if offset = stop then some ([], s)
    else match remaining with
    | 0 => none
    | fuel + 1 => do
      let site ← siteAt offset
      let (target, after) ← scalarStep site s
      match target with
      | .offset next =>
        let (path, final) ← runUntil stop fuel next after
        pure (site.offset :: path, final)
      | .link _ => none

theorem runUntil_done (stop remaining : Nat) (s : ScalarState) :
    runUntil stop remaining stop s = some ([], s) := by
  cases remaining <;> simp [runUntil]

theorem runUntil_step {stop remaining offset : Nat} {s t : ScalarState}
    {site : Site} {next : Nat} (different : offset ≠ stop)
    (fetched : siteAt offset = some site)
    (step : scalarStep site s = some (.offset next, t)) :
    runUntil stop (remaining + 1) offset s =
      (runUntil stop remaining next t).map (fun (path, final) => (site.offset :: path, final)) := by
  rw [runUntil]
  simp [different, fetched, step, Option.map]
  cases runUntil stop remaining next t <;> rfl

private theorem unfolding {stop fuel offset : Nat} {s t : ScalarState} {path : List Nat}
    (h : offset ≠ stop) (ok : runUntil stop (fuel+1) offset s = some (path,t)) :
    ∃ site next stage tail, siteAt offset = some site ∧ site.offset = offset ∧
      scalarStep site s = some (.offset next,stage) ∧ runUntil stop fuel next stage = some (tail,t) ∧
      path = offset :: tail := by
  rw [runUntil, if_neg h] at ok
  cases fetched : siteAt offset with
  | none => simp [fetched] at ok
  | some site =>
    have address : site.offset = offset := beq_iff_eq.mp (List.find?_some (p := fun loc : Site => loc.offset == offset) fetched)
    cases stepping : scalarStep site s with
    | none => simp [fetched, stepping] at ok
    | some got =>
      obtain ⟨next, stage⟩ := got
      cases next with
      | link back => simp [fetched, stepping] at ok
      | offset next =>
        cases run : runUntil stop fuel next stage with
        | none => simp [fetched, stepping, run] at ok
        | some result =>
          obtain ⟨tail, final⟩ := result
          simp [fetched, stepping, run, address] at ok
          obtain ⟨rfl, rfl⟩ := ok
          exact ⟨site, next, stage, tail, rfl, address, stepping, run, rfl⟩

theorem runUntil_extend {stop fuel offset : Nat} {s t : ScalarState} {path : List Nat}
    (run : runUntil stop fuel offset s = some (path,t)) (extra : Nat) :
    runUntil stop (fuel+extra) offset s = some (path,t) := by
  induction fuel generalizing offset s path with
  | zero =>
    by_cases same : offset = stop
    · subst offset
      rw [runUntil_done] at run ⊢
      exact run
    · simp [runUntil, same] at run
  | succ fuel ih =>
    by_cases same : offset = stop
    · subst offset
      rw [runUntil_done] at run ⊢
      exact run
    · obtain ⟨site, next, stage, tail, fetch, addr, step, rest, rfl⟩ := unfolding same run
      rw [show fuel.succ + extra = (fuel+extra)+1 by omega, runUntil_step same fetch step,
        ih rest, addr]
      rfl

theorem runUntil_length {stop fuel offset : Nat} {s t : ScalarState} {path : List Nat}
    (run : runUntil stop fuel offset s = some (path,t)) : path.length ≤ fuel := by
  induction fuel generalizing offset s path with
  | zero =>
    by_cases atStop : offset = stop
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl,rfl⟩ := Option.some.inj run
      exact Nat.le_refl _
    · simp [runUntil, atStop] at run
  | succ fuel ih =>
    by_cases atStop : offset = stop
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl,rfl⟩ := Option.some.inj run
      exact Nat.zero_le _
    · obtain ⟨_,next,stage,tail,_,_,_,remaining,rfl⟩ := unfolding atStop run
      exact Nat.succ_le_succ (ih remaining)

theorem runUntil_unique {stop f g offset : Nat} {s t u : ScalarState} {path a : List Nat}
    (one : runUntil stop f offset s = some (path,t)) (two : runUntil stop g offset s = some (a,u)) :
    path = a := by
  have e := runUntil_extend one g
  have h := runUntil_extend two f
  rw [Nat.add_comm g f, e] at h
  exact congrArg Prod.fst (Option.some.inj h)

theorem runUntil_compose {mid stop fuel rest offset : Nat} {s t out : ScalarState} {one two : List Nat}
    (first : runUntil mid fuel offset s = some (one,t)) (later : runUntil stop rest mid t = some (two,out))
    (separate : stop ∉ one) :
    runUntil stop (fuel+rest) offset s = some (one++two,out) := by
  induction fuel generalizing offset s one with
  | zero =>
    by_cases same : offset = mid
    · subst offset
      rw [runUntil_done] at first
      obtain ⟨rfl,rfl⟩ := Option.some.inj first
      simpa using later
    · simp [runUntil, same] at first
  | succ fuel ih =>
    by_cases same : offset = mid
    · subst offset
      rw [runUntil_done] at first
      obtain ⟨rfl,rfl⟩ := Option.some.inj first
      rw [Nat.add_comm]
      exact runUntil_extend later _
    · obtain ⟨site, next, stage, tail, fetch, addr, step, suffix, rfl⟩ := unfolding same first
      have distinct : offset ≠ stop := fun eq => separate (eq ▸ List.mem_cons_self)
      have noStop : stop ∉ tail := fun h => separate (List.mem_cons_of_mem _ h)
      rw [show fuel.succ + rest = (fuel+rest)+1 by omega, runUntil_step distinct fetch step,
        ih suffix noStop, addr]
      rfl

end Libp2p.BehaviourPenalty.RISCV64
