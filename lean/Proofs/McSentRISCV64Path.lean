import Proofs.McSentRISCV64Support
import Proofs.CheckAddrRISCV64Steps

namespace Libp2p.McSent.RISCV64
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)
open Libp2p.VarintGet.RISCV64 (execute_sll execute_bgeu read_zero)
open Libp2p.ShellSize.RISCV64 (execute_add execute_andi execute_addi execute_bltu)
open Libp2p.CheckAddr.RISCV64 (shift_left shift_right)

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem execute_srl (s after : Machine) (rs₂ rs₁ dst : regidx) (x y : Address)
    (a : (rX_bits rs₁).run s = .ok x s) (b : (rX_bits rs₂).run s = .ok y s)
    (write : (wX_bits dst (x >>> (y.toNat % 64))).run s = .ok () after) :
    (execute_RTYPE rs₂ rs₁ dst .SRL).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, a, b, RETIRE_SUCCESS]
  have shift : Sail.shift_bits_right x
      (Sail.BitVec.extractLsb y ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0) =
        x >>> (y.toNat % 64) := by
    change x >>> (y.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  simp only [run_pure]
  rw [shift, write]

private theorem shift_count (peer : Address) : (bitShift peer).toNat % 64 = (bitShift peer).toNat := by
  apply Nat.mod_eq_of_lt
  have h := shift_bound peer
  simp only [BitVec.ult, decide_eq_true_eq] at h
  change (bitShift peer).toNat < 63 at h
  omega

private theorem counter_test (d : CallData) :
    (d.word >>> d.amount.toNat &&& 3#64).toNat < (clamp d.config).toNat ↔ d.sends := by
  simpa only [CallData.sends, CallData.amount, BitVec.ult, decide_eq_true_eq, extractCounter,
    BitVec.ushiftRight_eq'] using room_iff d.word d.peer d.config

private theorem inc_word (d : CallData) (send : d.sends) :
    update d.word d.peer d.config = d.word + (1#64 <<< d.amount.toNat) := by
  rw [update_by_add, if_pos (show allowed _ _ _ from send), BitVec.shiftLeft_eq']
  rfl

private theorem get_pc {base : Address} (i j : Fin 25) (t : Machine)
    (rd : Register) (value : RegisterType rd)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t rd value).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

structure At (c : Call) (p : Placement) (initial : Machine) (i : Fin 25) (t : Machine) : Prop where
  stable : Stable p initial t
  image : ImageMapped (p.view t) c.base
  pc : t.regs.get? .PC = some (sitePC c.base i)

theorem At.write {c : Call} {p : Placement} {s t : Machine} {i j : Fin 25}
    (atSite : At c p s i t) (b : CallBoundary c p s)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (rd : Register) (v : RegisterType rd) (clobber : volatile rd = true) (neq : .nextPC ≠ rd)
    (handler : ∀ m : Machine, m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m rd v)) :
    At c p s j (writeAdvanced c.base i t rd v) ∧
      ClosedSingle c p i t (writeAdvanced c.base i t rd v) :=
  ⟨⟨stable_write atSite.stable _ i rd v clobber, imageAfterWrite i rd v atSite.image,
      get_pc i j t rd v adjacent⟩, closedWrite b atSite.stable atSite.image i atSite.pc rd v neq handler⟩

theorem At.load {c : Call} {p : Placement} {s t : Machine} {i j : Fin 25}
    (atSite : At c p s i t) (b : CallBoundary c p s)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (disp : BitVec 12) (src dst : regidx) (rd : Register) (clobber : volatile rd = true) (neq : .nextPC ≠ rd)
    (shape : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (pointer address : Address) (sum : pointer + sign_extend (m := 64) disp = address)
    (grant : Readable c.data address) (value : Address) (data : mappedBytes (p.view t) address 8 = value)
    (v : RegisterType rd)
    (readReg : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (writeReg : ∀ m : Machine, (wX_bits dst value).run m = .ok () (put m rd v)) :
    At c p s j (writeAdvanced c.base i t rd v) ∧ ClosedSingle c p i t (writeAdvanced c.base i t rd v) :=
  ⟨⟨stable_write atSite.stable _ i rd v clobber, imageAfterWrite _ _ _ atSite.image,
      get_pc i j t rd v adjacent⟩,
    closedLoad b atSite.stable atSite.image i atSite.pc disp src dst rd neq shape pointer address sum
      grant value data v readReg writeReg⟩

theorem At.store {c : Call} {p : Placement} {s t : Machine} {i j : Fin 25}
    (atSite : At c p s i t) (b : CallBoundary c p s)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (src dst : regidx) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (pointer a : Address) (sum : pointer + sign_extend (m := 64) disp = a)
    (region : a = c.data.slot ∨ a = c.data.output) (v : Address)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits dst).run m = .ok pointer m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok v m) :
    At c p s j (stored c.base (p.physical a) v i t) ∧ ClosedSingle c p i t (stored c.base (p.physical a) v i t) := by
  have step := closedStore b atSite.stable atSite.image i atSite.pc src dst disp shape pointer a sum region v readDst readVal
  refine ⟨⟨(stable_patch b (atSite.stable.put .nextPC _ rfl) region v).put .PC _ rfl,
    image_patched b atSite.image region v, ?_⟩, step⟩
  change (put (patchWord (prepared c.base i t) (p.physical a) v) .PC (sequentialTarget c.base i)).regs.get? .PC = _
  rw [← next_pc c.base i j adjacent]
  exact read_put _ _ _

theorem At.jump {c : Call} {p : Placement} {s t : Machine} {i j : Fin 25}
    (atSite : At c p s i t) (b : CallBoundary c p s)
    (handler : ∀ m : Machine, Stable p s m → m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m .nextPC (sitePC c.base j))) :
    At c p s j (jumpAdvanced c.base i t (sitePC c.base j)) ∧
      ClosedSingle c p i t (jumpAdvanced c.base i t (sitePC c.base j)) :=
  ⟨⟨stable_branch atSite.stable c.base i _, MemStable.image rfl atSite.image, read_put _ _ _⟩,
    closedJump b atSite.stable atSite.image i atSite.pc _ handler⟩

theorem At.fall {c : Call} {p : Placement} {s t : Machine} {i j : Fin 25}
    (atSite : At c p s i t) (b : CallBoundary c p s)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (handler : ∀ m : Machine, Stable p s m → m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) m) :
    At c p s j (fallthrough c.base i t) ∧ ClosedSingle c p i t (fallthrough c.base i t) := by
  refine ⟨⟨stable_fallthrough atSite.stable c.base i, MemStable.image rfl atSite.image, ?_⟩,
    closedFall b atSite.stable atSite.image i atSite.pc handler⟩
  rw [← next_pc c.base i j adjacent]
  exact read_put _ _ _

private theorem advanceRead (base : Address) (i : Fin 25) (u m : Machine)
    (regs : m.regs = (prepared base i u).regs) (reg : Register) (v : RegisterType reg)
    (different : reg ≠ .nextPC) (read : u.regs.get? reg = some v) :
    m.regs.get? reg = some v := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact read

private theorem readR1 (m : Machine) (v : Address) (known : m.regs.get? .x1 = some v) :
    (rX_bits (r 1)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x1 _ known] <;>
    exact run_read m .x1 _ known

private theorem readR5 (m : Machine) (v : Address) (known : m.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ known] <;>
    exact run_read m .x5 _ known

private theorem readR7 (m : Machine) (v : Address) (known : m.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 _ known] <;>
    exact run_read m .x7 _ known

private theorem readR10 (m : Machine) (v : Address) (known : m.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
    exact run_read m .x10 _ known

private theorem readR11 (m : Machine) (v : Address) (known : m.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
    exact run_read m .x11 _ known

private theorem readR12 (m : Machine) (v : Address) (known : m.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
    exact run_read m .x12 _ known

private theorem readR13 (m : Machine) (v : Address) (known : m.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
    exact run_read m .x13 _ known

private theorem readR14 (m : Machine) (v : Address) (known : m.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
    exact run_read m .x14 _ known

private theorem readR15 (m : Machine) (v : Address) (known : m.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
    exact run_read m .x15 _ known

private theorem readR16 (m : Machine) (v : Address) (known : m.regs.get? .x16 = some v) :
    (rX_bits (r 16)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x16 _ known] <;>
    exact run_read m .x16 _ known

private theorem readR17 (m : Machine) (v : Address) (known : m.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x17 _ known] <;>
    exact run_read m .x17 _ known

def Prefix (c : Call) (p : Placement) (sites : List (Fin 25)) (s t : Machine) : Prop :=
  ∀ events final, ClosedExecution c.base c.stop (PeerSafe c p) t events final →
    ClosedExecution c.base c.stop (PeerSafe c p) s (sites.map (projected c.base c.data) ++ events) final

theorem Prefix.append {c : Call} {p : Placement} {s t u : Machine} {a b : List (Fin 25)}
    (left : Prefix c p a s t) (right : Prefix c p b t u) :
    Prefix c p (a ++ b) s u := by
  intro events final run
  simpa only [List.map_append, List.append_assoc] using left _ final (right events final run)

private theorem prefixSite {c : Call} {p : Placement} {i : Fin 25} {s t : Machine}
    (step : ClosedSingle c p i s t) (event : observe c.base (siteAt i) s = projected c.base c.data i) :
    Prefix c p [i] s t := by
  intro events final tail
  simpa only [event, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using step.cons tail

private def prefixPath : List (Fin 25) := [0,1,2,3,4,5,6,7,8,9,10,11,12]

private theorem prefixSteps {c : Call} {p : Placement} {s : Machine} (b : CallBoundary c p s) :
    ∃ t, At c p s 13 t ∧ Prefix c p prefixPath s t ∧ t.mem = s.mem ∧
      t.regs.get? .x7 = some c.data.output ∧ t.regs.get? .x5 = some 3#64 ∧
      t.regs.get? .x17 = some c.data.config ∧ t.regs.get? .x14 = some c.data.slot ∧
      t.regs.get? .x13 = some c.data.amount ∧ t.regs.get? .x15 = some c.data.word ∧
      t.regs.get? .x16 = some (c.data.word >>> c.data.amount.toNat &&& 3#64) := by
  have site0 : At c p s 0 s := ⟨Stable.refl _ _, b.image, by simpa [sitePC, siteAt, sites] using b.initialPC⟩
  have read0_12 : s.regs.get? .x12 = some c.data.output :=
    b.initialOutput
  let a1 := writeAdvanced c.base 0 s .x7 c.data.output
  have ⟨site1, step0⟩ : At c p s 1 a1 ∧ ClosedSingle c p 0 s a1 := by
    apply At.write site0 b (by decide) .x7 c.data.output (by decide) (by decide)
    intro m regs
    apply execute_add m (r 0) (r 12) (r 7) _ _ _ (read_zero m) (readR12 m _ (advanceRead c.base 0 s m regs .x12 _ (by decide) read0_12))
    change (wX_bits (r 7) (0#64 + c.data.output)).run m = _
    rw [BitVec.zero_add]
    rfl
  have read1_11 : a1.regs.get? .x11 = some c.data.query :=
    (readAdvancedOther c.base 0 s .x7 .x11 c.data.output (by decide) (by decide) (by decide)).trans (b.initialQuery)
  let a2 := writeAdvanced c.base 1 a1 .x17 c.data.config
  have ⟨site2, step1⟩ : At c p s 2 a2 ∧ ClosedSingle c p 1 a1 a2 := by
    apply At.load site1 b (by decide) 8 (r 11) (r 17) .x17 (by decide) (by decide)
      rfl c.data.query (c.data.query + 8#64) rfl .config c.data.config
    · change mappedBytes (p.view s) (c.data.query + 8#64) 8 = _
      exact b.configWord
    · intro m regs
      exact (readR11 m _ (advanceRead c.base 1 a1 m regs .x11 _ (by decide) read1_11))
    · intro m
      rfl
  have event1 : observe c.base (siteAt 1) a1 = projected c.base c.data 1 := by
    simp [observe, dataRegister, siteAt, sites, projected, read1_11, sitePC]
  have read2_11 : a2.regs.get? .x11 = some c.data.query :=
    (readAdvancedOther c.base 1 a1 .x17 .x11 c.data.config (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 0 s .x7 .x11 c.data.output (by decide) (by decide) (by decide)).trans (b.initialQuery))
  let a3 := writeAdvanced c.base 2 a2 .x11 c.data.peer
  have ⟨site3, step2⟩ : At c p s 3 a3 ∧ ClosedSingle c p 2 a2 a3 := by
    apply At.load site2 b (by decide) 0 (r 11) (r 11) .x11 (by decide) (by decide)
      rfl c.data.query c.data.query (BitVec.add_zero _) .peer c.data.peer
    · change mappedBytes (p.view s) c.data.query 8 = _
      exact b.peerWord
    · intro m regs
      exact (readR11 m _ (advanceRead c.base 2 a2 m regs .x11 _ (by decide) read2_11))
    · intro m
      rfl
  have event2 : observe c.base (siteAt 2) a2 = projected c.base c.data 2 := by
    simp [observe, dataRegister, siteAt, sites, projected, read2_11, sitePC]
  have read3_11 : a3.regs.get? .x11 = some c.data.peer :=
    (readAdvancedSame c.base 2 a2 .x11 c.data.peer (by decide))
  let a4 := writeAdvanced c.base 3 a3 .x12 (c.data.peer >>> (5 : Nat))
  have ⟨site4, step3⟩ : At c p s 4 a4 ∧ ClosedSingle c p 3 a3 a4 := by
    apply At.write site3 b (by decide) .x12 (c.data.peer >>> (5 : Nat)) (by decide) (by decide)
    intro m regs
    apply shift_right m (r 11) (r 12) 5 _ (readR11 m _ (advanceRead c.base 3 a3 m regs .x11 _ (by decide) read3_11))
    rfl
  have read4_11 : a4.regs.get? .x11 = some c.data.peer :=
    (readAdvancedOther c.base 3 a3 .x12 .x11 (c.data.peer >>> (5 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 2 a2 .x11 c.data.peer (by decide)))
  let a5 := writeAdvanced c.base 4 a4 .x13 (c.data.peer &&& 31#64)
  have ⟨site5, step4⟩ : At c p s 5 a5 ∧ ClosedSingle c p 4 a4 a5 := by
    apply At.write site4 b (by decide) .x13 (c.data.peer &&& 31#64) (by decide) (by decide)
    intro m regs
    exact execute_andi m _ (r 11) (r 13) 31 _ (readR11 m _ (advanceRead c.base 4 a4 m regs .x11 _ (by decide) read4_11)) rfl
  have read5_13 : a5.regs.get? .x13 = some (c.data.peer &&& 31#64) :=
    (readAdvancedSame c.base 4 a4 .x13 (c.data.peer &&& 31#64) (by decide))
  let a6 := writeAdvanced c.base 5 a5 .x13 c.data.amount
  have ⟨site6, step5⟩ : At c p s 6 a6 ∧ ClosedSingle c p 5 a5 a6 := by
    apply At.write site5 b (by decide) .x13 c.data.amount (by decide) (by decide)
    intro m regs
    apply shift_left m (r 13) (r 13) 1 _ (readR13 m _ (advanceRead c.base 5 a5 m regs .x13 _ (by decide) read5_13))
    rfl
  have read6_10 : a6.regs.get? .x10 = some c.data.entry :=
    (readAdvancedOther c.base 5 a5 .x13 .x10 c.data.amount (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 4 a4 .x13 .x10 (c.data.peer &&& 31#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 3 a3 .x12 .x10 (c.data.peer >>> (5 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 2 a2 .x11 .x10 c.data.peer (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 1 a1 .x17 .x10 c.data.config (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 0 s .x7 .x10 c.data.output (by decide) (by decide) (by decide)).trans (b.initialEntry))))))
  let a7 := writeAdvanced c.base 6 a6 .x14 (c.data.entry + 80#64)
  have ⟨site7, step6⟩ : At c p s 7 a7 ∧ ClosedSingle c p 6 a6 a7 := by
    apply At.write site6 b (by decide) .x14 (c.data.entry + 80#64) (by decide) (by decide)
    intro m regs
    exact execute_addi m _ (r 10) (r 14) 80 _ (readR10 m _ (advanceRead c.base 6 a6 m regs .x10 _ (by decide) read6_10)) rfl
  have read7_12 : a7.regs.get? .x12 = some (c.data.peer >>> (5 : Nat)) :=
    (readAdvancedOther c.base 6 a6 .x14 .x12 (c.data.entry + 80#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 5 a5 .x13 .x12 c.data.amount (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 4 a4 .x13 .x12 (c.data.peer &&& 31#64) (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 3 a3 .x12 (c.data.peer >>> (5 : Nat)) (by decide)))))
  let a8 := writeAdvanced c.base 7 a7 .x12 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat))
  have ⟨site8, step7⟩ : At c p s 8 a8 ∧ ClosedSingle c p 7 a7 a8 := by
    apply At.write site7 b (by decide) .x12 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide) (by decide)
    intro m regs
    apply shift_left m (r 12) (r 12) 3 _ (readR12 m _ (advanceRead c.base 7 a7 m regs .x12 _ (by decide) read7_12))
    rfl
  have read8_14 : a8.regs.get? .x14 = some (c.data.entry + 80#64) :=
    (readAdvancedOther c.base 7 a7 .x12 .x14 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 6 a6 .x14 (c.data.entry + 80#64) (by decide)))
  have read8_12 : a8.regs.get? .x12 = some ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) :=
    (readAdvancedSame c.base 7 a7 .x12 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide))
  let a9 := writeAdvanced c.base 8 a8 .x14 c.data.slot
  have ⟨site9, step8⟩ : At c p s 9 a9 ∧ ClosedSingle c p 8 a8 a9 := by
    apply At.write site8 b (by decide) .x14 c.data.slot (by decide) (by decide)
    intro m regs
    apply execute_add m (r 14) (r 12) (r 14) _ _ _ (readR14 m _ (advanceRead c.base 8 a8 m regs .x14 _ (by decide) read8_14)) (readR12 m _ (advanceRead c.base 8 a8 m regs .x12 _ (by decide) read8_12))
    rw [counterAddress]
    rfl
  have read9_14 : a9.regs.get? .x14 = some c.data.slot :=
    (readAdvancedSame c.base 8 a8 .x14 c.data.slot (by decide))
  let a10 := writeAdvanced c.base 9 a9 .x15 c.data.word
  have ⟨site10, step9⟩ : At c p s 10 a10 ∧ ClosedSingle c p 9 a9 a10 := by
    apply At.load site9 b (by decide) 0 (r 14) (r 15) .x15 (by decide) (by decide)
      rfl c.data.slot c.data.slot (BitVec.add_zero _) .current c.data.word
    · change mappedBytes (p.view s) c.data.slot 8 = _
      exact b.counterWord
    · intro m regs
      exact (readR14 m _ (advanceRead c.base 9 a9 m regs .x14 _ (by decide) read9_14))
    · intro m
      rfl
  have event9 : observe c.base (siteAt 9) a9 = projected c.base c.data 9 := by
    change Observation.mk _ _ ((a9.regs.get? .x14).map fun v => (false, v + 0#64, 8)) = _
    rw [read9_14]
    simp [projected, sitePC, siteAt, sites]
  have read10_15 : a10.regs.get? .x15 = some c.data.word :=
    (readAdvancedSame c.base 9 a9 .x15 c.data.word (by decide))
  have read10_13 : a10.regs.get? .x13 = some c.data.amount :=
    (readAdvancedOther c.base 9 a9 .x15 .x13 c.data.word (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 8 a8 .x14 .x13 c.data.slot (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 7 a7 .x12 .x13 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 6 a6 .x14 .x13 (c.data.entry + 80#64) (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 5 a5 .x13 c.data.amount (by decide))))))
  let a11 := writeAdvanced c.base 10 a10 .x16 (c.data.word >>> c.data.amount.toNat)
  have ⟨site11, step10⟩ : At c p s 11 a11 ∧ ClosedSingle c p 10 a10 a11 := by
    apply At.write site10 b (by decide) .x16 (c.data.word >>> c.data.amount.toNat) (by decide) (by decide)
    intro m regs
    apply execute_srl m _ (r 13) (r 15) (r 16) _ _ (readR15 m _ (advanceRead c.base 10 a10 m regs .x15 _ (by decide) read10_15)) (readR13 m _ (advanceRead c.base 10 a10 m regs .x13 _ (by decide) read10_13))
    rw [show c.data.amount.toNat % 64 = c.data.amount.toNat from shift_count c.data.peer]
    rfl
  have read11_16 : a11.regs.get? .x16 = some (c.data.word >>> c.data.amount.toNat) :=
    (readAdvancedSame c.base 10 a10 .x16 (c.data.word >>> c.data.amount.toNat) (by decide))
  let a12 := writeAdvanced c.base 11 a11 .x16 (c.data.word >>> c.data.amount.toNat &&& 3#64)
  have ⟨site12, step11⟩ : At c p s 12 a12 ∧ ClosedSingle c p 11 a11 a12 := by
    apply At.write site11 b (by decide) .x16 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide) (by decide)
    intro m regs
    exact execute_andi m _ (r 16) (r 16) 3 _ (readR16 m _ (advanceRead c.base 11 a11 m regs .x16 _ (by decide) read11_16)) rfl
  let a13 := writeAdvanced c.base 12 a12 .x5 3#64
  have ⟨site13, step12⟩ : At c p s 13 a13 ∧ ClosedSingle c p 12 a12 a13 := by
    apply At.write site12 b (by decide) .x5 3#64 (by decide) (by decide)
    intro m regs
    exact execute_addi m _ (r 0) (r 5) 3 _ (read_zero m) rfl
  refine ⟨a13, site13, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro events final tail
    simp only [prefixPath, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [← event1]
    rw [← event2]
    rw [← event9]
    exact (step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons tail)))))))))))))
  · exact (readAdvancedOther c.base 12 a12 .x5 .x7 3#64 (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 11 a11 .x16 .x7 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 10 a10 .x16 .x7 (c.data.word >>> c.data.amount.toNat) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 9 a9 .x15 .x7 c.data.word (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 8 a8 .x14 .x7 c.data.slot (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 7 a7 .x12 .x7 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 6 a6 .x14 .x7 (c.data.entry + 80#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 5 a5 .x13 .x7 c.data.amount (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 4 a4 .x13 .x7 (c.data.peer &&& 31#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 3 a3 .x12 .x7 (c.data.peer >>> (5 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 2 a2 .x11 .x7 c.data.peer (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 1 a1 .x17 .x7 c.data.config (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 0 s .x7 c.data.output (by decide))))))))))))))
  · exact (readAdvancedSame c.base 12 a12 .x5 3#64 (by decide))
  · exact (readAdvancedOther c.base 12 a12 .x5 .x17 3#64 (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 11 a11 .x16 .x17 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 10 a10 .x16 .x17 (c.data.word >>> c.data.amount.toNat) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 9 a9 .x15 .x17 c.data.word (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 8 a8 .x14 .x17 c.data.slot (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 7 a7 .x12 .x17 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 6 a6 .x14 .x17 (c.data.entry + 80#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 5 a5 .x13 .x17 c.data.amount (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 4 a4 .x13 .x17 (c.data.peer &&& 31#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 3 a3 .x12 .x17 (c.data.peer >>> (5 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 2 a2 .x11 .x17 c.data.peer (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 1 a1 .x17 c.data.config (by decide)))))))))))))
  · exact (readAdvancedOther c.base 12 a12 .x5 .x14 3#64 (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 11 a11 .x16 .x14 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 10 a10 .x16 .x14 (c.data.word >>> c.data.amount.toNat) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 9 a9 .x15 .x14 c.data.word (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 8 a8 .x14 c.data.slot (by decide))))))
  · exact (readAdvancedOther c.base 12 a12 .x5 .x13 3#64 (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 11 a11 .x16 .x13 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 10 a10 .x16 .x13 (c.data.word >>> c.data.amount.toNat) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 9 a9 .x15 .x13 c.data.word (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 8 a8 .x14 .x13 c.data.slot (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 7 a7 .x12 .x13 ((c.data.peer >>> (5 : Nat)) <<< (3 : Nat)) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 6 a6 .x14 .x13 (c.data.entry + 80#64) (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 5 a5 .x13 c.data.amount (by decide)))))))))
  · exact (readAdvancedOther c.base 12 a12 .x5 .x15 3#64 (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 11 a11 .x16 .x15 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide) (by decide) (by decide)).trans ((readAdvancedOther c.base 10 a10 .x16 .x15 (c.data.word >>> c.data.amount.toNat) (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 9 a9 .x15 c.data.word (by decide)))))
  · exact (readAdvancedOther c.base 12 a12 .x5 .x16 3#64 (by decide) (by decide) (by decide)).trans ((readAdvancedSame c.base 11 a11 .x16 (c.data.word >>> c.data.amount.toNat &&& 3#64) (by decide)))

private theorem finish {c : Call} {p : Placement} {s t : Machine}
    (b : CallBoundary c p s) (site22 : At c p s 22 t)
    (output : t.regs.get? .x7 = some c.data.output)
    (verdict : t.regs.get? .x10 = some c.data.result) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) t
      ([22,23,24].map (projected c.base c.data)) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord t (p.physical c.data.output) c.data.result).mem := by
  let a23 := stored c.base (p.physical c.data.output) c.data.result 22 t
  have ⟨site23, step22⟩ : At c p s 23 a23 ∧ ClosedSingle c p 22 t a23 := by
    apply At.store site22 b (by decide) (r 10) (r 7) 0 rfl c.data.output c.data.output
      (BitVec.add_zero _) (.inr rfl) c.data.result
    · intro m regs
      exact readR7 m _ (advanceRead c.base 22 t m regs .x7 _ (by decide) output)
    · intro m regs
      exact readR10 m _ (advanceRead c.base 22 t m regs .x10 _ (by decide) verdict)
  let a24 := writeAdvanced c.base 23 a23 .x10 0#64
  have ⟨site24, step23⟩ : At c p s 24 a24 ∧ ClosedSingle c p 23 a23 a24 := by
    apply At.write site23 b (by decide) .x10 0 (by decide) (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  let final := jumpAdvanced c.base 24 a24 c.stop
  have step24 : ClosedSingle c p 24 a24 final := by
    apply closedJump b site24.stable site24.image 24 site24.pc c.stop
    intro m stablePrepared regs
    have link := (stablePrepared.1.registers .x1 rfl).trans b.initialReturn
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 24) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 24)
      link next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
  have event22 : observe c.base (siteAt 22) t = projected c.base c.data 22 := by
    change Observation.mk _ _ ((t.regs.get? .x7).map fun v => (true, v + 0#64, 8)) = _
    rw [output]
    simp [projected, sitePC, siteAt, sites]
  refine ⟨final, ?_, stable_branch site24.stable c.base 24 c.stop, ?_, ?_⟩
  · rw [List.map_cons, ← event22]
    exact step22.cons (step23.cons (step24.cons (.done final (read_put _ _ _))))
  · rw [show final = jumpAdvanced c.base 24 a24 c.stop from rfl,
      readJumped _ _ _ _ _ (by decide) (by decide)]
    exact readAdvancedSame _ _ _ _ _ (by decide)
  · exact patchWord_mem_congr _ _ _ _ rfl

private theorem readFall (base : Address) (i : Fin 25) (t : Machine)
    (dst : Register) (pc : .PC ≠ dst) (next : .nextPC ≠ dst) :
    (fallthrough base i t).regs.get? dst = t.regs.get? dst := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ (Ne.symm pc),
    read_put_other _ _ _ _ (Ne.symm next)]

private theorem clampSteps {c : Call} {p : Placement} {s t : Machine}
    (b : CallBoundary c p s) (at13 : At c p s 13 t)
    (cap : t.regs.get? .x17 = some c.data.config) (three : t.regs.get? .x5 = some 3#64) :
    ∃ u, At c p s 15 u ∧ Prefix c p ([13] ++ if c.data.config.toNat < 3 then [] else [14]) t u ∧
      u.mem = t.mem ∧ u.regs.get? .x17 = some (clamp c.data.config) ∧
      (∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x17 → u.regs.get? reg = t.regs.get? reg) := by
  have branch : ∀ m, Stable p s m → m.regs = (prepared c.base 13 t).regs →
      (executeScalar (siteAt 13).scalar).run m = .ok (.Retire_Success ())
        (if c.data.config.toNat < 3 then put m .nextPC (sitePC c.base 15) else m) := by
    intro m stable regs
    have pc := advanceRead c.base 13 t m regs .PC _ (by decide) at13.pc
    have aligned : Sail.BitVec.access (sitePC c.base 15) 0 = 0#1 :=
      aligned_offset c.base b.even 44 (by decide)
    exact execute_bltu m (sitePC c.base 13) c.data.config 3 (r 17) (r 5) 6 (sitePC c.base 15)
      pc (readR17 m _ (advanceRead c.base 13 t m regs .x17 _ (by decide) cap))
      (readR5 m _ (advanceRead c.base 13 t m regs .x5 _ (by decide) three))
      (by change c.base + 38#64 + 6#64 = c.base + 44#64; rw [BitVec.add_assoc]; rfl) aligned (b.profile m stable).1
  by_cases take : c.data.config.toNat < 3
  · let u := jumpAdvanced c.base 13 t (sitePC c.base 15)
    have ⟨site15, step⟩ : At c p s 15 u ∧ ClosedSingle c p 13 t u := by
      apply At.jump at13 b
      intro m stable regs
      simpa [take] using branch m stable regs
    refine ⟨u, site15, ?_, rfl, ?_, ?_⟩
    · simpa [take] using prefixSite step rfl
    · rw [readJumped _ _ _ _ _ (by decide) (by decide), clamp]
      simpa [BitVec.ult, take] using cap
    · intro reg npc nnext _
      exact readJumped _ _ _ _ _ (Ne.symm npc) (Ne.symm nnext)
  · let v := fallthrough c.base 13 t
    have ⟨site14, step13⟩ : At c p s 14 v ∧ ClosedSingle c p 13 t v := by
      apply At.fall at13 b (by decide)
      intro m stable regs
      simpa [take] using branch m stable regs
    have threeV := (readFall c.base 13 t .x5 (by decide) (by decide)).trans three
    let u := writeAdvanced c.base 14 v .x17 3#64
    have ⟨site15, step14⟩ : At c p s 15 u ∧ ClosedSingle c p 14 v u := by
      apply At.write site14 b (by decide) .x17 3 (by decide) (by decide)
      intro m regs
      apply execute_add m (r 0) (r 5) (r 17) _ _ _ (read_zero m)
        (readR5 m _ (advanceRead c.base 14 v m regs .x5 _ (by decide) threeV))
      rfl
    refine ⟨u, site15, ?_, rfl, ?_, ?_⟩
    · simpa only [if_neg take] using (prefixSite step13 rfl).append (prefixSite step14 rfl)
    · simpa [clamp, BitVec.ult, take] using (readAdvancedSame c.base 14 v .x17 3 (by decide))
    · intro reg npc nnext n17
      exact (readAdvancedOther c.base 14 v .x17 reg 3 (Ne.symm npc) (Ne.symm nnext)
        (Ne.symm n17)).trans (readFall c.base 13 t reg (Ne.symm npc) (Ne.symm nnext))

private theorem allowedSteps {c : Call} {p : Placement} {s t : Machine}
    (b : CallBoundary c p s) (at17 : At c p s 17 t) (yes : c.data.sends)
    (output : t.regs.get? .x7 = some c.data.output)
    (slot : t.regs.get? .x14 = some c.data.slot)
    (amount : t.regs.get? .x13 = some c.data.amount)
    (word : t.regs.get? .x15 = some c.data.word) :
    ∃ u, At c p s 22 u ∧ Prefix c p [17,18,19,20,21] t u ∧
      u.regs.get? .x7 = some c.data.output ∧ u.regs.get? .x10 = some c.data.result ∧
      u.mem = (patchWord t (p.physical c.data.slot) (update c.data.word c.data.peer c.data.config)).mem := by
  let a18 := writeAdvanced c.base 17 t .x5 1#64
  have ⟨site18, step17⟩ : At c p s 18 a18 ∧ ClosedSingle c p 17 t a18 := by
    apply At.write at17 b (by decide) .x5 1 (by decide) (by decide)
    intro m _
    exact execute_addi m _ (r 0) (r 5) 1 0 (read_zero m) rfl
  have one18 := readAdvancedSame c.base 17 t .x5 1 (by decide)
  have amount18 := (readAdvancedOther c.base 17 t .x5 .x13 1 (by decide) (by decide)
    (by decide)).trans amount
  let mask := 1#64 <<< c.data.amount.toNat
  let a19 := writeAdvanced c.base 18 a18 .x5 mask
  have ⟨site19, step18⟩ : At c p s 19 a19 ∧ ClosedSingle c p 18 a18 a19 := by
    apply At.write site18 b (by decide) .x5 mask (by decide) (by decide)
    intro m regs
    apply execute_sll m (put m .x5 mask) (r 13) (r 5) (r 5) 1 c.data.amount
    · exact readR5 m _ (advanceRead c.base 18 a18 m regs .x5 _ (by decide) one18)
    · exact readR13 m _ (advanceRead c.base 18 a18 m regs .x13 _ (by decide) amount18)
    · rw [show c.data.amount.toNat % 64 = c.data.amount.toNat from shift_count c.data.peer]
      rfl
  have mask19 := readAdvancedSame c.base 18 a18 .x5 mask (by decide)
  have word19 := (readAdvancedOther c.base 18 a18 .x5 .x15 mask (by decide) (by decide)
    (by decide)).trans ((readAdvancedOther c.base 17 t .x5 .x15 1 (by decide) (by decide) (by decide)).trans word)
  let changed := update c.data.word c.data.peer c.data.config
  let a20 := writeAdvanced c.base 19 a19 .x15 changed
  have ⟨site20, step19⟩ : At c p s 20 a20 ∧ ClosedSingle c p 19 a19 a20 := by
    apply At.write site19 b (by decide) .x15 changed (by decide) (by decide)
    intro m regs
    apply execute_add m (r 15) (r 5) (r 15) _ _ _
      (readR15 m _ (advanceRead c.base 19 a19 m regs .x15 _ (by decide) word19))
      (readR5 m _ (advanceRead c.base 19 a19 m regs .x5 _ (by decide) mask19))
    change (wX_bits (r 15) (c.data.word + mask)).run m = .ok () (put m .x15 changed)
    rw [show changed = c.data.word + mask from inc_word c.data yes]
    rfl
  have slot20 := (readAdvancedOther c.base 19 a19 .x15 .x14 changed (by decide) (by decide)
    (by decide)).trans ((readAdvancedOther c.base 18 a18 .x5 .x14 mask (by decide) (by decide)
    (by decide)).trans ((readAdvancedOther c.base 17 t .x5 .x14 1 (by decide) (by decide) (by decide)).trans slot))
  have changed20 := readAdvancedSame c.base 19 a19 .x15 changed (by decide)
  let a21 := stored c.base (p.physical c.data.slot) changed 20 a20
  have ⟨site21, step20⟩ : At c p s 21 a21 ∧ ClosedSingle c p 20 a20 a21 := by
    apply At.store site20 b (by decide) (r 15) (r 14) 0 rfl c.data.slot c.data.slot
      (BitVec.add_zero _) (.inl rfl) changed
    · intro m regs
      exact readR14 m _ (advanceRead c.base 20 a20 m regs .x14 _ (by decide) slot20)
    · intro m regs
      exact readR15 m _ (advanceRead c.base 20 a20 m regs .x15 _ (by decide) changed20)
  have event20 : observe c.base (siteAt 20) a20 = projected c.base c.data 20 := by
    change Observation.mk _ _ ((a20.regs.get? .x14).map fun v => (true, v + 0#64, 8)) = _
    rw [slot20]
    simp [projected, sitePC, siteAt, sites]
  let a22 := writeAdvanced c.base 21 a21 .x10 1#64
  have ⟨site22, step21⟩ : At c p s 22 a22 ∧ ClosedSingle c p 21 a21 a22 := by
    apply At.write site21 b (by decide) .x10 1 (by decide) (by decide)
    intro m _
    exact execute_addi m _ (r 0) (r 10) 1 0 (read_zero m) rfl
  refine ⟨a22, site22, ?_, ?_, ?_, ?_⟩
  · exact ((((prefixSite step17 rfl).append (prefixSite step18 rfl)).append (prefixSite step19 rfl)).append
      (prefixSite step20 event20)).append (prefixSite step21 rfl)
  · exact (readAdvancedOther c.base 21 a21 .x10 .x7 1 (by decide) (by decide) (by decide)).trans
      ((readStoredOutput c.base (p.physical c.data.slot) changed 20 a20 .x7 (by decide) (by decide)).trans
      ((readAdvancedOther c.base 19 a19 .x15 .x7 changed (by decide) (by decide) (by decide)).trans
      ((readAdvancedOther c.base 18 a18 .x5 .x7 mask (by decide) (by decide) (by decide)).trans
      ((readAdvancedOther c.base 17 t .x5 .x7 1 (by decide) (by decide) (by decide)).trans output))))
  · rw [CallData.result, McSent.result, if_pos (show allowed c.data.word c.data.peer c.data.config from yes)]
    exact readAdvancedSame c.base 21 a21 .x10 1 (by decide)
  · exact patchWord_mem_congr _ _ _ _ rfl

theorem sequential {c : Call} {p : Placement} {s : Machine} (b : CallBoundary c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (callTrace c.base c.data) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (c.data.reference p.physical s).mem := by
  obtain ⟨t, site13, pre, memT, outT, three, config, slotT, amountT, wordT, countT⟩ := prefixSteps b
  obtain ⟨u, site15, clamped, memU, cap, frame⟩ := clampSteps b site13 config three
  let v := writeAdvanced c.base 15 u .x10 0#64
  have ⟨site16, step15⟩ : At c p s 16 v ∧ ClosedSingle c p 15 u v := by
    apply At.write site15 b (by decide) .x10 0 (by decide) (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have quiet : ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → v.regs.get? reg = u.regs.get? reg :=
    fun reg hpc hn hd => readAdvancedOther c.base 15 u .x10 reg 0 (Ne.symm hpc) (Ne.symm hn) (Ne.symm hd)
  let count := c.data.word >>> c.data.amount.toNat &&& 3#64
  have countV : v.regs.get? .x16 = some count := (quiet .x16 (by decide) (by decide) (by decide)).trans
    ((frame .x16 (by decide) (by decide) (by decide)).trans countT)
  have capV := (quiet .x17 (by decide) (by decide) (by decide)).trans cap
  have outV := (quiet .x7 (by decide) (by decide) (by decide)).trans ((frame .x7 (by decide) (by decide) (by decide)).trans outT)
  have slotV := (quiet .x14 (by decide) (by decide) (by decide)).trans ((frame .x14 (by decide) (by decide) (by decide)).trans slotT)
  have amountV := (quiet .x13 (by decide) (by decide) (by decide)).trans ((frame .x13 (by decide) (by decide) (by decide)).trans amountT)
  have wordV := (quiet .x15 (by decide) (by decide) (by decide)).trans ((frame .x15 (by decide) (by decide) (by decide)).trans wordT)
  have memV : v.mem = s.mem := memU.trans memT
  have branch : ∀ m, Stable p s m → m.regs = (prepared c.base 16 v).regs →
      (executeScalar (siteAt 16).scalar).run m = .ok (.Retire_Success ())
        (if (clamp c.data.config).toNat ≤ count.toNat then put m .nextPC (sitePC c.base 22) else m) := by
    intro m stable regs
    exact execute_bgeu m (sitePC c.base 16) count (clamp c.data.config) (r 16) (r 17) 16 (sitePC c.base 22)
      (advanceRead c.base 16 v m regs .PC _ (by decide) site16.pc)
      (readR16 m _ (advanceRead c.base 16 v m regs .x16 _ (by decide) countV))
      (readR17 m _ (advanceRead c.base 16 v m regs .x17 _ (by decide) capV))
      (by change c.base + 46#64 + 16#64 = c.base + 62#64; rw [BitVec.add_assoc]; rfl)
      (aligned_offset c.base b.even 62 (by decide)) (b.profile m stable).1
  by_cases yes : c.data.sends
  · have take : ¬(clamp c.data.config).toNat ≤ count.toNat := Nat.not_le.mpr ((counter_test c.data).2 yes)
    let w := fallthrough c.base 16 v
    have ⟨site17, step16⟩ : At c p s 17 w ∧ ClosedSingle c p 16 v w := by
      apply At.fall site16 b (by decide)
      intro m stable regs
      simpa only [if_neg take] using branch m stable regs
    obtain ⟨x, site22, inc, outX, resultX, memX⟩ := allowedSteps b site17 yes
      ((readFall _ _ _ _ (by decide) (by decide)).trans outV)
      ((readFall _ _ _ _ (by decide) (by decide)).trans slotV)
      ((readFall _ _ _ _ (by decide) (by decide)).trans amountV)
      ((readFall _ _ _ _ (by decide) (by decide)).trans wordV)
    obtain ⟨final, rest, stable, zero, mem⟩ := finish b site22 outX resultX
    have memory := patchWord_mem_congr x
      (patchWord s (p.physical c.data.slot) (update c.data.word c.data.peer c.data.config))
      (p.physical c.data.output) c.data.result (memX.trans (patchWord_mem_congr _ _ _ _ memV))
    refine ⟨final, ?_, stable, zero, ?_⟩
    · unfold callTrace path
      rw [if_pos yes]
      simpa only [prefixPath, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        List.append_assoc] using pre _ final (clamped _ final (step15.cons (step16.cons (inc _ final rest))))
    · simpa only [CallData.reference, if_pos yes] using mem.trans memory
  · have take : (clamp c.data.config).toNat ≤ count.toNat :=
      Nat.le_of_not_gt (fun h => yes ((counter_test c.data).1 h))
    let w := jumpAdvanced c.base 16 v (sitePC c.base 22)
    have ⟨site22, step16⟩ : At c p s 22 w ∧ ClosedSingle c p 16 v w := by
      apply At.jump site16 b
      intro m stable regs
      simpa only [if_pos take] using branch m stable regs
    have outW : w.regs.get? .x7 = some c.data.output := (readJumped _ _ _ _ _ (by decide) (by decide)).trans outV
    have resultW : w.regs.get? .x10 = some c.data.result := by
      have noSend : ¬allowed c.data.word c.data.peer c.data.config := yes
      rw [CallData.result, McSent.result, if_neg noSend]
      exact (readJumped _ _ _ _ _ (by decide) (by decide)).trans (readAdvancedSame _ _ _ _ _ (by decide))
    obtain ⟨final, rest, stable, zero, mem⟩ := finish b site22 outW resultW
    refine ⟨final, ?_, stable, zero, ?_⟩
    · unfold callTrace path
      rw [if_neg yes]
      simpa only [prefixPath, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        List.append_assoc] using pre _ final (clamped _ final (step15.cons (step16.cons rest)))
    · simpa only [CallData.reference, if_neg yes] using mem.trans (patchWord_mem_congr _ _ _ _ memV)

end Libp2p.McSent.RISCV64
