import Models.ObservedX86_64
import Proofs.VarintPutX86_64
import Reference.Observed

namespace Libp2p.Observed.X86_64

open X86

def run (sites : List Nat) (s : Cpu) : Cpu :=
  sites.foldl (fun state i => step instructions[i]! state) s

def ipv6 (s : Cpu) : Bool := s.mem.readSize .q s.regs.rdi == 6
def quic (s : Cpu) : Bool := s.mem.readSize .q s.regs.rsi != 0

def clear (m : Mem) (out : Val) : Mem :=
  ((m.writeSize .q (out + 8) 0).writeSize .q (out + 16) 0).writeSize .q (out + 24) 0

private theorem mask_word (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
theorem start_effect (s : Cpu) (running : s.ms = none) :
    let t := run (List.range 11) s
    t.regs = { s.regs with
      r8 := s.mem.readSize .q s.regs.rsi,
      r9 := s.mem.readSize .q s.regs.rdi, r10 := s.mem.readSize .q (s.regs.rdi + 8),
      rax := s.mem.readSize .q (s.regs.rdi + 16), r11 := s.mem.readSize .q (s.regs.rdi + 24),
      rdi := s.regs.rdx, rdx := s.regs.rdx + 8 } ∧
    t.mem = clear s.mem s.regs.rdx ∧ t.rip = s.rip + 53 ∧ t.ms = none ∧
    t.flags.zf = ipv6 s := by
  simp only [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl, run,
    List.foldl_cons, List.foldl_nil, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags,
    Flags.add, Flags.addResult, Flags.sub, Flags.fromResult, Value.trunc, Size.mask,
    mask_word, BitVec.add_assoc, clear, ipv6, Value.isZero, Flags.subResult]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun eq => ?_, fun eq => by rw [eq, BitVec.sub_self]⟩
  simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (fun x : Val => x + 6#64) eq

private def ipSites (ipv6 : Bool) : List Nat :=
  11 :: if ipv6 then [16, 17, 18, 19] else [12, 13, 14, 15]

private def ipMem (s : Cpu) (v6 : Bool) : Mem :=
  let dst := s.regs.rdx
  if v6 then
    ((s.mem.writeSize .b dst 41).writeSize .q (dst + 1) s.regs.rax).writeSize .q (dst + 9) s.regs.r11
  else
    (s.mem.writeSize .b dst 4).writeSize .d (dst + 1) (Value.trunc .d s.regs.rax)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
private theorem ip_effect (s : Cpu) (v6 : Bool) (running : s.ms = none) (flag : s.flags.zf = v6)
    (canonical6 : canonical (s.rip + 14#64) = true) (canonical4 : canonical (s.rip + 29#64) = true) :
    let t := run (ipSites v6) s
    t.regs = { s.regs with rdx := s.regs.rdx + if v6 then 17 else 5 } ∧
    t.mem = ipMem s v6 ∧ t.rip = s.rip + 29 ∧ t.ms = none := by
  cases v6 <;>
    simp only [ipSites, run, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ,
      List.foldl_cons, List.foldl_nil, if_true, if_false, Bool.false_eq_true] <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cc.eval, flag,
      Cpu.setRip, Cpu.setRipChecked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags,
      Flags.add, Flags.addResult, Value.trunc, Size.mask, mask_word, BitVec.add_assoc, ipMem,
      canonical6, canonical4]

private def transportSites (quic : Bool) : List Nat :=
  [20, 21] ++ if quic then [25, 26, 27] else [22, 23, 24]

private def transportMem (s : Cpu) (quic : Bool) : Mem :=
  let dst := s.regs.rdx
  if quic then (s.mem.writeSize .b dst 145).writeSize .b (dst + 1) 2
  else s.mem.writeSize .b dst 6

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
private theorem transport_effect (s : Cpu) (q : Bool) (running : s.ms = none)
    (selector : (s.regs.r8 != 0) = q)
    (canonicalQ : canonical (s.rip + 13#64) = true) (canonicalT : canonical (s.rip + 24#64) = true) :
    let t := run (transportSites q) s
    t.regs = { s.regs with rdx := s.regs.rdx + if q then 2 else 1 } ∧
    t.mem = transportMem s q ∧ t.rip = s.rip + 24 ∧ t.ms = none := by
  cases q <;> simp at selector <;>
    simp only [transportSites, run, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ,
      List.foldl_cons, List.foldl_nil, if_true, if_false, Bool.false_eq_true, List.cons_append, List.nil_append] <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cc.eval,
      Cpu.setRip, Cpu.setRipChecked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit,
      Flags.logic, Flags.fromResult, Flags.add, Flags.addResult, Value.isZero,
      Value.trunc, Size.mask, mask_word, BitVec.add_assoc, transportMem,
      canonicalQ, canonicalT, selector]

private def portSites : List Nat := [28, 29, 30, 31, 32, 33]

private def portMem (s : Cpu) : Mem :=
  let p := s.regs.rdx
  let port := s.regs.r10
  (s.mem.writeSize .b p (Value.trunc .b (port >>> 8))).writeSize .b (p + 1) (Value.trunc .b port)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
private theorem port_effect (s : Cpu) (running : s.ms = none) :
    let t := run portSites s
    t.regs = { s.regs with
      rax := s.regs.r10, rcx := Value.trunc .d (s.regs.r10) >>> 8, rdx := s.regs.rdx + 2 } ∧
    t.mem = portMem s ∧ t.rip = s.rip + 17 ∧ t.ms = none := by
  simp only [portSites, run, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit,
    Flags.shiftCount, Flags.add, Flags.addResult, Value.trunc, Size.mask, mask_word,
    BitVec.add_assoc, portMem]
  simp [BitVec.and_assoc, BitVec.ushiftRight_and_distrib]

private def endSites (q : Bool) : List Nat := [34, 35] ++ if q then [36, 37, 38] else []

private def endMem (s : Cpu) (q : Bool) : Mem :=
  if q then (s.mem.writeSize .b s.regs.rdx 205).writeSize .b (s.regs.rdx + 1) 3 else s.mem

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
private theorem end_effect (s : Cpu) (q : Bool) (running : s.ms = none)
    (selector : (s.regs.r8 != 0) = q) (canonicalT : canonical (s.rip + 16#64) = true) :
    let t := run (endSites q) s
    t.regs = { s.regs with rdx := s.regs.rdx + if q then 2 else 0 } ∧
    t.mem = endMem s q ∧ t.rip = s.rip + 16 ∧ t.ms = none := by
  cases q <;> simp at selector <;>
    simp only [endSites, run, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ,
      List.foldl_cons, List.foldl_nil, if_true, if_false, Bool.false_eq_true, List.cons_append, List.nil_append] <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cc.eval,
      Cpu.setRip, Cpu.setRipChecked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit,
      Flags.logic, Flags.fromResult, Flags.add, Flags.addResult, Value.isZero,
      Value.trunc, Size.mask, mask_word, BitVec.add_assoc, endMem, canonicalT, selector]
  cases h : s.regs <;> simp_all

private def headerSites : List Nat := [39, 40, 41, 42]
private def returnSites : List Nat := [43]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
private theorem header_effect (s : Cpu) (running : s.ms = none) :
    let t := run headerSites s
    let length := s.regs.rdx - s.regs.rdi - 8
    t.regs = { s.regs with rax := 0, rdx := length } ∧
    t.mem = s.mem.writeSize .q s.regs.rdi length ∧ t.rip = s.rip + 12 ∧ t.ms = none := by
  simp only [headerSites, run, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit,
    Flags.logic, Flags.subResult, Value.trunc, Size.mask, mask_word, BitVec.add_assoc]

private def decodedBody (v6 q : Bool) : List Nat :=
  List.range 11 ++ ipSites v6 ++ transportSites q ++ portSites ++ endSites q ++ headerSites

private theorem run_append (a b : List Nat) (s : Cpu) :
    run (a ++ b) s = run b (run a s) := List.foldl_append

def bodyMemory (s : Cpu) : Mem :=
  let out := s.regs.rdx
  let v6 := ipv6 s
  let q := quic s
  let first := out + 8
  let afterIP := first + if v6 then 17 else 5
  let afterTag := afterIP + if q then 2 else 1
  let afterPort := afterTag + 2
  let finish := afterPort + if q then 2 else 0
  let ipRegs := { s.regs with
    rdx := first
    rax := s.mem.readSize .q (s.regs.rdi + 16)
    r11 := s.mem.readSize .q (s.regs.rdi + 24) }
  let ip := ipMem { s with mem := clear s.mem out, regs := ipRegs } v6
  let tag := transportMem { s with mem := ip, regs := { s.regs with rdx := afterIP } } q
  let portRegs := { s.regs with rdx := afterTag, r10 := s.mem.readSize .q (s.regs.rdi + 8) }
  let port := portMem { s with mem := tag, regs := portRegs }
  (endMem { s with mem := port, regs := { s.regs with rdx := afterPort } } q)
    |>.writeSize .q out (finish - out - 8)

def savedRegs (r : Regs) : Regs :=
  { r with rax := 0, rcx := 0, rdx := 0, rdi := 0, rsp := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0 }

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem body_effect (s : Cpu) (running : s.ms = none)
    (can : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true) :
    let t := run (decodedBody (ipv6 s) (quic s)) s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = bodyMemory s ∧
      t.rip = s.rip + 151 ∧ t.ms = none ∧ savedRegs t.regs = savedRegs s.regs := by
  dsimp only
  simp only [decodedBody, run_append]
  let a := run (List.range 11) s
  let b := run (ipSites (ipv6 s)) a
  let c := run (transportSites (quic s)) b
  let d := run portSites c
  let e := run (endSites (quic s)) d
  let f := run headerSites e
  change f.regs.rax = 0 ∧ f.regs.rsp = s.regs.rsp ∧ f.mem = bodyMemory s ∧
    f.rip = s.rip + 151 ∧ f.ms = none ∧ savedRegs f.regs = savedRegs s.regs
  obtain ⟨ar, am, ap, as, az⟩ := start_effect s running
  obtain ⟨br, bm, bp, bs⟩ := ip_effect a _ as az
    (by rw [ap, BitVec.add_assoc]; apply can; decide) (by rw [ap, BitVec.add_assoc]; apply can; decide)
  obtain ⟨cr, cm, cp, cs⟩ := transport_effect b (quic s) bs (by rw [br, ar]; rfl)
    (by rw [bp, ap]; simp only [BitVec.add_assoc]; apply can; decide)
    (by rw [bp, ap]; simp only [BitVec.add_assoc]; apply can; decide)
  obtain ⟨dr, dm, dp, ds⟩ := port_effect c cs
  obtain ⟨er, em, ep, es⟩ := end_effect d (quic s) ds (by rw [dr, cr, br, ar]; rfl)
    (by rw [dp, cp, bp, ap]; simp only [BitVec.add_assoc]; apply can; decide)
  obtain ⟨fr, fm, fp, fs⟩ := header_effect e es
  refine ⟨by rw [fr], by rw [fr, er, dr, cr, br, ar], ?_, ?_, fs, ?_⟩
  · change a.mem = _ at am
    change a.regs = _ at ar
    change b.mem = _ at bm
    change b.regs = _ at br
    change c.mem = _ at cm
    change c.regs = _ at cr
    change d.mem = _ at dm
    change d.regs = _ at dr
    rw [fm, em, er]
    cases hv : ipv6 s <;> cases hq : quic s <;>
      simp only [bodyMemory, endMem, portMem, transportMem, ipMem, hv, hq,
        Bool.false_eq_true, if_false, if_true, dm, dr, cm, cr, bm, br, am, ar]
  · rw [fp, ep, dp, cp, bp, ap]
    simp only [BitVec.add_assoc]
    rfl
  · rw [fr, er, dr, cr, br, ar]
    rfl

def readBytes (m : Mem) (p : Val) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => m.read p :: readBytes m (p + 1) n

private theorem readBytes_length (m : Mem) (p : Val) (n : Nat) :
    (readBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

def entryIP (s : Cpu) : List UInt8 :=
  (readBytes s.mem (s.regs.rdi + 16) (ipWidth (ipv6 s))).map UInt8.ofBitVec

private theorem entryIP_width (s : Cpu) : (entryIP s).length = ipWidth (ipv6 s) := by
  simp [entryIP, readBytes_length]

def entryPort (s : Cpu) : UInt16 :=
  UInt16.ofBitVec ((s.mem.readSize .q (s.regs.rdi + 8)).truncate 16)

def referenceOutput (s : Cpu) : List Nat :=
  let bytes := Multiformats.Multiaddr.toBytes
    (address (ipv6 s) (quic s) (entryIP s) (entryPort s) (entryIP_width s))
  bytes.length :: (List.replicate 7 0 ++ bytes ++ List.replicate (24 - bytes.length) 0)

private theorem read_store_byte (m : Mem) (p q : Val) (v : BitVec 8) :
    (m.write p v).read q = if q = p then v else m.read q := by
  split
  · rename_i yes
    subst q
    exact Mem.read_write_same _ _ _
  · exact Mem.read_write_ne _ _ _ _ ‹_›

private theorem addressEq (p a b : Val) : p + a = p + b ↔ a = b := BitVec.add_right_inj p

private theorem remove_base (p n : Val) : p + n - p - 8#64 = n - 8#64 := by
  rw [BitVec.add_comm p n, BitVec.add_sub_cancel]

private theorem extract_readN (m : Mem) (p : Val) (n i : Nat) (hi : i < n) (width : i < 8) :
    (m.readN p n).extractLsb' (8*i) 8 = m.read (p + BitVec.ofNat 64 i) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro j hj
      simp [Mem.readN, hj, show j < 64 by omega]
    | succ i =>
      have next := ih (p + 1) i (by omega) (by omega)
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro j hj
      have tail := BitVec.eq_of_getLsbD_eq_iff.mp next j hj
      have address : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        apply congrArg
        exact BitVec.add_comm ..
      have start : 8 * (i+1) + j - 8 = 8 * i + j := by omega
      have below : 8 * (i+1) + j < 64 := by omega
      have above : ¬8 * (i+1) + j < 8 := by omega
      have zero : (m.read p).getLsbD (8 * (i+1) + j) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      rw [address] at tail
      have small : 8 * i + j < 64 := by omega
      simpa [Mem.readN, hj, above, below, zero, start, small] using tail

private theorem read64_byte0 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 0 8 = m.read (p + 0#64) :=
  extract_readN m p 8 0 (by decide) (by decide)

private theorem read64_byte1 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 8 8 = m.read (p + 1#64) :=
  extract_readN m p 8 1 (by decide) (by decide)

private theorem read64_byte2 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 16 8 = m.read (p + 2#64) :=
  extract_readN m p 8 2 (by decide) (by decide)

private theorem read64_byte3 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 24 8 = m.read (p + 3#64) :=
  extract_readN m p 8 3 (by decide) (by decide)

private theorem read64_byte4 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 32 8 = m.read (p + 4#64) :=
  extract_readN m p 8 4 (by decide) (by decide)

private theorem read64_byte5 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 40 8 = m.read (p + 5#64) :=
  extract_readN m p 8 5 (by decide) (by decide)

private theorem read64_byte6 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 48 8 = m.read (p + 6#64) :=
  extract_readN m p 8 6 (by decide) (by decide)

private theorem read64_byte7 (m : Mem) (p : Val) :
    (m.readSize .q p).extractLsb' 56 8 = m.read (p + 7#64) :=
  extract_readN m p 8 7 (by decide) (by decide)

private theorem read32_byte0 (m : Mem) (p : Val) :
    (((m.readSize .q p) &&& 4294967295#64).extractLsb' 0 8) = m.read (p + 0#64) := by
  have mask (x : Val) : (x &&& 4294967295#64).extractLsb' 0 8 = x.extractLsb' 0 8 := by
    bv_decide
  rw [mask]
  exact read64_byte0 m p

private theorem read32_byte1 (m : Mem) (p : Val) :
    (((m.readSize .q p) &&& 4294967295#64).extractLsb' 8 8) = m.read (p + 1#64) := by
  have mask (x : Val) : (x &&& 4294967295#64).extractLsb' 8 8 = x.extractLsb' 8 8 := by
    bv_decide
  rw [mask]
  exact read64_byte1 m p

private theorem read32_byte2 (m : Mem) (p : Val) :
    (((m.readSize .q p) &&& 4294967295#64).extractLsb' 16 8) = m.read (p + 2#64) := by
  have mask (x : Val) : (x &&& 4294967295#64).extractLsb' 16 8 = x.extractLsb' 16 8 := by
    bv_decide
  rw [mask]
  exact read64_byte2 m p

private theorem read32_byte3 (m : Mem) (p : Val) :
    (((m.readSize .q p) &&& 4294967295#64).extractLsb' 24 8) = m.read (p + 3#64) := by
  have mask (x : Val) : (x &&& 4294967295#64).extractLsb' 24 8 = x.extractLsb' 24 8 := by
    bv_decide
  rw [mask]
  exact read64_byte3 m p

private theorem port_hi_matches (p : BitVec 64) :
    ((p >>> 8).truncate 8).toNat = ((UInt16.ofBitVec (p.truncate 16) >>> 8).toUInt8).toNat := by
  apply congrArg BitVec.toNat
  change (p >>> 8).setWidth 8 = ((p.setWidth 16) >>> 8).setWidth 8
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 8 + 8 ≤ 16)]

private theorem port_lo_matches (p : BitVec 64) :
    (p.truncate 8).toNat = (UInt16.ofBitVec (p.truncate 16)).toUInt8.toNat := by
  apply congrArg BitVec.toNat
  change p.truncate 8 = (p.truncate 16).truncate 8
  bv_decide

private theorem maskNat (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

private theorem lowNat (m : Mem) (p : Val) :
    (m.readSize .q p).toNat % 256 = (m.read p).toNat := by
  have h := congrArg BitVec.toNat (read64_byte0 m p)
  simpa using h

private theorem highNat (m : Mem) (p : Val) :
    (m.read (p + 1#64)).toNat = ((m.readSize .q p).toNat % 65536) >>> 8 % 256 := by
  have first := port_hi_matches (m.readSize .q p)
  change ((m.readSize .q p >>> (8 : Nat)).setWidth 8).toNat = _ at first
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb, read64_byte1] at first
  exact first

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option linter.unusedSimpArgs false in
theorem body_bytes (s : Cpu) :
    (readBytes (bodyMemory s) s.regs.rdx 32).map BitVec.toNat = referenceOutput s := by
  unfold referenceOutput
  rw [← wire_eq_toBytes]
  cases hv : ipv6 s <;> cases hq : quic s <;>
    simp [bodyMemory, clear, ipMem, transportMem, portMem, endMem, entryIP, entryPort,
      ipWidth, portBytes, wire, hv, hq, readBytes, Mem.writeSize, Mem.writeN, Size.bytes,
      read_store_byte, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceSub, addressEq,
      remove_base, Value.trunc, Size.mask, BitVec.setWidth_ushiftRight_eq_extractLsb,
      port_hi_matches, port_lo_matches,
      read64_byte0, read64_byte1, read64_byte2, read64_byte3,
      read64_byte4, read64_byte5, read64_byte6, read64_byte7,
      read32_byte0, read32_byte1, read32_byte2, read32_byte3, maskNat, lowNat, highNat,
      Nat.mod_eq_of_lt (BitVec.isLt (_ : BitVec 8))]
  all_goals simpa only [BitVec.add_assoc, BitVec.reduceAdd] using highNat s.mem (s.regs.rdi + 8#64)

private theorem frame_write (m : Mem) (out a v : Val) (sz : Size) (off : Nat)
    (bound : off + sz.bytes ≤ 32)
    (apart : ∀ j < 32, a ≠ out + BitVec.ofNat 64 j) :
    (m.writeSize sz (out + BitVec.ofNat 64 off) v).read a = m.read a := by
  apply Libp2p.VarintPut.X86_64.writeN_frame
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact apart (off + j) (by omega)

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem body_frame (s : Cpu) (a : Val) (apart : ∀ j < 32, a ≠ s.regs.rdx + BitVec.ofNat 64 j) :
    (bodyMemory s).read a = s.mem.read a := by
  have frame (m : Mem) (v : Val) (sz : Size) (off : Nat) (bound : off + sz.bytes ≤ 32) :=
    frame_write m s.regs.rdx a v sz off bound apart
  have finalWord (m : Mem) (v : Val) : (m.writeSize .q s.regs.rdx v).read a = m.read a := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using frame m v .q 0 (by decide)
  have q8 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rdx + 8) v).read a = m.read a := frame m v .q 8 (by decide)
  have q16 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rdx + 16) v).read a = m.read a := frame m v .q 16 (by decide)
  have q24 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rdx + 24) v).read a = m.read a := frame m v .q 24 (by decide)
  have q9 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rdx + 9#64) v).read a = m.read a := frame m v .q 9 (by decide)
  have q17 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rdx + 17#64) v).read a = m.read a := frame m v .q 17 (by decide)
  have b8 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 8) v).read a = m.read a := frame m v .b 8 (by decide)
  have b13 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 13#64) v).read a = m.read a := frame m v .b 13 (by decide)
  have b14 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 14#64) v).read a = m.read a := frame m v .b 14 (by decide)
  have b15 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 15#64) v).read a = m.read a := frame m v .b 15 (by decide)
  have b16 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 16) v).read a = m.read a := frame m v .b 16 (by decide)
  have b16Reduced (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 16#64) v).read a = m.read a := b16 m v
  have b17 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 17#64) v).read a = m.read a := frame m v .b 17 (by decide)
  have b18 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 18#64) v).read a = m.read a := frame m v .b 18 (by decide)
  have b25 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 25#64) v).read a = m.read a := frame m v .b 25 (by decide)
  have b26 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 26#64) v).read a = m.read a := frame m v .b 26 (by decide)
  have b27 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 27#64) v).read a = m.read a := frame m v .b 27 (by decide)
  have b28 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 28#64) v).read a = m.read a := frame m v .b 28 (by decide)
  have b29 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 29#64) v).read a = m.read a := frame m v .b 29 (by decide)
  have b30 (m : Mem) (v : Val) :
      (m.writeSize .b (s.regs.rdx + 30#64) v).read a = m.read a := frame m v .b 30 (by decide)
  have d9 (m : Mem) (v : Val) :
      (m.writeSize .d (s.regs.rdx + 9#64) v).read a = m.read a := frame m v .d 9 (by decide)
  cases hv : ipv6 s <;> cases hq : quic s <;>
    simp only [bodyMemory, ipMem, transportMem, portMem, endMem, clear, hv, hq, Bool.false_eq_true,
      if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd, finalWord,
      q8, q16, q24, q9, q17, b8, b13, b14, b15, b16, b16Reduced, b17, b18, b25, b26, b27, b28, b29, b30, d9]

theorem decoded_return (s : Cpu) (running : s.ms = none)
    (targets : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : ∀ i < 8, ∀ j < 32, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j) :
    let t := run (path (ipv6 s) (quic s)) s
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = bodyMemory s ∧ t.ms = none ∧
      savedRegs t.regs = savedRegs s.regs := by
  have sites (v6 q : Bool) : path v6 q = decodedBody v6 q ++ returnSites := by
    cases v6 <;> cases q <;> rfl
  dsimp only
  rw [sites, run_append]
  let f := run (decodedBody (ipv6 s) (quic s)) s
  obtain ⟨status, stack, mem, _, active, savedRegsBody⟩ := body_effect s running targets
  have saved : f.mem.readSize .q f.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change f.regs.rsp = _ at stack
    change f.mem = _ at mem
    rw [stack, mem]
    exact Mem.readN_congr _ _ _ 8 (fun i hi => body_frame s _ (apart i hi))
  have ret := Libp2p.VarintPut.X86_64.return_effect f active (by rw [saved]; exact returnCanonical)
  change (step ⟨.ret, 1⟩ f).rip = _ ∧ _ at ret
  obtain ⟨pc, retMem, regs, retActive⟩ := ret
  change (step ⟨.ret, 1⟩ f).rip = s.mem.readSize .q s.regs.rsp ∧
    (step ⟨.ret, 1⟩ f).regs.rax = 0 ∧ (step ⟨.ret, 1⟩ f).regs.rsp = s.regs.rsp + 8 ∧
    (step ⟨.ret, 1⟩ f).mem = bodyMemory s ∧ (step ⟨.ret, 1⟩ f).ms = none ∧
    savedRegs (step ⟨.ret, 1⟩ f).regs = savedRegs s.regs
  exact ⟨pc.trans saved, by rw [regs]; exact status, by rw [regs, stack], retMem.trans mem, retActive,
    by rw [regs]; exact savedRegsBody⟩

/-- Each executed instruction is decoded from the current loaded image. -/
inductive FetchTrace (base : Val) (scope : Access → Prop) : List Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : FetchTrace base scope [] s s
  | next {i : Nat} {rest : List Nat} {s final : Cpu}
      (within : i < offsets.length)
      (running : s.ms = none)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[i])
      (loaded : ImageLoaded base s.mem)
      (footprint : ∀ a ∈ accesses s instructions[i]!, scope a)
      (tail : FetchTrace base scope rest (step instructions[i]! s) final) :
      FetchTrace base scope (i :: rest) s final

def StepFrom (base : Val) (s t : Cpu) : Prop :=
  s.ms = none ∧ ∃ inst, fetch base s = some inst ∧ t = step inst s

inductive FirstReturn (base target : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) (returned : s.rip = target) : FirstReturn base target 0 s s
  | next {n : Nat} {s t final : Cpu}
      (inside : s.rip ≠ target) (step : StepFrom base s t)
      (tail : FirstReturn base target n t final) : FirstReturn base target (n + 1) s final

theorem FetchTrace.firstReturn {scope : Access → Prop} {base target : Val} {sites : List Nat} {s final : Cpu}
    (trace : FetchTrace base scope sites s final)
    (separate : ∀ i (hi : i < offsets.length), base + BitVec.ofNat 64 offsets[i] ≠ target)
    (returned : final.rip = target) : FirstReturn base target sites.length s final := by
  induction trace with
  | done => exact .done _ returned
  | next hit running pc loaded _ _ ih =>
    exact .next (pc ▸ separate _ hit) ⟨running, _, fetch_site _ _ _ hit loaded pc, rfl⟩ (ih returned)

theorem FetchTrace.result {scope : Access → Prop} {base : Val} {sites : List Nat} {s final : Cpu}
    (trace : FetchTrace base scope sites s final) : final = run sites s := by
  induction trace with
  | done => rfl
  | next _ _ _ _ _ _ ih => exact ih

def CodeSeparate (base out : Val) : Prop :=
  ∀ i < image.length, ∀ j < 32, base + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j

private theorem image_after_write (m : Mem) (base out : Val) (v : Val) (sz : Size) (off : Nat)
    (fits : off + sz.bytes ≤ 32) (apart : CodeSeparate base out) :
    ImageLoaded base (m.writeSize sz (out + BitVec.ofNat 64 off) v) ↔ ImageLoaded base m := by
  unfold ImageLoaded memoryImage
  have preserved :
      (List.range image.length).map (fun i =>
        UInt8.ofBitVec ((m.writeSize sz (out + BitVec.ofNat 64 off) v).read (base + BitVec.ofNat 64 i))) =
      (List.range image.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))) := by
    apply List.map_congr_left
    intro i hi
    rw [frame_write _ _ _ _ _ _ fits (apart i (List.mem_range.mp hi))]
  rw [preserved]

private theorem FetchTrace.append {scope : Access → Prop} {base : Val} {a b : List Nat} {s m f : Cpu}
    (head : FetchTrace base scope a s m) (tail : FetchTrace base scope b m f) :
    FetchTrace base scope (a ++ b) s f := by
  induction head with
  | done => exact tail
  | next inside running pc loaded footprint _ ih => exact .next inside running pc loaded footprint (ih tail)

local macro "simplify_trace" "(" opening:Lean.Parser.Tactic.simpLemma "," active:Lean.Parser.Tactic.simpLemma "," image:Lean.Parser.Tactic.simpLemma ")"
    "[" extra:Lean.Parser.Tactic.simpLemma,* "]" "[" stores:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    simp (config := {failIfUnchanged := false}) [offsets, instructions, step, Cpu.stopped, Op.lockIllegal,
      $active, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setRipChecked, Cc.eval, Cpu.readOperand,
      Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult,
      Flags.sub, Flags.subResult, Flags.add, Flags.addResult, Flags.shiftCount, Value.isZero,
      Value.trunc, Size.mask, mask_word, BitVec.add_assoc, BitVec.reduceAdd, $opening, $extra,*] <;>
    try simp (config := {failIfUnchanged := false}) only [$image, $stores,*])

local macro "simplify_access" "(" opening:Lean.Parser.Tactic.simpLemma "," active:Lean.Parser.Tactic.simpLemma ")"
    "[" extra:Lean.Parser.Tactic.simpLemma,* "]" target:Lean.Parser.Tactic.location : tactic =>
  `(tactic|
    simp [offsets, instructions, step, Cpu.stopped, Op.lockIllegal, $active,
      wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setRipChecked, Cc.eval, Cpu.readOperand,
      Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult,
      Flags.sub, Flags.subResult, Flags.add, Flags.addResult, Flags.shiftCount, Value.isZero,
      Value.trunc, Size.mask, Size.bytes, mask_word, BitVec.add_assoc, BitVec.reduceAdd,
      $opening, $extra,*] $target)

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem start_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (out : Val) (cursor : s.regs.rdx = out) (apart : CodeSeparate base out)
    (storeScoped : ∀ off width, off + width ≤ 32 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩)
    (inputScoped : ∀ off, off + 8 ≤ 32 → scope ⟨false, s.regs.rdi + BitVec.ofNat 64 off, 8⟩)
    (selectorScoped : scope ⟨false, s.regs.rsi, 8⟩) :
    FetchTrace base scope [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] s (run [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] s) ∧
      ImageLoaded base (run [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] s).mem := by
  have q8 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 8#64) v) ↔ ImageLoaded base m := image_after_write m base out v .q 8 (by decide) apart
  have q8num (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 8) v) ↔ ImageLoaded base m := q8 m v
  have q16 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 16#64) v) ↔ ImageLoaded base m := image_after_write m base out v .q 16 (by decide) apart
  have q16num (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 16) v) ↔ ImageLoaded base m := q16 m v
  have q24 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 24#64) v) ↔ ImageLoaded base m := image_after_write m base out v .q 24 (by decide) apart
  have q24num (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 24) v) ↔ ImageLoaded base m := q24 m v
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [cursor] [q8, q8num, q16, q16num, q24, q24num]
      · simplify_trace (entry, running, loaded) [cursor] [q8, q8num, q16, q16num, q24, q24num]
      · simplify_trace (entry, running, loaded) [cursor] [q8, q8num, q16, q16num, q24, q24num]
      · intro access member
        simplify_access (entry, running) [cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 8 8 (by decide)
          | simpa using storeScoped 16 8 (by decide)
          | simpa using storeScoped 24 8 (by decide)
          | simpa using inputScoped 0 (by decide)
          | simpa using inputScoped 8 (by decide)
          | simpa using inputScoped 16 (by decide)
          | simpa using inputScoped 24 (by decide)
          | exact selectorScoped
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [cursor] [q8, q8num, q16, q16num, q24, q24num]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem ip4_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 53#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (can82 : canonical (base + 82#64) = true) (flag : s.flags.zf = false) (out : Val) (cursor : s.regs.rdx = out + 8#64) (apart : CodeSeparate base out)
    (storeScoped : ∀ off width, off + width ≤ 32 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [11, 12, 13, 14, 15] s (run [11, 12, 13, 14, 15] s) ∧
      ImageLoaded base (run [11, 12, 13, 14, 15] s).mem := by
  have b8 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out + 8#64) v) ↔ ImageLoaded base m := image_after_write m base out v .b 8 (by decide) apart
  have d9 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .d (out + 9#64) v) ↔ ImageLoaded base m := image_after_write m base out v .d 9 (by decide) apart
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [can82, flag, cursor] [b8, d9]
      · simplify_trace (entry, running, loaded) [can82, flag, cursor] [b8, d9]
      · simplify_trace (entry, running, loaded) [can82, flag, cursor] [b8, d9]
      · intro access member
        simplify_access (entry, running) [can82, flag, cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 8 1 (by decide)
          | simpa using storeScoped 9 1 (by decide)
          | simpa using storeScoped 9 4 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [can82, flag, cursor] [b8, d9]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem ip6_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 53#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (can67 : canonical (base + 67#64) = true) (flag : s.flags.zf = true) (out : Val) (cursor : s.regs.rdx = out + 8#64) (apart : CodeSeparate base out)
    (storeScoped : ∀ off width, off + width ≤ 32 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [11, 16, 17, 18, 19] s (run [11, 16, 17, 18, 19] s) ∧
      ImageLoaded base (run [11, 16, 17, 18, 19] s).mem := by
  have b8 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out + 8#64) v) ↔ ImageLoaded base m := image_after_write m base out v .b 8 (by decide) apart
  have q9 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 9#64) v) ↔ ImageLoaded base m := image_after_write m base out v .q 9 (by decide) apart
  have q17 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out + 17#64) v) ↔ ImageLoaded base m := image_after_write m base out v .q 17 (by decide) apart
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [can67, flag, cursor] [b8, q9, q17]
      · simplify_trace (entry, running, loaded) [can67, flag, cursor] [b8, q9, q17]
      · simplify_trace (entry, running, loaded) [can67, flag, cursor] [b8, q9, q17]
      · intro access member
        simplify_access (entry, running) [can67, flag, cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 8 1 (by decide)
          | simpa using storeScoped 9 8 (by decide)
          | simpa using storeScoped 17 8 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [can67, flag, cursor] [b8, q9, q17]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem tcp_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 82#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (can106 : canonical (base + 106#64) = true) (selector : s.regs.r8 = 0#64) (out : Val) (cursor : s.regs.rdx = out) (storeSafe : ∀ m v sz off, off + sz.bytes ≤ 2 → (ImageLoaded base (m.writeSize sz (out + BitVec.ofNat 64 off) v) ↔ ImageLoaded base m))
    (storeScoped : ∀ off width, off + width ≤ 2 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [20, 21, 22, 23, 24] s (run [20, 21, 22, 23, 24] s) ∧
      ImageLoaded base (run [20, 21, 22, 23, 24] s).mem := by
  have b0 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out) v) ↔ ImageLoaded base m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using storeSafe m v .b 0 (by decide)
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [can106, selector, cursor] [b0]
      · simplify_trace (entry, running, loaded) [can106, selector, cursor] [b0]
      · simplify_trace (entry, running, loaded) [can106, selector, cursor] [b0]
      · intro access member
        simplify_access (entry, running) [can106, selector, cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 0 1 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [can106, selector, cursor] [b0]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem udp_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 82#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (can95 : canonical (base + 95#64) = true) (selector : s.regs.r8 ≠ 0#64) (out : Val) (cursor : s.regs.rdx = out) (storeSafe : ∀ m v sz off, off + sz.bytes ≤ 2 → (ImageLoaded base (m.writeSize sz (out + BitVec.ofNat 64 off) v) ↔ ImageLoaded base m))
    (storeScoped : ∀ off width, off + width ≤ 2 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [20, 21, 25, 26, 27] s (run [20, 21, 25, 26, 27] s) ∧
      ImageLoaded base (run [20, 21, 25, 26, 27] s).mem := by
  have b0 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out) v) ↔ ImageLoaded base m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using storeSafe m v .b 0 (by decide)
  have b1 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out + 1#64) v) ↔ ImageLoaded base m := storeSafe m v .b 1 (by decide)
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [can95, selector, cursor] [b0, b1]
      · simplify_trace (entry, running, loaded) [can95, selector, cursor] [b0, b1]
      · simplify_trace (entry, running, loaded) [can95, selector, cursor] [b0, b1]
      · intro access member
        simplify_access (entry, running) [can95, selector, cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 0 1 (by decide)
          | simpa using storeScoped 1 1 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [can95, selector, cursor] [b0, b1]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem port_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 106#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (out : Val) (cursor : s.regs.rdx = out) (storeSafe : ∀ m v sz off, off + sz.bytes ≤ 2 → (ImageLoaded base (m.writeSize sz (out + BitVec.ofNat 64 off) v) ↔ ImageLoaded base m))
    (storeScoped : ∀ off width, off + width ≤ 2 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [28, 29, 30, 31, 32, 33] s (run [28, 29, 30, 31, 32, 33] s) ∧
      ImageLoaded base (run [28, 29, 30, 31, 32, 33] s).mem := by
  have b0 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out) v) ↔ ImageLoaded base m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using storeSafe m v .b 0 (by decide)
  have b1 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out + 1#64) v) ↔ ImageLoaded base m := storeSafe m v .b 1 (by decide)
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [cursor] [b0, b1]
      · simplify_trace (entry, running, loaded) [cursor] [b0, b1]
      · simplify_trace (entry, running, loaded) [cursor] [b0, b1]
      · intro access member
        simplify_access (entry, running) [cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 0 1 (by decide)
          | simpa using storeScoped 1 1 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [cursor] [b0, b1]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem end_tcp_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 123#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (can139 : canonical (base + 139#64) = true) (selector : s.regs.r8 = 0#64) :
    FetchTrace base scope [34, 35] s (run [34, 35] s) ∧
      ImageLoaded base (run [34, 35] s).mem := by
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [can139, selector] []
      · simplify_trace (entry, running, loaded) [can139, selector] []
      · simplify_trace (entry, running, loaded) [can139, selector] []
      · intro access member
        simplify_access (entry, running) [can139, selector, accesses] at member
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [can139, selector] []

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem end_quic_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 123#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (selector : s.regs.r8 ≠ 0#64) (out : Val) (cursor : s.regs.rdx = out) (storeSafe : ∀ m v sz off, off + sz.bytes ≤ 2 → (ImageLoaded base (m.writeSize sz (out + BitVec.ofNat 64 off) v) ↔ ImageLoaded base m))
    (storeScoped : ∀ off width, off + width ≤ 2 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [34, 35, 36, 37, 38] s (run [34, 35, 36, 37, 38] s) ∧
      ImageLoaded base (run [34, 35, 36, 37, 38] s).mem := by
  have b0 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out) v) ↔ ImageLoaded base m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using storeSafe m v .b 0 (by decide)
  have b1 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .b (out + 1#64) v) ↔ ImageLoaded base m := storeSafe m v .b 1 (by decide)
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [selector, cursor] [b0, b1]
      · simplify_trace (entry, running, loaded) [selector, cursor] [b0, b1]
      · simplify_trace (entry, running, loaded) [selector, cursor] [b0, b1]
      · intro access member
        simplify_access (entry, running) [selector, cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 0 1 (by decide)
          | simpa using storeScoped 1 1 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [selector, cursor] [b0, b1]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem header_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 139#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (out : Val) (cursor : s.regs.rdi = out) (apart : CodeSeparate base out)
    (storeScoped : ∀ off width, off + width ≤ 32 → scope ⟨true, out + BitVec.ofNat 64 off, width⟩) :
    FetchTrace base scope [39, 40, 41, 42] s (run [39, 40, 41, 42] s) ∧
      ImageLoaded base (run [39, 40, 41, 42] s).mem := by
  have q0 (m : Mem) (v : Val) :
      ImageLoaded base (m.writeSize .q (out) v) ↔ ImageLoaded base m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using image_after_write m base out v .q 0 (by decide) apart
  constructor
  · repeat' (
      refine FetchTrace.next (by decide) ?_ ?_ ?_ ?_ ?_
      · simplify_trace (entry, running, loaded) [cursor] [q0]
      · simplify_trace (entry, running, loaded) [cursor] [q0]
      · simplify_trace (entry, running, loaded) [cursor] [q0]
      · intro access member
        simplify_access (entry, running) [cursor, accesses] at member
        all_goals
          subst access
          first
          | simpa using storeScoped 0 8 (by decide)
    )
    exact .done _
  · simp only [run, List.foldl_cons, List.foldl_nil]
    simplify_trace (entry, running, loaded) [cursor] [q0]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem ret_fetched (base : Val) (s : Cpu) {scope : Access → Prop}
    (entry : s.rip = base + 151#64) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (returnScoped : scope ⟨false, s.regs.rsp, 8⟩) :
    FetchTrace base scope [43] s (run [43] s) := by
  refine .next (by decide) running entry loaded ?_ (.done _)
  intro access member
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ, accesses,
    List.mem_singleton] at member
  subst access
  exact returnScoped

private theorem segment_store (base out : Val) (offset span : Nat)
    (fits : offset + span ≤ 32) (apart : CodeSeparate base out) :
    ∀ m v sz off, off + sz.bytes ≤ span →
      (ImageLoaded base (m.writeSize sz (out + BitVec.ofNat 64 offset + BitVec.ofNat 64 off) v) ↔
        ImageLoaded base m) := by
  intro m v sz off bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact image_after_write m base out v sz (offset + off) (by omega) apart

private theorem output_scope (s : Cpu) (off width : Nat) (fit : off + width ≤ 32) :
    Scope s ⟨true, s.regs.rdx + BitVec.ofNat 64 off, width⟩ :=
  ⟨off, fit, rfl⟩

private theorem output_segment (s : Cpu) (start size : Nat) (fit : start + size ≤ 32) :
    ∀ off width, off + width ≤ size →
      Scope s ⟨true, s.regs.rdx + BitVec.ofNat 64 start + BitVec.ofNat 64 off, width⟩ := by
  intro off width bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact output_scope _ _ _ (by omega)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
set_option linter.unusedSimpArgs false in
theorem fetched_path (base : Val) (s : Cpu) (entry : s.rip = base) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (apart : CodeSeparate base s.regs.rdx)
    (can : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true) :
    FetchTrace base (Scope s) (path (ipv6 s) (quic s)) s (run (path (ipv6 s) (quic s)) s) := by
  have splitPath (v6 q : Bool) : path v6 q = decodedBody v6 q ++ returnSites := by
    cases v6 <;> cases q <;> rfl
  rw [splitPath]
  simp only [decodedBody, run_append]
  let a := run (List.range 11) s
  let b := run (ipSites (ipv6 s)) a
  let c := run (transportSites (quic s)) b
  let d := run portSites c
  let e := run (endSites (quic s)) d
  let f := run headerSites e
  have can67 := can 67 (by decide)
  have can82 := can 82 (by decide)
  have can95 := can 95 (by decide)
  have can106 := can 106 (by decide)
  have can139 := can 139 (by decide)
  have baseCan (i : Val) (hi : i ∈ ([67, 82, 95, 106, 139] : List Val)) : canonical (base + i) = true := by
    rw [← entry]
    exact can i hi
  rw [entry] at can67 can82 can95 can106 can139
  have ⟨ar, _, ap, as, az⟩ := start_effect s running
  have aPC : a.rip = base + 53#64 := ap.trans (congrArg (fun pc => pc + 53) entry)
  have aCur : a.regs.rdx = s.regs.rdx + 8#64 := congrArg Regs.rdx ar
  have aTrace : FetchTrace base (Scope s) (List.range 11) s a ∧ ImageLoaded base a.mem :=
    start_fetched base s entry running loaded s.regs.rdx rfl apart (output_scope s)
      (fun off within => Or.inl ⟨off, within, rfl⟩) (Or.inr (Or.inl ⟨0, by change 0 + 8 ≤ 8; decide, by simp⟩))
  have ⟨br, _, bp, bs⟩ := ip_effect a (ipv6 s) as az
    (by rw [aPC, BitVec.add_assoc]; apply baseCan; decide)
    (by rw [aPC, BitVec.add_assoc]; apply baseCan; decide)
  have bPC : b.rip = base + 82#64 := by rw [bp, aPC, BitVec.add_assoc]; rfl
  have bSel : (b.regs.r8 != 0) = quic s := by rw [br, ar]; rfl
  have bTrace : FetchTrace base (Scope s) (ipSites (ipv6 s)) a b ∧ ImageLoaded base b.mem := by
    cases hv : ipv6 s <;> simp only [b, hv, ipSites, if_true, if_false, Bool.false_eq_true]
    · exact ip4_fetched base a aPC as aTrace.2 can82 (az.trans hv) s.regs.rdx aCur apart (output_scope s)
    · exact ip6_fetched base a aPC as aTrace.2 can67 (az.trans hv) s.regs.rdx aCur apart (output_scope s)
  have ⟨cr, _, cp, cs⟩ := transport_effect b (quic s) bs bSel
    (by rw [bPC, BitVec.add_assoc]; apply baseCan; decide)
    (by rw [bPC, BitVec.add_assoc]; apply baseCan; decide)
  have cPC : c.rip = base + 106#64 := by rw [cp, bPC, BitVec.add_assoc]; rfl
  have bCur : b.regs.rdx = s.regs.rdx + BitVec.ofNat 64 (if ipv6 s then 25 else 13) := by
    rw [br]
    change a.regs.rdx + (if ipv6 s then 17 else 5) = _
    rw [aCur]
    cases ipv6 s <;> simp only [if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl
  have cTrace : FetchTrace base (Scope s) (transportSites (quic s)) b c ∧ ImageLoaded base c.mem := by
    have save (m : Mem) (v : Val) (sz : Size) (off : Nat) (bound : off + sz.bytes ≤ 2) :
        ImageLoaded base (m.writeSize sz (b.regs.rdx + BitVec.ofNat 64 off) v) ↔ ImageLoaded base m := by
      rw [bCur]
      exact segment_store _ _ _ _ (by cases ipv6 s <;> decide) apart m v sz off bound
    have owned (off width : Nat) (bound : off + width ≤ 2) :
        Scope s ⟨true, b.regs.rdx + BitVec.ofNat 64 off, width⟩ := by
      rw [bCur]
      exact output_segment _ _ _ (by cases ipv6 s <;> decide) off width bound
    cases hq : quic s <;> simp only [c, hq, transportSites, if_true, if_false, Bool.false_eq_true]
    · exact tcp_fetched base b bPC bs bTrace.2 can106 (by simpa using bSel.trans hq) b.regs.rdx rfl save owned
    · exact udp_fetched base b bPC bs bTrace.2 can95 (by simpa using bSel.trans hq) b.regs.rdx rfl save owned
  have cCur : c.regs.rdx = s.regs.rdx + BitVec.ofNat 64 ((if ipv6 s then 25 else 13) + (if quic s then 2 else 1)) := by
    rw [cr]
    change b.regs.rdx + (if quic s then 2 else 1) = _
    rw [bCur]
    cases ipv6 s <;> cases quic s <;>
      simp only [if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl
  have dTrace : FetchTrace base (Scope s) portSites c d ∧ ImageLoaded base d.mem := by
    apply port_fetched base c cPC cs cTrace.2 c.regs.rdx rfl
    · intro m v sz off bound
      rw [cCur]
      exact segment_store _ _ _ _ (by cases ipv6 s <;> cases quic s <;> decide) apart m v sz off bound
    · intro off width bound
      rw [cCur]
      exact output_segment _ _ _ (by cases ipv6 s <;> cases quic s <;> decide) off width bound
  have ⟨dr, _, dp, ds⟩ := port_effect c cs
  have dPC : d.rip = base + 123#64 := by rw [dp, cPC, BitVec.add_assoc]; rfl
  have dSel : (d.regs.r8 != 0) = quic s := by rw [dr, cr, br, ar]; rfl
  have dCur : d.regs.rdx = s.regs.rdx + BitVec.ofNat 64
      ((if ipv6 s then 25 else 13) + (if quic s then 2 else 1) + 2) := by
    rw [dr]
    change c.regs.rdx + 2 = _
    rw [cCur, BitVec.add_assoc, show (2 : Val) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  have eTrace : FetchTrace base (Scope s) (endSites (quic s)) d e ∧ ImageLoaded base e.mem := by
    cases hq : quic s <;> simp only [e, hq, endSites, if_true, if_false, Bool.false_eq_true]
    · exact end_tcp_fetched base d dPC ds dTrace.2 can139 (by simpa using dSel.trans hq)
    · apply end_quic_fetched base d dPC ds dTrace.2 (by simpa using dSel.trans hq) d.regs.rdx rfl
      · intro m v sz off bound
        rw [dCur]
        exact segment_store _ _ _ _ (by cases ipv6 s <;> cases quic s <;> decide) apart m v sz off bound
      · intro off width bound
        rw [dCur]
        exact output_segment _ _ _ (by cases ipv6 s <;> cases quic s <;> decide) off width bound
  have ⟨er, _, ep, es⟩ := end_effect d (quic s) ds dSel
    (by rw [dPC, BitVec.add_assoc]; apply baseCan; decide)
  have ePC : e.rip = base + 139#64 := by rw [ep, dPC, BitVec.add_assoc]; rfl
  have eOut : e.regs.rdi = s.regs.rdx := by rw [er, dr, cr, br, ar]
  have fTrace : FetchTrace base (Scope s) headerSites e f ∧ ImageLoaded base f.mem :=
    header_fetched base e ePC es eTrace.2 s.regs.rdx eOut apart (output_scope s)
  have ⟨fr, _, fp, fs⟩ := header_effect e es
  have fPC : f.rip = base + 151#64 := by rw [fp, ePC, BitVec.add_assoc]; rfl
  have returnScope : Scope s ⟨false, f.regs.rsp, 8⟩ := by
    have rsp : f.regs.rsp = s.regs.rsp := by rw [fr, er, dr, cr, br, ar]
    rw [rsp]
    exact Or.inr (Or.inr ⟨0, by change 0 + 8 ≤ 8; decide, by simp⟩)
  exact (((((aTrace.1.append bTrace.1).append cTrace.1).append dTrace.1).append eTrace.1).append
    fTrace.1).append (ret_fetched base f fPC fs fTrace.2 returnScope)


def memoryTrace : List Nat → Cpu → List Access
  | [], _ => []
  | i :: rest, s => accesses s instructions[i]! ++ memoryTrace rest (step instructions[i]! s)

private theorem memoryTrace_append (left right : List Nat) (s : Cpu) :
    memoryTrace (left ++ right) s = memoryTrace left s ++ memoryTrace right (run left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons i rest ih => simp [memoryTrace, run, ih, List.append_assoc]

private def inputAccess (s : Cpu) : List Access :=
  [⟨false, s.regs.rsi, 8⟩, ⟨false, s.regs.rdi, 8⟩, ⟨false, s.regs.rdi + 8, 8⟩,
   ⟨false, s.regs.rdi + 16, 8⟩, ⟨false, s.regs.rdi + 24, 8⟩]

private def clearAccess (out : Val) : List Access :=
  [⟨true, out + 8, 8⟩, ⟨true, out + 16, 8⟩, ⟨true, out + 24, 8⟩]

private def ipAccess (cursor : Val) (family : Bool) : List Access :=
  if family then [⟨true, cursor, 1⟩, ⟨true, cursor + 1, 8⟩, ⟨true, cursor + 9, 8⟩]
  else [⟨true, cursor, 1⟩, ⟨true, cursor + 1, 4⟩]

private def portAccess (cursor : Val) : List Access :=
  [⟨true, cursor, 1⟩, ⟨true, cursor + 1, 1⟩]

private def transportAccess (cursor : Val) (q : Bool) : List Access :=
  if q then portAccess cursor else [⟨true, cursor, 1⟩]

private def suffixAccess (cursor : Val) (q : Bool) : List Access :=
  if q then portAccess cursor else []

private def finishAccess (s : Cpu) : List Access :=
  [⟨true, s.regs.rdx, 8⟩, ⟨false, s.regs.rsp, 8⟩]

def publicMemoryTrace (s : Cpu) : List Access :=
  let transport := s.regs.rdx + (if ipv6 s then 25 else 13)
  let port := transport + (if quic s then 2 else 1)
  inputAccess s ++ clearAccess s.regs.rdx ++ ipAccess (s.regs.rdx + 8) (ipv6 s) ++
    transportAccess transport (quic s) ++ portAccess port ++
    suffixAccess (port + 2) (quic s) ++ finishAccess s

local macro "observe_segment" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    simp [memoryTrace, accesses, Size.bytes, instructions, step, Cpu.stopped, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setRipChecked, Cc.eval, Cpu.readOperand,
      Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.writeView, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult,
      Flags.sub, Flags.subResult, Flags.add, Flags.addResult, Flags.shiftCount, Value.isZero,
      Value.trunc, Size.mask, mask_word, BitVec.add_assoc, BitVec.reduceAdd, $extra,*])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 5000000 in
theorem memoryTrace_public (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none)
    (can : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true) :
    memoryTrace (path (ipv6 s) (quic s)) s = publicMemoryTrace s := by
  have splitPath (v6 q : Bool) : path v6 q = decodedBody v6 q ++ returnSites := by
    cases v6 <;> cases q <;> rfl
  rw [splitPath]
  simp only [decodedBody, memoryTrace_append, run_append]
  let a := run (List.range 11) s
  let b := run (ipSites (ipv6 s)) a
  let c := run (transportSites (quic s)) b
  let d := run portSites c
  let e := run (endSites (quic s)) d
  let f := run headerSites e
  change memoryTrace (List.range 11) s ++ memoryTrace (ipSites (ipv6 s)) a ++
    memoryTrace (transportSites (quic s)) b ++ memoryTrace portSites c ++
    memoryTrace (endSites (quic s)) d ++ memoryTrace headerSites e ++ memoryTrace returnSites f =
    publicMemoryTrace s
  have baseCan (i : Val) (hi : i ∈ ([67, 82, 95, 106, 139] : List Val)) : canonical (base + i) = true := by
    rw [← entry]
    exact can i hi
  have ⟨ar, _, ap, as, az⟩ := start_effect s running
  change a.ms = none at as
  change a.flags.zf = ipv6 s at az
  have aPC : a.rip = base + 53#64 := ap.trans (congrArg (fun pc => pc + 53) entry)
  have aCur : a.regs.rdx = s.regs.rdx + 8#64 := congrArg Regs.rdx ar
  have aDone : memoryTrace (List.range 11) s = inputAccess s ++ clearAccess s.regs.rdx := by
    change memoryTrace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] s = _
    observe_segment [running, inputAccess, clearAccess]
  have canA6 : canonical (a.rip + 14#64) = true := by
    rw [aPC, BitVec.add_assoc]; apply baseCan; decide
  have canA4 : canonical (a.rip + 29#64) = true := by
    rw [aPC, BitVec.add_assoc]; apply baseCan; decide
  have bDone : memoryTrace (ipSites (ipv6 s)) a = ipAccess (s.regs.rdx + 8) (ipv6 s) := by
    cases hv : ipv6 s
    · have flag := az.trans hv
      observe_segment [ipSites, ipAccess, as, flag, aCur, hv, canA4]
    · have flag := az.trans hv
      observe_segment [ipSites, ipAccess, as, flag, aCur, hv, canA6]
  have ⟨br, _, bp, bs⟩ := ip_effect a (ipv6 s) as az canA6 canA4
  change b.ms = none at bs
  have bPC : b.rip = base + 82#64 := by rw [bp, aPC, BitVec.add_assoc]; rfl
  have bSel : (b.regs.r8 != 0) = quic s := by rw [br, ar]; rfl
  have bCur : b.regs.rdx = s.regs.rdx + (if ipv6 s then 25 else 13) := by
    rw [br]
    change a.regs.rdx + (if ipv6 s then 17 else 5) = _
    rw [aCur]
    cases ipv6 s <;> simp [BitVec.add_assoc]
  have canBQ : canonical (b.rip + 13#64) = true := by
    rw [bPC, BitVec.add_assoc]; apply baseCan; decide
  have canBT : canonical (b.rip + 24#64) = true := by
    rw [bPC, BitVec.add_assoc]; apply baseCan; decide
  have cDone : memoryTrace (transportSites (quic s)) b = transportAccess b.regs.rdx (quic s) := by
    cases hq : quic s
    · have selector : b.regs.r8 = 0 := by simpa using bSel.trans hq
      observe_segment [transportSites, transportAccess, portAccess, bs, selector, hq, canBT]
    · have selector : b.regs.r8 ≠ 0#64 := by simpa using bSel.trans hq
      observe_segment [transportSites, transportAccess, portAccess, bs, selector, hq, canBQ]
  have ⟨cr, _, cp, cs⟩ := transport_effect b (quic s) bs bSel canBQ canBT
  change c.ms = none at cs
  have cPC : c.rip = base + 106#64 := by rw [cp, bPC, BitVec.add_assoc]; rfl
  have cCur : c.regs.rdx = b.regs.rdx + (if quic s then 2 else 1) := congrArg Regs.rdx cr
  have dDone : memoryTrace portSites c = portAccess c.regs.rdx := by
    observe_segment [portSites, portAccess, cs]
  have ⟨dr, _, dp, ds⟩ := port_effect c cs
  change d.ms = none at ds
  have dPC : d.rip = base + 123#64 := by rw [dp, cPC, BitVec.add_assoc]; rfl
  have dCur : d.regs.rdx = c.regs.rdx + 2 := congrArg Regs.rdx dr
  have dSel : (d.regs.r8 != 0) = quic s := by rw [dr, cr, br, ar]; rfl
  have canDT : canonical (d.rip + 16#64) = true := by
    rw [dPC, BitVec.add_assoc]; apply baseCan; decide
  have eDone : memoryTrace (endSites (quic s)) d = suffixAccess d.regs.rdx (quic s) := by
    cases hq : quic s
    · have selector : d.regs.r8 = 0 := by simpa using dSel.trans hq
      observe_segment [endSites, suffixAccess, ds, selector, hq, canDT]
    · have selector : d.regs.r8 ≠ 0#64 := by simpa using dSel.trans hq
      observe_segment [endSites, suffixAccess, portAccess, ds, selector, hq]
  have ⟨er, _, _, es⟩ := end_effect d (quic s) ds dSel canDT
  change e.ms = none at es
  have eOut : e.regs.rdi = s.regs.rdx := by rw [er, dr, cr, br, ar]
  have fDone : memoryTrace headerSites e = [⟨true, s.regs.rdx, 8⟩] := by
    observe_segment [headerSites, es, eOut]
  have ⟨fr, _, _, _⟩ := header_effect e es
  have retDone : memoryTrace returnSites f = [⟨false, s.regs.rsp, 8⟩] := by
    have rsp : f.regs.rsp = s.regs.rsp := by rw [fr, er, dr, cr, br, ar]
    simp [memoryTrace, returnSites, instructions, accesses, rsp]
  simp only [aDone, bDone, cDone, dDone, eDone, fDone, retDone, publicMemoryTrace,
    finishAccess, dCur, cCur, bCur, List.append_assoc, List.cons_append, List.nil_append]

theorem publicMemoryTrace_eq (s t : Cpu) (family : ipv6 s = ipv6 t)
    (transport : quic s = quic t) (input : s.regs.rdi = t.regs.rdi)
    (selector : s.regs.rsi = t.regs.rsi) (output : s.regs.rdx = t.regs.rdx)
    (stack : s.regs.rsp = t.regs.rsp) :
    publicMemoryTrace s = publicMemoryTrace t := by
  simp [publicMemoryTrace, inputAccess, finishAccess, family, transport, input, selector, output, stack]

theorem path_bound (v6 q : Bool) : (path v6 q).length ≤ 37 := by
  cases v6 <;> cases q <;> decide +kernel

theorem baseline (base : Val) (s : Cpu) (entry : s.rip = base) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (apart : CodeSeparate base s.regs.rdx)
    (can : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stack : ∀ i < 8, ∀ j < 32, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j)
    (separate : ∀ i (hi : i < offsets.length),
      base + BitVec.ofNat 64 offsets[i] ≠ s.mem.readSize .q s.regs.rsp) :
    ∃ n ≤ 37, ∃ final, FirstReturn base (s.mem.readSize .q s.regs.rsp) n s final ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
      savedRegs final.regs = savedRegs s.regs ∧
      (readBytes final.mem s.regs.rdx 32).map BitVec.toNat = referenceOutput s ∧
      ∀ a, (∀ j < 32, a ≠ s.regs.rdx + BitVec.ofNat 64 j) → final.mem.read a = s.mem.read a := by
  let sites := path (ipv6 s) (quic s)
  let final := run sites s
  have trace := fetched_path base s entry loaded running apart can
  obtain ⟨pc, status, sp, mem, active, saved⟩ := decoded_return s running can returnCanonical stack
  refine ⟨sites.length, path_bound _ _, final, trace.firstReturn separate pc, status, sp, active, saved, ?_, ?_⟩
  · rw [show final.mem = bodyMemory s from mem]
    exact body_bytes s
  · intro a outside
    rw [show final.mem = bodyMemory s from mem]
    exact body_frame s a outside

#print axioms baseline

#print axioms decoded_return
#print axioms body_bytes

end Libp2p.Observed.X86_64
