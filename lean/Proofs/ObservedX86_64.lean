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

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem body_effect (s : Cpu) (running : s.ms = none)
    (can : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true) :
    let t := run (decodedBody (ipv6 s) (quic s)) s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = bodyMemory s ∧
      t.rip = s.rip + 151 ∧ t.ms = none := by
  dsimp only
  simp only [decodedBody, run_append]
  let a := run (List.range 11) s
  let b := run (ipSites (ipv6 s)) a
  let c := run (transportSites (quic s)) b
  let d := run portSites c
  let e := run (endSites (quic s)) d
  let f := run headerSites e
  change f.regs.rax = 0 ∧ f.regs.rsp = s.regs.rsp ∧ f.mem = bodyMemory s ∧
    f.rip = s.rip + 151 ∧ f.ms = none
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
  refine ⟨by rw [fr], by rw [fr, er, dr, cr, br, ar], ?_, ?_, fs⟩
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

private def readBytes (m : Mem) (p : Val) : Nat → List (BitVec 8)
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
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = bodyMemory s ∧ t.ms = none := by
  have sites (v6 q : Bool) : path v6 q = decodedBody v6 q ++ returnSites := by
    cases v6 <;> cases q <;> rfl
  dsimp only
  rw [sites, run_append]
  let f := run (decodedBody (ipv6 s) (quic s)) s
  obtain ⟨status, stack, mem, _, active⟩ := body_effect s running targets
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
    (step ⟨.ret, 1⟩ f).mem = bodyMemory s ∧ (step ⟨.ret, 1⟩ f).ms = none
  exact ⟨pc.trans saved, by rw [regs]; exact status, by rw [regs, stack], retMem.trans mem, retActive⟩

/-- Each executed instruction is decoded from the current loaded image. -/
inductive FetchTrace (base : Val) : List Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : FetchTrace base [] s s
  | next {i : Nat} {rest : List Nat} {s final : Cpu}
      (within : i < offsets.length)
      (running : s.ms = none)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[i])
      (loaded : ImageLoaded base s.mem)
      (tail : FetchTrace base rest (step instructions[i]! s) final) :
      FetchTrace base (i :: rest) s final

def StepFrom (base : Val) (s t : Cpu) : Prop :=
  s.ms = none ∧ ∃ inst, fetch base s = some inst ∧ t = step inst s

inductive FirstReturn (base target : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) (returned : s.rip = target) : FirstReturn base target 0 s s
  | next {n : Nat} {s t final : Cpu}
      (inside : s.rip ≠ target) (step : StepFrom base s t)
      (tail : FirstReturn base target n t final) : FirstReturn base target (n + 1) s final

theorem FetchTrace.firstReturn {base target : Val} {sites : List Nat} {s final : Cpu}
    (trace : FetchTrace base sites s final)
    (separate : ∀ i (hi : i < offsets.length), base + BitVec.ofNat 64 offsets[i] ≠ target)
    (returned : final.rip = target) : FirstReturn base target sites.length s final := by
  induction trace with
  | done => exact .done _ returned
  | next hit running pc loaded _ ih =>
    exact .next (pc ▸ separate _ hit) ⟨running, _, fetch_site _ _ _ hit loaded pc, rfl⟩ (ih returned)

theorem FetchTrace.result {base : Val} {sites : List Nat} {s final : Cpu}
    (trace : FetchTrace base sites s final) : final = run sites s := by
  induction trace with
  | done => rfl
  | next _ _ _ _ _ ih => exact ih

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

#print axioms decoded_return
#print axioms body_bytes

end Libp2p.Observed.X86_64
