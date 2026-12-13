import Proofs.EventRoomX86_64SerialSupport

namespace Libp2p.EventRoom.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

private theorem datagramCounter (s : Cpu) : (effect 9 (effect 8 s)).regs.r10 = s.regs.r10 := rfl
private theorem datagramMiss (s : Cpu) : (effect 10 (effect 9 s)).regs.rcx = -1#64 := rfl
private theorem datagramFit (s : Cpu) : (effect 10 (effect 9 (effect 8 s))).regs.r8 = 0#64 := rfl
private theorem datagramResult (s : Cpu) :
    (effect 12 (effect 11 s)).regs.r8 = if s.flags.cf then s.regs.rcx else s.regs.r8 := rfl

private theorem datagram (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 24#64) :
    ∃ t, Retires base ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 3 t3
  let t5 := effect 4 t4
  let t6 := effect 5 t5
  let t7 := effect 6 t6
  let t8 := effect 7 t7
  let t9 := effect 8 t8
  let t10 := effect 9 t9
  let t11 := effect 10 t10
  let t12 := effect 11 t11
  let t34 := effect 12 t12
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p3 : t3.rip = base + 10#64 := by
    have taken : Cc.eval .ne t2.flags = false := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = false
      rw [compare_z]
      simp [tag]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 2#64 = _
    exact pcAdd (a := 8) (b := 2) p2
  have p4 : t4.rip = base + 17#64 := by
    change t3.rip + 7#64 = _
    exact pcAdd (a := 10) (b := 7) p3
  have p5 : t5.rip = base + 20#64 := by
    change t4.rip + 3#64 = _
    exact pcAdd (a := 17) (b := 3) p4
  have p6 : t6.rip = base + 23#64 := by
    change t5.rip + 3#64 = _
    exact pcAdd (a := 20) (b := 3) p5
  have p7 : t7.rip = base + 27#64 := by
    change t6.rip + 4#64 = _
    exact pcAdd (a := 23) (b := 4) p6
  have p8 : t8.rip = base + 31#64 := by
    change t7.rip + 4#64 = _
    exact pcAdd (a := 27) (b := 4) p7
  have p9 : t9.rip = base + 34#64 := by
    change t8.rip + 3#64 = _
    exact pcAdd (a := 31) (b := 3) p8
  have p10 : t10.rip = base + 41#64 := by
    change t9.rip + 7#64 = _
    exact pcAdd (a := 34) (b := 7) p9
  have p11 : t11.rip = base + 44#64 := by
    change t10.rip + 3#64 = _
    exact pcAdd (a := 41) (b := 3) p10
  have p12 : t12.rip = base + 48#64 := by
    change t11.rip + 4#64 = _
    exact pcAdd (a := 44) (b := 4) p11
  have p34 : t34.rip = base + 128#64 := by
    change t12.rip + 80#64 = _
    exact pcAdd (a := 48) (b := 80) p12
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k3 := k2.trans (prefixFrame 2 t2 (by decide))
  have k4 := k3.trans (prefixFrame 3 t3 (by decide))
  have k5 := k4.trans (prefixFrame 4 t4 (by decide))
  have k6 := k5.trans (prefixFrame 5 t5 (by decide))
  have k7 := k6.trans (prefixFrame 6 t6 (by decide))
  have k8 := k7.trans (prefixFrame 7 t7 (by decide))
  have k9 := k8.trans (prefixFrame 8 t8 (by decide))
  have k10 := k9.trans (prefixFrame 9 t9 (by decide))
  have k11 := k10.trans (prefixFrame 10 t10 (by decide))
  have k12 := k11.trans (prefixFrame 11 t11 (by decide))
  have k34 := k12.trans (prefixFrame 12 t12 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 3 k3 p3 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 4 k4 p4 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 5 k5 p5 (by decide) ?_ ?_
    · intro _
      change quicOffset s + s.regs.rdi = quicAddress s
      exact BitVec.add_comm _ _
    refine prefixStep entry 6 k6 p6 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 7 k7 p7 (by decide) ?_ ?_
    · intro _
      change quicOffset s + s.regs.rdi = quicAddress s
      exact BitVec.add_comm _ _
    refine prefixStep entry 8 k8 p8 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 9 k9 p9 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 10 k10 p10 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 11 k11 p11 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 12 k12 p12 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · have queue5 : t5.regs.r9 = quicAddress s := BitVec.add_comm _ _
    have queue7 : t7.regs.r9 = quicAddress s := queue5
    have size6 : t6.regs.r10 = quicSize s := by
      change t5.mem.readSize .q (t5.regs.r9 + 0) = _
      rw [k5.mem, queue5, show quicAddress s + 0 = quicAddress s from BitVec.add_zero _]
      rfl
    have size7 : t7.regs.r10 = quicSize s - 24#64 := by
      change t6.regs.r10 - 24#64 = _
      rw [size6]
    have free8 : t8.regs.r10 = quicSize s - 24#64 - quicUsed s := by
      change t7.regs.r10 - t7.mem.readSize .q (t7.regs.r9 + 16) = _
      rw [size7, k7.mem, queue7]
      rfl
    have free10 : t10.regs.r10 = quicSize s - 24#64 - quicUsed s := (datagramCounter t8).trans free8
    have cf : t11.flags.cf = decide (quicSize s - 24#64 - quicUsed s < size s) := by
      change (Flags.sub .q t10.regs.r10 (t10.mem.readSize .q (t10.regs.rsi + 0)) t10.flags).cf = _
      rw [compare_cf, free10, k10.mem, k10.rsi, show s.regs.rsi + 0 = s.regs.rsi from BitVec.add_zero _]
      rfl
    have miss : t11.regs.rcx = -1#64 := datagramMiss t9
    have fit : t11.regs.r8 = 0#64 := datagramFit t8
    rw [show t34.regs.r8 = _ from datagramResult t11, cf, miss, fit]
    by_cases room : size s ≤ quicSize s - 24#64 - quicUsed s
    · have notShort := BitVec.not_lt.mpr room
      simpa [room, notShort] using datagram_word entry tag
    · have short := BitVec.not_le.mp room
      simpa [room, short] using datagram_word entry tag

private theorem receive (base : Val) (s : Cpu) (entry : Entry base s)
    (n24 : kind s ≠ 24#64) (tag : kind s = 4#64) :
    ∃ t, Retires base ([0, 1, 2, 13, 14, 15, 16, 17, 18].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t13 := effect 2 t2
  let t14 := effect 13 t13
  let t15 := effect 14 t14
  let t16 := effect 15 t15
  let t17 := effect 16 t16
  let t18 := effect 17 t17
  let t34 := effect 18 t18
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p13 : t13.rip = base + 50#64 := by
    have taken : Cc.eval .ne t2.flags = true := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n24]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 42#64 = _
    exact pcAdd (a := 8) (b := 42) p2
  have p14 : t14.rip = base + 54#64 := by
    change t13.rip + 4#64 = _
    exact pcAdd (a := 50) (b := 4) p13
  have p15 : t15.rip = base + 56#64 := by
    have taken : Cc.eval .ne t14.flags = false := by
      change (!(Flags.sub .q (kind s) 4#64 t13.flags).zf) = false
      rw [compare_z]
      simp [tag]
    change (branch t14 .ne 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t14.rip + 2#64 = _
    exact pcAdd (a := 54) (b := 2) p14
  have p16 : t16.rip = base + 60#64 := by
    change t15.rip + 4#64 = _
    exact pcAdd (a := 56) (b := 4) p15
  have p17 : t17.rip = base + 64#64 := by
    change t16.rip + 4#64 = _
    exact pcAdd (a := 60) (b := 4) p16
  have p18 : t18.rip = base + 68#64 := by
    change t17.rip + 4#64 = _
    exact pcAdd (a := 64) (b := 4) p17
  have p34 : t34.rip = base + 128#64 := by
    change t18.rip + 60#64 = _
    exact pcAdd (a := 68) (b := 60) p18
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k13 := k2.trans (prefixFrame 2 t2 (by decide))
  have k14 := k13.trans (prefixFrame 13 t13 (by decide))
  have k15 := k14.trans (prefixFrame 14 t14 (by decide))
  have k16 := k15.trans (prefixFrame 15 t15 (by decide))
  have k17 := k16.trans (prefixFrame 16 t16 (by decide))
  have k18 := k17.trans (prefixFrame 17 t17 (by decide))
  have k34 := k18.trans (prefixFrame 18 t18 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 13 k13 p13 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 14 k14 p14 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 15 k15 p15 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 16 k16 p16 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 17 k17 p17 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 18 k18 p18 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · change (count s <<< (4 : Nat)) + 64#64 = result s
    rw [shiftedRoom]
    have typed := (tagNat _ 4 (by decide)).mpr tag
    simp [result, input, bytesNeeded, typed, partialBase]

private theorem partialPeers (base : Val) (s : Cpu) (entry : Entry base s)
    (n24 : kind s ≠ 24#64) (n4 : kind s ≠ 4#64) (tag : kind s = 21#64) :
    ∃ t, Retires base ([0, 1, 2, 13, 14, 19, 20, 21, 22, 23, 24].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t13 := effect 2 t2
  let t14 := effect 13 t13
  let t19 := effect 14 t14
  let t20 := effect 19 t19
  let t21 := effect 20 t20
  let t22 := effect 21 t21
  let t23 := effect 22 t22
  let t24 := effect 23 t23
  let t34 := effect 24 t24
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p13 : t13.rip = base + 50#64 := by
    have taken : Cc.eval .ne t2.flags = true := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n24]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 42#64 = _
    exact pcAdd (a := 8) (b := 42) p2
  have p14 : t14.rip = base + 54#64 := by
    change t13.rip + 4#64 = _
    exact pcAdd (a := 50) (b := 4) p13
  have p19 : t19.rip = base + 70#64 := by
    have taken : Cc.eval .ne t14.flags = true := by
      change (!(Flags.sub .q (kind s) 4#64 t13.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n4]
    change (branch t14 .ne 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t14.rip + 16#64 = _
    exact pcAdd (a := 54) (b := 16) p14
  have p20 : t20.rip = base + 74#64 := by
    change t19.rip + 4#64 = _
    exact pcAdd (a := 70) (b := 4) p19
  have p21 : t21.rip = base + 76#64 := by
    have taken : Cc.eval .ne t20.flags = false := by
      change (!(Flags.sub .q (kind s) 21#64 t19.flags).zf) = false
      rw [compare_z]
      simp [tag]
    change (branch t20 .ne 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t20.rip + 2#64 = _
    exact pcAdd (a := 74) (b := 2) p20
  have p22 : t22.rip = base + 83#64 := by
    change t21.rip + 7#64 = _
    exact pcAdd (a := 76) (b := 7) p21
  have p23 : t23.rip = base + 87#64 := by
    change t22.rip + 4#64 = _
    exact pcAdd (a := 83) (b := 4) p22
  have p24 : t24.rip = base + 94#64 := by
    change t23.rip + 7#64 = _
    exact pcAdd (a := 87) (b := 7) p23
  have p34 : t34.rip = base + 128#64 := by
    change t24.rip + 34#64 = _
    exact pcAdd (a := 94) (b := 34) p24
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k13 := k2.trans (prefixFrame 2 t2 (by decide))
  have k14 := k13.trans (prefixFrame 13 t13 (by decide))
  have k19 := k14.trans (prefixFrame 14 t14 (by decide))
  have k20 := k19.trans (prefixFrame 19 t19 (by decide))
  have k21 := k20.trans (prefixFrame 20 t20 (by decide))
  have k22 := k21.trans (prefixFrame 21 t21 (by decide))
  have k23 := k22.trans (prefixFrame 22 t22 (by decide))
  have k24 := k23.trans (prefixFrame 23 t23 (by decide))
  have k34 := k24.trans (prefixFrame 24 t24 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 13 k13 p13 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 14 k14 p14 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 19 k19 p19 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 20 k20 p20 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 21 k21 p21 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 22 k22 p22 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 23 k23 p23 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 24 k24 p24 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · change (peers s <<< (4 : Nat)) + 288#64 = result s
    rw [shiftedRoom]
    have typed := (tagNat _ 21 (by decide)).mpr tag
    simp [result, input, bytesNeeded, typed, partialBase]

private theorem dial (base : Val) (s : Cpu) (entry : Entry base s)
    (n24 : kind s ≠ 24#64) (n4 : kind s ≠ 4#64) (n21 : kind s ≠ 21#64) (tag : kind s = 6#64) :
    ∃ t, Retires base ([0, 1, 2, 13, 14, 19, 20, 25, 26, 33].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t13 := effect 2 t2
  let t14 := effect 13 t13
  let t19 := effect 14 t14
  let t20 := effect 19 t19
  let t25 := effect 20 t20
  let t26 := effect 25 t25
  let t33 := effect 26 t26
  let t34 := effect 33 t33
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p13 : t13.rip = base + 50#64 := by
    have taken : Cc.eval .ne t2.flags = true := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n24]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 42#64 = _
    exact pcAdd (a := 8) (b := 42) p2
  have p14 : t14.rip = base + 54#64 := by
    change t13.rip + 4#64 = _
    exact pcAdd (a := 50) (b := 4) p13
  have p19 : t19.rip = base + 70#64 := by
    have taken : Cc.eval .ne t14.flags = true := by
      change (!(Flags.sub .q (kind s) 4#64 t13.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n4]
    change (branch t14 .ne 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t14.rip + 16#64 = _
    exact pcAdd (a := 54) (b := 16) p14
  have p20 : t20.rip = base + 74#64 := by
    change t19.rip + 4#64 = _
    exact pcAdd (a := 70) (b := 4) p19
  have p25 : t25.rip = base + 96#64 := by
    have taken : Cc.eval .ne t20.flags = true := by
      change (!(Flags.sub .q (kind s) 21#64 t19.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n21]
    change (branch t20 .ne 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t20.rip + 22#64 = _
    exact pcAdd (a := 74) (b := 22) p20
  have p26 : t26.rip = base + 100#64 := by
    change t25.rip + 4#64 = _
    exact pcAdd (a := 96) (b := 4) p25
  have p33 : t33.rip = base + 122#64 := by
    have taken : Cc.eval .e t26.flags = true := by
      change (Flags.sub .q (kind s) 6#64 t25.flags).zf = true
      rw [compare_z]
      simp [tag]
    change (branch t26 .e 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t26.rip + 22#64 = _
    exact pcAdd (a := 100) (b := 22) p26
  have p34 : t34.rip = base + 128#64 := by
    change t33.rip + 6#64 = _
    exact pcAdd (a := 122) (b := 6) p33
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k13 := k2.trans (prefixFrame 2 t2 (by decide))
  have k14 := k13.trans (prefixFrame 13 t13 (by decide))
  have k19 := k14.trans (prefixFrame 14 t14 (by decide))
  have k20 := k19.trans (prefixFrame 19 t19 (by decide))
  have k25 := k20.trans (prefixFrame 20 t20 (by decide))
  have k26 := k25.trans (prefixFrame 25 t25 (by decide))
  have k33 := k26.trans (prefixFrame 26 t26 (by decide))
  have k34 := k33.trans (prefixFrame 33 t33 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 13 k13 p13 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 14 k14 p14 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 19 k19 p19 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 20 k20 p20 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 25 k25 p25 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 26 k26 p26 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 33 k33 p33 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · have typed := (tagNat _ 6 (by decide)).mpr tag
    change 16384#64 = result s
    simp [result, input, bytesNeeded, typed]

private theorem closed (base : Val) (s : Cpu) (entry : Entry base s)
    (n24 : kind s ≠ 24#64) (n4 : kind s ≠ 4#64) (n21 : kind s ≠ 21#64) (n6 : kind s ≠ 6#64) (tag : kind s = 3#64) :
    ∃ t, Retires base ([0, 1, 2, 13, 14, 19, 20, 25, 26, 27, 28, 33].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t13 := effect 2 t2
  let t14 := effect 13 t13
  let t19 := effect 14 t14
  let t20 := effect 19 t19
  let t25 := effect 20 t20
  let t26 := effect 25 t25
  let t27 := effect 26 t26
  let t28 := effect 27 t27
  let t33 := effect 28 t28
  let t34 := effect 33 t33
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p13 : t13.rip = base + 50#64 := by
    have taken : Cc.eval .ne t2.flags = true := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n24]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 42#64 = _
    exact pcAdd (a := 8) (b := 42) p2
  have p14 : t14.rip = base + 54#64 := by
    change t13.rip + 4#64 = _
    exact pcAdd (a := 50) (b := 4) p13
  have p19 : t19.rip = base + 70#64 := by
    have taken : Cc.eval .ne t14.flags = true := by
      change (!(Flags.sub .q (kind s) 4#64 t13.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n4]
    change (branch t14 .ne 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t14.rip + 16#64 = _
    exact pcAdd (a := 54) (b := 16) p14
  have p20 : t20.rip = base + 74#64 := by
    change t19.rip + 4#64 = _
    exact pcAdd (a := 70) (b := 4) p19
  have p25 : t25.rip = base + 96#64 := by
    have taken : Cc.eval .ne t20.flags = true := by
      change (!(Flags.sub .q (kind s) 21#64 t19.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n21]
    change (branch t20 .ne 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t20.rip + 22#64 = _
    exact pcAdd (a := 74) (b := 22) p20
  have p26 : t26.rip = base + 100#64 := by
    change t25.rip + 4#64 = _
    exact pcAdd (a := 96) (b := 4) p25
  have p27 : t27.rip = base + 102#64 := by
    have taken : Cc.eval .e t26.flags = false := by
      change (Flags.sub .q (kind s) 6#64 t25.flags).zf = false
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n6]
    change (branch t26 .e 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t26.rip + 2#64 = _
    exact pcAdd (a := 100) (b := 2) p26
  have p28 : t28.rip = base + 106#64 := by
    change t27.rip + 4#64 = _
    exact pcAdd (a := 102) (b := 4) p27
  have p33 : t33.rip = base + 122#64 := by
    have taken : Cc.eval .e t28.flags = true := by
      change (Flags.sub .q (kind s) 3#64 t27.flags).zf = true
      rw [compare_z]
      simp [tag]
    change (branch t28 .e 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t28.rip + 16#64 = _
    exact pcAdd (a := 106) (b := 16) p28
  have p34 : t34.rip = base + 128#64 := by
    change t33.rip + 6#64 = _
    exact pcAdd (a := 122) (b := 6) p33
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k13 := k2.trans (prefixFrame 2 t2 (by decide))
  have k14 := k13.trans (prefixFrame 13 t13 (by decide))
  have k19 := k14.trans (prefixFrame 14 t14 (by decide))
  have k20 := k19.trans (prefixFrame 19 t19 (by decide))
  have k25 := k20.trans (prefixFrame 20 t20 (by decide))
  have k26 := k25.trans (prefixFrame 25 t25 (by decide))
  have k27 := k26.trans (prefixFrame 26 t26 (by decide))
  have k28 := k27.trans (prefixFrame 27 t27 (by decide))
  have k33 := k28.trans (prefixFrame 28 t28 (by decide))
  have k34 := k33.trans (prefixFrame 33 t33 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 13 k13 p13 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 14 k14 p14 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 19 k19 p19 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 20 k20 p20 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 25 k25 p25 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 26 k26 p26 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 27 k27 p27 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 28 k28 p28 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 33 k33 p33 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · have typed := (tagNat _ 3 (by decide)).mpr tag
    change 16384#64 = result s
    simp [result, input, bytesNeeded, typed]

private theorem disconnect (base : Val) (s : Cpu) (entry : Entry base s)
    (n24 : kind s ≠ 24#64) (n4 : kind s ≠ 4#64) (n21 : kind s ≠ 21#64) (n6 : kind s ≠ 6#64) (n3 : kind s ≠ 3#64) (tag : kind s = 8#64) :
    ∃ t, Retires base ([0, 1, 2, 13, 14, 19, 20, 25, 26, 27, 28, 29, 30, 33].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t13 := effect 2 t2
  let t14 := effect 13 t13
  let t19 := effect 14 t14
  let t20 := effect 19 t19
  let t25 := effect 20 t20
  let t26 := effect 25 t25
  let t27 := effect 26 t26
  let t28 := effect 27 t27
  let t29 := effect 28 t28
  let t30 := effect 29 t29
  let t33 := effect 30 t30
  let t34 := effect 33 t33
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p13 : t13.rip = base + 50#64 := by
    have taken : Cc.eval .ne t2.flags = true := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n24]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 42#64 = _
    exact pcAdd (a := 8) (b := 42) p2
  have p14 : t14.rip = base + 54#64 := by
    change t13.rip + 4#64 = _
    exact pcAdd (a := 50) (b := 4) p13
  have p19 : t19.rip = base + 70#64 := by
    have taken : Cc.eval .ne t14.flags = true := by
      change (!(Flags.sub .q (kind s) 4#64 t13.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n4]
    change (branch t14 .ne 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t14.rip + 16#64 = _
    exact pcAdd (a := 54) (b := 16) p14
  have p20 : t20.rip = base + 74#64 := by
    change t19.rip + 4#64 = _
    exact pcAdd (a := 70) (b := 4) p19
  have p25 : t25.rip = base + 96#64 := by
    have taken : Cc.eval .ne t20.flags = true := by
      change (!(Flags.sub .q (kind s) 21#64 t19.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n21]
    change (branch t20 .ne 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t20.rip + 22#64 = _
    exact pcAdd (a := 74) (b := 22) p20
  have p26 : t26.rip = base + 100#64 := by
    change t25.rip + 4#64 = _
    exact pcAdd (a := 96) (b := 4) p25
  have p27 : t27.rip = base + 102#64 := by
    have taken : Cc.eval .e t26.flags = false := by
      change (Flags.sub .q (kind s) 6#64 t25.flags).zf = false
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n6]
    change (branch t26 .e 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t26.rip + 2#64 = _
    exact pcAdd (a := 100) (b := 2) p26
  have p28 : t28.rip = base + 106#64 := by
    change t27.rip + 4#64 = _
    exact pcAdd (a := 102) (b := 4) p27
  have p29 : t29.rip = base + 108#64 := by
    have taken : Cc.eval .e t28.flags = false := by
      change (Flags.sub .q (kind s) 3#64 t27.flags).zf = false
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n3]
    change (branch t28 .e 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t28.rip + 2#64 = _
    exact pcAdd (a := 106) (b := 2) p28
  have p30 : t30.rip = base + 112#64 := by
    change t29.rip + 4#64 = _
    exact pcAdd (a := 108) (b := 4) p29
  have p33 : t33.rip = base + 122#64 := by
    have taken : Cc.eval .e t30.flags = true := by
      change (Flags.sub .q (kind s) 8#64 t29.flags).zf = true
      rw [compare_z]
      simp [tag]
    change (branch t30 .e 8#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t30.rip + 10#64 = _
    exact pcAdd (a := 112) (b := 10) p30
  have p34 : t34.rip = base + 128#64 := by
    change t33.rip + 6#64 = _
    exact pcAdd (a := 122) (b := 6) p33
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k13 := k2.trans (prefixFrame 2 t2 (by decide))
  have k14 := k13.trans (prefixFrame 13 t13 (by decide))
  have k19 := k14.trans (prefixFrame 14 t14 (by decide))
  have k20 := k19.trans (prefixFrame 19 t19 (by decide))
  have k25 := k20.trans (prefixFrame 20 t20 (by decide))
  have k26 := k25.trans (prefixFrame 25 t25 (by decide))
  have k27 := k26.trans (prefixFrame 26 t26 (by decide))
  have k28 := k27.trans (prefixFrame 27 t27 (by decide))
  have k29 := k28.trans (prefixFrame 28 t28 (by decide))
  have k30 := k29.trans (prefixFrame 29 t29 (by decide))
  have k33 := k30.trans (prefixFrame 30 t30 (by decide))
  have k34 := k33.trans (prefixFrame 33 t33 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 13 k13 p13 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 14 k14 p14 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 19 k19 p19 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 20 k20 p20 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 25 k25 p25 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 26 k26 p26 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 27 k27 p27 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 28 k28 p28 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 29 k29 p29 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 30 k30 p30 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 33 k33 p33 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · have typed := (tagNat _ 8 (by decide)).mpr tag
    change 16384#64 = result s
    simp [result, input, bytesNeeded, typed]

private theorem other (base : Val) (s : Cpu) (entry : Entry base s)
    (n24 : kind s ≠ 24#64) (n4 : kind s ≠ 4#64) (n21 : kind s ≠ 21#64) (n6 : kind s ≠ 6#64) (n3 : kind s ≠ 3#64) (n8 : kind s ≠ 8#64) :
    ∃ t, Retires base ([0, 1, 2, 13, 14, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t ∧
      t.rip = base + 128#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r8 = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t1 := effect 0 s
  let t2 := effect 1 t1
  let t13 := effect 2 t2
  let t14 := effect 13 t13
  let t19 := effect 14 t14
  let t20 := effect 19 t19
  let t25 := effect 20 t20
  let t26 := effect 25 t25
  let t27 := effect 26 t26
  let t28 := effect 27 t27
  let t29 := effect 28 t28
  let t30 := effect 29 t29
  let t31 := effect 30 t30
  let t32 := effect 31 t31
  let t34 := effect 32 t32
  have p0 : s.rip = base + 0#64 := by simpa using entry.pc
  have p1 : t1.rip = base + 4#64 := by
    change s.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) p0
  have p2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) p1
  have p13 : t13.rip = base + 50#64 := by
    have taken : Cc.eval .ne t2.flags = true := by
      change (!(Flags.sub .q (kind s) 24#64 t1.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n24]
    change (branch t2 .ne 40#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t2.rip + 42#64 = _
    exact pcAdd (a := 8) (b := 42) p2
  have p14 : t14.rip = base + 54#64 := by
    change t13.rip + 4#64 = _
    exact pcAdd (a := 50) (b := 4) p13
  have p19 : t19.rip = base + 70#64 := by
    have taken : Cc.eval .ne t14.flags = true := by
      change (!(Flags.sub .q (kind s) 4#64 t13.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n4]
    change (branch t14 .ne 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t14.rip + 16#64 = _
    exact pcAdd (a := 54) (b := 16) p14
  have p20 : t20.rip = base + 74#64 := by
    change t19.rip + 4#64 = _
    exact pcAdd (a := 70) (b := 4) p19
  have p25 : t25.rip = base + 96#64 := by
    have taken : Cc.eval .ne t20.flags = true := by
      change (!(Flags.sub .q (kind s) 21#64 t19.flags).zf) = true
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n21]
    change (branch t20 .ne 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t20.rip + 22#64 = _
    exact pcAdd (a := 74) (b := 22) p20
  have p26 : t26.rip = base + 100#64 := by
    change t25.rip + 4#64 = _
    exact pcAdd (a := 96) (b := 4) p25
  have p27 : t27.rip = base + 102#64 := by
    have taken : Cc.eval .e t26.flags = false := by
      change (Flags.sub .q (kind s) 6#64 t25.flags).zf = false
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n6]
    change (branch t26 .e 20#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t26.rip + 2#64 = _
    exact pcAdd (a := 100) (b := 2) p26
  have p28 : t28.rip = base + 106#64 := by
    change t27.rip + 4#64 = _
    exact pcAdd (a := 102) (b := 4) p27
  have p29 : t29.rip = base + 108#64 := by
    have taken : Cc.eval .e t28.flags = false := by
      change (Flags.sub .q (kind s) 3#64 t27.flags).zf = false
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n3]
    change (branch t28 .e 14#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t28.rip + 2#64 = _
    exact pcAdd (a := 106) (b := 2) p28
  have p30 : t30.rip = base + 112#64 := by
    change t29.rip + 4#64 = _
    exact pcAdd (a := 108) (b := 4) p29
  have p31 : t31.rip = base + 114#64 := by
    have taken : Cc.eval .e t30.flags = false := by
      change (Flags.sub .q (kind s) 8#64 t29.flags).zf = false
      rw [compare_z]
      simp [beq_eq_false_iff_ne.mpr n8]
    change (branch t30 .e 8#64).rip = _
    rw [nextBranch _ _ _ _ taken]
    change t30.rip + 2#64 = _
    exact pcAdd (a := 112) (b := 2) p30
  have p32 : t32.rip = base + 120#64 := by
    change t31.rip + 6#64 = _
    exact pcAdd (a := 114) (b := 6) p31
  have p34 : t34.rip = base + 128#64 := by
    change t32.rip + 8#64 = _
    exact pcAdd (a := 120) (b := 8) p32
  have k0 := Snapshot.refl s
  have k1 := k0.trans (prefixFrame 0 s (by decide))
  have k2 := k1.trans (prefixFrame 1 t1 (by decide))
  have k13 := k2.trans (prefixFrame 2 t2 (by decide))
  have k14 := k13.trans (prefixFrame 13 t13 (by decide))
  have k19 := k14.trans (prefixFrame 14 t14 (by decide))
  have k20 := k19.trans (prefixFrame 19 t19 (by decide))
  have k25 := k20.trans (prefixFrame 20 t20 (by decide))
  have k26 := k25.trans (prefixFrame 25 t25 (by decide))
  have k27 := k26.trans (prefixFrame 26 t26 (by decide))
  have k28 := k27.trans (prefixFrame 27 t27 (by decide))
  have k29 := k28.trans (prefixFrame 28 t28 (by decide))
  have k30 := k29.trans (prefixFrame 29 t29 (by decide))
  have k31 := k30.trans (prefixFrame 30 t30 (by decide))
  have k32 := k31.trans (prefixFrame 31 t31 (by decide))
  have k34 := k32.trans (prefixFrame 32 t32 (by decide))
  refine ⟨t34, ?_, p34, k34.running.trans entry.running, k34.mem, ?_, k34.stack, k34.rdx, k34.regs, k34.frame, k34.bits⟩
  · refine prefixStep entry 0 k0 p0 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 1 k1 p1 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 2 k2 p2 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 13 k13 p13 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 14 k14 p14 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 19 k19 p19 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 20 k20 p20 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 25 k25 p25 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 26 k26 p26 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 27 k27 p27 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 28 k28 p28 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 29 k29 p29 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 30 k30 p30 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 31 k31 p31 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    refine prefixStep entry 32 k32 p32 (by decide) ?_ ?_
    · intro atQueue; rcases atQueue with h | h <;> contradiction
    exact .done _
  · exact (default_value s n24 n4 n21 n6 n3 n8).symm

private theorem finish (base : Val) (s t : Cpu) (entry : Entry base s)
    (pc34 : t.rip = base + 128#64) (running : t.ms = none) (memory : t.mem = s.mem)
    (rounded : t.regs.r8 = result s) (stack : t.regs.rsp = s.regs.rsp)
    (output : t.regs.rdx = s.regs.rdx) :
    ∃ u, Retires base ([34, 35, 36].map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) t u ∧
      u.regs.rax = 0 ∧ u.rip = s.mem.readSize .q s.regs.rsp ∧ u.regs.rsp = s.regs.rsp + 8 ∧
      u.ms = none ∧ u.mem = referenceMemory s ∧ Kept t u ∧
      ambient u = ambient t ∧ u.oracle.bits = t.oracle.bits := by
  let a34 := t
  let a35 := effect 34 a34
  let a36 := effect 35 a35
  let a37 := effect 36 a36
  let event := eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp
  have loadedBefore : ImageLoaded base t.mem := memory.symm ▸ entry.loaded
  have mem : a35.mem = referenceMemory s := by
    change t.mem.writeSize .q (t.regs.rdx + 0) t.regs.r8 = _
    rw [memory, output, show (s.regs.rdx + 0 : Val) = s.regs.rdx from BitVec.add_zero _]
    exact congrArg (s.mem.writeSize .q s.regs.rdx) rounded
  have loaded : ImageLoaded base a35.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : a36.mem.readSize .q a36.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a35.mem.readSize .q t.regs.rsp = _
    rw [mem, stack]
    exact writeLeavesReturn base s entry _
  have pc35 : a35.rip = base + 131#64 := by
    change a34.rip + 3#64 = _
    rw [pc34, BitVec.add_assoc]
    rfl
  have pc36 : a36.rip = base + 133#64 := by
    change a35.rip + 2#64 = _
    rw [pc35, BitVec.add_assoc]
    rfl
  have f34 := fetch_site base a34 34 (by decide) loadedBefore pc34
  have h34 : step instructions[34]! a34 = a35 :=
    instruction_effect 34 a34 running (fun _ invalid => nomatch invalid) (fun bad => False.elim ((by decide : (34 : Nat) ≠ 36) bad))
  have o34 : ObservedStep base a34 a35 (event 34) := by
    rw [← h34]
    apply observeAt 34 (s := a34) running f34
    change (a34.rip, [(true, t.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc34, output]
    simp [eventAt, offsets, BitVec.add_zero] <;> rfl
  have f35 := fetch_site base a35 35 (by decide) loaded pc35
  have h35 : step instructions[35]! a35 = a36 := instruction_effect 35 a35 running (fun _ invalid => nomatch invalid) (fun bad => False.elim ((by decide : (35 : Nat) ≠ 36) bad))
  have o35 : ObservedStep base a35 a36 (event 35) := by
    rw [← h35]
    apply observeAt 35 (s := a35) running f35
    change (a35.rip, []) = _
    rw [pc35]
    simp [eventAt, offsets] <;> rfl
  have f36 := fetch_site base a36 36 (by decide) loaded pc36
  have h36 : step instructions[36]! a36 = a37 := instruction_effect 36 a36 running (fun _ invalid => nomatch invalid) (fun _ => ret.symm ▸ entry.returnCanonical)
  have o36 : ObservedStep base a36 a37 (event 36) := by
    rw [← h36]
    apply observeAt 36 (s := a36) running f36
    change (a36.rip, [(false, t.regs.rsp, 8)]) = _
    rw [pc36, stack]
    simp [eventAt, offsets] <;> rfl
  refine ⟨a37, ?_, rfl, ret, congrArg (· + 8) stack, running, mem, ?_, rfl, rfl⟩
  · exact .next o34 <| .next o35 <| .next o36 <| .done _
  · intro r kept
    cases r <;> first | rfl | simp_all

private theorem append_retires {base : Val} {s t u : Cpu} {head tail : List Event}
    (a : Retires base head s t) (b : Retires base tail t u) :
    Retires base (head ++ tail) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private theorem finishPath {base : Val} {s t : Cpu} {sites : List Nat} (entry : Entry base s)
    (pathEq : path (kind s) = sites ++ [34, 35, 36])
    (front : Retires base (sites.map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)) s t)
    (pc : t.rip = base + 128#64) (running : t.ms = none) (memory : t.mem = s.mem)
    (rounded : t.regs.r8 = result s) (stack : t.regs.rsp = s.regs.rsp) (output : t.regs.rdx = s.regs.rdx)
    (kept : Kept s t) (frame : ambient t = ambient s) (bits : t.oracle.bits = s.oracle.bits) :
    ∃ final, Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      Kept s final ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  obtain ⟨final, tail, zero, ret, sp, running, mem, keepTail, frameTail, bitsTail⟩ :=
    finish base s t entry pc running memory rounded stack output
  refine ⟨final, ?_, zero, ret, sp, running, mem, kept.trans keepTail,
    frameTail.trans frame, bitsTail.trans bits⟩
  simp only [callTrace, pathEq, List.map_append]
  exact append_retires front tail


theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      Kept s final ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  by_cases tag24 : kind s = 24#64
  · obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      datagram base s entry tag24
    exact finishPath entry (by simp [path, tag24]) run pc running mem room stack output kept frame bits
  by_cases tag4 : kind s = 4#64
  · obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      receive base s entry tag24 tag4
    exact finishPath entry (by simp [path, tag24, tag4]) run pc running mem room stack output kept frame bits
  by_cases tag21 : kind s = 21#64
  · obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      partialPeers base s entry tag24 tag4 tag21
    exact finishPath entry (by simp [path, tag24, tag4, tag21]) run pc running mem room stack output kept frame bits
  by_cases tag6 : kind s = 6#64
  · obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      dial base s entry tag24 tag4 tag21 tag6
    exact finishPath entry (by simp [path, tag24, tag4, tag21, tag6]) run pc running mem room stack output kept frame bits
  by_cases tag3 : kind s = 3#64
  · obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      closed base s entry tag24 tag4 tag21 tag6 tag3
    exact finishPath entry (by simp [path, tag24, tag4, tag21, tag6, tag3]) run pc running mem room stack output kept frame bits
  by_cases tag8 : kind s = 8#64
  · obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      disconnect base s entry tag24 tag4 tag21 tag6 tag3 tag8
    exact finishPath entry (by simp [path, tag24, tag4, tag21, tag6, tag3, tag8]) run pc running mem room stack output kept frame bits
  obtain ⟨t, run, pc, running, mem, room, stack, output, kept, frame, bits⟩ :=
      other base s entry tag24 tag4 tag21 tag6 tag3 tag8
  exact finishPath entry (by simp [path, tag24, tag4, tag21, tag6, tag3, tag8]) run pc running mem room stack output kept frame bits

end Libp2p.EventRoom.X86_64
