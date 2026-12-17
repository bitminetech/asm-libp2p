import Proofs.ShellDropRISCV64Return

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
variable {err : Address} {l : Lease}

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem reserve {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) (ok : Fits q)
    (live : Live p s base t 7) (c : Checked t state query err q) (mem : t.mem = s.mem) :
    ∃ f, Prefix p base stop state query err q t
      [event base 7 (some (query + 8#64,8)),
       event base 8 (some (err,8)),
       event base 9 (some (query,8)),
       event base 10,
       event base 11,
       event base 12 (some (state + 16#64,8)),
       event base 13 (some (dest state q,8)),
       event base 14,
       event base 15 (some (dest state q + 8#64,8)),
       event base 16 (some (dest state q + 16#64,8)),
       event base 17 (some (dest state q + 24#64,8)),
       event base 18,
       event base 19 (some (query,8)),
       event base 20 (some (query + 16#64,8)),
       event base 21 (some (query + 24#64,8)),
       event base 22,
       event base 23] f ∧
      Live p s base f 24 ∧ f.regs.get? .x10 = some l.socket ∧
      f.regs.get? .x17 = some 57#64 ∧ f.mem = (expected p s state query q).mem := by
  let m7 := t
  let l7 := live
  have ptr7 : m7.regs.get? .x10 = some (query) := by
    simp (disch := decide) only [m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  let m8 := writeAdvanced base 7 m7 .x17 (q.handle)
  have l8 : Live p s base m8 8 := l7.written .x17 _ rfl rfl
  have h7 := field_prefix b l7.stable l7.image 7 l7.pc
    (ptr := query) (address := query + 8#64) (.Regidx 17) (.Regidx 10) 8 rfl rfl
    (loan := Borrowed.handle) (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide)
      (by have span : query.toNat + 32 ≤ 2^64 := b.queryExtent; omega))
    (fun u regs => reg10 u _ (prep_read ptr7 regs (by decide))) .x17 rfl (by decide) put17
  have field7 : mappedBytes (p.view m7) (query + 8#64) 8 = q.handle := by
    have same : m7.mem = s.mem := mem
    simpa only [mappedBytes, Placement.view, same] using b.handleWord
  rw [field7,observe7 _ _ _ ptr7] at h7
  have ptr8 : m8.regs.get? .x12 = some (err) := by
    simp (disch := decide) only [m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  let m9 := writeAdvanced base 8 m8 .x12 (q.value)
  have l9 : Live p s base m9 9 := l8.written .x12 _ rfl rfl
  have h8 := field_prefix b l8.stable l8.image 8 l8.pc
    (ptr := err) (address := err) (.Regidx 12) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.value) b.errorAligned
    (fun u regs => reg12 u _ (prep_read ptr8 regs (by decide))) .x12 rfl (by decide) put12
  have field8 : mappedBytes (p.view m8) (err) 8 = q.value := by
    have same : m8.mem = s.mem := mem
    simpa only [mappedBytes, Placement.view, same] using b.valueWord
  rw [field8,observe8 _ _ _ ptr8] at h8
  have ptr9 : m9.regs.get? .x10 = some (query) := by
    simp (disch := decide) only [m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  let m10 := writeAdvanced base 9 m9 .x5 (l.socket)
  have l10 : Live p s base m10 10 := l9.written .x5 _ rfl rfl
  have h9 := field_prefix b l9.stable l9.image 9 l9.pc
    (ptr := query) (address := query) (.Regidx 5) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.socket) b.queryAligned
    (fun u regs => reg10 u _ (prep_read ptr9 regs (by decide))) .x5 rfl (by decide) put5
  have field9 : mappedBytes (p.view m9) (query) 8 = l.socket := by
    have same : m9.mem = s.mem := mem
    simpa only [mappedBytes, Placement.view, same] using b.socketWord
  rw [field9,observe9 _ _ _ ptr9] at h9
  have ptr10 : m10.regs.get? .x11 = some (state) := by
    simp (disch := decide) only [m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have dst10 : m10.regs.get? .x14 = some (BitVec.ofNat 64 q.cursor) := by
    simp (disch := decide) only [m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h10 := op10 b l10 ptr10 dst10
  let m11 := writeAdvanced base 10 m10 .x14 (dest state q)
  have l11 : Live p s base m11 11 := l10.written .x14 _ rfl rfl
  have ct11 : m11.regs.get? .x15 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have len11 : m11.regs.get? .x16 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h11 := op11 b l11 ct11 len11
  let m12 := writeAdvanced base 11 m11 .x15 (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  have l12 : Live p s base m12 12 := l11.written .x15 _ rfl rfl
  have ptr12 : m12.regs.get? .x11 = some (state) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have val12 : m12.regs.get? .x15 = some (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h12 := store_prefix b ok .count 12 l12 (word := BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length) (ptr := state)
    (.Regidx 15) (.Regidx 11) 16 rfl rfl
    (fun u regs => reg11 u _ (prep_read ptr12 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val12 regs (by decide)))
  rw [observe12 _ _ _ ptr12] at h12
  let m13 := stored 12 base (p.physical (state + 16#64)) (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length) m12
  have l13 : Live p s base m13 13 := l12.stored_next b ok .count _ rfl
  have mem13 := stored_memory (p := p) (t := m12) 12 base (state + 16#64) (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length) (show m12.mem = s.mem from mem)
  have ptr13 : m13.regs.get? .x14 = some (dest state q) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have val13 : m13.regs.get? .x16 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h13 := store_prefix b ok .size 13 l13 (word := BitVec.ofNat 64 q.length) (ptr := dest state q)
    (.Regidx 16) (.Regidx 14) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg14 u _ (prep_read ptr13 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read val13 regs (by decide)))
  rw [observe13 _ _ _ ptr13] at h13
  let m14 := stored 13 base (p.physical (dest state q)) (BitVec.ofNat 64 q.length) m13
  have l14 : Live p s base m14 14 := l13.stored_next b ok .size _ rfl
  have mem14 := stored_memory (p := p) (t := m13) 13 base (dest state q) (BitVec.ofNat 64 q.length) mem13
  let m15 := writeAdvanced base 14 m14 .x16 (6)
  have l15 : Live p s base m15 15 := l14.written .x16 _ rfl rfl
  have h14 := constant_prefix b l14.stable l14.image 14 l14.pc (.Regidx 16) .x16 (by decide) rfl 6 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h14
  change Prefix p base stop state query err q m14 [event base 14] m15 at h14
  have ptr15 : m15.regs.get? .x14 = some (dest state q) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have val15 : m15.regs.get? .x16 = some (6) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h15 := store_prefix b ok .kind 15 l15 (word := 6) (ptr := dest state q)
    (.Regidx 16) (.Regidx 14) 8 rfl rfl
    (fun u regs => reg14 u _ (prep_read ptr15 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read val15 regs (by decide)))
  rw [observe15 _ _ _ ptr15] at h15
  let m16 := stored 15 base (p.physical (dest state q + 8#64)) (6) m15
  have l16 : Live p s base m16 16 := l15.stored_next b ok .kind _ rfl
  have mem16 := stored_memory (p := p) (t := m15) 15 base (dest state q + 8#64) (6) mem14
  have ptr16 : m16.regs.get? .x14 = some (dest state q) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have val16 : m16.regs.get? .x17 = some (q.handle) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h16 := store_prefix b ok .handle 16 l16 (word := q.handle) (ptr := dest state q)
    (.Regidx 17) (.Regidx 14) 16 rfl rfl
    (fun u regs => reg14 u _ (prep_read ptr16 regs (by decide)))
    (fun u regs => reg17 u _ (prep_read val16 regs (by decide)))
  rw [observe16 _ _ _ ptr16] at h16
  let m17 := stored 16 base (p.physical (dest state q + 16#64)) (q.handle) m16
  have l17 : Live p s base m17 17 := l16.stored_next b ok .handle _ rfl
  have mem17 := stored_memory (p := p) (t := m16) 16 base (dest state q + 16#64) (q.handle) mem16
  have ptr17 : m17.regs.get? .x14 = some (dest state q) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have val17 : m17.regs.get? .x12 = some (q.value) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h17 := store_prefix b ok .value 17 l17 (word := q.value) (ptr := dest state q)
    (.Regidx 12) (.Regidx 14) 24 rfl rfl
    (fun u regs => reg14 u _ (prep_read ptr17 regs (by decide)))
    (fun u regs => reg12 u _ (prep_read val17 regs (by decide)))
  rw [observe17 _ _ _ ptr17] at h17
  let m18 := stored 17 base (p.physical (dest state q + 24#64)) (q.value) m17
  have l18 : Live p s base m18 18 := l17.stored_next b ok .value _ rfl
  have mem18 := stored_memory (p := p) (t := m17) 17 base (dest state q + 24#64) (q.value) mem17
  let m19 := writeAdvanced base 18 m18 .x16 (-1)
  have l19 : Live p s base m19 19 := l18.written .x16 _ rfl rfl
  have h18 := constant_prefix b l18.stable l18.image 18 l18.pc (.Regidx 16) .x16 (by decide) rfl 4095 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h18
  change Prefix p base stop state query err q m18 [event base 18] m19 at h18
  have ptr19 : m19.regs.get? .x10 = some (query) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have val19 : m19.regs.get? .x16 = some (-1) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h19 := store_prefix b ok .socket 19 l19 (word := -1) (ptr := query)
    (.Regidx 16) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg10 u _ (prep_read ptr19 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read val19 regs (by decide)))
  rw [observe19 _ _ _ ptr19] at h19
  let m20 := stored 19 base (p.physical (query)) (-1) m19
  have l20 : Live p s base m20 20 := l19.stored_next b ok .socket _ rfl
  have mem20 := stored_memory (p := p) (t := m19) 19 base (query) (-1) mem18
  have ptr20 : m20.regs.get? .x10 = some (query) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h20 := store_prefix b ok .stateWord 20 l20 (word := 0) (ptr := query)
    (.Regidx 0) (.Regidx 10) 16 rfl rfl
    (fun u regs => reg10 u _ (prep_read ptr20 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe20 _ _ _ ptr20] at h20
  let m21 := stored 20 base (p.physical (query + 16#64)) (0) m20
  have l21 : Live p s base m21 21 := l20.stored_next b ok .stateWord _ rfl
  have mem21 := stored_memory (p := p) (t := m20) 20 base (query + 16#64) (0) mem20
  have ptr21 : m21.regs.get? .x10 = some (query) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h21 := store_prefix b ok .length 21 l21 (word := 0) (ptr := query)
    (.Regidx 0) (.Regidx 10) 24 rfl rfl
    (fun u regs => reg10 u _ (prep_read ptr21 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe21 _ _ _ ptr21] at h21
  let m22 := stored 21 base (p.physical (query + 24#64)) (0) m21
  have l22 : Live p s base m22 22 := l21.stored_next b ok .length _ rfl
  have mem22 := stored_memory (p := p) (t := m21) 21 base (query + 24#64) (0) mem21
  have fd : m22.regs.get? .x5 = some (l.socket) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have h22 := op22 b l22 fd
  let m23 := writeAdvanced base 22 m22 .x10 (l.socket)
  have l23 : Live p s base m23 23 := l22.written .x10 _ rfl rfl
  let m24 := writeAdvanced base 23 m23 .x17 (57)
  have l24 : Live p s base m24 24 := l23.written .x17 _ rfl rfl
  have h23 := constant_prefix b l23.stable l23.image 23 l23.pc (.Regidx 17) .x17 (by decide) rfl 57 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h23
  change Prefix p base stop state query err q m23 [event base 23] m24 at h23
  have arg : m24.regs.get? .x10 = some (l.socket) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  have num : m24.regs.get? .x17 = some (57) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,stored,patch_regs,
      writeAdvanced,finishAt,prepared,read_put,read_put_other,c.pointer,c.request,c.errorPointer,
      c.count,c.length,c.cursor]
  refine ⟨m24, h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16.append (h17.append (h18.append (h19.append (h20.append (h21.append (h22.append (h23)))))))))))))))), l24,arg,num,?_⟩
  simpa only [expected,commit,appendRecord,ok,if_true,record,count_eq ok,b.closed] using mem22

end Libp2p.ShellDrop.RISCV64
