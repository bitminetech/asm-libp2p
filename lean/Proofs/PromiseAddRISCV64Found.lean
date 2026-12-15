import Proofs.PromiseAddRISCV64Return
namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

def InputAt (p : Placement) (s : Machine) (state : Address) (q : Request) :=
  Fields (fun a => mappedBytes (p.view s) a 8) state q

theorem input_store {p : Placement} {s t : Machine} {base state query stop row : Address}
    {q : Request} (b : Boundary p s base state query stop q)
    (inside : InTable query row) (d : Nat) (aligned : d % 8 = 0) (fit : d ≤ 48)
    (v : Address) (h : InputAt p t state q) :
    InputAt p (store p t (row + BitVec.ofNat 64 d) v) state q := by
  unfold store VarintLength.RISCV64.patchWord
  generalize e : List.range 8 = indices
  have valid : ∀ j ∈ indices, j < 8 := by rw [← e]; simp
  clear e
  induction indices generalizing t with
  | nil => exact h
  | cons j rest ih =>
    apply ih
    · have hj := valid j (by simp)
      intro off alg bound
      dsimp only
      rw [VarintLength.RISCV64.mappedBytes_patch_peer]
      · exact h off alg bound
      · intro i hi
        rw [← b.contiguous row inside d aligned fit j hj]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact b.outputJobApart _ (fits inside fit hj) _ (by omega)
    · intro k hk
      exact valid k (by simp [hk])

theorem found {p : Placement} {s t : Machine} {base state query stop row : Address}
    {q : Request} (b : Boundary p s base state query stop q)
    (inside : InTable query row) (live : Live p s base t 8)
    (input : t.regs.get? .x10 = some state) (output : t.regs.get? .x11 = some row)
    (same : t.mem = s.mem) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q) t
      (foundTrace base state row) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (insert (store p) row q s).mem := by
  let m8 := t
  have l8 : Live p s base m8 8 := live
  have data8 : InputAt p m8 state q := by
    have eq : p.view m8 = p.view s := by simp only [Placement.view,m8,same]
    unfold InputAt
    rw [eq]
    exact b.fields
  have src8 : m8.regs.get? .x10 = some state := by
    simp (disch := decide) only [m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan8 := Borrowed.field (q := q) (state := state) (query := query) 0 (by decide) (by decide)
  have h8 := field_prefix b l8.stable l8.image 8 l8.pc
    (ptr := state) (address := state + BitVec.ofNat 64 0) (.Regidx 15) (.Regidx 10) 0 rfl rfl
    loan8 (b.aligned _ _ loan8)
    (fun u regs => reg10 u _ (prep_read src8 regs (by decide))) .x15 rfl (by decide) put15
  have v8 : mappedBytes (p.view m8) (state + BitVec.ofNat 64 0) 8 = q.peer :=
    data8 0 (by decide) (by decide)
  rw [v8, observe8 _ _ _ src8] at h8
  let m9 := writeAdvanced base 8 m8 .x15 q.peer
  have l9 : Live p s base m9 9 := l8.written .x15 _ rfl rfl
  have dst9 : m9.regs.get? .x11 = some row := by
    simp (disch := decide) only [m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val9 : m9.regs.get? .x15 = some q.peer := by
    simp (disch := decide) only [m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h9 := store_prefix b inside (d := 0) (by decide) (by decide) 9 l9
    (word := q.peer) (ptr := row) (.Regidx 15) (.Regidx 11) 0 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst9 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val9 regs (by decide)))
  rw [observe9 _ _ _ dst9] at h9
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h9
  let m10 := stored 9 base (p.physical row) q.peer m9
  have l10 : Live p s base m10 10 := by
    have after := l9.stored_next (j := 10) b inside (d := 0) (by decide) (by decide) q.peer rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem10 := stored_memory (p := p) (t := m9) 9 base row q.peer same
  have data10 : InputAt p m10 state q := by
    have after := input_store (t := m9) b inside 0 (by decide) (by decide) q.peer data8
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at after
    exact after
  have src10 : m10.regs.get? .x10 = some state := by
    simp (disch := decide) only [m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan10 := Borrowed.field (q := q) (state := state) (query := query) 8 (by decide) (by decide)
  have h10 := field_prefix b l10.stable l10.image 10 l10.pc
    (ptr := state) (address := state + BitVec.ofNat 64 8) (.Regidx 15) (.Regidx 10) 8 rfl rfl
    loan10 (b.aligned _ _ loan10)
    (fun u regs => reg10 u _ (prep_read src10 regs (by decide))) .x15 rfl (by decide) put15
  have v10 : mappedBytes (p.view m10) (state + BitVec.ofNat 64 8) 8 = q.now :=
    data10 8 (by decide) (by decide)
  rw [v10, observe10 _ _ _ src10] at h10
  let m11 := writeAdvanced base 10 m10 .x15 q.now
  have l11 : Live p s base m11 11 := l10.written .x15 _ rfl rfl
  have src11 : m11.regs.get? .x10 = some state := by
    simp (disch := decide) only [m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan11 := Borrowed.field (q := q) (state := state) (query := query) 56 (by decide) (by decide)
  have h11 := field_prefix b l11.stable l11.image 11 l11.pc
    (ptr := state) (address := state + BitVec.ofNat 64 56) (.Regidx 16) (.Regidx 10) 56 rfl rfl
    loan11 (b.aligned _ _ loan11)
    (fun u regs => reg10 u _ (prep_read src11 regs (by decide))) .x16 rfl (by decide) put16
  have v11 : mappedBytes (p.view m11) (state + BitVec.ofNat 64 56) 8 = q.delay :=
    data10 56 (by decide) (by decide)
  rw [v11, observe11 _ _ _ src11] at h11
  let m12 := writeAdvanced base 11 m11 .x16 q.delay
  have l12 : Live p s base m12 12 := l11.written .x16 _ rfl rfl
  have x12 : m12.regs.get? .x15 = some q.now := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have y12 : m12.regs.get? .x16 = some q.delay := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h12 := op12 b l12 x12 y12
  let m13 := writeAdvanced base 12 m12 .x15 (q.now + q.delay)
  have l13 : Live p s base m13 13 := l12.written .x15 _ rfl rfl
  have dst13 : m13.regs.get? .x11 = some row := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val13 : m13.regs.get? .x15 = some (q.now + q.delay) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h13 := store_prefix b inside (d := 8) (by decide) (by decide) 13 l13
    (word := (q.now + q.delay)) (ptr := row) (.Regidx 15) (.Regidx 11) 8 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst13 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val13 regs (by decide)))
  rw [observe13 _ _ _ dst13] at h13
  let m14 := stored 13 base (p.physical (row + 8)) (q.now + q.delay) m13
  have l14 : Live p s base m14 14 := by
    have after := l13.stored_next (j := 14) b inside (d := 8) (by decide) (by decide) (q.now + q.delay) rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem14 := stored_memory (p := p) (t := m13) 13 base (row + 8) (q.now + q.delay) mem10
  have data14 : InputAt p m14 state q := by
    have after := input_store (t := m13) b inside 8 (by decide) (by decide) (q.now + q.delay) data10
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at after
    exact after
  have src14 : m14.regs.get? .x10 = some state := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan14 := Borrowed.field (q := q) (state := state) (query := query) 16 (by decide) (by decide)
  have h14 := field_prefix b l14.stable l14.image 14 l14.pc
    (ptr := state) (address := state + BitVec.ofNat 64 16) (.Regidx 15) (.Regidx 10) 16 rfl rfl
    loan14 (b.aligned _ _ loan14)
    (fun u regs => reg10 u _ (prep_read src14 regs (by decide))) .x15 rfl (by decide) put15
  have v14 : mappedBytes (p.view m14) (state + BitVec.ofNat 64 16) 8 = q.length :=
    data14 16 (by decide) (by decide)
  rw [v14, observe14 _ _ _ src14] at h14
  let m15 := writeAdvanced base 14 m14 .x15 q.length
  have l15 : Live p s base m15 15 := l14.written .x15 _ rfl rfl
  have dst15 : m15.regs.get? .x11 = some row := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val15 : m15.regs.get? .x15 = some q.length := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h15 := store_prefix b inside (d := 16) (by decide) (by decide) 15 l15
    (word := q.length) (ptr := row) (.Regidx 15) (.Regidx 11) 16 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst15 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val15 regs (by decide)))
  rw [observe15 _ _ _ dst15] at h15
  let m16 := stored 15 base (p.physical (row + 16)) q.length m15
  have l16 : Live p s base m16 16 := by
    have after := l15.stored_next (j := 16) b inside (d := 16) (by decide) (by decide) q.length rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem16 := stored_memory (p := p) (t := m15) 15 base (row + 16) q.length mem14
  have data16 : InputAt p m16 state q := by
    have after := input_store (t := m15) b inside 16 (by decide) (by decide) q.length data14
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at after
    exact after
  have src16 : m16.regs.get? .x10 = some state := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan16 := Borrowed.field (q := q) (state := state) (query := query) 24 (by decide) (by decide)
  have h16 := field_prefix b l16.stable l16.image 16 l16.pc
    (ptr := state) (address := state + BitVec.ofNat 64 24) (.Regidx 15) (.Regidx 10) 24 rfl rfl
    loan16 (b.aligned _ _ loan16)
    (fun u regs => reg10 u _ (prep_read src16 regs (by decide))) .x15 rfl (by decide) put15
  have v16 : mappedBytes (p.view m16) (state + BitVec.ofNat 64 24) 8 = q.id0 :=
    data16 24 (by decide) (by decide)
  rw [v16, observe16 _ _ _ src16] at h16
  let m17 := writeAdvanced base 16 m16 .x15 q.id0
  have l17 : Live p s base m17 17 := l16.written .x15 _ rfl rfl
  have dst17 : m17.regs.get? .x11 = some row := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val17 : m17.regs.get? .x15 = some q.id0 := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h17 := store_prefix b inside (d := 24) (by decide) (by decide) 17 l17
    (word := q.id0) (ptr := row) (.Regidx 15) (.Regidx 11) 24 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst17 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val17 regs (by decide)))
  rw [observe17 _ _ _ dst17] at h17
  let m18 := stored 17 base (p.physical (row + 24)) q.id0 m17
  have l18 : Live p s base m18 18 := by
    have after := l17.stored_next (j := 18) b inside (d := 24) (by decide) (by decide) q.id0 rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem18 := stored_memory (p := p) (t := m17) 17 base (row + 24) q.id0 mem16
  have data18 : InputAt p m18 state q := by
    have after := input_store (t := m17) b inside 24 (by decide) (by decide) q.id0 data16
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at after
    exact after
  have src18 : m18.regs.get? .x10 = some state := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan18 := Borrowed.field (q := q) (state := state) (query := query) 32 (by decide) (by decide)
  have h18 := field_prefix b l18.stable l18.image 18 l18.pc
    (ptr := state) (address := state + BitVec.ofNat 64 32) (.Regidx 15) (.Regidx 10) 32 rfl rfl
    loan18 (b.aligned _ _ loan18)
    (fun u regs => reg10 u _ (prep_read src18 regs (by decide))) .x15 rfl (by decide) put15
  have v18 : mappedBytes (p.view m18) (state + BitVec.ofNat 64 32) 8 = q.id1 :=
    data18 32 (by decide) (by decide)
  rw [v18, observe18 _ _ _ src18] at h18
  let m19 := writeAdvanced base 18 m18 .x15 q.id1
  have l19 : Live p s base m19 19 := l18.written .x15 _ rfl rfl
  have dst19 : m19.regs.get? .x11 = some row := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val19 : m19.regs.get? .x15 = some q.id1 := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h19 := store_prefix b inside (d := 32) (by decide) (by decide) 19 l19
    (word := q.id1) (ptr := row) (.Regidx 15) (.Regidx 11) 32 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst19 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val19 regs (by decide)))
  rw [observe19 _ _ _ dst19] at h19
  let m20 := stored 19 base (p.physical (row + 32)) q.id1 m19
  have l20 : Live p s base m20 20 := by
    have after := l19.stored_next (j := 20) b inside (d := 32) (by decide) (by decide) q.id1 rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem20 := stored_memory (p := p) (t := m19) 19 base (row + 32) q.id1 mem18
  have data20 : InputAt p m20 state q := by
    have after := input_store (t := m19) b inside 32 (by decide) (by decide) q.id1 data18
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at after
    exact after
  have src20 : m20.regs.get? .x10 = some state := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan20 := Borrowed.field (q := q) (state := state) (query := query) 40 (by decide) (by decide)
  have h20 := field_prefix b l20.stable l20.image 20 l20.pc
    (ptr := state) (address := state + BitVec.ofNat 64 40) (.Regidx 15) (.Regidx 10) 40 rfl rfl
    loan20 (b.aligned _ _ loan20)
    (fun u regs => reg10 u _ (prep_read src20 regs (by decide))) .x15 rfl (by decide) put15
  have v20 : mappedBytes (p.view m20) (state + BitVec.ofNat 64 40) 8 = q.id2 :=
    data20 40 (by decide) (by decide)
  rw [v20, observe20 _ _ _ src20] at h20
  let m21 := writeAdvanced base 20 m20 .x15 q.id2
  have l21 : Live p s base m21 21 := l20.written .x15 _ rfl rfl
  have dst21 : m21.regs.get? .x11 = some row := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val21 : m21.regs.get? .x15 = some q.id2 := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h21 := store_prefix b inside (d := 40) (by decide) (by decide) 21 l21
    (word := q.id2) (ptr := row) (.Regidx 15) (.Regidx 11) 40 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst21 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val21 regs (by decide)))
  rw [observe21 _ _ _ dst21] at h21
  let m22 := stored 21 base (p.physical (row + 40)) q.id2 m21
  have l22 : Live p s base m22 22 := by
    have after := l21.stored_next (j := 22) b inside (d := 40) (by decide) (by decide) q.id2 rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem22 := stored_memory (p := p) (t := m21) 21 base (row + 40) q.id2 mem20
  have data22 : InputAt p m22 state q := by
    have after := input_store (t := m21) b inside 40 (by decide) (by decide) q.id2 data20
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at after
    exact after
  have src22 : m22.regs.get? .x10 = some state := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have loan22 := Borrowed.field (q := q) (state := state) (query := query) 48 (by decide) (by decide)
  have h22 := field_prefix b l22.stable l22.image 22 l22.pc
    (ptr := state) (address := state + BitVec.ofNat 64 48) (.Regidx 15) (.Regidx 10) 48 rfl rfl
    loan22 (b.aligned _ _ loan22)
    (fun u regs => reg10 u _ (prep_read src22 regs (by decide))) .x15 rfl (by decide) put15
  have v22 : mappedBytes (p.view m22) (state + BitVec.ofNat 64 48) 8 = q.id3 :=
    data22 48 (by decide) (by decide)
  rw [v22, observe22 _ _ _ src22] at h22
  let m23 := writeAdvanced base 22 m22 .x15 q.id3
  have l23 : Live p s base m23 23 := l22.written .x15 _ rfl rfl
  have dst23 : m23.regs.get? .x11 = some row := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have val23 : m23.regs.get? .x15 = some q.id3 := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,read_put,input,output]
  have h23 := store_prefix b inside (d := 48) (by decide) (by decide) 23 l23
    (word := q.id3) (ptr := row) (.Regidx 15) (.Regidx 11) 48 rfl rfl
    (fun u regs => reg11 u _ (prep_read dst23 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val23 regs (by decide)))
  rw [observe23 _ _ _ dst23] at h23
  let m24 := stored 23 base (p.physical (row + 48)) q.id3 m23
  have l24 : Live p s base m24 24 := by
    have after := l23.stored_next (j := 24) b inside (d := 48) (by decide) (by decide) q.id3 rfl
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using after
  have mem24 := stored_memory (p := p) (t := m23) 23 base (row + 48) q.id3 mem22
  obtain ⟨f,run,stable,status,mem⟩ := finish b 24 25 l24 0 rfl rfl rfl (by decide) (by decide)
  exact ⟨f, h8 _ _ (h9 _ _ (h10 _ _ (h11 _ _ (h12 _ _ (h13 _ _ (h14 _ _ (h15 _ _ (h16 _ _ (h17 _ _ (h18 _ _ (h19 _ _ (h20 _ _ (h21 _ _ (h22 _ _ (h23 _ _ (run)))))))))))))))),
    stable,status,mem.trans mem24⟩

end Libp2p.PromiseAdd.RISCV64
