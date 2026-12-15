import Proofs.PromiseAddRISCV64Found

namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option maxRecDepth 7000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

structure Invariant (s t : Machine) (state row : Address) (n : Nat) : Prop where
  input : t.regs.get? .x10 = some state
  ptr : t.regs.get? .x11 = some row
  count : t.regs.get? .x13 = some (BitVec.ofNat 64 n)
  sentinel : t.regs.get? .x14 = some free
  same : t.mem = s.mem

theorem scan_table {p : Placement} {s t : Machine} {base state query stop row : Address}
    {q : Request} (b : Boundary p s base state query stop q)
    (peers : List Word) (live : Live p s base t 2) (inv : Invariant s t state row peers.length)
    (idx : Nat) (atRow : row = record query idx) (size : idx + peers.length = capacity)
    (rows : Table (fun a => mappedBytes (p.view s) a 8) row peers) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q) t
      (loopTrace base state row (peers.map (· == free))) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (match vacancy row peers with
        | none => s
        | some r => insert (store p) r q s).mem := by
  induction peers generalizing t row idx with
  | nil =>
    have h2 := test b live inv.count
    rw [if_pos (show BitVec.ofNat 64 ([] : List Word).length = 0#64 from rfl)] at h2
    obtain ⟨f,run,stable,status,mem⟩ := finish b 24 25 live.jumped 0 rfl rfl rfl (by decide) (by decide)
    exact ⟨f, h2 _ _ run, stable, status, mem.trans inv.same⟩
  | cons peer tail ih =>
    simp only [List.length_cons] at size inv
    have inside : InTable query row := ⟨idx,by omega,atRow⟩
    obtain ⟨value,rest⟩ := rows
    have h2 := test b live inv.count
    rw [if_neg (remaining (by omega))] at h2
    let m3 := fallthrough base 2 t
    have l3 : Live p s base m3 3 := live.fallen rfl
    have ptr3 : m3.regs.get? .x11 = some row :=
      (reg_fallen base 2 t _ (by decide) (by decide)).trans inv.ptr
    have loan : Borrowed q state query row 8 := .row row inside
    have h3 := field_prefix b l3.stable l3.image 3 l3.pc
      (ptr := row) (address := row) (.Regidx 15) (.Regidx 11) 0 rfl (BitVec.add_zero _)
      loan (b.aligned _ _ loan) (fun u regs => reg11 u _ (prep_read ptr3 regs (by decide)))
      .x15 rfl (by decide) put15
    have rowValue : mappedBytes (p.view m3) row 8 = peer := by
      have same : m3.mem = s.mem := inv.same
      have eq : p.view m3 = p.view s := by simp only [Placement.view,same]
      rw [eq]; exact value
    rw [rowValue,observe3 _ _ _ ptr3] at h3
    let m4 := writeAdvanced base 3 m3 .x15 peer
    have l4 : Live p s base m4 4 := l3.written .x15 _ rfl rfl
    have peer4 : m4.regs.get? .x15 = some peer := read_written_same _ _ _ _ _ (by decide)
    have sentinel : m4.regs.get? .x14 = some free := by
      simp (disch := decide) only [m4,m3,writeAdvanced,finishAt,fallthrough,prepared,read_put_other,inv.sentinel]
    have h4 := checkSlot b l4 peer4 sentinel
    by_cases hit : peer = free
    · rw [if_pos hit] at h4
      let m := jumpAdvanced base 4 m4 (sitePC base 8)
      have input : m.regs.get? .x10 = some state := by
        simp (disch := decide) only [m,m4,m3,jumpAdvanced,writeAdvanced,finishAt,fallthrough,prepared,
          read_put_other,inv.input]
      have ptr : m.regs.get? .x11 = some row := by
        simp (disch := decide) only [m,m4,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put_other,ptr3]
      obtain ⟨f,run,stable,status,mem⟩ := found b inside l4.jumped input ptr inv.same
      simp only [loopTrace, List.map_cons, scan, beq_iff_eq, hit, ↓reduceIte, vacancy]
      exact ⟨f, h2 _ _ (h3 _ _ (h4 _ _ run)),stable,status,mem⟩
    · rw [if_neg hit] at h4
      let m5 := fallthrough base 4 m4
      have l5 : Live p s base m5 5 := l4.fallen rfl
      have ptr : m5.regs.get? .x11 = some row := by
        simp (disch := decide) only [m5,m4,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,ptr3]
      have h5 := op5 b l5 ptr
      let m6 := writeAdvanced base 5 m5 .x11 (row + 56#64)
      have l6 : Live p s base m6 6 := l5.written .x11 _ rfl rfl
      have count : m6.regs.get? .x13 = some (BitVec.ofNat 64 (tail.length+1)) := by
        simp (disch := decide) only [m6,m5,m4,m3,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.count]
      have h6 := op6 b l6 count
      have dec : BitVec.ofNat 64 (tail.length+1) + (-1#64) = BitVec.ofNat 64 tail.length :=
        (BitVec.sub_eq_add_neg _ _).symm.trans (decrease _)
      rw [dec] at h6
      let m7 := writeAdvanced base 6 m6 .x13 (BitVec.ofNat 64 tail.length)
      have l7 : Live p s base m7 7 := l6.written .x13 _ rfl rfl
      have h7 := back b l7
      have after : Invariant s (jumpAdvanced base 7 m7 (sitePC base 2)) state (row + 56) tail.length := by
        constructor <;> simp (disch := decide) only [m7,m6,m5,m4,m3,jumpAdvanced,fallthrough,
          writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.sentinel,inv.same] <;> first | rfl | exact inv.same
      obtain ⟨f,run,stable,status,mem⟩ :=
        ih l7.jumped after (idx+1) (by rw [atRow]; exact next _ _) (by omega) rest
      simp only [loopTrace, List.map_cons, scan, beq_iff_eq, hit, ↓reduceIte, vacancy]
      exact ⟨f,h2 _ _ (h3 _ _ (h4 _ _ (h5 _ _ (h6 _ _ (h7 _ _ run))))),stable,status,mem⟩

end Libp2p.PromiseAdd.RISCV64
