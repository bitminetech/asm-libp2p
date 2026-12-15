import Proofs.AllocSlotRISCV64Found

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

structure Invariant (q : Request) (t : Machine) (query out off : Address) (n : Nat) : Prop where
  table : t.regs.get? .x11 = some query
  output : t.regs.get? .x12 = some out
  offset : t.regs.get? .x13 = some off
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 n)
  size : t.regs.get? .x15 = some (BitVec.ofNat 64 (stride q))

theorem scan_table {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) {off : Address}
    (rows : List Word) (live : Live p s base t 3) (inv : Invariant q t query out off rows.length)
    (same : t.mem = s.mem) (idx : Nat) (atRow : off = atIndex q idx)
    (total : idx + rows.length = q.heads.length)
    (contents : Table (fun a => mappedBytes (p.view s) a 8) query q off rows) :
    let target := match vacancy q off rows with
      | none => store p s out 0
      | some (key,h) => allocate (store p) query out q s key h
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t
      (loopTrace base (query+off) out q (rows.map vacant)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = target.mem := by
  induction rows generalizing t off idx with
  | nil =>
    have h3 := test3 b live inv.count
    rw [if_pos (show BitVec.ofNat 64 ([] : List Word).length = 0#64 from rfl)] at h3
    let m21 := jumpAdvanced base 3 t (sitePC base 21)
    have l21 : Live p s base m21 21 := live.jumped
    have h21 := constant_prefix b l21.stable l21.image 21 l21.pc (.Regidx 13) .x13
      (by decide) rfl 0 rfl put13
    rw [observe_quiet _ _ _ (by decide)] at h21
    let m22 := writeAdvanced base 21 m21 .x13 0#64
    have l22 : Live p s base m22 22 := l21.written .x13 _ rfl rfl
    obtain ⟨f,run,stable,status,mem⟩ := emit b l22 (m := s) (off := 0)
      (by simp (disch := decide) only [m22,m21,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.output]) (by simp (disch := decide) only [m22,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put];rfl) same
    exact ⟨f,h3 _ _ (h21 _ _ run),stable,status,mem⟩
  | cons h tail ih =>
    simp only [List.length_cons] at total inv
    obtain ⟨value,rest⟩ := contents
    have inside : InTable q off := ⟨idx,by omega,atRow⟩
    have bound : tail.length+1 ≤ capacity := by
      have lim := b.valid.2.2.2.1
      omega
    have h3 := test3 b live inv.count
    rw [if_neg (remaining bound)] at h3
    let m4 := fallthrough base 3 t
    have l4 : Live p s base m4 4 := live.fallen rfl
    have h4 := op4 b l4 (x := query) (y := off)
      (by simp (disch := decide) only [m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.table]) (by simp (disch := decide) only [m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.offset])
    let m5 := writeAdvanced base 4 m4 .x16 (query+off)
    have l5 : Live p s base m5 5 := l4.written .x16 _ rfl rfl
    have ptr : m5.regs.get? .x16 = some (query+off) := by simp (disch := decide) only [m5,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put]
    have loan : Borrowed q state query (query+off) 8 := .row off inside
    have h5 := field_prefix b l5.stable l5.image 5 l5.pc
      (ptr := query+off) (address := query+off) (.Regidx 17) (.Regidx 16) 0 rfl (BitVec.add_zero _)
      loan (b.aligned _ loan) (fun u regs => reg16 u _ (prep_read ptr regs (by decide)))
      .x17 rfl (by decide) put17
    have rowValue : mappedBytes (p.view m5) (query+off) 8 = h := by
      rw [view_eq (show m5.mem = s.mem from same)]
      exact value
    rw [rowValue,observe5 _ _ _ ptr] at h5
    let m6 := writeAdvanced base 5 m5 .x17 h
    have l6 : Live p s base m6 6 := l5.written .x17 _ rfl rfl
    have h6 := op6 b l6 (x := h) (by simp (disch := decide) only [m6,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put])
    let m7 := writeAdvanced base 6 m6 .x5 (h >>> 32)
    have l7 : Live p s base m7 7 := l6.written .x5 _ rfl rfl
    have h7 := test7 b l7 (x := h >>> 32) (by simp (disch := decide) only [m7,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put])
    by_cases active : h >>> 32 = 0#64
    · rw [if_pos active] at h7
      have hit : Found q (jumpAdvanced base 7 m7 (sitePC base 11)) query out off h := by
        constructor <;> simp (disch := decide) only [m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.output,inv.offset,inv.size]
      obtain ⟨f,run,stable,status,mem⟩ := initRow b l7.jumped hit same inside active
      have yes : vacant h = true := by simp [vacant,active]
      simp only [loopTrace,List.map_cons,scan,vacancy,yes,↓reduceIte]
      exact ⟨f,(h3 _ _ (h4 _ _ (h5 _ _ (h6 _ _ (h7 _ _ run))))),stable,status,mem⟩
    · rw [if_neg active] at h7
      let m8 := fallthrough base 7 m7
      have l8 : Live p s base m8 8 := l7.fallen rfl
      have h8 := op8 b l8 (x := off) (y := BitVec.ofNat 64 (stride q))
        (by simp (disch := decide) only [m8,m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.offset]) (by simp (disch := decide) only [m8,m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.size])
      let m9 := writeAdvanced base 8 m8 .x13 (off+BitVec.ofNat 64 (stride q))
      have l9 : Live p s base m9 9 := l8.written .x13 _ rfl rfl
      have h9 := op9 b l9 (x := BitVec.ofNat 64 (tail.length+1)) (by simp (disch := decide) only [m9,m8,m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.count])
      have dec : BitVec.ofNat 64 (tail.length+1) + (-1#64) = BitVec.ofNat 64 tail.length := by
        rw [← BitVec.sub_eq_add_neg];exact decrease _
      rw [dec] at h9
      let m10 := writeAdvanced base 9 m9 .x14 (BitVec.ofNat 64 tail.length)
      have l10 : Live p s base m10 10 := l9.written .x14 _ rfl rfl
      have h10 := back10 b l10
      have after : Invariant q (jumpAdvanced base 10 m10 (sitePC base 3)) query out
          (off+BitVec.ofNat 64 (stride q)) tail.length := by
        constructor <;> simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.table,inv.output,inv.size]
      obtain ⟨f,run,stable,status,mem⟩ := ih l10.jumped after same (idx+1)
        (by rw [atRow,next]) (by omega) rest
      have no : vacant h = false := by simp [vacant,active]
      simp only [loopTrace,List.map_cons,scan,vacancy,no,Bool.false_eq_true,↓reduceIte,BitVec.add_assoc]
      exact ⟨f,(h3 _ _ (h4 _ _ (h5 _ _ (h6 _ _ (h7 _ _ (h8 _ _ (h9 _ _ (h10 _ _ run)))))))),stable,status,mem⟩

end Libp2p.AllocSlot.RISCV64
