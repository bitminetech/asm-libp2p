import Proofs.OnDialRISCV64Action
noncomputable section
namespace Libp2p.OnDial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def publishPath (c : Call) : List Observation := [event c.base 77,
  event c.base 78 (some (c.dest,8)),
  event c.base 79 (some (c.dest+8,8)),
  event c.base 80 (some (c.dest+16,8)),
  event c.base 81 (some (c.request+24,8)),
  event c.base 82 (some (c.dest+24,8)),
  event c.base 83 (some (c.request+32,8)),
  event c.base 84 (some (c.dest+32,8)),
  event c.base 85 (some (c.request+40,8)),
  event c.base 86 (some (c.dest+40,8)),
  event c.base 87 (some (c.request+48,8)),
  event c.base 88 (some (c.dest+48,8)),
  event c.base 89,
  event c.base 90 (some (c.actions+16,8)),
  event c.base 91]

theorem sendDial (e : Boundary c p s) (l : Live c p s t 77)
    (fit : 56 ≤ room c.q) (mem : t.mem = (configured c p s).mem)
    (h : Delta p c.rest (spills c p s) t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (56#64))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (handle c.q)) :
    ∃ u, SegmentAt c t (publishPath c) u ∧ Live c p s u 94 ∧
      u.mem = (dial (storeWord p) c.actions c.q (configured c p s)).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m77 := t
  have l77 := l
  have ex77 := Observed.RISCV64.execute_addi (prepared c.base 77 m77) _ (.Regidx 0) (.Regidx 6) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 77 m77) = .ok 0#64 _ from rfl) (put6 _ _)
  let m78 := advanceRegister c.base 77 m77 .x6 (1#64)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x6 (1#64) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have ptr78 : m78.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val78 : m78.regs.get? .x5 = some (56#64) := by
    simp (disch := decide) only [m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m79 := storeAdvanced p c.base 78 m78 (c.dest) (56#64)
  obtain ⟨h78,l79⟩ := l78.store (j:=79) (word:=56#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 5) (.Regidx 15) 0 rfl (startW e (by omega)) (alignWrite e (startW e (by omega))) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr78))
    (reg5 _ _ ((prepare_read (by decide)).trans val78)) rfl
  have r78 : Recorded c (event c.base 78 (some (c.dest,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr78]; simp
  have d78 : Delta p c.rest (spills c p s) m79 := by
    have update := emit e h 0 (by decide) (by omega) (56#64)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at update
    exact update
  have ptr79 : m79.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val79 : m79.regs.get? .x6 = some (1#64) := by
    simp (disch := decide) only [m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m80 := storeAdvanced p c.base 79 m79 (c.dest+8) (1#64)
  obtain ⟨h79,l80⟩ := l79.store (j:=80) (word:=1#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 6) (.Regidx 15) 8 rfl (actionW e 8 (by decide) (by omega)) (alignWrite e (actionW e 8 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr79))
    (reg6 _ _ ((prepare_read (by decide)).trans val79)) rfl
  have r79 : Recorded c (event c.base 79 (some (c.dest+8,8))) m79 m80 := by
    apply h79.recorded
    change event c.base 79 ((m79.regs.get? .x15).map (fun y => (y + (8#64),8))) = _
    rw [ptr79]; rfl
  have d79 : Delta p c.rest (spills c p s) m80 := by
    have update := emit e d78 8 (by decide) (by omega) (1#64)
    exact update
  have ptr80 : m80.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val80 : m80.regs.get? .x13 = some (handle c.q) := by
    simp (disch := decide) only [m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m81 := storeAdvanced p c.base 80 m80 (c.dest+16) (handle c.q)
  obtain ⟨h80,l81⟩ := l80.store (j:=81) (word:=handle c.q) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 13) (.Regidx 15) 16 rfl (actionW e 16 (by decide) (by omega)) (alignWrite e (actionW e 16 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr80))
    (reg13 _ _ ((prepare_read (by decide)).trans val80)) rfl
  have r80 : Recorded c (event c.base 80 (some (c.dest+16,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x15).map (fun y => (y + (16#64),8))) = _
    rw [ptr80]; rfl
  have d80 : Delta p c.rest (spills c p s) m81 := by
    have update := emit e d79 16 (by decide) (by omega) (handle c.q)
    exact update
  have ptr81 : m81.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have ok81 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inl ⟨24,by decide,by decide,rfl⟩))⟩
  have read81 : loadWord p m81 (c.request+24) = c.q.addr0 := by
    exact (requestAt e (ownedChange e d80) 24 (by decide)).trans e.inputs.addr0
  let m82 := advanceRegister c.base 81 m81 .x6 (c.q.addr0)
  obtain ⟨h81,l82⟩ := l81.load (j:=82) (ptr:=(c.request)) (a:=c.request+24) (word:=c.q.addr0) e
    (.Regidx 11) (.Regidx 6) 24 .x6 id rfl ok81 (alignRead e ok81) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr81))
    read81 put6 rfl (by decide) rfl
  have r81 : Recorded c (event c.base 81 (some (c.request+24,8))) m81 m82 := by
    apply h81.recorded
    change event c.base 81 ((m81.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr81]; rfl
  have ptr82 : m82.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val82 : m82.regs.get? .x6 = some (c.q.addr0) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m83 := storeAdvanced p c.base 82 m82 (c.dest+24) (c.q.addr0)
  obtain ⟨h82,l83⟩ := l82.store (j:=83) (word:=c.q.addr0) (ptr:=c.dest) (a:=c.dest+24) e
    (.Regidx 6) (.Regidx 15) 24 rfl (actionW e 24 (by decide) (by omega)) (alignWrite e (actionW e 24 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr82))
    (reg6 _ _ ((prepare_read (by decide)).trans val82)) rfl
  have r82 : Recorded c (event c.base 82 (some (c.dest+24,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x15).map (fun y => (y + (24#64),8))) = _
    rw [ptr82]; rfl
  have d82 : Delta p c.rest (spills c p s) m83 := by
    have update := emit e d80 24 (by decide) (by omega) (c.q.addr0)
    exact update
  have ptr83 : m83.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have ok83 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inl ⟨32,by decide,by decide,rfl⟩))⟩
  have read83 : loadWord p m83 (c.request+32) = c.q.addr1 := by
    exact (requestAt e (ownedChange e d82) 32 (by decide)).trans e.inputs.addr1
  let m84 := advanceRegister c.base 83 m83 .x6 (c.q.addr1)
  obtain ⟨h83,l84⟩ := l83.load (j:=84) (ptr:=(c.request)) (a:=c.request+32) (word:=c.q.addr1) e
    (.Regidx 11) (.Regidx 6) 32 .x6 id rfl ok83 (alignRead e ok83) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr83))
    read83 put6 rfl (by decide) rfl
  have r83 : Recorded c (event c.base 83 (some (c.request+32,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr83]; rfl
  have ptr84 : m84.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val84 : m84.regs.get? .x6 = some (c.q.addr1) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m85 := storeAdvanced p c.base 84 m84 (c.dest+32) (c.q.addr1)
  obtain ⟨h84,l85⟩ := l84.store (j:=85) (word:=c.q.addr1) (ptr:=c.dest) (a:=c.dest+32) e
    (.Regidx 6) (.Regidx 15) 32 rfl (actionW e 32 (by decide) (by omega)) (alignWrite e (actionW e 32 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr84))
    (reg6 _ _ ((prepare_read (by decide)).trans val84)) rfl
  have r84 : Recorded c (event c.base 84 (some (c.dest+32,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x15).map (fun y => (y + (32#64),8))) = _
    rw [ptr84]; rfl
  have d84 : Delta p c.rest (spills c p s) m85 := by
    have update := emit e d82 32 (by decide) (by omega) (c.q.addr1)
    exact update
  have ptr85 : m85.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have ok85 : c.readable (c.request+40) 8 := ⟨rfl,.inr (.inr (.inl ⟨40,by decide,by decide,rfl⟩))⟩
  have read85 : loadWord p m85 (c.request+40) = c.q.addr2 := by
    exact (requestAt e (ownedChange e d84) 40 (by decide)).trans e.inputs.addr2
  let m86 := advanceRegister c.base 85 m85 .x6 (c.q.addr2)
  obtain ⟨h85,l86⟩ := l85.load (j:=86) (ptr:=(c.request)) (a:=c.request+40) (word:=c.q.addr2) e
    (.Regidx 11) (.Regidx 6) 40 .x6 id rfl ok85 (alignRead e ok85) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr85))
    read85 put6 rfl (by decide) rfl
  have r85 : Recorded c (event c.base 85 (some (c.request+40,8))) m85 m86 := by
    apply h85.recorded
    change event c.base 85 ((m85.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr85]; rfl
  have ptr86 : m86.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val86 : m86.regs.get? .x6 = some (c.q.addr2) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m87 := storeAdvanced p c.base 86 m86 (c.dest+40) (c.q.addr2)
  obtain ⟨h86,l87⟩ := l86.store (j:=87) (word:=c.q.addr2) (ptr:=c.dest) (a:=c.dest+40) e
    (.Regidx 6) (.Regidx 15) 40 rfl (actionW e 40 (by decide) (by omega)) (alignWrite e (actionW e 40 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr86))
    (reg6 _ _ ((prepare_read (by decide)).trans val86)) rfl
  have r86 : Recorded c (event c.base 86 (some (c.dest+40,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x15).map (fun y => (y + (40#64),8))) = _
    rw [ptr86]; rfl
  have d86 : Delta p c.rest (spills c p s) m87 := by
    have update := emit e d84 40 (by decide) (by omega) (c.q.addr2)
    exact update
  have ptr87 : m87.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have ok87 : c.readable (c.request+48) 8 := ⟨rfl,.inr (.inr (.inl ⟨48,by decide,by decide,rfl⟩))⟩
  have read87 : loadWord p m87 (c.request+48) = c.q.addr3 := by
    exact (requestAt e (ownedChange e d86) 48 (by decide)).trans e.inputs.addr3
  let m88 := advanceRegister c.base 87 m87 .x6 (c.q.addr3)
  obtain ⟨h87,l88⟩ := l87.load (j:=88) (ptr:=(c.request)) (a:=c.request+48) (word:=c.q.addr3) e
    (.Regidx 11) (.Regidx 6) 48 .x6 id rfl ok87 (alignRead e ok87) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr87))
    read87 put6 rfl (by decide) rfl
  have r87 : Recorded c (event c.base 87 (some (c.request+48,8))) m87 m88 := by
    apply h87.recorded
    change event c.base 87 ((m87.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [ptr87]; rfl
  have ptr88 : m88.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val88 : m88.regs.get? .x6 = some (c.q.addr3) := by
    simp (disch := decide) only [m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m89 := storeAdvanced p c.base 88 m88 (c.dest+48) (c.q.addr3)
  obtain ⟨h88,l89⟩ := l88.store (j:=89) (word:=c.q.addr3) (ptr:=c.dest) (a:=c.dest+48) e
    (.Regidx 6) (.Regidx 15) 48 rfl (actionW e 48 (by decide) (by omega)) (alignWrite e (actionW e 48 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr88))
    (reg6 _ _ ((prepare_read (by decide)).trans val88)) rfl
  have r88 : Recorded c (event c.base 88 (some (c.dest+48,8))) m88 m89 := by
    apply h88.recorded
    change event c.base 88 ((m88.regs.get? .x15).map (fun y => (y + (48#64),8))) = _
    rw [ptr88]; rfl
  have src89 : m89.regs.get? .x14 = some (word c.q.count) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have ex89 := Observed.RISCV64.execute_addi (prepared c.base 89 m89) _ (.Regidx 14) (.Regidx 14) 56 _
    (reg14 _ _ ((prepare_read (by decide)).trans src89)) (put14 _ _)
  let m90 := advanceRegister c.base 89 m89 .x14 (word c.q.count+56)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x14 (word c.q.count+56) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have ptr90 : m90.regs.get? .x12 = some c.actions := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  have val90 : m90.regs.get? .x14 = some (word c.q.count+56) := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]
  let m91 := storeAdvanced p c.base 90 m90 (c.actions+16) (word c.q.count+56)
  obtain ⟨h90,l91⟩ := l90.store (j:=91) (word:=word c.q.count+56) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 14) (.Regidx 12) 16 rfl (countW e) (alignWrite e (countW e)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr90))
    (reg14 _ _ ((prepare_read (by decide)).trans val90)) rfl
  have r90 : Recorded c (event c.base 90 (some (c.actions+16,8))) m90 m91 := by
    apply h90.recorded
    change event c.base 90 ((m90.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr90]; rfl
  let m92 := redirect c.base 91 94 m91
  obtain ⟨h91,l92⟩ := l91.taken (j:=94) e (jump91 e l91)
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  refine ⟨m92,r77 (r78 (r79 (r80 (r81 (r82 (r83 (r84 (r85 (r86 (r87 (r88 (r89 (r90 (r91 (.done _))))))))))))))),l92,?_,?_⟩
  · exact storeEq (storeEq (storeEq (storeEq (storeEq (storeEq (storeEq (storeEq mem (c.dest) (56#64) p) (c.dest+8) (1#64) p) (c.dest+16) (handle c.q) p) (c.dest+24) (c.q.addr0) p) (c.dest+32) (c.q.addr1) p) (c.dest+40) (c.q.addr2) p) (c.dest+48) (c.q.addr3) p) (c.actions+16) (word c.q.count+56) p
  all_goals simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x11,x13,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
