import Proofs.StreamFreeRISCV64Branch
noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem ownerRun (e : Boundary c p s) (l : Live c p s t 34) (mem : t.mem = (unlinked c p s).mem)
    (d : Delta p c.edits (spills c p s) t)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, SegmentAt c t (ownerPath c) u ∧ Live c p s u (if word (gossip c.q) = 0 then 72 else 54) ∧
      u.mem = (detached c p s).mem ∧ Delta p c.edits (spills c p s) u ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (word (gossip c.q)) ∧
      u.regs.get? .x14 = some (index c.q) := by
  let m34 := t
  have l34 := l
  have ptr34 : m34.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ok34 : c.readable (c.request+32) 8 := ⟨rfl,.inr ⟨32,by decide,by decide,rfl⟩⟩
  have read34 : loadWord p m34 (c.request+32) = word (conn c.q) := by
    have h := requestAt e ((ownedChange e d).same (u:=m34) rfl) 32 (by decide)
    exact h.trans e.inputs.connection
  let m35 := advanceRegister c.base 34 m34 .x12 (word (conn c.q))
  obtain ⟨h34,l35⟩ := l34.load (j:=35) (ptr:=(c.request)) (a:=c.request+32) (word:=word (conn c.q)) e
    (.Regidx 11) (.Regidx 12) 32 .x12 id rfl ok34 (alignRead e ok34) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr34))
    read34 put12 rfl (by decide) rfl
  have r34 : Recorded c (event c.base 34 (some (c.request+32,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr34]; rfl
  have lhs35 : m35.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have rhs35 : m35.regs.get? .x12 = some (word (conn c.q)) := by
    simp (disch := decide) only [m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex35 := Observed.RISCV64.execute_add (prepared c.base 35 m35) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs35)) (reg12 _ _ ((prepare_read (by decide)).trans rhs35)) (put12 _ _)
  let m36 := advanceRegister c.base 35 m35 .x12 (c.state + word (conn c.q))
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x12 (c.state + word (conn c.q)) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have ptr36 : m36.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ok36 : c.readable (c.request+112) 8 := ⟨rfl,.inr ⟨112,by decide,by decide,rfl⟩⟩
  have read36 : loadWord p m36 (c.request+112) = c.q.live := by
    have h := requestAt e ((ownedChange e d).same (u:=m36) rfl) 112 (by decide)
    exact h.trans e.inputs.count
  let m37 := advanceRegister c.base 36 m36 .x13 (c.q.live)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=(c.request)) (a:=c.request+112) (word:=c.q.live) e
    (.Regidx 11) (.Regidx 13) 112 .x13 id rfl ok36 (alignRead e ok36) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr36))
    read36 put13 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.request+112,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x11).map (fun y => (y + (112#64),8))) = _
    rw [ptr36]; rfl
  have src37 : m37.regs.get? .x13 = some (c.q.live) := by
    simp (disch := decide) only [m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 13) (.Regidx 13) 4095 _
    (reg13 _ _ ((prepare_read (by decide)).trans src37)) (put13 _ _)
  rw [show c.q.live + sign_extend (m := 64) (4095 : BitVec 12) = c.q.live-1 by rw [BitVec.sub_eq_add_neg]; rfl] at ex37
  let m38 := advanceRegister c.base 37 m37 .x13 (c.q.live-1)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x13 (c.q.live-1) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  obtain ⟨ok38,fit38⟩ := atState (a:=(c.state+word (conn c.q))+1528) e ((conn c.q)+1528)
    (by have := e.valid.connFit; omega) (by have := e.valid.alignment; unfold conn; omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr38 : m38.regs.get? .x12 = some (c.state+word (conn c.q)) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have val38 : m38.regs.get? .x13 = some (c.q.live-1) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  let m39 := storeAdvanced p c.base 38 m38 ((c.state+word (conn c.q))+1528) (c.q.live-1)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=c.q.live-1) (ptr:=(c.state+word (conn c.q))) (a:=(c.state+word (conn c.q))+1528) e
    (.Regidx 13) (.Regidx 12) 1528 rfl ok38 (alignWrite e ok38) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg13 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some ((c.state+word (conn c.q))+1528,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x12).map (fun y => (y + (1528#64),8))) = _
    rw [ptr38]; rfl
  have d38 : Delta p c.edits (spills c p s) m39 :=
    (changed e (d.same (u:=m38) rfl) ok38 (c.q.live-1) fit38).same rfl
  have ptr39 : m39.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ok39 : c.readable (c.request+24) 8 := ⟨rfl,.inr ⟨24,by decide,by decide,rfl⟩⟩
  have read39 : loadWord p m39 (c.request+24) = index c.q := by
    have h := requestAt e ((ownedChange e d38).same (u:=m39) rfl) 24 (by decide)
    exact h.trans e.inputs.number
  let m40 := advanceRegister c.base 39 m39 .x14 (index c.q)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=(c.request)) (a:=c.request+24) (word:=index c.q) e
    (.Regidx 11) (.Regidx 14) 24 .x14 id rfl ok39 (alignRead e ok39) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr39))
    read39 put14 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.request+24,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr39]; rfl
  have ptr40 : m40.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ok40 : c.readable (c.request+120) 8 := ⟨rfl,.inr ⟨120,by decide,by decide,rfl⟩⟩
  have read40 : loadWord p m40 (c.request+120) = c.q.cursor := by
    have h := requestAt e ((ownedChange e d38).same (u:=m40) rfl) 120 (by decide)
    exact h.trans e.inputs.drain
  let m41 := advanceRegister c.base 40 m40 .x13 (c.q.cursor)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=(c.request)) (a:=c.request+120) (word:=c.q.cursor) e
    (.Regidx 11) (.Regidx 13) 120 .x13 id rfl ok40 (alignRead e ok40) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put13 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request+120,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (120#64),8))) = _
    rw [ptr40]; rfl
  have src41 : m41.regs.get? .x13 = some (c.q.cursor) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have next41 : m41.regs.get? .x14 = some (index c.q) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex41 := HeapFree.RISCV64.execute_xor (prepared c.base 41 m41) _ (.Regidx 14) (.Regidx 13) (.Regidx 15) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src41)) (reg14 _ _ ((prepare_read (by decide)).trans next41)) (put15 _ _)
  let m42 := advanceRegister c.base 41 m41 .x15 (c.q.cursor ^^^ index c.q)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x15 (c.q.cursor ^^^ index c.q) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have src42 : m42.regs.get? .x15 = some (c.q.cursor ^^^ index c.q) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex42 := Room.RISCV64.execute_sltiu (prepared c.base 42 m42) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans src42)) (put15 _ _)
  let m43 := advanceRegister c.base 42 m42 .x15 (Room.RISCV64.borrow (c.q.cursor ^^^ index c.q) 1)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x15 (Room.RISCV64.borrow (c.q.cursor ^^^ index c.q) 1) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have src43 : m43.regs.get? .x15 = some (Room.RISCV64.borrow (c.q.cursor ^^^ index c.q) 1) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex43 := Observed.RISCV64.execute_sub (prepared c.base 43 m43) _ (.Regidx 15) (.Regidx 0) (.Regidx 15) 0 _
    rfl (reg15 _ _ ((prepare_read (by decide)).trans src43)) (put15 _ _)
  let m44 := advanceRegister c.base 43 m43 .x15 (mask c.q c.q.cursor)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x15 (mask c.q c.q.cursor) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have src44 : m44.regs.get? .x13 = some (c.q.cursor) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have next44 : m44.regs.get? .x15 = some (mask c.q c.q.cursor) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex44 := GossipOutReady.RISCV64.execute_or (prepared c.base 44 m44) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src44)) (reg15 _ _ ((prepare_read (by decide)).trans next44)) (put13 _ _)
  rw [orMask] at ex44
  let m45 := advanceRegister c.base 44 m44 .x13 (disconnect c.q c.q.cursor)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x13 (disconnect c.q c.q.cursor) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  obtain ⟨ok45,fit45⟩ := atState (a:=(c.state+word (conn c.q))+1544) e ((conn c.q)+1544)
    (by have := e.valid.connFit; omega) (by have := e.valid.alignment; unfold conn; omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr45 : m45.regs.get? .x12 = some (c.state+word (conn c.q)) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have val45 : m45.regs.get? .x13 = some (disconnect c.q c.q.cursor) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  let m46 := storeAdvanced p c.base 45 m45 ((c.state+word (conn c.q))+1544) (disconnect c.q c.q.cursor)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (word:=disconnect c.q c.q.cursor) (ptr:=(c.state+word (conn c.q))) (a:=(c.state+word (conn c.q))+1544) e
    (.Regidx 13) (.Regidx 12) 1544 rfl ok45 (alignWrite e ok45) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr45))
    (reg13 _ _ ((prepare_read (by decide)).trans val45)) rfl
  have r45 : Recorded c (event c.base 45 (some ((c.state+word (conn c.q))+1544,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x12).map (fun y => (y + (1544#64),8))) = _
    rw [ptr45]; rfl
  have d45 : Delta p c.edits (spills c p s) m46 :=
    (changed e (d38.same (u:=m45) rfl) ok45 (disconnect c.q c.q.cursor) fit45).same rfl
  have ptr46 : m46.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ok46 : c.readable (c.request+128) 8 := ⟨rfl,.inr ⟨128,by decide,by decide,rfl⟩⟩
  have read46 : loadWord p m46 (c.request+128) = c.q.current := by
    have h := requestAt e ((ownedChange e d45).same (u:=m46) rfl) 128 (by decide)
    exact h.trans e.inputs.frame
  let m47 := advanceRegister c.base 46 m46 .x13 (c.q.current)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=(c.request)) (a:=c.request+128) (word:=c.q.current) e
    (.Regidx 11) (.Regidx 13) 128 .x13 id rfl ok46 (alignRead e ok46) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr46))
    read46 put13 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.request+128,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x11).map (fun y => (y + (128#64),8))) = _
    rw [ptr46]; rfl
  have src47 : m47.regs.get? .x13 = some (c.q.current) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have next47 : m47.regs.get? .x14 = some (index c.q) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex47 := HeapFree.RISCV64.execute_xor (prepared c.base 47 m47) _ (.Regidx 14) (.Regidx 13) (.Regidx 15) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src47)) (reg14 _ _ ((prepare_read (by decide)).trans next47)) (put15 _ _)
  let m48 := advanceRegister c.base 47 m47 .x15 (c.q.current ^^^ index c.q)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x15 (c.q.current ^^^ index c.q) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have src48 : m48.regs.get? .x15 = some (c.q.current ^^^ index c.q) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex48 := Room.RISCV64.execute_sltiu (prepared c.base 48 m48) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans src48)) (put15 _ _)
  let m49 := advanceRegister c.base 48 m48 .x15 (Room.RISCV64.borrow (c.q.current ^^^ index c.q) 1)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x15 (Room.RISCV64.borrow (c.q.current ^^^ index c.q) 1) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have src49 : m49.regs.get? .x15 = some (Room.RISCV64.borrow (c.q.current ^^^ index c.q) 1) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex49 := Observed.RISCV64.execute_sub (prepared c.base 49 m49) _ (.Regidx 15) (.Regidx 0) (.Regidx 15) 0 _
    rfl (reg15 _ _ ((prepare_read (by decide)).trans src49)) (put15 _ _)
  let m50 := advanceRegister c.base 49 m49 .x15 (mask c.q c.q.current)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x15 (mask c.q c.q.current) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have src50 : m50.regs.get? .x13 = some (c.q.current) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have next50 : m50.regs.get? .x15 = some (mask c.q c.q.current) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ex50 := GossipOutReady.RISCV64.execute_or (prepared c.base 50 m50) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src50)) (reg15 _ _ ((prepare_read (by decide)).trans next50)) (put13 _ _)
  rw [orMask] at ex50
  let m51 := advanceRegister c.base 50 m50 .x13 (disconnect c.q c.q.current)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x13 (disconnect c.q c.q.current) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  obtain ⟨ok51,fit51⟩ := atState (a:=(c.state+word (conn c.q))+1464) e ((conn c.q)+1464)
    (by have := e.valid.connFit; omega) (by have := e.valid.alignment; unfold conn; omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr51 : m51.regs.get? .x12 = some (c.state+word (conn c.q)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have val51 : m51.regs.get? .x13 = some (disconnect c.q c.q.current) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  let m52 := storeAdvanced p c.base 51 m51 ((c.state+word (conn c.q))+1464) (disconnect c.q c.q.current)
  obtain ⟨h51,l52⟩ := l51.store (j:=52) (word:=disconnect c.q c.q.current) (ptr:=(c.state+word (conn c.q))) (a:=(c.state+word (conn c.q))+1464) e
    (.Regidx 13) (.Regidx 12) 1464 rfl ok51 (alignWrite e ok51) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr51))
    (reg13 _ _ ((prepare_read (by decide)).trans val51)) rfl
  have r51 : Recorded c (event c.base 51 (some ((c.state+word (conn c.q))+1464,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x12).map (fun y => (y + (1464#64),8))) = _
    rw [ptr51]; rfl
  have d51 : Delta p c.edits (spills c p s) m52 :=
    (changed e (d45.same (u:=m51) rfl) ok51 (disconnect c.q c.q.current) fit51).same rfl
  have ptr52 : m52.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  have ok52 : c.readable (c.request+56) 8 := ⟨rfl,.inr ⟨56,by decide,by decide,rfl⟩⟩
  have read52 : loadWord p m52 (c.request+56) = word (gossip c.q) := by
    have h := requestAt e ((ownedChange e d51).same (u:=m52) rfl) 56 (by decide)
    exact h.trans e.inputs.row
  let m53 := advanceRegister c.base 52 m52 .x12 (word (gossip c.q))
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=(c.request)) (a:=c.request+56) (word:=word (gossip c.q)) e
    (.Regidx 11) (.Regidx 12) 56 .x12 id rfl ok52 (alignRead e ok52) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr52))
    read52 put12 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.request+56,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [ptr52]; rfl
  have bl : m53.regs.get? .x12 = some (word (gossip c.q)) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]
  let m54 := go c.base 53 72 m53 (word (gossip c.q) = 0)
  obtain ⟨h53,l54⟩ := l53.choose (j:=72) (k:=54) e rfl (word (gossip c.q) = 0) (branch53 e l53 bl)
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  refine ⟨m54,r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (r52 (r53 (.done _)))))))))))))))))))),l54,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show m54 = go _ _ _ _ _ from rfl,go_mem]
    exact storeEq (storeEq (storeEq (mem) ((c.state+word (conn c.q))+1528) (c.q.live-1) p) ((c.state+word (conn c.q))+1544) (disconnect c.q c.q.cursor) p) ((c.state+word (conn c.q))+1464) (disconnect c.q c.q.current) p
  · exact d51.same (go_mem _ _ _ _ _)
  all_goals simp (disch := decide) only [m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,BitVec.add_zero]

end Libp2p.StreamFree.RISCV64
