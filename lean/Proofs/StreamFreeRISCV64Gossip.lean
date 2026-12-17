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



theorem gossipRun (e : Boundary c p s) (l : Live c p s t 54) (mem : t.mem = (detached c p s).mem)
    (d : Delta p c.edits (spills c p s) t)
    (more : word (gossip c.q) ≠ 0)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (word (gossip c.q)))
    (x14 : t.regs.get? .x14 = some (index c.q)) :
    ∃ u, SegmentAt c t (gossipPath c) u ∧ Live c p s u 72 ∧
      u.mem = (result c p s).mem ∧ Delta p c.edits (spills c p s) u ∧
      u.regs.get? .x2 = some (c.frame) := by
  let m54 := t
  have l54 := l
  have lhs54 : m54.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have rhs54 : m54.regs.get? .x12 = some (word (gossip c.q)) := by
    simp (disch := decide) only [m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex54 := Observed.RISCV64.execute_add (prepared c.base 54 m54) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs54)) (reg12 _ _ ((prepare_read (by decide)).trans rhs54)) (put12 _ _)
  let m55 := advanceRegister c.base 54 m54 .x12 (c.state + word (gossip c.q))
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x12 (c.state + word (gossip c.q)) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have ptr55 : m55.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ok55 : c.readable (c.request+136) 8 := ⟨rfl,.inr ⟨136,by decide,by decide,rfl⟩⟩
  have read55 : loadWord p m55 (c.request+136) = c.q.outbound := by
    have h := requestAt e ((ownedChange e d).same (u:=m55) rfl) 136 (by decide)
    exact h.trans (e.inputs.outbound more)
  let m56 := advanceRegister c.base 55 m55 .x13 (c.q.outbound)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=(c.request)) (a:=c.request+136) (word:=c.q.outbound) e
    (.Regidx 11) (.Regidx 13) 136 .x13 id rfl ok55 (alignRead e ok55) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put13 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.request+136,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x11).map (fun y => (y + (136#64),8))) = _
    rw [ptr55]; rfl
  have src56 : m56.regs.get? .x13 = some (c.q.outbound) := by
    simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have next56 : m56.regs.get? .x14 = some (index c.q) := by
    simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex56 := HeapFree.RISCV64.execute_xor (prepared c.base 56 m56) _ (.Regidx 14) (.Regidx 13) (.Regidx 15) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src56)) (reg14 _ _ ((prepare_read (by decide)).trans next56)) (put15 _ _)
  let m57 := advanceRegister c.base 56 m56 .x15 (c.q.outbound ^^^ index c.q)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x15 (c.q.outbound ^^^ index c.q) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have src57 : m57.regs.get? .x15 = some (c.q.outbound ^^^ index c.q) := by
    simp (disch := decide) only [m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex57 := Room.RISCV64.execute_sltiu (prepared c.base 57 m57) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans src57)) (put15 _ _)
  let m58 := advanceRegister c.base 57 m57 .x15 (Room.RISCV64.borrow (c.q.outbound ^^^ index c.q) 1)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x15 (Room.RISCV64.borrow (c.q.outbound ^^^ index c.q) 1) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have src58 : m58.regs.get? .x15 = some (Room.RISCV64.borrow (c.q.outbound ^^^ index c.q) 1) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex58 := Observed.RISCV64.execute_sub (prepared c.base 58 m58) _ (.Regidx 15) (.Regidx 0) (.Regidx 15) 0 _
    rfl (reg15 _ _ ((prepare_read (by decide)).trans src58)) (put15 _ _)
  let m59 := advanceRegister c.base 58 m58 .x15 (mask c.q c.q.outbound)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x15 (mask c.q c.q.outbound) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have src59 : m59.regs.get? .x13 = some (c.q.outbound) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have next59 : m59.regs.get? .x15 = some (mask c.q c.q.outbound) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex59 := GossipOutReady.RISCV64.execute_or (prepared c.base 59 m59) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src59)) (reg15 _ _ ((prepare_read (by decide)).trans next59)) (put13 _ _)
  rw [orMask] at ex59
  let m60 := advanceRegister c.base 59 m59 .x13 (disconnect c.q c.q.outbound)
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x13 (disconnect c.q c.q.outbound) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  obtain ⟨ok60,fit60⟩ := atState (a:=(c.state+word (gossip c.q))+80) e ((gossip c.q)+80)
    (by have := e.valid.gossipFit; omega) (by have := e.valid.alignment; unfold gossip; split <;> omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr60 : m60.regs.get? .x12 = some (c.state+word (gossip c.q)) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have val60 : m60.regs.get? .x13 = some (disconnect c.q c.q.outbound) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  let m61 := storeAdvanced p c.base 60 m60 ((c.state+word (gossip c.q))+80) (disconnect c.q c.q.outbound)
  obtain ⟨h60,l61⟩ := l60.store (j:=61) (word:=disconnect c.q c.q.outbound) (ptr:=(c.state+word (gossip c.q))) (a:=(c.state+word (gossip c.q))+80) e
    (.Regidx 13) (.Regidx 12) 80 rfl ok60 (alignWrite e ok60) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr60))
    (reg13 _ _ ((prepare_read (by decide)).trans val60)) rfl
  have r60 : Recorded c (event c.base 60 (some ((c.state+word (gossip c.q))+80,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x12).map (fun y => (y + (80#64),8))) = _
    rw [ptr60]; rfl
  have d60 : Delta p c.edits (spills c p s) m61 :=
    (changed e (d.same (u:=m60) rfl) ok60 (disconnect c.q c.q.outbound) fit60).same rfl
  have ptr61 : m61.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ok61 : c.readable (c.request+152) 8 := ⟨rfl,.inr ⟨152,by decide,by decide,rfl⟩⟩
  have read61 : loadWord p m61 (c.request+152) = c.q.flags := by
    have h := requestAt e ((ownedChange e d60).same (u:=m61) rfl) 152 (by decide)
    exact h.trans (e.inputs.ready more)
  let m62 := advanceRegister c.base 61 m61 .x13 (c.q.flags)
  obtain ⟨h61,l62⟩ := l61.load (j:=62) (ptr:=(c.request)) (a:=c.request+152) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 13) 152 .x13 id rfl ok61 (alignRead e ok61) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr61))
    read61 put13 rfl (by decide) rfl
  have r61 : Recorded c (event c.base 61 (some (c.request+152,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x11).map (fun y => (y + (152#64),8))) = _
    rw [ptr61]; rfl
  have src62 : m62.regs.get? .x15 = some (mask c.q c.q.outbound) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex62 := ShellSize.RISCV64.execute_andi (prepared c.base 62 m62) _ (.Regidx 15) (.Regidx 15) 14 _
    (reg15 _ _ ((prepare_read (by decide)).trans src62)) (put15 _ _)
  let m63 := advanceRegister c.base 62 m62 .x15 (mask c.q c.q.outbound &&& 14)
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x15 (mask c.q c.q.outbound &&& 14) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  have src63 : m63.regs.get? .x15 = some (mask c.q c.q.outbound &&& 14) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex63 := CheckAddr.RISCV64.execute_xori (prepared c.base 63 m63) _ (.Regidx 15) (.Regidx 15) 4095 _
    (reg15 _ _ ((prepare_read (by decide)).trans src63)) (put15 _ _)
  let m64 := advanceRegister c.base 63 m63 .x15 ((mask c.q c.q.outbound &&& 14) ^^^ (-1))
  obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x15 ((mask c.q c.q.outbound &&& 14) ^^^ (-1)) rfl (by decide) rfl ex63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  have src64 : m64.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have next64 : m64.regs.get? .x15 = some ((mask c.q c.q.outbound &&& 14) ^^^ (-1)) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex64 := GossipOutReady.RISCV64.execute_and (prepared c.base 64 m64) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src64)) (reg15 _ _ ((prepare_read (by decide)).trans next64)) (put13 _ _)
  rw [maskFlags] at ex64
  let m65 := advanceRegister c.base 64 m64 .x13 (readiness c.q)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x13 (readiness c.q) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  obtain ⟨ok65,fit65⟩ := atState (a:=(c.state+word (gossip c.q))+72) e ((gossip c.q)+72)
    (by have := e.valid.gossipFit; omega) (by have := e.valid.alignment; unfold gossip; split <;> omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr65 : m65.regs.get? .x12 = some (c.state+word (gossip c.q)) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have val65 : m65.regs.get? .x13 = some (readiness c.q) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  let m66 := storeAdvanced p c.base 65 m65 ((c.state+word (gossip c.q))+72) (readiness c.q)
  obtain ⟨h65,l66⟩ := l65.store (j:=66) (word:=readiness c.q) (ptr:=(c.state+word (gossip c.q))) (a:=(c.state+word (gossip c.q))+72) e
    (.Regidx 13) (.Regidx 12) 72 rfl ok65 (alignWrite e ok65) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr65))
    (reg13 _ _ ((prepare_read (by decide)).trans val65)) rfl
  have r65 : Recorded c (event c.base 65 (some ((c.state+word (gossip c.q))+72,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x12).map (fun y => (y + (72#64),8))) = _
    rw [ptr65]; rfl
  have d65 : Delta p c.edits (spills c p s) m66 :=
    (changed e (d60.same (u:=m65) rfl) ok65 (readiness c.q) fit65).same rfl
  have ptr66 : m66.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ok66 : c.readable (c.request+144) 8 := ⟨rfl,.inr ⟨144,by decide,by decide,rfl⟩⟩
  have read66 : loadWord p m66 (c.request+144) = c.q.inbound := by
    have h := requestAt e ((ownedChange e d65).same (u:=m66) rfl) 144 (by decide)
    exact h.trans (e.inputs.inbound more)
  let m67 := advanceRegister c.base 66 m66 .x13 (c.q.inbound)
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=(c.request)) (a:=c.request+144) (word:=c.q.inbound) e
    (.Regidx 11) (.Regidx 13) 144 .x13 id rfl ok66 (alignRead e ok66) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr66))
    read66 put13 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (c.request+144,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x11).map (fun y => (y + (144#64),8))) = _
    rw [ptr66]; rfl
  have src67 : m67.regs.get? .x13 = some (c.q.inbound) := by
    simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have next67 : m67.regs.get? .x14 = some (index c.q) := by
    simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex67 := HeapFree.RISCV64.execute_xor (prepared c.base 67 m67) _ (.Regidx 14) (.Regidx 13) (.Regidx 15) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src67)) (reg14 _ _ ((prepare_read (by decide)).trans next67)) (put15 _ _)
  let m68 := advanceRegister c.base 67 m67 .x15 (c.q.inbound ^^^ index c.q)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x15 (c.q.inbound ^^^ index c.q) rfl (by decide) rfl ex67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  have src68 : m68.regs.get? .x15 = some (c.q.inbound ^^^ index c.q) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex68 := Room.RISCV64.execute_sltiu (prepared c.base 68 m68) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans src68)) (put15 _ _)
  let m69 := advanceRegister c.base 68 m68 .x15 (Room.RISCV64.borrow (c.q.inbound ^^^ index c.q) 1)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x15 (Room.RISCV64.borrow (c.q.inbound ^^^ index c.q) 1) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have src69 : m69.regs.get? .x15 = some (Room.RISCV64.borrow (c.q.inbound ^^^ index c.q) 1) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex69 := Observed.RISCV64.execute_sub (prepared c.base 69 m69) _ (.Regidx 15) (.Regidx 0) (.Regidx 15) 0 _
    rfl (reg15 _ _ ((prepare_read (by decide)).trans src69)) (put15 _ _)
  let m70 := advanceRegister c.base 69 m69 .x15 (mask c.q c.q.inbound)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x15 (mask c.q c.q.inbound) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have src70 : m70.regs.get? .x13 = some (c.q.inbound) := by
    simp (disch := decide) only [m70,m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have next70 : m70.regs.get? .x15 = some (mask c.q c.q.inbound) := by
    simp (disch := decide) only [m70,m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have ex70 := GossipOutReady.RISCV64.execute_or (prepared c.base 70 m70) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans src70)) (reg15 _ _ ((prepare_read (by decide)).trans next70)) (put13 _ _)
  rw [orMask] at ex70
  let m71 := advanceRegister c.base 70 m70 .x13 (disconnect c.q c.q.inbound)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x13 (disconnect c.q c.q.inbound) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  obtain ⟨ok71,fit71⟩ := atState (a:=(c.state+word (gossip c.q))+88) e ((gossip c.q)+88)
    (by have := e.valid.gossipFit; omega) (by have := e.valid.alignment; unfold gossip; split <;> omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr71 : m71.regs.get? .x12 = some (c.state+word (gossip c.q)) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  have val71 : m71.regs.get? .x13 = some (disconnect c.q c.q.inbound) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]
  let m72 := storeAdvanced p c.base 71 m71 ((c.state+word (gossip c.q))+88) (disconnect c.q c.q.inbound)
  obtain ⟨h71,l72⟩ := l71.store (j:=72) (word:=disconnect c.q c.q.inbound) (ptr:=(c.state+word (gossip c.q))) (a:=(c.state+word (gossip c.q))+88) e
    (.Regidx 13) (.Regidx 12) 88 rfl ok71 (alignWrite e ok71) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr71))
    (reg13 _ _ ((prepare_read (by decide)).trans val71)) rfl
  have r71 : Recorded c (event c.base 71 (some ((c.state+word (gossip c.q))+88,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x12).map (fun y => (y + (88#64),8))) = _
    rw [ptr71]; rfl
  have d71 : Delta p c.edits (spills c p s) m72 :=
    (changed e (d65.same (u:=m71) rfl) ok71 (disconnect c.q c.q.inbound) fit71).same rfl
  refine ⟨m72,r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (r64 (r65 (r66 (r67 (r68 (r69 (r70 (r71 (.done _)))))))))))))))))),l72,?_,?_,?_⟩
  · unfold result reference
    rw [if_neg more]
    exact storeEq (storeEq (storeEq (mem) ((c.state+word (gossip c.q))+80) (disconnect c.q c.q.outbound) p) ((c.state+word (gossip c.q))+72) (readiness c.q) p) ((c.state+word (gossip c.q))+88) (disconnect c.q c.q.inbound) p
  · exact d71.same rfl
  all_goals simp (disch := decide) only [m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,x14,BitVec.add_zero]

end Libp2p.StreamFree.RISCV64
