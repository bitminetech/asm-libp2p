import Proofs.StreamNewRISCV64Owner
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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



open SeenFind (AtByte)
def putRowPath (c : Call) : List Observation :=
  [event c.base 37 (some (c.row+8,8)),
   event c.base 38 (some (c.request+8,8)),
   event c.base 39 (some (c.row+16,8)),
   event c.base 40 (some (c.request+16,8)),
   event c.base 41 (some (c.row+24,8)),
   event c.base 42 (some (c.state+conn c.q+16,8)),
   event c.base 43 (some (c.row+56,8)),
   event c.base 44,
   event c.base 45 (some (c.row+64,8)),
   event c.base 46 (some (c.row+72,8)),
   event c.base 47,
   event c.base 48 (some (c.row+88,8)),
   event c.base 49 (some (c.row+96,8)),
   event c.base 50 (some (c.row+120,8)),
   event c.base 51 (some (c.state+conn c.q+1520,8)),
   event c.base 52 (some (c.row+112,8))]

theorem putRow (e : Boundary c p s) (l37 : Live c p s t 37)
    (nz : slot c.q ≠ 0) (f : Ready c p s t)
    (sp : t.regs.get? .x2 = some (c.frame))
    (state : t.regs.get? .x10 = some (c.state))
    (req : t.regs.get? .x11 = some (c.request))
    (slotR : t.regs.get? .x13 = some (slot c.q))
    (row : t.regs.get? .x16 = some (c.row))
    (owner : t.regs.get? .x17 = some (c.state+conn c.q))
    (v : t.regs.get? .x14 = some (word c.q.owner)) :
    ∃ u, SegmentAt c t (putRowPath c) u ∧ Live c p s u 53 ∧
      u.mem = (populate (storeWord p) c.state c.q t).mem ∧ Ready c p s u ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (slot c.q) ∧
      u.regs.get? .x17 = some (c.state+conn c.q) ∧
      u.regs.get? .x14 = some (c.q.head) := by
  let m37 := t
  have ptr37 : m37.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val37 : m37.regs.get? .x14 = some (word c.q.owner) := by
    simp (disch := decide) only [m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m38 := storeAdvanced p c.base 37 m37 (c.row+8) (word c.q.owner)
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=word c.q.owner) (ptr:=c.row) (a:=c.row+8) e
    (.Regidx 14) (.Regidx 16) 8 rfl (rowW e nz 8 rfl (by decide)) (alignWrite e (rowW e nz 8 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg14 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.row+8,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x16).map (fun y => (y + (8#64),8))) = _
    rw [ptr37]; rfl
  have f37 : Ready c p s m38 := (f.putRow e nz 8 rfl (by decide) (word c.q.owner)).same rfl
  have ptr38 : m38.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have ok38 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read38 : loadWord p m38 (c.request+8) = c.q.wire := by
    exact (readArg e f37.rest 8 (by decide)).trans e.inputs.wire
  let m39 := advanceRegister c.base 38 m38 .x14 (c.q.wire)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=c.request) (a:=c.request+8) (word:=c.q.wire) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok38 (alignRead e ok38) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr38))
    read38 put14 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.request+8,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr38]; rfl
  have ptr39 : m39.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val39 : m39.regs.get? .x14 = some (c.q.wire) := by
    simp (disch := decide) only [m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m40 := storeAdvanced p c.base 39 m39 (c.row+16) (c.q.wire)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=c.q.wire) (ptr:=c.row) (a:=c.row+16) e
    (.Regidx 14) (.Regidx 16) 16 rfl (rowW e nz 16 rfl (by decide)) (alignWrite e (rowW e nz 16 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr39))
    (reg14 _ _ ((prepare_read (by decide)).trans val39)) rfl
  have r39 : Recorded c (event c.base 39 (some (c.row+16,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x16).map (fun y => (y + (16#64),8))) = _
    rw [ptr39]; rfl
  have f39 : Ready c p s m40 := (f37.putRow e nz 16 rfl (by decide) (c.q.wire)).same rfl
  have ptr40 : m40.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have ok40 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inr (rfl)))⟩
  have read40 : loadWord p m40 (c.request+16) = c.q.flags := by
    exact (readArg e f39.rest 16 (by decide)).trans e.inputs.flags
  let m41 := advanceRegister c.base 40 m40 .x14 (c.q.flags)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=c.request) (a:=c.request+16) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok40 (alignRead e ok40) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put14 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request+16,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr40]; rfl
  have ptr41 : m41.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val41 : m41.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m42 := storeAdvanced p c.base 41 m41 (c.row+24) (c.q.flags)
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (word:=c.q.flags) (ptr:=c.row) (a:=c.row+24) e
    (.Regidx 14) (.Regidx 16) 24 rfl (rowW e nz 24 rfl (by decide)) (alignWrite e (rowW e nz 24 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr41))
    (reg14 _ _ ((prepare_read (by decide)).trans val41)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.row+24,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x16).map (fun y => (y + (24#64),8))) = _
    rw [ptr41]; rfl
  have f41 : Ready c p s m42 := (f39.putRow e nz 24 rfl (by decide) (c.q.flags)).same rfl
  have ptr42 : m42.regs.get? .x17 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have ok42 : c.readable (c.state+conn c.q+16) 8 := ⟨rfl,.inl (connW e 16 rfl (by decide))⟩
  have read42 : loadWord p m42 (c.state+conn c.q+16) = c.q.peer := by
    exact (f41.ownerRead e 16 (by decide)).trans e.inputs.peer
  let m43 := advanceRegister c.base 42 m42 .x14 (c.q.peer)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+16) (word:=c.q.peer) e
    (.Regidx 17) (.Regidx 14) 16 .x14 id rfl ok42 (alignRead e ok42) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put14 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.state+conn c.q+16,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x17).map (fun y => (y + (16#64),8))) = _
    rw [ptr42]; rfl
  have ptr43 : m43.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val43 : m43.regs.get? .x14 = some (c.q.peer) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m44 := storeAdvanced p c.base 43 m43 (c.row+56) (c.q.peer)
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (word:=c.q.peer) (ptr:=c.row) (a:=c.row+56) e
    (.Regidx 14) (.Regidx 16) 56 rfl (rowW e nz 56 rfl (by decide)) (alignWrite e (rowW e nz 56 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr43))
    (reg14 _ _ ((prepare_read (by decide)).trans val43)) rfl
  have r43 : Recorded c (event c.base 43 (some (c.row+56,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x16).map (fun y => (y + (56#64),8))) = _
    rw [ptr43]; rfl
  have f43 : Ready c p s m44 := (f41.putRow e nz 56 rfl (by decide) (c.q.peer)).same rfl
  have ex44 := ShellSize.RISCV64.execute_lui (prepared c.base 44 m44) (.Regidx 14) 64 _ (put14 _ _)
  let m45 := advanceRegister c.base 44 m44 .x14 (0x40000#64)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x14 (0x40000#64) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have ptr45 : m45.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val45 : m45.regs.get? .x14 = some (262144#64) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m46 := storeAdvanced p c.base 45 m45 (c.row+64) (262144)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (word:=262144) (ptr:=c.row) (a:=c.row+64) e
    (.Regidx 14) (.Regidx 16) 64 rfl (rowW e nz 64 rfl (by decide)) (alignWrite e (rowW e nz 64 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr45))
    (reg14 _ _ ((prepare_read (by decide)).trans val45)) rfl
  have r45 : Recorded c (event c.base 45 (some (c.row+64,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x16).map (fun y => (y + (64#64),8))) = _
    rw [ptr45]; rfl
  have f45 : Ready c p s m46 := (f43.putRow e nz 64 rfl (by decide) (262144)).same rfl
  have ptr46 : m46.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val46 : m46.regs.get? .x14 = some (262144#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m47 := storeAdvanced p c.base 46 m46 (c.row+72) (262144)
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (word:=262144) (ptr:=c.row) (a:=c.row+72) e
    (.Regidx 14) (.Regidx 16) 72 rfl (rowW e nz 72 rfl (by decide)) (alignWrite e (rowW e nz 72 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr46))
    (reg14 _ _ ((prepare_read (by decide)).trans val46)) rfl
  have r46 : Recorded c (event c.base 46 (some (c.row+72,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x16).map (fun y => (y + (72#64),8))) = _
    rw [ptr46]; rfl
  have f46 : Ready c p s m47 := (f45.putRow e nz 72 rfl (by decide) (262144)).same rfl
  have ex47 := Observed.RISCV64.execute_addi (prepared c.base 47 m47) _ (.Regidx 0) (.Regidx 14) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 47 m47) = .ok 0#64 _ from rfl) (put14 _ _)
  let m48 := advanceRegister c.base 47 m47 .x14 (-1#64)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x14 (-1#64) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have ptr48 : m48.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val48 : m48.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m49 := storeAdvanced p c.base 48 m48 (c.row+88) (-1)
  obtain ⟨h48,l49⟩ := l48.store (j:=49) (word:=-1) (ptr:=c.row) (a:=c.row+88) e
    (.Regidx 14) (.Regidx 16) 88 rfl (rowW e nz 88 rfl (by decide)) (alignWrite e (rowW e nz 88 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr48))
    (reg14 _ _ ((prepare_read (by decide)).trans val48)) rfl
  have r48 : Recorded c (event c.base 48 (some (c.row+88,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x16).map (fun y => (y + (88#64),8))) = _
    rw [ptr48]; rfl
  have f48 : Ready c p s m49 := (f46.putRow e nz 88 rfl (by decide) (-1)).same rfl
  have ptr49 : m49.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val49 : m49.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m50 := storeAdvanced p c.base 49 m49 (c.row+96) (-1)
  obtain ⟨h49,l50⟩ := l49.store (j:=50) (word:=-1) (ptr:=c.row) (a:=c.row+96) e
    (.Regidx 14) (.Regidx 16) 96 rfl (rowW e nz 96 rfl (by decide)) (alignWrite e (rowW e nz 96 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr49))
    (reg14 _ _ ((prepare_read (by decide)).trans val49)) rfl
  have r49 : Recorded c (event c.base 49 (some (c.row+96,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x16).map (fun y => (y + (96#64),8))) = _
    rw [ptr49]; rfl
  have f49 : Ready c p s m50 := (f48.putRow e nz 96 rfl (by decide) (-1)).same rfl
  have ptr50 : m50.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val50 : m50.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m51 := storeAdvanced p c.base 50 m50 (c.row+120) (-1)
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (word:=-1) (ptr:=c.row) (a:=c.row+120) e
    (.Regidx 14) (.Regidx 16) 120 rfl (rowW e nz 120 rfl (by decide)) (alignWrite e (rowW e nz 120 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr50))
    (reg14 _ _ ((prepare_read (by decide)).trans val50)) rfl
  have r50 : Recorded c (event c.base 50 (some (c.row+120,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x16).map (fun y => (y + (120#64),8))) = _
    rw [ptr50]; rfl
  have f50 : Ready c p s m51 := (f49.putRow e nz 120 rfl (by decide) (-1)).same rfl
  have ptr51 : m51.regs.get? .x17 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have ok51 : c.readable (c.state+conn c.q+1520) 8 := ⟨rfl,.inl (connW e 1520 rfl (by decide))⟩
  have read51 : loadWord p m51 (c.state+conn c.q+1520) = c.q.head := by
    exact (f50.ownerRead e 1520 (by decide)).trans e.inputs.head
  let m52 := advanceRegister c.base 51 m51 .x14 (c.q.head)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1520) (word:=c.q.head) e
    (.Regidx 17) (.Regidx 14) 1520 .x14 id rfl ok51 (alignRead e ok51) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put14 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.state+conn c.q+1520,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x17).map (fun y => (y + (1520#64),8))) = _
    rw [ptr51]; rfl
  have ptr52 : m52.regs.get? .x16 = some (c.row) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  have val52 : m52.regs.get? .x14 = some (c.q.head) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]
  let m53 := storeAdvanced p c.base 52 m52 (c.row+112) (c.q.head)
  obtain ⟨h52,l53⟩ := l52.store (j:=53) (word:=c.q.head) (ptr:=c.row) (a:=c.row+112) e
    (.Regidx 14) (.Regidx 16) 112 rfl (rowW e nz 112 rfl (by decide)) (alignWrite e (rowW e nz 112 rfl (by decide))) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr52))
    (reg14 _ _ ((prepare_read (by decide)).trans val52)) rfl
  have r52 : Recorded c (event c.base 52 (some (c.row+112,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x16).map (fun y => (y + (112#64),8))) = _
    rw [ptr52]; rfl
  have f52 : Ready c p s m53 := (f50.putRow e nz 112 rfl (by decide) (c.q.head)).same rfl
  refine ⟨m53,r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (r52 (.done _)))))))))))))))),l53,rfl,f52,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,req,slotR,row,owner,v,BitVec.add_zero]

end Libp2p.StreamNew.RISCV64
