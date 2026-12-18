import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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

variable {m n : Machine}


theorem stepSubmit (e : Boundary c p s)  (l37 : Live c p s t 37) (mem : t.mem = (storeWord p (cleared c p s) (c.frame+48) (conn c.q)).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state)) :
    ∃ u, Segment c.base c.caller t (submitPath c) u ∧ Stable p s u ∧ attemptArgs c p s u := by
  let m37 := t
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 13) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 37 m37) = .ok 0#64 _ from rfl) (put13 _ _)
  let m38 := advanceRegister c.base 37 m37 .x13 (2#64)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x13 (2#64) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have ptr38 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have val38 : m38.regs.get? .x13 = some (2#64) := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+56) (2#64)
  have ok38 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=2#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 13) (.Regidx 2) 56 rfl ok38 (alignWrite e ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg13 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+56,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr38]; rfl
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 39 m39) = .ok 0#64 _ from rfl) (put13 _ _)
  let m40 := advanceRegister c.base 39 m39 .x13 (0#64)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x13 (0#64) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ptr40 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have val40 : m40.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  let m41 := storeAdvanced p c.base 40 m40 (c.frame+64) (0#64)
  have ok40 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (word:=0#64) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 13) (.Regidx 2) 64 rfl ok40 (alignWrite e ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr40))
    (reg13 _ _ ((prepare_read (by decide)).trans val40)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+64,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr40]; rfl
  have ptr41 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have val41 : m41.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  let m42 := storeAdvanced p c.base 41 m41 (c.frame+72) (0#64)
  have ok41 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (word:=0#64) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 13) (.Regidx 2) 72 rfl ok41 (alignWrite e ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr41))
    (reg13 _ _ ((prepare_read (by decide)).trans val41)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+72,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr41]; rfl
  have d0 := Delta.refl p c.localMem.Contains (cleared c p s)
  have d1 := Delta.set e d0 (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48)) (fun _ g => framePart e (i:=48) (by decide) g) (conn c.q)
  have d2 := Delta.set e d1 (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56)) (fun _ g => framePart e (i:=56) (by decide) g) (2#64)
  have d3 := Delta.set e d2 (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64)) (fun _ g => framePart e (i:=64) (by decide) g) (0#64)
  have d4 := Delta.set e d3 (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (fun _ g => framePart e (i:=72) (by decide) g) (0#64)
  have mem38 : m38.mem = (storeWord p (cleared c p s) (c.frame+48) (conn c.q)).mem := mem
  have d : Delta p c.localMem.Contains (cleared c p s) m42 := d4.same (storeEq (storeEq (storeEq mem38 (c.frame+56) (2#64) p) (c.frame+64) (0#64) p) (c.frame+72) (0#64) p)
  have ptr42 : m42.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok42 : c.readable (c.state+1160) 8 := ⟨rfl,.inl (baseWrite e 1160 (by decide) (by decide))⟩
  have read42 : loadWord p m42 (c.state+1160) = c.q.stream.offer.v12 := by
    have h : Delta p c.localMem.Contains (cleared c p s) m42 := d.same rfl
    exact (Delta.read e h (fun _ h => .inl h) (a:=c.state+1160)
      (fun _ a => .inr (.inl (statePart e (i:=1160) (by have := stateFit e.valid; omega) a)))
      (fun _ a g => e.disjoint _ (statePart e (i:=1160) (by have := stateFit e.valid; omega) a) g)).trans e.clearedInputs.v12
  let m43 := advanceRegister c.base 42 m42 .x14 (c.q.stream.offer.v12)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.state) (a:=c.state+1160) (word:=c.q.stream.offer.v12) e
    (.Regidx 10) (.Regidx 14) 1160 .x14 id rfl ok42 (alignRead e ok42) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put14 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.state+1160,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x10).map (fun y => (y + (1160#64),8))) = _
    rw [ptr42]; rfl
  have ptr43 : m43.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok43 : c.readable (c.state+1208) 8 := ⟨rfl,.inl (baseWrite e 1208 (by decide) (by decide))⟩
  have read43 : loadWord p m43 (c.state+1208) = c.q.stream.offer.v13 := by
    have h : Delta p c.localMem.Contains (cleared c p s) m43 := d.same rfl
    exact (Delta.read e h (fun _ h => .inl h) (a:=c.state+1208)
      (fun _ a => .inr (.inl (statePart e (i:=1208) (by have := stateFit e.valid; omega) a)))
      (fun _ a g => e.disjoint _ (statePart e (i:=1208) (by have := stateFit e.valid; omega) a) g)).trans e.clearedInputs.v13
  let m44 := advanceRegister c.base 43 m43 .x15 (c.q.stream.offer.v13)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.state) (a:=c.state+1208) (word:=c.q.stream.offer.v13) e
    (.Regidx 10) (.Regidx 15) 1208 .x15 id rfl ok43 (alignRead e ok43) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr43))
    read43 put15 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.state+1208,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x10).map (fun y => (y + (1208#64),8))) = _
    rw [ptr43]; rfl
  have lhs44 : m44.regs.get? .x14 = some (c.q.stream.offer.v12) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have rhs44 : m44.regs.get? .x15 = some (c.q.stream.offer.v13) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex44 := Observed.RISCV64.execute_add (prepared c.base 44 m44) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs44)) (reg15 _ _ ((prepare_read (by decide)).trans rhs44)) (put14 _ _)
  let m45 := advanceRegister c.base 44 m44 .x14 (c.q.stream.offer.v12 + c.q.stream.offer.v13)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x14 (c.q.stream.offer.v12 + c.q.stream.offer.v13) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _ (.Regidx 0) (.Regidx 13) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 45 m45) = .ok 0#64 _ from rfl) (put13 _ _)
  let m46 := advanceRegister c.base 45 m45 .x13 (1#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x13 (1#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have lhs46 : m46.regs.get? .x14 = some (c.q.stream.offer.v12 + c.q.stream.offer.v13) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have rhs46 : m46.regs.get? .x13 = some (1#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex46 := Observed.RISCV64.execute_add (prepared c.base 46 m46) _ (.Regidx 13) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs46)) (reg13 _ _ ((prepare_read (by decide)).trans rhs46)) (put14 _ _)
  let m47 := advanceRegister c.base 46 m46 .x14 (count c.q)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x14 (count c.q) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have ptr47 : m47.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have val47 : m47.regs.get? .x14 = some (count c.q) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  let m48 := storeAdvanced p c.base 47 m47 (c.frame+80) (count c.q)
  have ok47 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (word:=count c.q) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 14) (.Regidx 2) 80 rfl ok47 (alignWrite e ok47) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr47))
    (reg14 _ _ ((prepare_read (by decide)).trans val47)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.frame+80,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr47]; rfl
  have src48 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex48 := Observed.RISCV64.execute_addi (prepared c.base 48 m48) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src48)) (put11 _ _)
  let m49 := advanceRegister c.base 48 m48 .x11 (c.frame+48)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x11 (c.frame+48) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have src49 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 2) (.Regidx 12) 88 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src49)) (put12 _ _)
  let m50 := advanceRegister c.base 49 m49 .x12 (c.frame+88)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x12 (c.frame+88) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl

  have packed : m48.mem = (attemptMem c p s).mem := by
    obtain ⟨target,tag,list,n,_⟩ := e.valid.gossip
    unfold attemptMem pack
    rw [target,tag,list,n]
    exact (storeEq (storeEq (storeEq (storeEq mem38 (c.frame+56) (2#64) p) (c.frame+64) (0#64) p) (c.frame+72) (0#64) p) (c.frame+80) (count c.q) p)
  let m51 := enterAttempt c.base m50
  obtain ⟨h50,stable⟩ := transferAttempt e l50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  refine ⟨m51,r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (r48 (r49 (r50 (.done _)))))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,packed⟩
  · exact read_put _ _ _
  · unfold m51 enterAttempt
    rw [read_put_other _ _ _ _ (by decide),read_put,linkAttempt]
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
