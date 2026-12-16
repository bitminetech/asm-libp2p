import Proofs.ScoreDuplicateRISCV64Byte
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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



theorem peerHigh (n : Nat) :
    ((word n >>> 8).truncate 8) = ((BitVec.ofNat 16 n >>> 8).setWidth 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate,word,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  omega

theorem peerLow (n : Nat) :
    (word n).truncate 8 = (BitVec.ofNat 16 n).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate,word,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem appendRest (e : Boundary c p s) (free : c.q.entries.length < 12) :
    Delta p c.rest (spills c p s)
      (appendPeer (storeWord p) (half p) c.state c.q (spills c p s)) := by
  apply Delta.set e _ (countRegion e)
  · intro x hx
    refine .inr (.inl ?_)
    have fits : c.q.seen+64+8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    apply statePart e fits
    simpa only [word,seenAddr,BitVec.ofNat_add,BitVec.add_assoc] using hx

  · unfold half
    apply Delta.byte
    · apply Delta.byte (Delta.refl _ _ _)
      exact .inr (.inl (slotRegion e ⟨free,.inl rfl⟩))
    · exact .inr (.inl (slotRegion e ⟨free,.inr rfl⟩))

def peerPath (c : Call) := (appendPath c).take 5
def countPath (c : Call) := (appendPath c).drop 5
theorem peerStep (e : Boundary c p s) (free : c.q.entries.length < 12)
    (l45 : Live c p s t 45) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (seen : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (peer : t.regs.get? .x15 = some (word c.q.peer)) (pack : t.regs.get? .x16 = some (packed c.q))
    (n : t.regs.get? .x17 = some (count c.q)) :
    ∃ u, Segment c.base c.caller t (peerPath c) u ∧ Live c p s u 50 ∧
      u.regs.get? .x2 = some c.frame ∧ controls u = controls s ∧
      u.regs.get? .x13 = some (seenAddr c.state c.q) ∧ u.regs.get? .x16 = some (packed c.q) ∧
      u.mem = (half p (spills c p s) (slot c.state c.q) (BitVec.ofNat 16 c.q.peer)).mem := by
  let m45 := t
  have src45 : m45.regs.get? .x17 = some (count c.q) := by
    simp (disch := decide) only [m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have ex45 := ScoreDelivery.RISCV64.execute_slli (prepared c.base 45 m45) _ (.Regidx 17) (.Regidx 17) 1 (count c.q) (.inl rfl)
    (reg17 _ _ ((prepare_read (by decide)).trans src45)) (put17 _ _)
  let m46 := advanceRegister c.base 45 m45 .x17 ((count c.q) <<< 1)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x17 ((count c.q) <<< 1) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have lhs46 : m46.regs.get? .x13 = some (seenAddr c.state c.q) := by
    simp (disch := decide) only [m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have rhs46 : m46.regs.get? .x17 = some ((count c.q <<< 1)) := by
    simp (disch := decide) only [m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have ex46 := Observed.RISCV64.execute_add (prepared c.base 46 m46) _ (.Regidx 17) (.Regidx 13) (.Regidx 17) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs46)) (reg17 _ _ ((prepare_read (by decide)).trans rhs46)) (put17 _ _)
  let m47 := advanceRegister c.base 46 m46 .x17 (seenAddr c.state c.q + (count c.q <<< 1))
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x17 (seenAddr c.state c.q + (count c.q <<< 1)) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have d47 : Delta p c.owned s m47 := ((spillChange e).same mem).widen fun _ h => .inl h
  have ok47 : c.slotByte (slot c.state c.q) := ⟨free,.inl rfl⟩
  have ptr47 : m47.regs.get? .x17 = some (seenAddr c.state c.q + (count c.q <<< 1)) := by
    simp (disch := decide) only [m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have val47 : m47.regs.get? .x15 = some (word c.q.peer) := by
    simp (disch := decide) only [m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have addr47 : (seenAddr c.state c.q + (count c.q <<< 1)) + sign_extend (m := 64) (72#12) = slot c.state c.q := by
    rfl
  let m48 := stored c p 47 m47 (slot c.state c.q) ((word c.q.peer).truncate 8)
  obtain ⟨h47,l48⟩ := byteWrite e (j:=48) l47 72 addr47 ok47 ptr47 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans val47)) rfl rfl d47
  have r47 : Recorded c (event c.base 47 (some (slot c.state c.q,1))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x17).map (fun x => (x + sign_extend (m := 64) (72#12),1))) = _
    rw [ptr47,Option.map_some,addr47]
  have src48 : m48.regs.get? .x15 = some (word c.q.peer) := by
    simp (disch := decide) only [m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have ex48 := execute_srli8 (prepared c.base 48 m48) _ (.Regidx 15) (.Regidx 15) (word c.q.peer)
    (reg15 _ _ ((prepare_read (by decide)).trans src48)) (put15 _ _)
  let m49 := advanceRegister c.base 48 m48 .x15 ((word c.q.peer) >>> 8)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x15 ((word c.q.peer) >>> 8) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have d49 : Delta p c.owned s m49 :=
    d47.byte (.inr (.inl (slotRegion e ok47))) ((word c.q.peer).truncate 8)
  have ok49 : c.slotByte (slot c.state c.q+1) := ⟨free,.inr rfl⟩
  have ptr49 : m49.regs.get? .x17 = some (seenAddr c.state c.q + (count c.q <<< 1)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have val49 : m49.regs.get? .x15 = some (word c.q.peer >>> 8) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  have addr49 : (seenAddr c.state c.q + (count c.q <<< 1)) + sign_extend (m := 64) (73#12) = slot c.state c.q+1 := by
    unfold slot; rw [BitVec.add_assoc _ 72 1]; rfl
  let m50 := stored c p 49 m49 (slot c.state c.q+1) ((word c.q.peer >>> 8).truncate 8)
  obtain ⟨h49,l50⟩ := byteWrite e (j:=50) l49 73 addr49 ok49 ptr49 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans val49)) rfl rfl d49
  have r49 : Recorded c (event c.base 49 (some (slot c.state c.q+1,1))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x17).map (fun x => (x + sign_extend (m := 64) (73#12),1))) = _
    rw [ptr49,Option.map_some,addr49]
  refine ⟨m50,r45 (r46 (r47 (r48 (r49 (.done _))))),l50,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m50,m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  · unfold controls ScoreDelivery.RISCV64.controls
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,store_other,advance_other,stored_other]
    exact armed.fp
  · simp (disch := decide) only [m50,m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  · simp (disch := decide) only [m50,m49,m48,m47,m46,m45,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,peer,pack,n,stored_other,BitVec.add_zero]
  · change (MsPut.RISCV64.writeByte p (MsPut.RISCV64.writeByte p t (slot c.state c.q)
      ((word c.q.peer).truncate 8)) (slot c.state c.q+1) ((word c.q.peer >>> 8).truncate 8)).mem = _
    rw [peerLow,peerHigh]
    simp only [half,MsPut.RISCV64.writeByte,VarintLength.RISCV64.patchByte,mem]

theorem countStep (e : Boundary c p s) (l50 : Live c p s t 50)
    (sp : t.regs.get? .x2 = some c.frame) (fp : controls t = controls s)
    (seen : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (pack : t.regs.get? .x16 = some (packed c.q))
    (mem : t.mem = (half p (spills c p s) (slot c.state c.q) (BitVec.ofNat 16 c.q.peer)).mem) :
    ∃ u, Segment c.base c.caller t (countPath c) u ∧ Live c p s u 54 ∧
      u.regs.get? .x2 = some c.frame ∧ controls u = controls s ∧
      u.mem = (appendPeer (storeWord p) (half p) c.state c.q (spills c p s)).mem := by
  let m50 := t
  have ex50 := Observed.RISCV64.execute_addi (prepared c.base 50 m50) _ (.Regidx 0) (.Regidx 14) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 50 m50) = .ok 0#64 _ from rfl) (put14 _ _)
  let m51 := advanceRegister c.base 50 m50 .x14 (1#64)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x14 (1#64) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have src51 : m51.regs.get? .x14 = some (1#64) := by
    simp (disch := decide) only [m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,pack,BitVec.add_zero]
  have ex51 := Slot.RISCV64.execute_slli (prepared c.base 51 m51) _ (.Regidx 14) (.Regidx 14) (1#64)
    (reg14 _ _ ((prepare_read (by decide)).trans src51)) (put14 _ _)
  let m52 := advanceRegister c.base 51 m51 .x14 ((1#64) <<< 32)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x14 ((1#64) <<< 32) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have lhs52 : m52.regs.get? .x16 = some (packed c.q) := by
    simp (disch := decide) only [m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,pack,BitVec.add_zero]
  have rhs52 : m52.regs.get? .x14 = some ((1#64 <<< 32)) := by
    simp (disch := decide) only [m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,pack,BitVec.add_zero]
  have ex52 := Observed.RISCV64.execute_add (prepared c.base 52 m52) _ (.Regidx 14) (.Regidx 16) (.Regidx 16) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs52)) (reg14 _ _ ((prepare_read (by decide)).trans rhs52)) (put16 _ _)
  let m53 := advanceRegister c.base 52 m52 .x16 (packed c.q + 0x100000000)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x16 (packed c.q + 0x100000000) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have ptr53 : m53.regs.get? .x13 = some (seenAddr c.state c.q) := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,pack,BitVec.add_zero]
  have val53 : m53.regs.get? .x16 = some (packed c.q + 0x100000000) := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,pack,BitVec.add_zero]
  let m54 := storeAdvanced p c.base 53 m53 (seenAddr c.state c.q+64) (packed c.q + 0x100000000)
  obtain ⟨h53,l54⟩ := l53.store (j:=54) (word:=packed c.q + 0x100000000) (ptr:=seenAddr c.state c.q)
    (a:=seenAddr c.state c.q+64) e (.Regidx 16) (.Regidx 13) 64 rfl (countRegion e)
    (alignWrite e (countRegion e)) rfl (reg13 _ _ ((prepare_read (by decide)).trans ptr53))
    (reg16 _ _ ((prepare_read (by decide)).trans val53)) rfl
  have r53 : Recorded c (event c.base 53 (some (seenAddr c.state c.q+64,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x13).map (fun y => (y + (64#64),8))) = _
    rw [ptr53]; rfl
  refine ⟨m54,r50 (r51 (r52 (r53 (.done _)))),l54,?_,?_,?_⟩
  · simp (disch := decide) only [m54,m53,m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,seen,pack,BitVec.add_zero]
  · unfold controls ScoreDelivery.RISCV64.controls
    simp (disch := decide) only [m54,m53,m52,m51,m50,store_other,advance_other]
    exact fp
  · change (storeWord p t (seenAddr c.state c.q+64) (packed c.q + 0x100000000)).mem = _
    rw [increment]
    exact storeEq mem _ _ p

theorem appendSlot (e : Boundary c p s) (free : c.q.entries.length < 12)
    (l45 : Live c p s t 45) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (seen : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (peer : t.regs.get? .x15 = some (word c.q.peer)) (pack : t.regs.get? .x16 = some (packed c.q))
    (n : t.regs.get? .x17 = some (count c.q)) :
    ∃ u, Segment c.base c.caller t (appendPath c) u ∧ Live c p s u 54 ∧
      u.regs.get? .x2 = some c.frame ∧ controls u = controls s ∧
      u.mem = (appendPeer (storeWord p) (half p) c.state c.q (spills c p s)).mem := by
  obtain ⟨u,a,l,x,h,y,z,m⟩ := peerStep e free l45 armed mem sp seen peer pack n
  obtain ⟨v,b,l',sp',fp,vm⟩ := countStep e l x h y z m
  exact ⟨v,Segment.append a b,l',sp',fp,vm⟩

end Libp2p.ScoreDuplicate.RISCV64
