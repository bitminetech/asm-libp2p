import Proofs.ConnNewRISCV64Reads
noncomputable section
namespace Libp2p.ConnNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

theorem rowRest (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (nz : slot c.q ≠ 0) (i : Nat) (ha : i%8 = 0) (hi : i+8 ≤ 1680) (x : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.row+word i) x) :=
  Delta.set e h (rowW e nz i ha hi) (fun _ a => .inr (.inl (rowPart e nz i hi a))) x

structure Ready (c : Call) (p : Mapping) (s t : Machine) : Prop where
  rest : Delta p c.rest (spills c p s) t
  handshake : loadWord p t (c.state+704) = c.q.handshake
  live : loadWord p t (c.state+1584) = c.q.live

theorem Ready.putRow (e : Boundary c p s) (h : Ready c p s t)
    (nz : slot c.q ≠ 0) (i : Nat) (ha : i%8 = 0) (hi : i+8 ≤ 1680) (x : Word) :
    Ready c p s (storeWord p t (c.row+word i) x) :=
  ⟨rowRest e h.rest nz i ha hi x,
   (beforeRow e nz 704 (by decide) i ha hi _).trans h.handshake,
   (beforeRow e nz 1584 (by decide) i ha hi _).trans h.live⟩

theorem Ready.same (h : Ready c p s t) (eq : u.mem = t.mem) : Ready c p s u :=
  ⟨h.rest.same eq,by rw [sameRead p eq,h.handshake],by rw [sameRead p eq,h.live]⟩

theorem publishRow (e : Boundary c p s) (l43 : Live c p s t 43)
    (nz : slot c.q ≠ 0) (ready : Ready c p s t)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state)
    (arg : t.regs.get? .x11 = some c.request) (row : t.regs.get? .x13 = some (slot c.q)) :
    ∃ u, SegmentAt c t (publishPath c) u ∧ Live c p s u 58 ∧
      u.mem = (publish (storeWord p) c.state c.q t).mem ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u := by
  let m43 := t
  have f := readArg e ready.rest 0 (by decide)
  simp [word,e.inputs.flags] at f
  have lhs43 : m43.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have rhs43 : m43.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ex43 := Observed.RISCV64.execute_add (prepared c.base 43 m43) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs43)) (reg13 _ _ ((prepare_read (by decide)).trans rhs43)) (put13 _ _)
  let m44 := advanceRegister c.base 43 m43 .x13 (c.row)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x13 (c.row) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have ptr44 : m44.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ok44 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read44 : loadWord p m44 (c.request) = c.q.flags := by
    exact f
  let m45 := advanceRegister c.base 44 m44 .x14 (c.q.flags)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=c.request) (a:=c.request) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok44 (alignRead e ok44) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr44))
    read44 put14 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.request,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr44]; simp
  have ptr45 : m45.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val45 : m45.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m46 := storeAdvanced p c.base 45 m45 (c.row+8) (c.q.flags)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (word:=c.q.flags) (ptr:=c.row) (a:=c.row+8) e
    (.Regidx 14) (.Regidx 13) 8 rfl (rowW e nz 8 rfl (by decide)) (alignWrite e (rowW e nz 8 rfl (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr45))
    (reg14 _ _ ((prepare_read (by decide)).trans val45)) rfl
  have r45 : Recorded c (event c.base 45 (some (c.row+8,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x13).map (fun y => (y + (8#64),8))) = _
    rw [ptr45]; rfl
  have hReady45 : Ready c p s m46 := (Ready.putRow e ready nz 8 rfl (by decide) (c.q.flags)).same rfl
  have ex46 := Observed.RISCV64.execute_addi (prepared c.base 46 m46) _ (.Regidx 0) (.Regidx 14) (-1) _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 46 m46) = .ok 0#64 _ from rfl) (put14 _ _)
  let m47 := advanceRegister c.base 46 m46 .x14 (-1#64)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x14 (-1#64) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have ptr47 : m47.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val47 : m47.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m48 := storeAdvanced p c.base 47 m47 (c.row+16) (-1#64)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (word:=-1#64) (ptr:=c.row) (a:=c.row+16) e
    (.Regidx 14) (.Regidx 13) 16 rfl (rowW e nz 16 rfl (by decide)) (alignWrite e (rowW e nz 16 rfl (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr47))
    (reg14 _ _ ((prepare_read (by decide)).trans val47)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.row+16,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x13).map (fun y => (y + (16#64),8))) = _
    rw [ptr47]; rfl
  have hReady47 : Ready c p s m48 := (Ready.putRow e hReady45 nz 16 rfl (by decide) (-1#64)).same rfl
  have ptr48 : m48.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val48 : m48.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m49 := storeAdvanced p c.base 48 m48 (c.row+1520) (-1#64)
  obtain ⟨h48,l49⟩ := l48.store (j:=49) (word:=-1#64) (ptr:=c.row) (a:=c.row+1520) e
    (.Regidx 14) (.Regidx 13) 1520 rfl (rowW e nz 1520 rfl (by decide)) (alignWrite e (rowW e nz 1520 rfl (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr48))
    (reg14 _ _ ((prepare_read (by decide)).trans val48)) rfl
  have r48 : Recorded c (event c.base 48 (some (c.row+1520,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x13).map (fun y => (y + (1520#64),8))) = _
    rw [ptr48]; rfl
  have hReady48 : Ready c p s m49 := (Ready.putRow e hReady47 nz 1520 rfl (by decide) (-1#64)).same rfl
  have ptr49 : m49.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val49 : m49.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m50 := storeAdvanced p c.base 49 m49 (c.row+1464) (-1#64)
  obtain ⟨h49,l50⟩ := l49.store (j:=50) (word:=-1#64) (ptr:=c.row) (a:=c.row+1464) e
    (.Regidx 14) (.Regidx 13) 1464 rfl (rowW e nz 1464 rfl (by decide)) (alignWrite e (rowW e nz 1464 rfl (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr49))
    (reg14 _ _ ((prepare_read (by decide)).trans val49)) rfl
  have r49 : Recorded c (event c.base 49 (some (c.row+1464,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x13).map (fun y => (y + (1464#64),8))) = _
    rw [ptr49]; rfl
  have hReady49 : Ready c p s m50 := (Ready.putRow e hReady48 nz 1464 rfl (by decide) (-1#64)).same rfl
  have ptr50 : m50.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val50 : m50.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m51 := storeAdvanced p c.base 50 m50 (c.row+1544) (-1#64)
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (word:=-1#64) (ptr:=c.row) (a:=c.row+1544) e
    (.Regidx 14) (.Regidx 13) 1544 rfl (rowW e nz 1544 rfl (by decide)) (alignWrite e (rowW e nz 1544 rfl (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr50))
    (reg14 _ _ ((prepare_read (by decide)).trans val50)) rfl
  have r50 : Recorded c (event c.base 50 (some (c.row+1544,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x13).map (fun y => (y + (1544#64),8))) = _
    rw [ptr50]; rfl
  have hReady50 : Ready c p s m51 := (Ready.putRow e hReady49 nz 1544 rfl (by decide) (-1#64)).same rfl
  have ptr51 : m51.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ok51 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inr rfl)⟩
  have read51 : loadWord p m51 (c.request+8) = c.q.now := by
    exact (readArg e hReady50.rest 8 (by decide)).trans e.inputs.time
  let m52 := advanceRegister c.base 51 m51 .x14 (c.q.now)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.request) (a:=c.request+8) (word:=c.q.now) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok51 (alignRead e ok51) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put14 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.request+8,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr51]; rfl
  have ptr52 : m52.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ok52 : c.readable (c.state+704) 8 := ⟨rfl,.inl (stateW (i:=704) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide)))⟩
  have read52 : loadWord p m52 (c.state+704) = c.q.handshake := by
    exact hReady50.handshake
  let m53 := advanceRegister c.base 52 m52 .x15 (c.q.handshake)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.state) (a:=c.state+704) (word:=c.q.handshake) e
    (.Regidx 10) (.Regidx 15) 704 .x15 id rfl ok52 (alignRead e ok52) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr52))
    read52 put15 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.state+704,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x10).map (fun y => (y + (704#64),8))) = _
    rw [ptr52]; rfl
  have lhs53 : m53.regs.get? .x14 = some (c.q.now) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have rhs53 : m53.regs.get? .x15 = some (c.q.handshake) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ex53 := Observed.RISCV64.execute_add (prepared c.base 53 m53) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs53)) (reg15 _ _ ((prepare_read (by decide)).trans rhs53)) (put14 _ _)
  let m54 := advanceRegister c.base 53 m53 .x14 (deadline c.q)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x14 (deadline c.q) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have ptr54 : m54.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val54 : m54.regs.get? .x14 = some (deadline c.q) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m55 := storeAdvanced p c.base 54 m54 (c.row+64) (deadline c.q)
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (word:=deadline c.q) (ptr:=c.row) (a:=c.row+64) e
    (.Regidx 14) (.Regidx 13) 64 rfl (rowW e nz 64 rfl (by decide)) (alignWrite e (rowW e nz 64 rfl (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr54))
    (reg14 _ _ ((prepare_read (by decide)).trans val54)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.row+64,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x13).map (fun y => (y + (64#64),8))) = _
    rw [ptr54]; rfl
  have hReady54 : Ready c p s m55 := (Ready.putRow e hReady50 nz 64 rfl (by decide) (deadline c.q)).same rfl
  have ptr55 : m55.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ok55 : c.readable (c.state+1584) 8 := ⟨rfl,.inl (stateW (i:=1584) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide)))⟩
  have read55 : loadWord p m55 (c.state+1584) = c.q.live := by
    exact hReady54.live
  let m56 := advanceRegister c.base 55 m55 .x14 (c.q.live)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.state) (a:=c.state+1584) (word:=c.q.live) e
    (.Regidx 10) (.Regidx 14) 1584 .x14 id rfl ok55 (alignRead e ok55) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put14 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.state+1584,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x10).map (fun y => (y + (1584#64),8))) = _
    rw [ptr55]; rfl
  have src56 : m56.regs.get? .x14 = some (c.q.live) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have ex56 := Observed.RISCV64.execute_addi (prepared c.base 56 m56) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src56)) (put14 _ _)
  let m57 := advanceRegister c.base 56 m56 .x14 (c.q.live+1)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x14 (c.q.live+1) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have ptr57 : m57.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  have val57 : m57.regs.get? .x14 = some (c.q.live+1) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  let m58 := storeAdvanced p c.base 57 m57 (c.state+1584) (c.q.live+1)
  obtain ⟨h57,l58⟩ := l57.store (j:=58) (word:=c.q.live+1) (ptr:=c.state) (a:=c.state+1584) e
    (.Regidx 14) (.Regidx 10) 1584 rfl (stateW (i:=1584) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide))) (alignWrite e (stateW (i:=1584) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide)))) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr57))
    (reg14 _ _ ((prepare_read (by decide)).trans val57)) rfl
  have r57 : Recorded c (event c.base 57 (some (c.state+1584,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x10).map (fun y => (y + (1584#64),8))) = _
    rw [ptr57]; rfl
  refine ⟨m58,r43 (r44 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (r52 (r53 (r54 (r55 (r56 (r57 (.done _))))))))))))))),l58,rfl,?_,?_⟩
  · simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,arg,row,sp]
  · have w := HeapAlloc.fixedSlot e.valid.heap (i:=1584) rfl (by decide)
    exact Delta.set e hReady54.rest (stateW w)
      (fun _ a => .inr (.inl (statePart e w.2 a))) (c.q.live+1)

end Libp2p.ConnNew.RISCV64
