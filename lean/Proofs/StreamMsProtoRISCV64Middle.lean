import Proofs.StreamMsProtoRISCV64Encoder
noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

def readTrace (c : Call) := [event c.base 14 (some (c.frame+16,8)),
  event c.base 15 (some (c.frame+24,8)),
  event c.base 16 (some (c.frame+48,8))]
def packTrace (c : Call) := [event c.base 17 (some (c.frame+32,8)),
  event c.base 18 (some (c.frame+40,8)),
  event c.base 19 (some (c.frame+48,8))]
def callTrace (c : Call) := [event c.base 20,
  event c.base 21,
  event c.base 22]

def Loaded (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 17 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x5 = some (word c.q.stream) ∧ t.regs.get? .x6 = some (word c.q.frame.length) ∧
  Frame p c.localBytes s t ∧ t.mem = (encoded c p s).mem

def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 20 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  Frame p c.localBytes s t ∧ t.mem = (packed c p s).mem

theorem readArgs (e : Boundary c p s) (h : Encoded c p s t) :
    ∃ u, Segment c.base c.caller t (readTrace c) u ∧ Loaded c p s u := by
  obtain ⟨st,pc,sp,mem,ft,_,ptr,stream,count⟩ := h
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨st,ft.loaded e (fun _ i => .inl i),pc⟩
  have p14 : m14.regs.get? .x2 = some (c.frame) := sp
  have ok14 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inr (.inl rfl)))⟩
  let m15 := advanceRegister c.base 14 m14 .x10 (c.state)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok14 (e.access _ (.inl ok14)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p14)) ptr put10 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+16,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p14]; rfl
  have p15 : m15.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m15,advance_other,store_other,advance_known,p14]
  have ok15 : c.readable (c.frame+24) 8 := ⟨rfl,(.inl (.inr (.inr (.inl rfl))))⟩
  let m16 := advanceRegister c.base 15 m15 .x5 (word c.q.stream)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+24) (word:=word c.q.stream) e
    (.Regidx 2) (.Regidx 5) 24 .x5 id rfl ok15 (e.access _ (.inl ok15)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p15)) stream put5 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+24,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun x => (x + (24#64),8))) = _
    rw [p15]; rfl
  have p16 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,advance_other,store_other,advance_known,p15]
  have ok16 : c.readable (c.frame+48) 8 := ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr rfl))))))⟩
  let m17 := advanceRegister c.base 16 m16 .x6 (word c.q.frame.length)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+48) (word:=word c.q.frame.length) e
    (.Regidx 2) (.Regidx 6) 48 .x6 id rfl ok16 (e.access _ (.inl ok16)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16)) count put6 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+48,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun x => (x + (48#64),8))) = _
    rw [p16]; rfl
  refine ⟨m17,r14 (r15 (r16 (.done _))),l17,?_,?_,?_,?_,ft,mem⟩
  all_goals simp (disch := decide) only [m17,m16,m15,advance_other,advance_known,p14]

theorem advanceEq {a v : Word} (p : Mapping) (b : Word) (i : Fin 26) (eq : t.mem = s.mem) :
    (storeAdvanced p b i t a v).mem = (storeWord p s a v).mem :=
  storeEq (p:=p) (t:=prepared b i t) (a:=a) (v:=v) eq

theorem packArgs (e : Boundary c p s) (h : Loaded c p s t) :
    ∃ u, Segment c.base c.caller t (packTrace c) u ∧ Ready c p s u := by
  obtain ⟨l17,p17,ptr,stream,count,ft,mem⟩ := h
  let m17 := t
  have ok17 : c.writable (c.frame+32) := (.inr (.inr (.inr (.inl rfl))))
  let m18 := storeAdvanced p c.base 17 m17 (c.frame+32) (0)
  obtain ⟨h17,st18⟩ := l17.store (ptr:=c.frame) (a:=c.frame+32) (word:=0) e
    (.Regidx 0) (.Regidx 2) 32 rfl ok17 (e.access _ (.inr ok17)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p17)) rfl
  have f18 : Frame p c.localBytes s m18 :=
    ft.trans (stackFrame (v:=0) e ok17 m17)
  have l18 : Live c p s m18 18 :=
    ⟨st18,f18.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 17 18 rfl))⟩
  have r17 : Recorded c (event c.base 17 (some (c.frame+32,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [p17]; rfl
  have v18 : m18.regs.get? .x6 = some (word c.q.frame.length) := by
    simp (disch := decide) only [m18,m17,store_other,count]
  have p18 : m18.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m18,m17,store_other,p17]
  have ok18 : c.writable (c.frame+40) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m19 := storeAdvanced p c.base 18 m18 (c.frame+40) (word c.q.frame.length)
  obtain ⟨h18,st19⟩ := l18.store (ptr:=c.frame) (a:=c.frame+40) (word:=word c.q.frame.length) e
    (.Regidx 6) (.Regidx 2) 40 rfl ok18 (e.access _ (.inr ok18)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18)) (reg6 _ _ ((prepare_read (by decide)).trans v18))
  have f19 : Frame p c.localBytes s m19 :=
    f18.trans (stackFrame (v:=word c.q.frame.length) e ok18 m18)
  have l19 : Live c p s m19 19 :=
    ⟨st19,f19.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 18 19 rfl))⟩
  have r18 : Recorded c (event c.base 18 (some (c.frame+40,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map (fun x => (x + 40#64,8))) = _
    rw [p18]; rfl
  have v19 : m19.regs.get? .x5 = some (word c.q.stream) := by
    simp (disch := decide) only [m19,m18,m17,store_other,stream]
  have p19 : m19.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m19,advance_other,store_other,advance_known,p18]
  have ok19 : c.writable (c.frame+48) := (.inr (.inr (.inr (.inr (.inr rfl)))))
  let m20 := storeAdvanced p c.base 19 m19 (c.frame+48) (word c.q.stream)
  obtain ⟨h19,st20⟩ := l19.store (ptr:=c.frame) (a:=c.frame+48) (word:=word c.q.stream) e
    (.Regidx 5) (.Regidx 2) 48 rfl ok19 (e.access _ (.inr ok19)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19)) (reg5 _ _ ((prepare_read (by decide)).trans v19))
  have f20 : Frame p c.localBytes s m20 :=
    f19.trans (stackFrame (v:=word c.q.stream) e ok19 m19)
  have l20 : Live c p s m20 20 :=
    ⟨st20,f20.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 19 20 rfl))⟩
  have r19 : Recorded c (event c.base 19 (some (c.frame+48,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun x => (x + 48#64,8))) = _
    rw [p19]; rfl
  have eq1 := advanceEq (a:=c.frame+32) (v:=0) p c.base 17 mem
  have eq2 := advanceEq (a:=c.frame+40) (v:=word c.q.frame.length) p c.base 18 eq1
  have eq3 := advanceEq (a:=c.buf) (v:=word c.q.stream) p c.base 19 eq2
  refine ⟨m20,r17 (r18 (r19 (.done _))),l20,?_,?_,f20,eq3⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,store_other,p17,ptr]

theorem callQueue (e : Boundary c p s) (h : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (callTrace c) u ∧ Stable p s u ∧ Frame p c.localBytes s u ∧
      QueueArgs c p s u := by
  obtain ⟨l20,a20,ptr,f20,mem⟩ := h
  let m20 := t
  have add20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _
    (.Regidx 2) (.Regidx 11) (32) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a20)) (put11 _ _)
  let m21 := advanceRegister c.base 20 m20 .x11 (c.frame+32)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x11 (c.frame+32) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have a21 : m21.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m21,m20,advance_other,a20]
  have add21 := Observed.RISCV64.execute_addi (prepared c.base 21 m21) _
    (.Regidx 2) (.Regidx 12) (56) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a21)) (put12 _ _)
  let m22 := advanceRegister c.base 21 m21 .x12 (c.frame+56)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x12 (c.frame+56) rfl (by decide) rfl add21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have next : sequentialTarget c.base 22 = c.queue.caller := by
    change c.base + 88#64 + 4#64 = c.base + 92#64
    rw [BitVec.add_assoc]; rfl
  have dest : sitePC c.base 22 + (53304#21).signExtend 64 = c.queue.base := by
    change c.base + 88#64 + (53304#64) = c.base + 53392#64
    bv_omega
  let final := jumped c.base 22 m22 c.queue.caller c.queue.base
  obtain ⟨h22,st,pc,lr_1⟩ := l22.call e (53304) _ _ rfl next dest e.queueEven
  have r22 : Recorded c (event c.base 22) m22 final := h22.recorded rfl
  have eq : final.mem = (packed c p s).mem := mem
  obtain ⟨_,zero,len,offset⟩ := packedWords e eq
  refine ⟨final,r20 (r21 (r22 (.done _))),st,f20,pc,lr_1,?_,?_,?_,?_,eq,zero,len,offset,packedBytes e eq⟩
  all_goals simp (disch := decide) only [final,m22,m21,m20,advance_known,jumped_read,advance_other,a20,ptr]

theorem middle (e : Boundary c p s) (h : Encoded c p s t) :
    ∃ u, Segment c.base c.caller t (middleTrace c) u ∧ Stable p s u ∧ Frame p c.localBytes s u ∧
      loadWord p u (c.frame+8) = c.caller ∧ QueueArgs c p s u := by
  obtain ⟨x,h1,hx⟩ := readArgs e h
  obtain ⟨y,h2,hy⟩ := packArgs e hx
  obtain ⟨u,h3,st,ft,args⟩ := callQueue e hy
  have eq := args.2.2.2.2.2.2.1
  exact ⟨u,h1.append (h2.append h3),st,ft,(packedWords e eq).1.trans h.2.2.2.2.2.1,args⟩
end Libp2p.StreamMsProto.RISCV64
