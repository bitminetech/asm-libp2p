import Proofs.GSRpcRISCV64Shifts
import Proofs.MplexEmitRISCV64StartOpen
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem keepDigit (e : Boundary c p s) (m : Machine) (v : Word)
    (k j : Nat) (lo : 144 ≤ k) (hi : k+8 ≤ 224) (hj : j < 20)
    (ok : c.writable (c.frame+word k)) :
    (p.view (storeWord p m (c.frame+word k) v)).byteAt (c.frame+112+word j) =
    (p.view m).byteAt (c.frame+112+word j) := by
  apply (Delta.set e (Delta.refl p (AtByte (c.frame+word k) 8) m) ok (fun _ h => h) v).view
  intro x hx same
  have eq := e.injective _ _ (.inl (digitLocal e j hj)) (.inl (framePart e hi hx)) same
  obtain ⟨⟨l,hl⟩,rfl⟩ := hx
  simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (112 : Word).toNat = 112 by rfl] at this
  omega

private theorem byteEq {p : Mapping} {t u : Machine} (h : t.mem = u.mem) (x : Word) :
    (p.view t).byteAt x = (p.view u).byteAt x :=
  congrArg (fun m => (m[(p.physical x).toNat]?).getD 0) h

theorem step_openCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openCall,g⟩ := by
  intro rs path ok t0 inv
  obtain ⟨v,first,start⟩ := startOpen e g ok inv
  obtain ⟨t,loop,⟨f,agree,atLoop⟩,names⟩ := makeName e g _ start
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30⟩ := atLoop
  have l52 : Live c p s t 52 := f.live e pc
  let m52 := t
  let m86 := redirect c.base 52 86 m52
  obtain ⟨h52,l86⟩ := jump52 e l52
  have r52 : Recorded c (event c.base 52) m52 m86 := h52.recorded rfl
  have src86 : m86.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex86 := GSRpc.RISCV64.execute_slli (prepared c.base 86 m86) _ (.Regidx 22) (.Regidx 11) _ (reg22 _ _ ((prepare_read (by decide)).trans src86)) (put11 _ _)
  let m87 := advanceRegister c.base 86 m86 .x11 (c.q.id <<< (3 : Nat))
  obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x11 (c.q.id <<< (3 : Nat)) rfl (by decide) rfl ex86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
  have lhs87 : m87.regs.get? .x11 = some ((c.q.id <<< (3 : Nat))) := by
    simp (disch := decide) only [m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have rhs87 : m87.regs.get? .x23 = some (0#64) := by
    simp (disch := decide) only [m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex87 := GossipOutReady.RISCV64.execute_or (prepared c.base 87 m87) _ (.Regidx 23) (.Regidx 11) (.Regidx 11) _ _ (reg11 _ _ ((prepare_read (by decide)).trans lhs87)) (reg23 _ _ ((prepare_read (by decide)).trans rhs87)) (put11 _ _)
  let m88 := advanceRegister c.base 87 m87 .x11 ((c.q.id <<< (3 : Nat)) ||| 0#64)
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x11 ((c.q.id <<< (3 : Nat)) ||| 0#64) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have src88 : m88.regs.get? .x24 = some ((word (name c.q).length)) := by
    simp (disch := decide) only [m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex88 := Observed.RISCV64.execute_addi (prepared c.base 88 m88) _ (.Regidx 24) (.Regidx 12) 0 _
    (reg24 _ _ ((prepare_read (by decide)).trans src88)) (put12 _ _)
  let m89 := advanceRegister c.base 88 m88 .x12 ((word (name c.q).length) + 0#64)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x12 ((word (name c.q).length) + 0#64) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have src89 : m89.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex89 := Observed.RISCV64.execute_addi (prepared c.base 89 m89) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src89)) (put10 _ _)
  let m90 := advanceRegister c.base 89 m89 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have ptr90 : m90.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have val90 : m90.regs.get? .x11 = some (((c.q.id <<< (3 : Nat)) ||| 0#64)) := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  let m91 := storeAdvanced p c.base 90 m90 (c.frame+144) (((c.q.id <<< (3 : Nat)) ||| 0#64))
  have ok90 : c.writable (c.frame+144) := .inl ⟨144,by decide,by decide,rfl⟩
  obtain ⟨h90,l91⟩ := l90.store (j:=91) (word:=((c.q.id <<< (3 : Nat)) ||| 0#64)) (ptr:=c.frame) (a:=c.frame+144) e
    (.Regidx 11) (.Regidx 2) 144 rfl ok90 (alignWrite e ok90) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr90))
    (reg11 _ _ ((prepare_read (by decide)).trans val90)) rfl
  have r90 : Recorded c (event c.base 90 (some (c.frame+144,8))) m90 m91 := by
    apply h90.recorded
    change event c.base 90 ((m90.regs.get? .x2).map (fun y => (y + (144#64),8))) = _
    rw [ptr90]; rfl
  have prior90 : Delta p c.rest t m90 := (Delta.refl p c.rest t).same rfl
  have delta90 : Delta p c.rest t m91 :=
    (Delta.set e prior90 ok90 (tailWord c 144 (by decide) (by decide)) (((c.q.id <<< (3 : Nat)) ||| 0#64))).same rfl
  have ptr91 : m91.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have val91 : m91.regs.get? .x12 = some (((word (name c.q).length) + 0#64)) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  let m92 := storeAdvanced p c.base 91 m91 (c.frame+152) (((word (name c.q).length) + 0#64))
  have ok91 : c.writable (c.frame+152) := .inl ⟨152,by decide,by decide,rfl⟩
  obtain ⟨h91,l92⟩ := l91.store (j:=92) (word:=((word (name c.q).length) + 0#64)) (ptr:=c.frame) (a:=c.frame+152) e
    (.Regidx 12) (.Regidx 2) 152 rfl ok91 (alignWrite e ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr91))
    (reg12 _ _ ((prepare_read (by decide)).trans val91)) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+152,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map (fun y => (y + (152#64),8))) = _
    rw [ptr91]; rfl
  have prior91 : Delta p c.rest t m91 := delta90.same rfl
  have delta91 : Delta p c.rest t m92 :=
    (Delta.set e prior91 ok91 (tailWord c 152 (by decide) (by decide)) (((word (name c.q).length) + 0#64))).same rfl
  have ptr92 : m92.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have val92 : m92.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  let m93 := storeAdvanced p c.base 92 m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))
  have ok92 : c.writable (c.frame+208) := .inl ⟨208,by decide,by decide,rfl⟩
  obtain ⟨h92,l93⟩ := l92.store (j:=93) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+208) e
    (.Regidx 10) (.Regidx 2) 208 rfl ok92 (alignWrite e ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr92))
    (reg10 _ _ ((prepare_read (by decide)).trans val92)) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+208,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map (fun y => (y + (208#64),8))) = _
    rw [ptr92]; rfl
  have prior92 : Delta p c.rest t m92 := delta91.same rfl
  have delta92 : Delta p c.rest t m93 :=
    (Delta.set e prior92 ok92 (tailWord c 208 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src93 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex93 := Observed.RISCV64.execute_addi (prepared c.base 93 m93) _ (.Regidx 2) (.Regidx 10) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src93)) (put10 _ _)
  let m94 := advanceRegister c.base 93 m93 .x10 (c.frame + 144#64)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x10 (c.frame + 144#64) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have src94 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex94 := Observed.RISCV64.execute_addi (prepared c.base 94 m94) _ (.Regidx 2) (.Regidx 11) 160 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src94)) (put11 _ _)
  let m95 := advanceRegister c.base 94 m94 .x11 (c.frame + 160#64)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x11 (c.frame + 160#64) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  let m96 := enterD95 c.base m95
  obtain ⟨h95,st⟩ := transferD95 e l95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [52, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]) m96 :=
    r52 (r86 (r87 (r88 (r89 (r90 (r91 (r92 (r93 (r94 (r95 (.done _)))))))))))
  have regs : registers c m96 (Edge.dst c.q ⟨.openCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_  ,?_,?_⟩
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,resetHeader,closeHeader,side,dataHeader] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Edge.dst,resetHeader,closeHeader,side,dataHeader] <;> rfl
  have args : Args (c.instanceAt ⟨.openCall,g⟩ (Job.header (opening c.q g))) m96 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD95 c.base m95).regs.get? .x1 = some (c.base+384)
      rw [enterD95,read_put_other _ _ _ _ (by decide),read_put,linkD95]
    · change m96.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m96.regs.get? .x10 = some (c.frame+144)
      simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m96.regs.get? .x11 = some (c.frame+144+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m52,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,enterD95_other,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro pos t he; cases he
  have back144 : loadWord p m96 (c.frame+144) = ((c.q.id <<< (3 : Nat)) ||| 0#64) := by
    erw [sameRead p (show m96.mem = (storeWord p m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok92 144 208 (by decide) (by decide) rfl]
    erw [sameRead p (show m92.mem = (storeWord p m91 (c.frame+152) (((word (name c.q).length) + 0#64))).mem from rfl),stackAfter e _ _ ok91 144 152 (by decide) (by decide) rfl]
    rw [sameRead p (show m91.mem = (storeWord p m90 (c.frame+144) (((c.q.id <<< (3 : Nat)) ||| 0#64))).mem from rfl)]
    exact latest e m90 ok90 (((c.q.id <<< (3 : Nat)) ||| 0#64))
  have back152 : loadWord p m96 (c.frame+152) = ((word (name c.q).length) + 0#64) := by
    erw [sameRead p (show m96.mem = (storeWord p m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok92 152 208 (by decide) (by decide) rfl]
    rw [sameRead p (show m92.mem = (storeWord p m91 (c.frame+152) (((word (name c.q).length) + 0#64))).mem from rfl)]
    exact latest e m91 ok91 (((word (name c.q).length) + 0#64))
  have back208 : loadWord p m96 (c.frame+208) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m96.mem = (storeWord p m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m92 ok92 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.openCall,g⟩ (Job.header (opening c.q g))) (loadWord p m96) c.buffers.args := by
    simp at back144 back152
    simp [packed,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,reset,closing,opening,writing,
      resetHeader,closeHeader,openHeader,key,side,back144,back152]
  have frameOut : Frame c p s m96 := f.more e st (delta92.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.openCall,g⟩) m96 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((agree.localStore (localWord e 144 (by decide) (by decide)) (((c.q.id <<< (3 : Nat)) ||| 0#64))).localStore (localWord e 152 (by decide) (by decide)) (((word (name c.q).length) + 0#64))).localStore (localWord e 208 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (opening c.q g)) = .header r → loadWord p m96 (c.buffers.args+64) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back208
  have namesY : named c p m96 := by
    intro i hi
    have bound : i < 20 := Nat.lt_of_lt_of_le hi (digitsBound c.q.id 20)
    erw [byteEq (p:=p) (show m96.mem = (storeWord p m92 (c.frame+208) (c.buffers.pos c.q g + 0#64)).mem from rfl),
      keepDigit e m92 _ 208 i (by decide) (by decide) bound ok92]
    erw [byteEq (p:=p) (show m92.mem = (storeWord p m91 (c.frame+152) (word (name c.q).length + 0#64)).mem from rfl),
      keepDigit e m91 _ 152 i (by decide) (by decide) bound ok91]
    erw [byteEq (p:=p) (show m91.mem = (storeWord p m90 (c.frame+144) ((c.q.id <<< (3 : Nat)) ||| (0#64))).mem from rfl),
      keepDigit e m90 _ 144 i (by decide) (by decide) bound ok90]
    exact names i hi
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (opening c.q g))) rfl frameOut regs args pack pos (fun _ => namesY) same
  exact ⟨u,⟨m96,(first.append loop).append seg,call⟩,next⟩

end Libp2p.MplexEmit.RISCV64
