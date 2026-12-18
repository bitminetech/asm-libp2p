import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Words
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem removeState (a b : Word) : a + b - a = b := by bv_omega

theorem step_writeCallN (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) (limit88 : ¬(available c.q g h ≤ g.room - 40)) :
    Progress c p s ⟨.writeCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l84 : Live c p s t 84 := f.live e pc
  let m84 := t
  have queue : g.queue = h::xs := ok.1
  have cond : ¬g.room ≤ 40 := ok.2
  have exreg : t.regs.get? .x23 = some (available c.q g h) := ext
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have ptr84 : m84.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ok84 : c.readable (c.frame+112) 8 := ⟨rfl,.inl (.inl ⟨112,by decide,by decide,rfl⟩)⟩
  have read84 : loadWord p m84 (c.frame+112) = g.room := by
    rw [sameRead p (show m84.mem = t.mem from rfl)]
    exact ans
  let m85 := advanceRegister c.base 84 m84 .x10 (g.room)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.frame) (a:=c.frame+112) (word:=g.room) e
    (.Regidx 2) (.Regidx 10) 112 .x10 id rfl ok84 (alignRead e ok84) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr84))
    read84 put10 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.frame+112,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr84]; rfl
  have ex85 := Observed.RISCV64.execute_addi (prepared c.base 85 m85) _ (.Regidx 0) (.Regidx 5) 40 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 85 m85) = .ok 0#64 _ from rfl) (put5 _ _)
  let m86 := advanceRegister c.base 85 m85 .x5 (40#64)
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x5 (40#64) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have lhs86 : m86.regs.get? .x5 = some ((40#64)) := by
    simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have rhs86 : m86.regs.get? .x10 = some ((g.room)) := by
    simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have br86 := branch86 e l86 lhs86 rhs86
  dsimp only at br86
  have test86 : ¬(((g.room)).toNat ≤ ((40#64)).toNat) := cond
  erw [if_neg test86] at br86
  let m87 := proceed c.base 86 m86
  obtain ⟨h86,l87⟩ := l86.fall (j:=87) e rfl br86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
  have lhs87 : m87.regs.get? .x10 = some ((g.room)) := by
    simp (disch := decide) only [m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have rhs87 : m87.regs.get? .x5 = some ((40#64)) := by
    simp (disch := decide) only [m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex87 := Observed.RISCV64.execute_sub (prepared c.base 87 m87) _ (.Regidx 5) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs87)) (reg5 _ _ ((prepare_read (by decide)).trans rhs87)) (put10 _ _)
  let m88 := advanceRegister c.base 87 m87 .x10 ((g.room) - (40#64))
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x10 ((g.room) - (40#64)) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have lhs88 : m88.regs.get? .x10 = some (((g.room) - (40#64))) := by
    simp (disch := decide) only [m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have rhs88 : m88.regs.get? .x23 = some ((available c.q g h)) := by
    simp (disch := decide) only [m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have br88 := branch88 e l88 lhs88 rhs88
  dsimp only at br88
  have test88 : ¬(((available c.q g h)).toNat ≤ (((g.room) - (40#64))).toNat) := limit88
  erw [if_neg test88] at br88
  let m89 := proceed c.base 88 m88
  obtain ⟨h88,l89⟩ := l88.fall (j:=89) e rfl br88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have src89 : m89.regs.get? .x10 = some (((g.room) - (40#64))) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex89 := Observed.RISCV64.execute_addi (prepared c.base 89 m89) _ (.Regidx 10) (.Regidx 23) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src89)) (put23 _ _)
  let m90 := advanceRegister c.base 89 m89 .x23 (((g.room) - (40#64)) + 0#64)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x23 (((g.room) - (40#64)) + 0#64) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have src90 : m90.regs.get? .x23 = some ((((g.room) - (40#64)) + 0#64)) := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex90 := Observed.RISCV64.execute_addi (prepared c.base 90 m90) _ (.Regidx 23) (.Regidx 11) 39 _
    (reg23 _ _ ((prepare_read (by decide)).trans src90)) (put11 _ _)
  let m91 := advanceRegister c.base 90 m90 .x11 ((((g.room) - (40#64)) + 0#64) + 39#64)
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x11 ((((g.room) - (40#64)) + 0#64) + 39#64) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have src91 : m91.regs.get? .x11 = some (((((g.room) - (40#64)) + 0#64) + 39#64)) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex91 := ShellSize.RISCV64.execute_andi (prepared c.base 91 m91) _ (.Regidx 11) (.Regidx 11) 4088 _
    (reg11 _ _ ((prepare_read (by decide)).trans src91)) (put11 _ _)
  let m92 := advanceRegister c.base 91 m91 .x11 (((((g.room) - (40#64)) + 0#64) + 39#64) &&& 18446744073709551608#64)
  obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x11 (((((g.room) - (40#64)) + 0#64) + 39#64) &&& 18446744073709551608#64) rfl (by decide) rfl ex91
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  have ex92 := Observed.RISCV64.execute_addi (prepared c.base 92 m92) _ (.Regidx 0) (.Regidx 10) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 92 m92) = .ok 0#64 _ from rfl) (put10 _ _)
  let m93 := advanceRegister c.base 92 m92 .x10 (4#64)
  obtain ⟨h92,l93⟩ := l92.writeReg (j:=93) e .x10 (4#64) rfl (by decide) rfl ex92
  have r92 : Recorded c (event c.base 92) m92 m93 := h92.recorded rfl
  have ptr93 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val93 : m93.regs.get? .x10 = some (4) := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  let m94 := storeAdvanced p c.base 93 m93 (c.frame+112) (4)
  have ok93 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h93,l94⟩ := l93.store (j:=94) (word:=4) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 10) (.Regidx 2) 112 rfl ok93 (alignWrite e ok93) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr93))
    (reg10 _ _ ((prepare_read (by decide)).trans val93)) rfl
  have r93 : Recorded c (event c.base 93 (some (c.frame+112,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr93]; rfl
  have prior93 : Delta p c.rest t m93 := (Delta.refl p c.rest t).same rfl
  have delta93 : Delta p c.rest t m94 :=
    (Delta.set e prior93 ok93 (tailWord c 112 (by decide) (by decide)) (4)).same rfl
  have ptr94 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val94 : m94.regs.get? .x11 = some ((amount c.q g h+39) &&& (-8)) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,limit88] <;> rfl
  let m95 := storeAdvanced p c.base 94 m94 (c.frame+120) ((amount c.q g h+39) &&& (-8))
  have ok94 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h94,l95⟩ := l94.store (j:=95) (word:=(amount c.q g h+39) &&& (-8)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 11) (.Regidx 2) 120 rfl ok94 (alignWrite e ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr94))
    (reg11 _ _ ((prepare_read (by decide)).trans val94)) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+120,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr94]; rfl
  have prior94 : Delta p c.rest t m94 := delta93.same rfl
  have delta94 : Delta p c.rest t m95 :=
    (Delta.set e prior94 ok94 (tailWord c 120 (by decide) (by decide)) ((amount c.q g h+39) &&& (-8))).same rfl
  have ptr95 : m95.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ok95 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read95 : loadWord p m95 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m95.mem = m95.mem from rfl)]
    erw [sameRead p (show m95.mem = (storeWord p m94 (c.frame+120) ((amount c.q g h+39) &&& (-8))).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+120) from ⟨120,by decide,by decide,rfl⟩)]
    erw [sameRead p (show m94.mem = (storeWord p m93 (c.frame+112) (4)).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+112) from ⟨112,by decide,by decide,rfl⟩)]
    rw [sameRead p (show m93.mem = t.mem from rfl)]
    exact md.offset
  let m96 := advanceRegister c.base 95 m95 .x10 (word c.q.events)
  obtain ⟨h95,l96⟩ := l95.load (j:=96) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok95 (alignRead e ok95) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr95))
    read95 put10 rfl (by decide) rfl
  have r95 : Recorded c (event c.base 95 (some (c.state+1504,8))) m95 m96 := by
    apply h95.recorded
    change event c.base 95 ((m95.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr95]; rfl
  have lhs96 : m96.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have rhs96 : m96.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex96 := Observed.RISCV64.execute_add (prepared c.base 96 m96) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs96)) (reg10 _ _ ((prepare_read (by decide)).trans rhs96)) (put10 _ _)
  let m97 := advanceRegister c.base 96 m96 .x10 (c.state + (word c.q.events))
  obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex96
  have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
  have src97 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex97 := Observed.RISCV64.execute_addi (prepared c.base 97 m97) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src97)) (put11 _ _)
  let m98 := advanceRegister c.base 97 m97 .x11 (c.frame + 112#64)
  obtain ⟨h97,l98⟩ := l97.writeReg (j:=98) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex97
  have r97 : Recorded c (event c.base 97) m97 m98 := h97.recorded rfl
  have src98 : m98.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex98 := Observed.RISCV64.execute_addi (prepared c.base 98 m98) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src98)) (put12 _ _)
  let m99 := advanceRegister c.base 98 m98 .x12 (c.frame + 128#64)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  let m100 := enterD99 c.base m99
  obtain ⟨h99,st⟩ := transferD99 e l99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.writeCall h xs,g⟩) m100 := by
    simp only [traceAt,code,limit88,if_true,if_false,List.nil_append,List.cons_append,List.map_cons,List.map_nil]
    exact
    r84 (r85 (r86 (r87 (r88 (r89 (r90 (r91 (r92 (r93 (r94 (r95 (r96 (r97 (r98 (r99 (.done _))))))))))))))))
  have regs : registers c m100 (Edge.dst c.q ⟨.writeCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg,amount,least,if_true,if_false,limit88,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.reserve (writing c.q g h))) m100 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD99 c.base m99).regs.get? .x1 = some (c.base+400)
      rw [enterD99,read_put_other _ _ _ _ (by decide),read_put,linkD99]
    · change m100.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
    · change m100.regs.get? .x10 = some (c.state+word c.q.events)
      simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
    · change m100.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
    · intro a ha
      have hdest : some (c.frame+128) = some a := by simpa [third,Invocation.third,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,Addresses.body,Addresses.events,writing,QEvent.Reservation.offset,Cursor.pos,QRoom.headerBytes] using ha
      cases Option.some.inj hdest
      simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD99_other,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have readBack112 : loadWord p m100 (c.frame+112) = 4 := by
    erw [sameRead p (show m100.mem = (storeWord p m94 (c.frame+120) ((amount c.q g h+39) &&& (-8))).mem from rfl),stackAfter e _ _ ok94 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m94.mem = (storeWord p m93 (c.frame+112) (4)).mem from rfl)]
    exact latest e m93 ok93 (4)
  have readBack120 : loadWord p m100 (c.frame+120) = (amount c.q g h+39) &&& (-8) := by
    rw [sameRead p (show m100.mem = (storeWord p m94 (c.frame+120) ((amount c.q g h+39) &&& (-8))).mem from rfl)]
    exact latest e m94 ok94 ((amount c.q g h+39) &&& (-8))
  have pack : packed (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.reserve (writing c.q g h))) (loadWord p m100) (second (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.reserve (writing c.q g h)))) := by
    simpa [packed,Call.instanceAt,context,second,Call.buffers,BitVec.add_assoc,reset,opening,closing,take,writing] using (show loadWord p m100 (c.frame+112) = 4 ∧ loadWord p m100 (c.frame+120) = (amount c.q g h+39) &&& (-8) from ⟨readBack112,readBack120⟩)
  have frameOut : Frame c p s m100 := f.more e st (delta94.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.writeCall h xs,g⟩) m100 := by
    rw [modelCall c p s rs _ (Job.reserve (writing c.q g h)) ok rfl]
    exact Delta.same (P:=c.scratch) ((agree.localStore (localWord e 112 (by decide) (by decide)) (4)).localStore (localWord e 120 (by decide) (by decide)) ((amount c.q g h+39) &&& (-8))) rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.reserve (writing c.q g h))) rfl frameOut regs args pack same
  exact ⟨u,⟨m100,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
