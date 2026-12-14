import Proofs.QAckedARM64Update

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader.ARM64 (sp_alignment)
open QStreamOf.ARM64 (write)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

private theorem pair_effect (base : Val) (t : State) (off : Val) (a b : Reg)
    (align : t.spAligned = true)
    (r0 : t.mem.canRead (t.sp + off) 8 = true)
    (r1 : t.mem.canRead (t.sp + off + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) t =
      ((t.writeReg64 a (t.mem.read64 (t.sp + off))).writeReg64 b
        (t.mem.read64 (t.sp + off + 8))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
    checkRegSPAligned, AddrMode.baseReg, align, r0, r1, Memory.readSized, State.writeReg]

private theorem frame_effect (base : Val) (t : State) (align : t.spAligned = true)
    (r0 : t.mem.canRead t.sp 8 = true) (r1 : t.mem.canRead (t.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[30]! t =
      (((t.writeReg64 .sp (t.sp + 112)).writeReg64 .x29 (t.mem.read64 t.sp)).writeReg64 .lr
        (t.mem.read64 (t.sp + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, r0, r1, Memory.readSized,
    State.writeReg]

def restoreTrace (base : Val) (s : State) : List Access :=
  [(site base 24, []), (site base 25, pair s 10 11 false),
   (site base 26, pair s 8 9 false), (site base 27, pair s 6 7 false),
   (site base 28, pair s 4 5 false), (site base 29, pair s 2 3 false),
   (site base 30, pair s 0 1 false), (site base 31, [])]

omit placement in
theorem finish_trace (base : Val) (s : State) (q : QStreamOf.Lookup) :
    finishTrace base s q = updateTrace base s q ++ restoreTrace base s := by
  simp only [finishTrace, updateTrace, restoreTrace, List.append_assoc]

omit placement in
private theorem restore_grant {t : State} {ins : Instr}
    (noOther : (observed t ins).2 = [(p, 8, false), (q, 8, false)])
    (r0 : t.mem.canRead p 8 = true) (r1 : t.mem.canRead q 8 = true)
    (shape : ∃ a b addr, ins = .ldp .W64 false a b addr)
    (aligned : t.spAligned = true) : granted t ins := by
  refine ⟨?_, ?_⟩
  · intro a n w seen
    rw [noOther] at seen
    simp at seen
    rcases seen with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact r0
    · exact r1
  · obtain ⟨a, b, addr, rfl⟩ := shape
    exact fun _ => aligned

private def z (base : Val) (t : State) : State :=
  (write t .x0 0).setPC (site base 25)

private def restore (base : Val) (s t : State) (i : Nat) (r r' : BitVec 5) : State :=
  ((t.writeReg64 (.gpr r) (s.readReg64 (.gpr r))).writeReg64 (.gpr r')
    (s.readReg64 (.gpr r'))).setPC (site base (i + 1))

private def u26 (base : Val) (s t : State) := restore base s (z base t) 25 27 28
private def u27 (base : Val) (s t : State) := restore base s (u26 base s t) 26 25 26
private def u28 (base : Val) (s t : State) := restore base s (u27 base s t) 27 23 24
private def u29 (base : Val) (s t : State) := restore base s (u28 base s t) 28 21 22
private def u30 (base : Val) (s t : State) := restore base s (u29 base s t) 29 19 20

private def u31 (base : Val) (s t : State) :=
  ((((u30 base s t).writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 31)

def completed (base : Val) (s t : State) := (u31 base s t).setPC (s.readReg64 .lr)

theorem restore_steps {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (post : ReadyToRestore base s t q) :
    Retires base (restoreTrace base s) t (completed base s t) := by
  have running := post.status.trans entry.running
  have image : HasImage base t.mem := post.mem.symm ▸ reference_loaded entry
  have read (i : Fin 14) : t.mem.canRead (slot s i) 8 = true :=
    post.mem.symm ▸ reference_canRead entry i
  have values (i : Fin 14) (bound : i.val < 12) : t.mem.read64 (slot s i) = saved s i :=
    post.mem.symm ▸ reference_restores entry i bound
  have fits := entry.hasFrame
  have alignment := entry.stackAligned
  have align : t.spAligned = true :=
    (sp_alignment _).mpr (by rw [post.sp, frame_nat s fits]; omega)
  have step24 : Retires base [(site base 24, [])] t (z base t) := by
    apply one 24 running post.pc image
    · change granted t (.moveWide .W64 .MOVZ .x0 0 0)
      simp [granted, observed]
    · change (t.writeReg64 .x0 0).setPC (t.pc + 4#64) = _
      rw [post.pc, pc_next]
      rfl
    · change (t.pc, []) = _
      rw [post.pc]
  have step25 : Retires base [(site base 25, pair s 10 11 false)]
      (z base t) (u26 base s t) := by
    let p := z base t
    have addr0 : p.sp + 80#64 = slot s 10 := by
      change t.sp + 80#64 = _
      rw [post.sp]
      rfl
    have addr1 : p.sp + 80#64 + 8#64 = slot s 11 := by
      rw [BitVec.add_assoc]
      change p.sp + 88#64 = _
      change t.sp + 88#64 = _
      rw [post.sp]
      rfl
    have observations : observed p instructions[25]! = (site base 25, pair s 10 11 false) := by
      change (site base 25, [(p.sp + 80#64, 8, false), (p.sp + 80#64 + 8#64, 8, false)]) = _
      rw [addr1, addr0]
      rfl
    apply one 25 (s := p) running rfl image
    · refine restore_grant (congrArg Prod.snd observations) (read 10) (read 11) ?_ align
      exact ⟨.gpr 27, .gpr 28, .Offset .sp 80, rfl⟩
    · have permission0 : p.mem.canRead (p.sp + 80#64) 8 = true := by rw [addr0]; exact read 10
      have permission1 : p.mem.canRead (p.sp + 80#64 + 8#64) 8 = true := by rw [addr1]; exact read 11
      refine (pair_effect base p 80 (.gpr 27) (.gpr 28) align permission0 permission1).trans ?_
      change ((p.writeReg64 (.gpr 27) (t.mem.read64 (p.sp + 80#64))).writeReg64 (.gpr 28)
        (t.mem.read64 (p.sp + 80#64 + 8#64))).setPC (site base 25 + 4#64) = _
      rw [addr1, addr0, values 10 (by decide), values 11 (by decide), pc_next]
      rfl
    · exact observations
  have step26 : Retires base [(site base 26, pair s 8 9 false)]
      (u26 base s t) (u27 base s t) := by
    let p := u26 base s t
    have addr0 : p.sp + 64#64 = slot s 8 := by
      change t.sp + 64#64 = _
      rw [post.sp]
      rfl
    have addr1 : p.sp + 64#64 + 8#64 = slot s 9 := by
      rw [BitVec.add_assoc]
      change p.sp + 72#64 = _
      change t.sp + 72#64 = _
      rw [post.sp]
      rfl
    have observations : observed p instructions[26]! = (site base 26, pair s 8 9 false) := by
      change (site base 26, [(p.sp + 64#64, 8, false), (p.sp + 64#64 + 8#64, 8, false)]) = _
      rw [addr1, addr0]
      rfl
    apply one 26 (s := p) running rfl image
    · refine restore_grant (congrArg Prod.snd observations) (read 8) (read 9) ?_ align
      exact ⟨.gpr 25, .gpr 26, .Offset .sp 64, rfl⟩
    · have permission0 : p.mem.canRead (p.sp + 64#64) 8 = true := by rw [addr0]; exact read 8
      have permission1 : p.mem.canRead (p.sp + 64#64 + 8#64) 8 = true := by rw [addr1]; exact read 9
      refine (pair_effect base p 64 (.gpr 25) (.gpr 26) align permission0 permission1).trans ?_
      change ((p.writeReg64 (.gpr 25) (t.mem.read64 (p.sp + 64#64))).writeReg64 (.gpr 26)
        (t.mem.read64 (p.sp + 64#64 + 8#64))).setPC (site base 26 + 4#64) = _
      rw [addr1, addr0, values 8 (by decide), values 9 (by decide), pc_next]
      rfl
    · exact observations
  have step27 : Retires base [(site base 27, pair s 6 7 false)]
      (u27 base s t) (u28 base s t) := by
    let p := u27 base s t
    have addr0 : p.sp + 48#64 = slot s 6 := by
      change t.sp + 48#64 = _
      rw [post.sp]
      rfl
    have addr1 : p.sp + 48#64 + 8#64 = slot s 7 := by
      rw [BitVec.add_assoc]
      change p.sp + 56#64 = _
      change t.sp + 56#64 = _
      rw [post.sp]
      rfl
    have observations : observed p instructions[27]! = (site base 27, pair s 6 7 false) := by
      change (site base 27, [(p.sp + 48#64, 8, false), (p.sp + 48#64 + 8#64, 8, false)]) = _
      rw [addr1, addr0]
      rfl
    apply one 27 (s := p) running rfl image
    · refine restore_grant (congrArg Prod.snd observations) (read 6) (read 7) ?_ align
      exact ⟨.gpr 23, .gpr 24, .Offset .sp 48, rfl⟩
    · have permission0 : p.mem.canRead (p.sp + 48#64) 8 = true := by rw [addr0]; exact read 6
      have permission1 : p.mem.canRead (p.sp + 48#64 + 8#64) 8 = true := by rw [addr1]; exact read 7
      refine (pair_effect base p 48 (.gpr 23) (.gpr 24) align permission0 permission1).trans ?_
      change ((p.writeReg64 (.gpr 23) (t.mem.read64 (p.sp + 48#64))).writeReg64 (.gpr 24)
        (t.mem.read64 (p.sp + 48#64 + 8#64))).setPC (site base 27 + 4#64) = _
      rw [addr1, addr0, values 6 (by decide), values 7 (by decide), pc_next]
      rfl
    · exact observations
  have step28 : Retires base [(site base 28, pair s 4 5 false)]
      (u28 base s t) (u29 base s t) := by
    let p := u28 base s t
    have addr0 : p.sp + 32#64 = slot s 4 := by
      change t.sp + 32#64 = _
      rw [post.sp]
      rfl
    have addr1 : p.sp + 32#64 + 8#64 = slot s 5 := by
      rw [BitVec.add_assoc]
      change p.sp + 40#64 = _
      change t.sp + 40#64 = _
      rw [post.sp]
      rfl
    have observations : observed p instructions[28]! = (site base 28, pair s 4 5 false) := by
      change (site base 28, [(p.sp + 32#64, 8, false), (p.sp + 32#64 + 8#64, 8, false)]) = _
      rw [addr1, addr0]
      rfl
    apply one 28 (s := p) running rfl image
    · refine restore_grant (congrArg Prod.snd observations) (read 4) (read 5) ?_ align
      exact ⟨.gpr 21, .gpr 22, .Offset .sp 32, rfl⟩
    · have permission0 : p.mem.canRead (p.sp + 32#64) 8 = true := by rw [addr0]; exact read 4
      have permission1 : p.mem.canRead (p.sp + 32#64 + 8#64) 8 = true := by rw [addr1]; exact read 5
      refine (pair_effect base p 32 (.gpr 21) (.gpr 22) align permission0 permission1).trans ?_
      change ((p.writeReg64 (.gpr 21) (t.mem.read64 (p.sp + 32#64))).writeReg64 (.gpr 22)
        (t.mem.read64 (p.sp + 32#64 + 8#64))).setPC (site base 28 + 4#64) = _
      rw [addr1, addr0, values 4 (by decide), values 5 (by decide), pc_next]
      rfl
    · exact observations
  have step29 : Retires base [(site base 29, pair s 2 3 false)]
      (u29 base s t) (u30 base s t) := by
    let p := u29 base s t
    have addr0 : p.sp + 16#64 = slot s 2 := by
      change t.sp + 16#64 = _
      rw [post.sp]
      rfl
    have addr1 : p.sp + 16#64 + 8#64 = slot s 3 := by
      rw [BitVec.add_assoc]
      change p.sp + 24#64 = _
      change t.sp + 24#64 = _
      rw [post.sp]
      rfl
    have observations : observed p instructions[29]! = (site base 29, pair s 2 3 false) := by
      change (site base 29, [(p.sp + 16#64, 8, false), (p.sp + 16#64 + 8#64, 8, false)]) = _
      rw [addr1, addr0]
      rfl
    apply one 29 (s := p) running rfl image
    · refine restore_grant (congrArg Prod.snd observations) (read 2) (read 3) ?_ align
      exact ⟨.gpr 19, .gpr 20, .Offset .sp 16, rfl⟩
    · have permission0 : p.mem.canRead (p.sp + 16#64) 8 = true := by rw [addr0]; exact read 2
      have permission1 : p.mem.canRead (p.sp + 16#64 + 8#64) 8 = true := by rw [addr1]; exact read 3
      refine (pair_effect base p 16 (.gpr 19) (.gpr 20) align permission0 permission1).trans ?_
      change ((p.writeReg64 (.gpr 19) (t.mem.read64 (p.sp + 16#64))).writeReg64 (.gpr 20)
        (t.mem.read64 (p.sp + 16#64 + 8#64))).setPC (site base 29 + 4#64) = _
      rw [addr1, addr0, values 2 (by decide), values 3 (by decide), pc_next]
      rfl
    · exact observations
  have step30 : Retires base [(site base 30, pair s 0 1 false)] (u30 base s t) (u31 base s t) := by
    let p := u30 base s t
    have addr0 : p.sp = slot s 0 := by
      change t.sp = _
      rw [post.sp]
      simp [slot]
    have addr1 : p.sp + 8#64 = slot s 1 := by
      change t.sp + 8#64 = _
      rw [post.sp]
      rfl
    have observations : observed p instructions[30]! = (site base 30, pair s 0 1 false) := by
      change (site base 30, [(p.sp, 8, false), (p.sp + 8#64, 8, false)]) = _
      rw [addr1, addr0]
      rfl
    apply one 30 (s := p) running rfl image
    · refine restore_grant (congrArg Prod.snd observations) (read 0) (read 1) ?_ align
      exact ⟨.x29, .lr, .PostIndex .sp 112, rfl⟩
    · have permission0 : p.mem.canRead p.sp 8 = true := by rw [addr0]; exact read 0
      have permission1 : p.mem.canRead (p.sp + 8#64) 8 = true := by rw [addr1]; exact read 1
      change (program base).evalInst instructions[30]! p = _
      rw [frame_effect base p align permission0 permission1]
      change (((p.writeReg64 .sp (p.sp + 112#64)).writeReg64 .x29 (t.mem.read64 p.sp)).writeReg64
        .lr (t.mem.read64 (p.sp + 8#64))).setPC (site base 30 + 4#64) = _
      have finish : p.sp + 112#64 = s.sp := by
        change t.sp + 112#64 = _
        rw [post.sp, frame, BitVec.sub_add_cancel]
      rw [finish, addr1, addr0, values 0 (by decide), values 1 (by decide), pc_next]
      rfl
    · exact observations
  have step31 : Retires base [(site base 31, [])] (u31 base s t) (completed base s t) := by
    let p := u31 base s t
    apply one 31 (s := p) running rfl image
    · change granted p (.ret .lr)
      simp [granted, observed]
    · change p.setPC (p.readReg64 .lr) = _
      have link : p.readReg64 .lr = s.readReg64 .lr := by
        simp [p, u31, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
      rw [link]
      rfl
    · rfl
  exact step24.append (step25.append (step26.append (step27.append (step28.append
    (step29.append (step30.append step31))))))


theorem completed_abi {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (post : ReadyToRestore base s t q) :
    ∀ i : BitVec 5, 18 ≤ i.toNat → (completed base s t).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  intro i keep
  have cases : i.toNat = 18 ∨ i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨ i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨ i.toNat = 29 ∨ i.toNat = 30 ∨ i.toNat = 31 := by
    have high := i.isLt
    omega
  have same (n : BitVec 5) (nat : i.toNat = n.toNat) : i = n := BitVec.eq_of_toNat_eq nat
  rcases cases with h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31
  · rw [same 18 h18]
    change t.readReg64 (.gpr 18) = _
    exact (post.fixed 18 (by decide)).trans rfl
  · rw [same 19 h19]
    rfl
  · rw [same 20 h20]
    rfl
  · rw [same 21 h21]
    rfl
  · rw [same 22 h22]
    rfl
  · rw [same 23 h23]
    rfl
  · rw [same 24 h24]
    rfl
  · rw [same 25 h25]
    rfl
  · rw [same 26 h26]
    rfl
  · rw [same 27 h27]
    rfl
  · rw [same 28 h28]
    rfl
  · rw [same 29 h29]
    rfl
  · rw [same 30 h30]
    rfl
  · rw [same 31 h31]
    rfl

theorem completed_ambient {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (post : ReadyToRestore base s t q) :
    VarintLength.ARM64.ambient (completed base s t) = VarintLength.ARM64.ambient s := by
  have same := post.ambient
  let overwrite (u : State) := { u with sp := s.sp }
  have restored := congrArg overwrite same
  have left : VarintLength.ARM64.ambient (completed base s t) =
      overwrite (VarintLength.ARM64.ambient t) := by
    cases t
    rfl
  have right : overwrite (VarintLength.ARM64.ambient { s with sp := frame s }) =
      VarintLength.ARM64.ambient s := by rfl
  exact left.trans (restored.trans right)

theorem serial {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    ∃ f, Retires base (fullTrace base s q) s f ∧
      f.mem = referenceMemory s q ∧ f.readReg64 .x0 = 0 ∧
      f.pc = s.readReg64 .lr ∧ f.sp = s.sp ∧ f.status = s.status ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      f.trace = s.trace ∧ VarintLength.ARM64.ambient f = VarintLength.ARM64.ambient s := by
  obtain ⟨afterCall, call, exited⟩ := call_steps e
  have update := update_steps e exited
  have post := update_post exited
  have restore := restore_steps e post
  have execution := call.append (update.append restore)
  rw [← finish_trace base s q, List.append_assoc] at execution
  change Retires base (fullTrace base s q) s _ at execution
  have ambient := completed_ambient post
  have trace := congrArg State.trace ambient
  exact ⟨_, execution, post.mem, rfl, rfl, rfl, post.status,
    completed_abi post, trace, ambient⟩

end Libp2p.QAcked.ARM64
