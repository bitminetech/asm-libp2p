import Proofs.ShellPollSetX86_64Memory
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellPollEventsX86_64
import X86.Theorems

namespace Libp2p.ShellPollSet.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store return_step zero_reg32)

def replay (layout : Layout) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay layout (step (instructions layout)[i]! s) rest

inductive Ready (layout : Layout) (base socket events idx slot stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready layout base socket events idx slot stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets layout).length) (loaded : ImageLoaded layout base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets layout)[i])
      (event : observation s (instructions layout)[i]! = eventAt layout base socket events idx slot stack i)
      (ready : Ready layout base socket events idx slot stack (step (instructions layout)[i]! s) rest) :
      Ready layout base socket events idx slot stack s (i :: rest)

theorem Ready.retires {layout : Layout} {base socket events idx slot stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready layout base socket events idx slot stack s indices) : Runs layout base indices.length s (replay layout s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site layout base s i bound loaded pc) ih

theorem Ready.observed {layout : Layout} {base socket events idx slot stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready layout base socket events idx slot stack s indices) :
    Retires layout base (indices.map (eventAt layout base socket events idx slot stack)) s (replay layout s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions layout).length := by cases layout <;> exact bound
    have fetched := fetch_site layout base s i bound loaded pc
    simp only [getElem!_pos (instructions layout) i bound'] at fetched ih ⊢
    exact .next (.exec ⟨i, bound'⟩ running fetched) ih

set_option linter.unnecessarySimpa false in
@[simp] private theorem get_quad (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .q dst v).regs.get src = if src = dst then v else s.regs.get src := by
  by_cases h : src = dst
  · subst src
    simpa [Cpu.getReg] using
      Cpu.getReg_setReg_same s .q dst v
  · simpa [Cpu.getReg, h] using
      Cpu.getReg_setReg_ne s .q .q dst src v (Ne.symm h)

@[simp] private theorem setRip_ms (s : Cpu) (target : Val) : (s.setRip target).ms = s.ms := rfl
@[simp] private theorem setFlags_ms (s : Cpu) (f : Flags) : (s.setFlags f).ms = s.ms := rfl

theorem runs_deterministic {layout : Layout} {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs layout base n s left) (b : Runs layout base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix

def shifted (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rdx (s.regs.get .rdx <<< (4 : Nat))
           flags := Flags.shiftFlags .shl .q (s.regs.get .rdx) (s.regs.get .rdx <<< (4 : Nat)) 4
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

@[simp] theorem shift_index (s : Cpu) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩ s = shifted s := by
  rw [X86.step_shift_reg_nonzero .shl .q .rdx 4 (by exact running) (by decide)]
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount,
    Regs.get, Regs.set, mask]

@[simp] theorem shift_datum (s : Cpu) (r : GPR) :
    (shifted s).regs.get r = if r = .rdx then s.regs.get .rdx <<< (4 : Nat) else s.regs.get r := by
  cases r <;> rfl

@[simp] theorem shift_rip (s : Cpu) : (shifted s).rip = s.rip + 4 := rfl
@[simp] theorem shift_mem (s : Cpu) : (shifted s).mem = s.mem := rfl
@[simp] theorem shift_running (s : Cpu) : (shifted s).ms = s.ms := rfl

@[simp] theorem movSized_load (s : Cpu) (dst base : GPR) (size : Size) (len : Nat)
    (running : s.ms = none) :
    step ⟨.mov size (.reg dst) (.mem {base := some base}), len⟩ s =
      (s.setReg size dst (s.mem.readSize size (s.regs.get base))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

@[simp] theorem movSized_store (s : Cpu) (src base : GPR) (size : Size) (disp : Val) (len : Nat)
    (running : s.ms = none) :
    step ⟨.mov size (.mem {base := some base, disp}) (.reg src), len⟩ s =
      ({ s with mem := s.mem.writeSize size (s.regs.get base + disp) (s.getReg size src) }).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset]

@[simp] theorem mov_zero (s : Cpu) (base : GPR) (disp : Val) (len : Nat) (running : s.ms = none) :
    step ⟨.mov .w (.mem {base := some base, disp}) (.imm 0), len⟩ s =
      ({ s with mem := s.mem.writeSize .w (s.regs.get base + disp) 0 }).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Value.trunc]

@[simp] theorem lea_index (s : Cpu) (dest base idx : GPR) (scale : Scale) (len : Nat)
    (running : s.ms = none) :
    step ⟨.lea .q dest {base := some base, index := some idx, scale}, len⟩ s =
      (s.setReg .q dest (s.regs.get base + s.regs.get idx * scale.toVal)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Ea.offset]

@[simp] theorem mov_events (s : Cpu) (running : s.ms = none) :
    step ⟨.movx .zero .d .w .rsi (.mem {base := some .rsi}), 3⟩ s =
      (s.setReg .d .rsi (Value.zext .w (s.mem.readSize .w s.regs.rsi))).setRip (s.rip + 3) := by
  rw [X86.step_movx_memsrc .zero .d .w .rsi _ (by exact running) rfl]
  simp [Cpu.readMem, Ea.addr, Ea.offset, Regs.get]
  rfl

@[simp] private theorem reg_mem (s : Cpu) (sz : Size) (r : GPR) (v : Val) :
    (s.setReg sz r v).mem = s.mem := rfl
@[simp] private theorem reg_ms (s : Cpu) (sz : Size) (r : GPR) (v : Val) :
    (s.setReg sz r v).ms = s.ms := rfl
@[simp] private theorem rip_mem (s : Cpu) (target : Val) : (s.setRip target).mem = s.mem := rfl
@[simp] private theorem rip_regs (s : Cpu) (target : Val) : (s.setRip target).regs = s.regs := rfl
@[simp] private theorem rip_rip (s : Cpu) (target : Val) : (s.setRip target).rip = target := rfl
@[simp] private theorem flags_regs (s : Cpu) (f : Flags) : (s.setFlags f).regs = s.regs := rfl
@[simp] private theorem flags_mem (s : Cpu) (f : Flags) : (s.setFlags f).mem = s.mem := rfl
@[simp] private theorem undef_regs (s : Cpu) : s.undefBit.2.regs = s.regs := rfl
@[simp] private theorem undef_mem (s : Cpu) : s.undefBit.2.mem = s.mem := rfl
@[simp] private theorem undef_ms (s : Cpu) : s.undefBit.2.ms = s.ms := rfl

@[simp] private theorem get_dword (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .d dst v).regs.get src = if src = dst then Value.trunc .d v else s.regs.get src := by
  by_cases h : src = dst
  · subst src
    simp [Cpu.setReg, Value.writeView]
  · have stable := Cpu.getReg_setReg_ne s .d .q dst src v (Ne.symm h)
    simpa [Cpu.getReg, h] using stable

@[simp] private theorem posix_scale (v : Val) : v * 8 = v <<< (3 : Nat) :=
  BitVec.mul_twoPow_eq_shiftLeft v 3

@[simp] private theorem shift_after_load (s : Cpu) (v pc : Val) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩ ((s.setReg .q .rdx v).setRip pc) =
      shifted ((s.setReg .q .rdx v).setRip pc) := by
  exact shift_index _ running

def finalState (layout : Layout) (s : Cpu) : Cpu :=
  replay layout s (path layout)

def beforeReturn (layout : Layout) (s : Cpu) : Cpu :=
  replay layout s (path layout).dropLast

@[simp] theorem posix_lea_step (s : Cpu) (running : s.ms = none) :
    step (instructions .posix)[1]! s =
      (s.setReg .q .rcx (s.regs.get .rcx + (s.regs.get .rdx <<< (3 : Nat)))).setRip (s.rip + 4) := by
  simpa [instructions, sites, Scale.toVal, show ∀ v : Val, v * 8#64 = v <<< (3 : Nat) from posix_scale] using lea_index s .rcx .rcx .rdx .s8 4 running

@[simp] theorem windows_lea_step (s : Cpu) (running : s.ms = none) :
    step (instructions .windows)[2]! s =
      (s.setReg .q .rcx (s.regs.get .rcx + s.regs.get .rdx)).setRip (s.rip + 4) := by
  simpa [instructions, sites, Scale.toVal] using lea_index s .rcx .rcx .rdx .s1 4 running

private theorem small_after_reg (s : Cpu) (reg : GPR) (value : Val) :
    (s.setReg .d reg value).getReg .d reg = Value.zext .d value := by
  simp [Cpu.getReg, get_dword, Value.trunc, Value.zext, BitVec.and_assoc]

private theorem half_after_reg (s : Cpu) (reg : GPR) (value : Val) :
    (s.setReg .d reg (Value.zext .w value)).getReg .w reg = Value.zext .w value := by
  simp [Cpu.getReg, get_dword, Value.trunc, Value.zext, Size.mask, BitVec.and_assoc]

set_option linter.unusedSimpArgs false in
theorem index_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[0]! s =
      (s.setReg .q .rdx (indexWord s)).setRip (s.rip + 3) := by
  cases layout <;> simpa [instructions, sites, loadIndex, indexWord, Regs.get] using
    movSized_load s .rdx .rdx .q 3 live

theorem windows_shift_step (s : Cpu) (live : s.ms = none) :
    step (instructions .windows)[1]! s = shifted s := shift_index s live

theorem socket_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 3 else 2]! s =
      (s.setReg (socketSize layout) .rdi (s.mem.readSize (socketSize layout) s.regs.rdi)).setRip
        (s.rip + (if layout = ShellPollEvents.Layout.windows then 3 else 2)) := by
  cases layout
  · exact movSized_load s .rdi .rdi .d 2 live
  · exact movSized_load s .rdi .rdi .q 3 live

theorem store_socket_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 4 else 3]! s =
      ({ s with mem := (s.mem.writeSize (socketSize layout) s.regs.rcx
        (s.getReg (socketSize layout) .rdi)) }).setRip (s.rip + (if layout = ShellPollEvents.Layout.windows then 3 else 2)) := by
  cases layout
  · simpa [instructions, sites, loadIndex, Regs.get] using movSized_store s .rdi .rcx .d 0 2 live
  · simpa [instructions, sites, loadIndex, Regs.get] using movSized_store s .rdi .rcx .q 0 3 live

theorem events_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 5 else 4]! s =
      (s.setReg .d .rsi (eventsValue s)).setRip (s.rip + 3) := by
  cases layout <;> exact mov_events s live

theorem store_events_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 6 else 5]! s =
      ({ s with mem := (s.mem.writeSize .w (eventsAddress layout s.regs.rcx)
        (s.getReg .w .rsi)) }).setRip (s.rip + 4) := by
  cases layout
  · exact movSized_store s .rsi .rcx .w 4 4 live
  · exact movSized_store s .rsi .rcx .w 8 4 live

theorem store_revents_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 7 else 6]! s =
      ({ s with mem := s.mem.writeSize .w (reventsAddress layout s.regs.rcx) 0 }).setRip (s.rip + 6) := by
  cases layout
  · exact mov_zero s .rcx 6 6 live
  · exact mov_zero s .rcx 10 6 live

theorem status_step (layout : Layout) (s : Cpu) (live : s.ms = none) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 8 else 7]! s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2) := by
  cases layout <;> exact zero_reg32 _ _ _ live

theorem ret_step (layout : Layout) (s : Cpu) (live : s.ms = none)
    (ret : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 9 else 8]! s =
      (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
  cases layout <;> exact return_step _ live ret

private theorem advance_eq (s : Cpu) (o a b : Val) (h : s.rip = o + a) :
    s.rip + b = o + (a + b) := by rw [h, BitVec.add_assoc]

private theorem memory_stage_code {layout : Layout} {base : Val} {s : Cpu}
    (entry : Entry layout base s) :
    ImageLoaded layout base (socketMemory layout s) ∧
    ImageLoaded layout base (eventMemory layout s) ∧
    ImageLoaded layout base (referenceMemory layout s) := by
  exact ⟨agrees_loaded entry.loaded (fun a hit => outside_socketMemory _ _ _ (apart_code entry _ hit)),
    agrees_loaded entry.loaded (fun a hit => outside_eventMemory _ _ _ (apart_code entry _ hit)),
    agrees_loaded entry.loaded (fun a hit => outside_referenceMemory _ _ _ (apart_code entry _ hit))⟩

private def preparedAddress (layout : Layout) (s : Cpu) : Cpu :=
  let index := (s.setReg .q .rdx (indexWord s)).setRip (s.rip + 3)
  let scaled := if layout = ShellPollEvents.Layout.windows then shifted index else index
  (scaled.setReg .q .rcx (record layout s)).setRip (scaled.rip + 4)

set_option linter.unusedSimpArgs false in
private theorem prepared_fields (layout : Layout) (s : Cpu) :
    let t := preparedAddress layout s
    t.mem = s.mem ∧ t.ms = s.ms ∧ t.regs.rcx = record layout s ∧
      ∀ r : GPR, r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r := by
  dsimp only [preparedAddress]
  split <;> simp [← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl]
  all_goals intro r a b
  all_goals simp [a, b]

private def loadSocket (layout : Layout) (s : Cpu) : Cpu :=
  let t := preparedAddress layout s
  (t.setReg (socketSize layout) .rdi (s.mem.readSize (socketSize layout) s.regs.rdi)).setRip
    (t.rip + if layout = ShellPollEvents.Layout.windows then 3 else 2)

private def storeSocket (layout : Layout) (s : Cpu) : Cpu :=
  let t := loadSocket layout s
  ({t with mem := socketMemory layout s}).setRip
    (t.rip + if layout = ShellPollEvents.Layout.windows then 3 else 2)

private def loadEvents (layout : Layout) (s : Cpu) : Cpu :=
  let t := storeSocket layout s
  (t.setReg .d .rsi (eventsValue s)).setRip (t.rip + 3)

private def storeEvents (layout : Layout) (s : Cpu) : Cpu :=
  let t := loadEvents layout s
  ({t with mem := eventMemory layout s}).setRip (t.rip + 4)

private def storeRevents (layout : Layout) (s : Cpu) : Cpu :=
  let t := storeEvents layout s
  ({t with mem := referenceMemory layout s}).setRip (t.rip + 6)

private def clearStatus (layout : Layout) (s : Cpu) : Cpu :=
  let t := storeRevents layout s
  ((t.undefBit.2.setFlags (Flags.logic .d 0 t.undefBit.1 t.flags)).setReg .d .rax 0).setRip (t.rip + 2)

set_option linter.unusedSimpArgs false in
private theorem suffix_eq (layout : Layout) (s : Cpu) (base : Val) (e : Entry layout base s) :
    let start := preparedAddress layout s
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 3 else 2]! start = loadSocket layout s ∧
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 4 else 3]! (loadSocket layout s) = storeSocket layout s ∧
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 5 else 4]! (storeSocket layout s) = loadEvents layout s ∧
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 6 else 5]! (loadEvents layout s) = storeEvents layout s ∧
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 7 else 6]! (storeEvents layout s) = storeRevents layout s ∧
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 8 else 7]! (storeRevents layout s) = clearStatus layout s := by
  have prep := prepared_fields layout s
  have live : (preparedAddress layout s).ms = none := prep.2.1.trans e.running
  have rdi : (preparedAddress layout s).regs.rdi = s.regs.rdi := prep.2.2.2 .rdi (by decide) (by decide)
  have rsi : (preparedAddress layout s).regs.get .rsi = s.regs.rsi := prep.2.2.2 .rsi (by decide) (by decide)
  have rcx : (preparedAddress layout s).regs.get .rcx = record layout s := prep.2.2.1
  have socket_live : (loadSocket layout s).ms = none := live
  have stored_live : (storeSocket layout s).ms = none := live
  have events_live : (loadEvents layout s).ms = none := live
  have event_store_live : (storeEvents layout s).ms = none := live
  have revents_store_live : (storeRevents layout s).ms = none := live
  have unchanged_events : (socketMemory layout s).readSize .w (s.regs.get .rsi) =
      s.mem.readSize .w (s.regs.get .rsi) := stable_events e
  refine ⟨?_, ?_, ?_, ?_, ?_, status_step layout _ revents_store_live⟩
  · rw [socket_step layout _ live]
    simp [loadSocket, prep.1, rdi]
  · rw [store_socket_step layout _ socket_live]
    cases layout
    · simp [loadSocket, storeSocket, socketSize, socketMemory, socketValue, rcx, prep.1,
        ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl, small_after_reg, Cpu.getReg,
        Value.zext, Value.trunc, BitVec.and_assoc]
    · simp [loadSocket, storeSocket, socketSize, socketMemory, socketValue, rcx, prep.1, Cpu.getReg,
        ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
        Value.zext, Value.trunc, Size.mask]
  · rw [events_step layout _ stored_live]
    simp [loadEvents, eventsValue, storeSocket, loadSocket, unchanged_events,
      ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl, rsi]
    cases layout <;> simp [socketSize, rsi, unchanged_events,
      ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl]
  · rw [store_events_step layout _ events_live]
    cases layout <;>
      simp [storeEvents, loadEvents, storeSocket, loadSocket, socketSize, eventMemory,
        ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl, rcx,
        Cpu.getReg, eventsValue, Value.zext, Value.trunc, Size.mask, BitVec.and_assoc]
  · rw [store_revents_step layout _ event_store_live]
    cases layout <;>
      simp [storeRevents, storeEvents, loadEvents, storeSocket, loadSocket, socketSize, referenceMemory,
        ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl, rcx]

private theorem clear_keeps_stack (layout : Layout) (s : Cpu) :
    (clearStatus layout s).regs.rsp = s.regs.rsp := by cases layout <;> rfl

private theorem clear_live (layout : Layout) (s : Cpu) :
    (clearStatus layout s).ms = s.ms := by cases layout <;> rfl

private theorem clear_mem (layout : Layout) (s : Cpu) :
    (clearStatus layout s).mem = referenceMemory layout s := by cases layout <;> rfl

private theorem clear_return_step (layout : Layout) (base : Val) (s : Cpu) (e : Entry layout base s) :
    step (instructions layout)[if layout = ShellPollEvents.Layout.windows then 9 else 8]!
      (clearStatus layout s) =
      ((clearStatus layout s).setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
  rw [ret_step _ _ ((clear_live layout s).trans e.running)]
  · rw [clear_keeps_stack, clear_mem, stable_return e]
  · rw [clear_keeps_stack, clear_mem, stable_return e]
    exact e.returnCanonical

private def returned (layout : Layout) (s : Cpu) : Cpu :=
  ((clearStatus layout s).setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
theorem execution (layout : Layout) (base : Val) (s : Cpu) (e : Entry layout base s) :
    Ready layout base s.regs.rdi s.regs.rsi s.regs.rdx (record layout s) s.regs.rsp s (path layout) ∧
    finalState layout s = returned layout s := by
  have live := e.running
  have pc := e.pc
  let index := (s.setReg .q .rdx (indexWord s)).setRip (s.rip + 3)
  have ix : index.rip = base + 3 := by simp [index, pc]
  have iz : index.ms = none := live
  have im : index.mem = s.mem := rfl
  have socketImage := (memory_stage_code e).1
  have eventImage := (memory_stage_code e).2.1
  have refImage := (memory_stage_code e).2.2
  have fetch0 : step (instructions layout)[0]! s = index := index_step layout s live
  have suffix := suffix_eq layout s base e
  have final := clear_return_step layout base s e
  have prep := prepared_fields layout s
  cases layout
  case posix =>
    have fetch1 : step (instructions .posix)[1]! index = preparedAddress .posix s := by
      rw [posix_lea_step _ iz]
      rfl
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := suffix
    change step (instructions .posix)[2]! _ = _ at h2
    change step (instructions .posix)[3]! _ = _ at h3
    change step (instructions .posix)[4]! _ = _ at h4
    change step (instructions .posix)[5]! _ = _ at h5
    change step (instructions .posix)[6]! _ = _ at h6
    change step (instructions .posix)[7]! _ = _ at h7
    change step (instructions .posix)[8]! _ = _ at final
    constructor
    · unfold path
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [fetch0]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [fetch1]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h2]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h3]
      refine .next (by decide) socketImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h4]
      refine .next (by decide) socketImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h5]
      refine .next (by decide) eventImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h6]
      refine .next (by decide) refImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h7]
      refine .next (by decide) refImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [final]
      exact .done _
    · simp only [finalState, path, replay, fetch0, fetch1, h2, h3, h4, h5, h6, h7, final, returned]
  case windows =>
    have fetch1 : step (instructions .windows)[1]! index = shifted index := windows_shift_step _ iz
    have fetch2 : step (instructions .windows)[2]! (shifted index) = preparedAddress .windows s := by
      rw [windows_lea_step (shifted index) (by exact iz)]
      rfl
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := suffix
    change step (instructions .windows)[3]! _ = _ at h3
    change step (instructions .windows)[4]! _ = _ at h4
    change step (instructions .windows)[5]! _ = _ at h5
    change step (instructions .windows)[6]! _ = _ at h6
    change step (instructions .windows)[7]! _ = _ at h7
    change step (instructions .windows)[8]! _ = _ at h8
    change step (instructions .windows)[9]! _ = _ at final
    constructor
    · unfold path
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [fetch0]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [fetch1]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [fetch2]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h3]
      refine .next (by decide) e.loaded live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h4]
      refine .next (by decide) socketImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h5]
      refine .next (by decide) socketImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h6]
      refine .next (by decide) eventImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h7]
      refine .next (by decide) refImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [h8]
      refine .next (by decide) refImage live ?_ ?_ ?_
      · simp [index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents, storeEvents,
          storeRevents, clearStatus, pc, offsets, BitVec.add_assoc]
      · simp [observation, eventAt, instructions, sites, loadIndex, tailSites, offsets,
          YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, index, shifted, preparedAddress, loadSocket, storeSocket, loadEvents,
          storeEvents, storeRevents, clearStatus, socketSize, socketWidth, pc, BitVec.add_assoc,
          eventsAddress, reventsAddress, ShellPollEvents.Layout.reventsOffset,
          ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rcx = r.rcx from fun _ => rfl,
          ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
      rw [final]
      exact .done _
    · simp only [finalState, path, replay, fetch0, fetch1, fetch2, h3, h4, h5, h6, h7, h8, final, returned]

theorem observed_steps (layout : Layout) (base : Val) (s : Cpu) (e : Entry layout base s) :
    Retires layout base (callTrace layout base s) s (finalState layout s) :=
  (execution layout base s e).1.observed

theorem actual_steps (layout : Layout) (base : Val) (s : Cpu) (e : Entry layout base s) :
    Runs layout base (path layout).length s (finalState layout s) :=
  (execution layout base s e).1.retires

theorem refinement (layout : Layout) (base : Val) (s : Cpu) (e : Entry layout base s) :
    let f := finalState layout s
    f.regs.rax = 0#64 ∧ f.mem = referenceMemory layout s ∧
    f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ f.ms = none ∧
    (∀ r : GPR, r ∉ ([.rax, .rsi, .rdi, .rdx, .rcx, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
    VarintLength.X86_64.ambient f = VarintLength.X86_64.ambient s ∧ f.oracle.bits = s.oracle.bits := by
  dsimp only
  rw [(execution layout base s e).2]
  cases layout <;> refine ⟨rfl, rfl, rfl, rfl, e.running, ?_, rfl, rfl⟩
  all_goals
    intro r keep
    cases r <;> first | rfl | simp at keep

end Libp2p.ShellPollSet.X86_64
