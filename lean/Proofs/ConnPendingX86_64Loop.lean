import Proofs.ConnPendingX86_64Segments
import Proofs.ConnPendingReference
import Requirements.ConnPendingX86_64Equal

namespace Libp2p.ConnPending.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

structure Ready (base : Val) (s : Cpu) (_q : Request) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  outside : ∀ a, ¬Region s.regs.rdx 8 a → m.read a = s.mem.read a

theorem Ready.update {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m n : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (same : ∀ a, ¬Region s.regs.rdx 8 a → n.read a = m.read a) :
    Ready base s q n := by
  constructor
  · unfold ImageLoaded
    rw [← r.code]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    exact same _ (fun h => (entry.separate _ h).1 ⟨i,List.mem_range.mp inside,rfl⟩)
  · rw [← r.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact same _ (fun h => (entry.separate _ h).2.2.2 ⟨i,hi,rfl⟩)
  · exact fun a h => (same a h).trans (r.outside a h)

theorem Ready.size {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q) (v : Val) :
    Ready base s q (m.writeSize .q s.regs.rdx v) := by
  apply r.update entry
  intro a h
  apply patchOutside
  rintro ⟨i,hi,eq⟩
  exact h ⟨i,by omega,eq⟩

private theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]


private theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [eqFlag]


private theorem logic_e (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .e (Flags.logic .q a af f) = decide (a = 0#64) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

private theorem logic_ne (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .ne (Flags.logic .q a af f) = !decide (a = 0#64) := by
  change (!Cc.eval .e (Flags.logic .q a af f)) = _
  rw [logic_e]

def Chunk (rights : Rights) (b : Word) (s : Cpu) (trace : List Observation) (t : Cpu) : Prop :=
  ∃ path, Located rights b s path ∧ roll s path = t ∧ eventPath s path = trace

theorem Chunk.append {rights : Rights} {b : Word} {s t u : Cpu} {a c : List Observation}
    (left : Chunk rights b s a t) (right : Chunk rights b t c u) :
    Chunk rights b s (a ++ c) u := by
  obtain ⟨p,first,rfl,obs⟩ := left
  obtain ⟨r,last,rfl,tail⟩ := right
  exact ⟨p ++ r,first.append last,roll_append _ _ _, by rw [eventPath_append,obs,tail]⟩

structure Initial (s t : Cpu) (q : Request) : Prop where
  mem : t.mem = s.mem
  live : t.ms = none
  state : t.regs.rdi = s.regs.rdi
  conn : t.regs.rsi = s.regs.rsi
  out : t.regs.rdx = s.regs.rdx
  link : t.regs.rsp = s.regs.rsp
  table : t.regs.r8 = BitVec.ofNat 64 q.table
  one : t.regs.r9 = 1#64
  cursor : t.regs.rcx = headIndex q.chain

structure Scanning (s t : Cpu) (q : Request) : Prop where
  mem : t.mem = s.mem
  live : t.ms = none
  state : t.regs.rdi = s.regs.rdi
  conn : t.regs.rsi = s.regs.rsi
  out : t.regs.rdx = s.regs.rdx
  link : t.regs.rsp = s.regs.rsp
  table : t.regs.r8 = BitVec.ofNat 64 q.table
  one : t.regs.r9 = 1#64

structure Candidate (s t : Cpu) (q : Request) (e : Entry) : Prop where
  mem : t.mem = s.mem
  live : t.ms = none
  state : t.regs.rdi = s.regs.rdi
  conn : t.regs.rsi = s.regs.rsi
  out : t.regs.rdx = s.regs.rdx
  link : t.regs.rsp = s.regs.rsp
  table : t.regs.r8 = BitVec.ofNat 64 q.table
  one : t.regs.r9 = 1#64
  slot : t.regs.rax = location q e

structure Found (b : Word) (s t : Cpu) (value : Word) : Prop where
  pc : t.rip = b + 148#64
  mem : t.mem = s.mem
  live : t.ms = none
  out : t.regs.rdx = s.regs.rdx
  link : t.regs.rsp = s.regs.rsp
  valueAt : t.regs.r9 = value

private theorem record_eq (state : Word) (q : Request) (e : Entry) :
    state + location q e = record state q e := rfl

private def foldWith (d : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d (stepEffectWith d s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith backDelta t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem backOffset : 142#64 + backDelta = 46#64 := by decide +kernel

theorem start {rights : Rights} {b : Word} {s : Cpu} {q : Request}
    (entry : Boundary rights b s q) :
    ∃ u, Chunk rights b s (startTrace b s.regs.rdi s.regs.rsi) u ∧ Initial s u q ∧
      (if q.pings ≠ 0#64 then u.rip = b + 148#64 else u.rip = b + 33#64) := by
  obtain ⟨table,_,head,pings,_,_,_⟩ := entry.data
  have tab := entry.table
  simp at tab
  refine ⟨_,⟨[0, 1, 2, 3, 4, 5],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Initial.mk
  all_goals by_cases taken : q.pings = 0#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      table, head, pings, tab, entry.head, entry.pings, entry.entry, entry.live]

theorem reset {rights : Rights} {b : Word} {s t : Cpu} {q : Request}
    (entry : Boundary rights b s q) (inv : Initial s t q)
    (pos : t.rip = b + 33#64) :
    ∃ u, Chunk rights b t (resetTrace b s.regs.rsi) u ∧ Initial s u q ∧
      (if q.resets ≠ 0#64 then u.rip = b + 148#64 else u.rip = b + 46#64) := by
  have resets := entry.data.2.2.2.2.1
  refine ⟨_,⟨[6, 7, 8],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Initial.mk
  all_goals by_cases taken : q.resets = 0#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.cursor, resets, entry.resets]

theorem prepare {rights : Rights} {b : Word} {s t : Cpu} {q : Request}
    (_entry : Boundary rights b s q) (inv : Initial s t q)
    (pos : t.rip = b + 46#64) :
    ∃ u, Chunk rights b t (setupTrace b) u ∧ Scanning s u q ∧ u.regs.rcx = headIndex q.chain ∧ u.rip = b + 46#64 := by
  refine ⟨_,⟨[],?_,rfl,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try apply Scanning.mk
  all_goals simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      _entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, _entry.branches.absent, _entry.branches.finish,
      _entry.branches.loop, _entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.cursor]

theorem absent {rights : Rights} {b : Word} {s t : Cpu} {q : Request}
    (entry : Boundary rights b s q) (inv : Scanning s t q)
    (pos : t.rip = b + 46#64)
    (cur : t.regs.rcx = sentinel) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).empty) u ∧ Found b s u 0#64 := by
  refine ⟨_,⟨[9, 10, 34],?_,rfl,?_⟩,?_⟩
  all_goals try apply Found.mk
  all_goals simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, cur]

theorem inspectFlags {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry}
    (entry : Boundary rights b s q) (inv : Scanning s t q)
    (pos : t.rip = b + 46#64)
    (cur : t.regs.rcx = BitVec.ofNat 64 e.index)
    (inside : e ∈ q.chain) (data : (s.mem.readSize .q) ((record s.regs.rdi q e) + 24#64) = e.flags) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).flags (record s.regs.rdi q e)) u ∧ Candidate s u q e ∧ u.regs.r10 = e.flags ∧
      (if e.control ≠ 0#64 then u.rip = b + 148#64 else u.rip = b + 79#64) := by
  have ne := present entry.valid inside
  have grant := (entry.row e inside).1
  refine ⟨_,⟨[9, 10, 11, 12, 13, 14, 15, 16],?_,rfl,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (e.flags &&& 294#64) = 0#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, cur, ne, location_eq_rev q e, grant, data]

theorem inspectFIN {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry}
    (entry : Boundary rights b s q) (inv : Candidate s t q e)
    (pos : t.rip = b + 79#64)
    (flags : t.regs.r10 = e.flags) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).fin) u ∧ Candidate s u q e ∧
      (if e.fin = 8#64 then u.rip = b + 148#64 else u.rip = b + 89#64) := by
  refine ⟨_,⟨[17, 18, 19],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (e.flags &&& 24#64) = 8#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, flags]

theorem inspectCredit {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry}
    (entry : Boundary rights b s q) (inv : Candidate s t q e)
    (pos : t.rip = b + 89#64)
    (inside : e ∈ q.chain) (data : (s.mem.readSize .q) ((record s.regs.rdi q e) + 80#64) = e.recv) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).credit (record s.regs.rdi q e)) u ∧ Candidate s u q e ∧
      (if e.credit ≠ 0#64 then u.rip = b + 148#64 else u.rip = b + 103#64) := by
  have grant := (entry.row e inside).2.2.1
  refine ⟨_,⟨[20, 21, 22],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (e.recv &&& 0xffffffffffff0000#64) = 0#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, grant, data]

theorem inspectQueue {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry}
    (entry : Boundary rights b s q) (inv : Candidate s t q e)
    (pos : t.rip = b + 103#64)
    (inside : e ∈ q.chain) (data : (s.mem.readSize .q) ((record s.regs.rdi q e) + 88#64) = e.queue) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).queue (record s.regs.rdi q e)) u ∧ Candidate s u q e ∧
      (if e.queue = sentinel then u.rip = b + 135#64 else u.rip = b + 114#64) := by
  have grant := (entry.row e inside).2.2.2.1
  refine ⟨_,⟨[23, 24, 25],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : e.queue = sentinel <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, grant, data]

theorem inspectMux {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry}
    (entry : Boundary rights b s q) (inv : Candidate s t q e)
    (pos : t.rip = b + 114#64) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).mux) u ∧ Candidate s u q e ∧
      (if q.yamux = 0#64 then u.rip = b + 148#64 else u.rip = b + 124#64) := by
  have mux := entry.data.2.2.2.2.2.1
  refine ⟨_,⟨[26, 27, 28],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (q.flags &&& 2#64) = 0#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, mux, entry.flags]

theorem inspectWindow {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry}
    (entry : Boundary rights b s q) (inv : Candidate s t q e)
    (pos : t.rip = b + 124#64)
    (inside : e ∈ q.chain) (data : (s.mem.readSize .q) ((record s.regs.rdi q e) + 64#64) = e.window) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).window (record s.regs.rdi q e)) u ∧ Candidate s u q e ∧
      (if e.window ≠ 0#64 then u.rip = b + 148#64 else u.rip = b + 135#64) := by
  have grant := (entry.row e inside).2.1
  refine ⟨_,⟨[29, 30, 31],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : e.window = 0#64 <;>
    simp [taken,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, grant, data]

theorem advance {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry} {es : List Entry}
    (entry : Boundary rights b s q) (inv : Candidate s t q e)
    (pos : t.rip = b + 135#64)
    (inside : e ∈ q.chain) (data : (s.mem.readSize .q) ((record s.regs.rdi q e) + 112#64) = headIndex es) :
    ∃ u, Chunk rights b t ((pieces b s.regs.rsi).advance (record s.regs.rdi q e)) u ∧ Scanning s u q ∧ u.regs.rcx = headIndex es ∧ u.rip = b + 46#64 := by
  have grant := (entry.row e inside).2.2.2.2
  have step (d : Val) (back : 142#64 + d = 46#64) :
      let u := foldWith d t [32,33]
      Scanning s u q ∧ u.regs.rcx = headIndex es ∧ u.rip = b + 46#64 := by
    dsimp only
    refine ⟨?_,?_,?_⟩
    all_goals try apply Scanning.mk
    all_goals simp [foldWith,back,Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, grant, data]
  have next := step backDelta backOffset
  dsimp only at next
  rw [fold_eq] at next
  refine ⟨_,⟨[32, 33],?_,rfl,?_⟩,next⟩
  all_goals simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, logic_e, logic_ne, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.next, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.slot, grant, data]

end Libp2p.ConnPending.X86_64
