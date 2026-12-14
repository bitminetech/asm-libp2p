import Proofs.ShellAddressARM64Steps
import Proofs.ConnPendingARM64Frame
import Proofs.ConnPendingReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ConnPending.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

structure Ready (base : Word) (s : State) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬Contains (s.readReg64 .x2) 8 a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬Contains (s.readReg64 .x2) 8 a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ inside).1 ⟨j,rfl⟩)

theorem Ready.size {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s m) (b : CallBoundary base s q) (v : Word) :
    Ready base s (m.write64 (s.readReg64 .x2) v) := by
  apply r.update b
  · intro a outside
    exact write64_outside _ _ _ _ (fun i eq => outside ⟨⟨i.val,by omega⟩,eq⟩)
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

private theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]



theorem flags_adv (s : State) (f : PState) : (s.setPState f).advancePC.pstate = f := rfl


def Chunk (b : Word) (s : State) (trace : List Observation) (t : State) : Prop :=
  ∃ path, Located b s path ∧ roll s path = t ∧ observePath s path = trace

theorem Chunk.append {b : Word} {s t u : State} {a c : List Observation}
    (left : Chunk b s a t) (right : Chunk b t c u) :
    Chunk b s (a ++ c) u := by
  obtain ⟨p,first,rfl,obs⟩ := left
  obtain ⟨r,last,rfl,tail⟩ := right
  exact ⟨p ++ r,first.append last,roll_append _ _ _, by rw [observe_append,obs,tail]⟩

structure Initial (s t : State) (q : Request) : Prop where
  mem : t.mem = s.mem
  live : t.status = .Running
  state : (t.readReg64 .x0) = (s.readReg64 .x0)
  conn : (t.readReg64 .x1) = (s.readReg64 .x1)
  out : (t.readReg64 .x2) = (s.readReg64 .x2)
  link : (t.readReg64 .lr) = (s.readReg64 .lr)
  table : (t.readReg64 .x3) = BitVec.ofNat 64 q.table
  one : (t.readReg64 .x7) = 1#64
  cursor : (t.readReg64 .x4) = headIndex q.chain

structure Scanning (s t : State) (q : Request) : Prop where
  mem : t.mem = s.mem
  live : t.status = .Running
  state : (t.readReg64 .x0) = (s.readReg64 .x0)
  conn : (t.readReg64 .x1) = (s.readReg64 .x1)
  out : (t.readReg64 .x2) = (s.readReg64 .x2)
  link : (t.readReg64 .lr) = (s.readReg64 .lr)
  table : (t.readReg64 .x3) = BitVec.ofNat 64 q.table
  one : (t.readReg64 .x7) = 1#64
  stride : t.readReg64 .x5 = 368#64
  none : t.readReg64 .x6 = sentinel
  mask : t.readReg64 .x12 = 294#64
  fin : t.readReg64 .x13 = 8#64

structure Candidate (s t : State) (q : Request) (e : Entry) : Prop where
  mem : t.mem = s.mem
  live : t.status = .Running
  state : (t.readReg64 .x0) = (s.readReg64 .x0)
  conn : (t.readReg64 .x1) = (s.readReg64 .x1)
  out : (t.readReg64 .x2) = (s.readReg64 .x2)
  link : (t.readReg64 .lr) = (s.readReg64 .lr)
  table : (t.readReg64 .x3) = BitVec.ofNat 64 q.table
  one : (t.readReg64 .x7) = 1#64
  stride : t.readReg64 .x5 = 368#64
  none : t.readReg64 .x6 = sentinel
  mask : t.readReg64 .x12 = 294#64
  fin : t.readReg64 .x13 = 8#64
  slot : (t.readReg64 .x9) = (record (s.readReg64 .x0) q e)

structure Found (b : Word) (s t : State) (value : Word) : Prop where
  pc : t.pc = b + 140#64
  mem : t.mem = s.mem
  live : t.status = .Running
  out : (t.readReg64 .x2) = (s.readReg64 .x2)
  link : (t.readReg64 .lr) = (s.readReg64 .lr)
  valueAt : (t.readReg64 .x7) = value

private theorem record_eq (state : Word) (q : Request) (e : Entry) :
    state + location q e = record state q e := rfl

theorem start {b : Word} {s : State} {q : Request}
    (entry : CallBoundary b s q) :
    ∃ u, Chunk b s (startTrace b (s.readReg64 .x0) (s.readReg64 .x1)) u ∧ Initial s u q ∧
      (if q.pings ≠ 0#64 then u.pc = b + 140#64 else u.pc = b + 20#64) := by
  obtain ⟨table,_,head,pings,_,_,_⟩ := entry.data
  have tab := entry.table
  simp at tab
  refine ⟨_,⟨[0, 1, 2, 3, 4],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Initial.mk
  all_goals by_cases taken : q.pings = 0#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      table, head, pings, tab, entry.head, entry.pings, entry.start, entry.running]

theorem reset {b : Word} {s t : State} {q : Request}
    (entry : CallBoundary b s q) (inv : Initial s t q)
    (pos : t.pc = b + 20#64) :
    ∃ u, Chunk b t (resetTrace b (s.readReg64 .x1)) u ∧ Initial s u q ∧
      (if q.resets ≠ 0#64 then u.pc = b + 140#64 else u.pc = b + 28#64) := by
  have resets := entry.data.2.2.2.2.1
  refine ⟨_,⟨[5, 6],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Initial.mk
  all_goals by_cases taken : q.resets = 0#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.cursor, resets, entry.resets]

theorem prepare {b : Word} {s t : State} {q : Request}
    (entry : CallBoundary b s q) (inv : Initial s t q)
    (pos : t.pc = b + 28#64) :
    ∃ u, Chunk b t (setupTrace b) u ∧ Scanning s u q ∧ (u.readReg64 .x4) = headIndex q.chain ∧ u.pc = b + 44#64 := by
  refine ⟨_,⟨[7, 8, 9, 10],?_,rfl,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try apply Scanning.mk
  all_goals simp [Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.cursor]

theorem absent {b : Word} {s t : State} {q : Request}
    (entry : CallBoundary b s q) (inv : Scanning s t q)
    (pos : t.pc = b + 44#64)
    (cur : (t.readReg64 .x4) = sentinel) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).empty) u ∧ Found b s u 0#64 := by
  refine ⟨_,⟨[11, 12, 34],?_,rfl,?_⟩,?_⟩
  all_goals try apply Found.mk
  all_goals simp [Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, cur]

theorem inspectFlags {b : Word} {s t : State} {q : Request} {e : Entry}
    (entry : CallBoundary b s q) (inv : Scanning s t q)
    (pos : t.pc = b + 44#64)
    (cur : (t.readReg64 .x4) = BitVec.ofNat 64 e.index)
    (inside : e ∈ q.chain) (data : s.mem.read64 ((record (s.readReg64 .x0) q e) + 24#64) = e.flags) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).flags (record (s.readReg64 .x0) q e)) u ∧ Candidate s u q e ∧ (u.readReg64 .x10) = e.flags ∧
      (if e.control ≠ 0#64 then u.pc = b + 140#64 else u.pc = b + 72#64) := by
  have ne := present entry.valid inside
  have grant := (entry.row e inside).1
  refine ⟨_,⟨[11, 12, 13, 14, 15, 16, 17],?_,rfl,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (e.flags &&& 294#64) = 0#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, cur, ne, location_eq q e, grant, data]

theorem inspectFIN {b : Word} {s t : State} {q : Request} {e : Entry}
    (entry : CallBoundary b s q) (inv : Candidate s t q e)
    (pos : t.pc = b + 72#64)
    (flags : (t.readReg64 .x10) = e.flags) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).fin) u ∧ Candidate s u q e ∧
      (if e.fin = 8#64 then u.pc = b + 140#64 else u.pc = b + 84#64) := by
  refine ⟨_,⟨[18, 19, 20],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (e.flags &&& 24#64) = 8#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, inv.slot, flags]

theorem inspectCredit {b : Word} {s t : State} {q : Request} {e : Entry}
    (entry : CallBoundary b s q) (inv : Candidate s t q e)
    (pos : t.pc = b + 84#64)
    (inside : e ∈ q.chain) (data : s.mem.read64 ((record (s.readReg64 .x0) q e) + 80#64) = e.recv) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).credit (record (s.readReg64 .x0) q e)) u ∧ Candidate s u q e ∧
      (if e.credit ≠ 0#64 then u.pc = b + 140#64 else u.pc = b + 96#64) := by
  have grant := (entry.row e inside).2.2.1
  refine ⟨_,⟨[21, 22, 23],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (e.recv &&& 0xffffffffffff0000#64) = 0#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, inv.slot, grant, data]

theorem inspectQueue {b : Word} {s t : State} {q : Request} {e : Entry}
    (entry : CallBoundary b s q) (inv : Candidate s t q e)
    (pos : t.pc = b + 96#64)
    (inside : e ∈ q.chain) (data : s.mem.read64 ((record (s.readReg64 .x0) q e) + 88#64) = e.queue) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).queue (record (s.readReg64 .x0) q e)) u ∧ Candidate s u q e ∧
      (if e.queue = sentinel then u.pc = b + 128#64 else u.pc = b + 108#64) := by
  have grant := (entry.row e inside).2.2.2.1
  refine ⟨_,⟨[24, 25, 26],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : e.queue = sentinel <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, inv.slot, grant, data]

theorem inspectMux {b : Word} {s t : State} {q : Request} {e : Entry}
    (entry : CallBoundary b s q) (inv : Candidate s t q e)
    (pos : t.pc = b + 108#64) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).mux) u ∧ Candidate s u q e ∧
      (if q.yamux = 0#64 then u.pc = b + 140#64 else u.pc = b + 120#64) := by
  have mux := entry.data.2.2.2.2.2.1
  refine ⟨_,⟨[27, 28, 29],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : (q.flags &&& 2#64) = 0#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, inv.slot, mux, entry.flags]

theorem inspectWindow {b : Word} {s t : State} {q : Request} {e : Entry}
    (entry : CallBoundary b s q) (inv : Candidate s t q e)
    (pos : t.pc = b + 120#64)
    (inside : e ∈ q.chain) (data : s.mem.read64 ((record (s.readReg64 .x0) q e) + 64#64) = e.window) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).window (record (s.readReg64 .x0) q e)) u ∧ Candidate s u q e ∧
      (if e.window ≠ 0#64 then u.pc = b + 140#64 else u.pc = b + 128#64) := by
  have grant := (entry.row e inside).2.1
  refine ⟨_,⟨[30, 31],?_,rfl,?_⟩,⟨?_,?_⟩⟩
  all_goals try apply Candidate.mk
  all_goals by_cases taken : e.window = 0#64 <;>
    simp [taken,Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, inv.slot, grant, data]

theorem advance {b : Word} {s t : State} {q : Request} {e : Entry} {es : List Entry}
    (entry : CallBoundary b s q) (inv : Candidate s t q e)
    (pos : t.pc = b + 128#64)
    (inside : e ∈ q.chain) (data : s.mem.read64 ((record (s.readReg64 .x0) q e) + 112#64) = headIndex es) :
    ∃ u, Chunk b t ((pieces b (s.readReg64 .x1)).advance (record (s.readReg64 .x0) q e)) u ∧ Scanning s u q ∧ (u.readReg64 .x4) = headIndex es ∧ u.pc = b + 44#64 := by
  have grant := (entry.row e inside).2.2.2.2
  refine ⟨_,⟨[32, 33],?_,rfl,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try apply Scanning.mk
  all_goals simp [Located, roll, observePath, stepEffect, write, load, instructions, permitted, accesses,
      evalAddrMode, flags_adv, compare_z, entry.code, BitVec.add_assoc,
      startTrace,resetTrace,setupTrace,pieces,record_eq,Entry.control,Entry.fin,Entry.credit,Request.yamux,
      pos, inv.mem, inv.live, inv.state, inv.conn, inv.out, inv.link, inv.table, inv.one, inv.stride, inv.none, inv.mask, inv.fin, inv.slot, grant, data]

end Libp2p.ConnPending.ARM64
