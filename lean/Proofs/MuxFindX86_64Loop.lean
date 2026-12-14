import Proofs.MuxFindX86_64Segments
import Proofs.MuxFindReference
import Requirements.MuxFindX86_64Equal

namespace Libp2p.MuxFind.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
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

def loopSites (q : Request) : List Entry → List Nat :=
  scan 0 q [4,5,17] (fun _ => [4,5,6,7,8,9,10]) (fun _ => [11,12,13,14])
    (fun _ => [15,16])

structure Invariant (b : Word) (s : Cpu) (q : Request) (t : Cpu) (rows : List Entry) : Prop where
  pc : t.rip = b + 18#64
  live : t.ms = none
  mem : t.mem = s.mem
  state : t.regs.rdi = s.regs.rdi
  out : t.regs.rdx = s.regs.rdx
  table : t.regs.r10 = BitVec.ofNat 64 q.table
  cursor : t.regs.rcx = headIndex rows
  id : t.regs.r8 = q.id
  side : t.regs.r9 = q.side
  stack : t.regs.rsp = s.regs.rsp

structure Found (b : Word) (s : Cpu) (value : Word) (t : Cpu) : Prop where
  pc : t.rip = b + 70#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = s.regs.rdx
  valueAt : t.regs.rax = value
  stack : t.regs.rsp = s.regs.rsp

private theorem record_eq (state : Word) (q : Request) (e : Entry) :
    state + location q e = record state q e := rfl

private theorem backOffset : 65#64 + backDelta = 18#64 := by decide +kernel

private theorem hit {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry} {es : List Entry}
    (entry : Boundary rights b s q) (inv : Invariant b s q t (e :: es))
    (inside : e ∈ q.chain) (data : ChainAt (s.mem.readSize .q) s.regs.rdi q (e :: es))
    (ident : e.id = q.id) (localBit : (e.flags &&& 1#64) = q.side) :
    let path := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    let p := record s.regs.rdi q e
    Located rights b t path ∧ Found b s (location q e) (roll t path) ∧
    eventPath t path = [plain b 18 4,plain b 22 2,plain b 24 7,plain b 31 3,
      ⟨b+34,5,some (p+16,8),none⟩,plain b 39 3,plain b 42 2,⟨b+44,5,some (p+24,8),none⟩,
      plain b 49 4,plain b 53 3,plain b 56 2] := by
  obtain ⟨id,flags,next,_⟩ := data
  obtain ⟨r1,r2,r3⟩ := entry.row e inside
  simp at r1 r2 r3
  have ne := present entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      inv.pc, inv.live, inv.mem, inv.out, inv.cursor, inv.stack, headIndex, entry.codeImage,
      eqFlag, neFlag, entry.branches.absent, entry.branches.finish, entry.branches.loop,
      entry.branches.next, backOffset, BitVec.add_assoc,
      inv.state, inv.table, inv.id, inv.side, ne, location_eq_rev q e, record_eq,
      id, flags, next, r1, r2, r3, ident, localBit]

structure Advance (b : Word) (s : Cpu) (q : Request) (t : Cpu) (e : Entry) : Prop where
  pc : t.rip = b + 58#64
  live : t.ms = none
  mem : t.mem = s.mem
  state : t.regs.rdi = s.regs.rdi
  out : t.regs.rdx = s.regs.rdx
  table : t.regs.r10 = BitVec.ofNat 64 q.table
  slot : t.regs.rax = location q e
  id : t.regs.r8 = q.id
  side : t.regs.r9 = q.side
  stack : t.regs.rsp = s.regs.rsp


private def foldWith (d : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d (stepEffectWith d s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith backDelta t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

set_option linter.unusedVariables false in
private theorem advanceWith (d : Val) (back : 65#64 + d = 18#64)
    {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry} {es : List Entry}
    (entry : Boundary rights b s q) (inv : Advance b s q t e)
    (inside : e ∈ q.chain) (data : ChainAt (s.mem.readSize .q) s.regs.rdi q (e :: es)) :
    Invariant b s q (foldWith d t [15,16]) es := by
  obtain ⟨_,_,next,_⟩ := data
  constructor <;> simp [foldWith, stepEffectWith, load, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
    inv.state, inv.out, inv.pc, inv.live, inv.mem, inv.slot, inv.stack, inv.table, inv.id, inv.side,
    record_eq, next, BitVec.add_assoc, back, entry.branches.loop]

private theorem advance {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry} {es : List Entry}
    (entry : Boundary rights b s q) (inv : Advance b s q t e)
    (inside : e ∈ q.chain) (data : ChainAt (s.mem.readSize .q) s.regs.rdi q (e :: es)) :
    Located rights b t [15,16] ∧ Invariant b s q (roll t [15,16]) es ∧
      eventPath t [15,16] = [⟨b+58,5,some (record s.regs.rdi q e + 112,8),none⟩,plain b 63 2] := by
  have r := (entry.row e inside).2.2
  simp at r
  have state := advanceWith backDelta backOffset entry inv inside data
  rw [fold_eq] at state
  refine ⟨?_,state,?_⟩
  all_goals simp [Located, offsets, permits, eventPath, observationAt, plain, instructions, sites,
    stepEffectWith, load, Cpu.setReg, Cpu.setRip, inv.pc, inv.live, inv.state, inv.slot,
    inv.mem, record_eq, entry.codeImage, r, BitVec.add_assoc]

private theorem otherSide {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry} {es : List Entry}
    (entry : Boundary rights b s q) (inv : Invariant b s q t (e :: es))
    (inside : e ∈ q.chain) (data : ChainAt (s.mem.readSize .q) s.regs.rdi q (e :: es))
    (ident : e.id = q.id) (localBit : (e.flags &&& 1#64) ≠ q.side) :
    let path := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    let p := record s.regs.rdi q e
    Located rights b t path ∧ Advance b s q (roll t path) e ∧
    eventPath t path = [plain b 18 4,plain b 22 2,plain b 24 7,plain b 31 3,
      ⟨b+34,5,some (p+16,8),none⟩,plain b 39 3,plain b 42 2,⟨b+44,5,some (p+24,8),none⟩,
      plain b 49 4,plain b 53 3,plain b 56 2] := by
  obtain ⟨id,flags,next,_⟩ := data
  obtain ⟨r1,r2,r3⟩ := entry.row e inside
  simp at r1 r2 r3
  have ne := present entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      inv.pc, inv.live, inv.mem, inv.out, inv.cursor, inv.stack, headIndex, entry.codeImage,
      eqFlag, neFlag, entry.branches.absent, entry.branches.finish, entry.branches.loop,
      entry.branches.next, backOffset, BitVec.add_assoc,
      inv.state, inv.table, inv.id, inv.side, ne, location_eq_rev q e, record_eq,
      id, flags, next, r1, r2, r3, ident, localBit]

private theorem otherID {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {e : Entry} {es : List Entry}
    (entry : Boundary rights b s q) (inv : Invariant b s q t (e :: es))
    (inside : e ∈ q.chain) (data : ChainAt (s.mem.readSize .q) s.regs.rdi q (e :: es))
    (ident : e.id ≠ q.id) :
    let path := [4, 5, 6, 7, 8, 9, 10]
    let p := record s.regs.rdi q e
    Located rights b t path ∧ Advance b s q (roll t path) e ∧
    eventPath t path = [plain b 18 4,plain b 22 2,plain b 24 7,plain b 31 3,
      ⟨b+34,5,some (p+16,8),none⟩,plain b 39 3,plain b 42 2] := by
  obtain ⟨id,flags,next,_⟩ := data
  obtain ⟨r1,r2,r3⟩ := entry.row e inside
  simp at r1 r2 r3
  have ne := present entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      inv.pc, inv.live, inv.mem, inv.out, inv.cursor, inv.stack, headIndex, entry.codeImage,
      eqFlag, neFlag, entry.branches.absent, entry.branches.finish, entry.branches.loop,
      entry.branches.next, backOffset, BitVec.add_assoc,
      inv.state, inv.table, inv.id, inv.side, ne, location_eq_rev q e, record_eq,
      id, flags, next, r1, r2, r3, ident]

private theorem compose {rights : Rights} {b : Word} {s t : Cpu} {v : Word}
    {p r l : List Nat} {a c d : List VarintPut.X86_64.Observation}
    (pre : Located rights b t p) (more : Located rights b (roll t p) r)
    (rest : Located rights b (roll (roll t p) r) l)
    (found : Found b s v (roll (roll (roll t p) r) l))
    (first : eventPath t p = a) (last : eventPath (roll t p) r = c)
    (obs : eventPath (roll (roll t p) r) l = d) :
    Located rights b t (p ++ (r ++ l)) ∧ Found b s v (roll t (p ++ (r ++ l))) ∧
    eventPath t (p ++ (r ++ l)) = a ++ (c ++ d) := by
  rw [roll_append,roll_append,eventPath_append,eventPath_append,first,last,obs]
  exact ⟨pre.append (more.append rest),found,rfl⟩

theorem traverse {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {rows : List Entry}
    (entry : Boundary rights b s q) (inv : Invariant b s q t rows)
    (sub : ∀ e ∈ rows, e ∈ q.chain) (data : ChainAt (s.mem.readSize .q) s.regs.rdi q rows) :
    Located rights b t (loopSites q rows) ∧ Found b s (lookup q rows) (roll t (loopSites q rows)) ∧
    eventPath t (loopSites q rows) = loopTrace b s.regs.rdi q rows := by
  induction rows generalizing t with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    all_goals try apply Found.mk
    all_goals simp [loopSites, loopTrace, scan, lookup_nil, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      ShellSize.X86_64.multiplied, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      inv.pc, inv.live, inv.mem, inv.out, inv.cursor, inv.stack, headIndex, entry.codeImage,
      eqFlag, neFlag, entry.branches.absent, entry.branches.finish, entry.branches.loop,
      entry.branches.next, backOffset, BitVec.add_assoc,
      show Value.trunc .d 0#64 = 0#64 from by decide]
  | cons e es ih =>
    have inside := sub e List.mem_cons_self
    have tail {u : Cpu} (h : Invariant b s q u es) := ih h (fun a ha => sub a (.tail _ ha)) data.2.2.2
    by_cases ident : e.id = q.id
    · by_cases bit : (e.flags &&& 1#64) = q.side
      · simpa only [loopSites,loopTrace,scan,lookup_cons,qualifies,ident,bit,beq_self_eq_true,
          Bool.and_self,if_true,List.append_nil,List.cons_append,List.nil_append]
          using hit entry inv inside data ident bit
      · obtain ⟨pre,adv,first⟩ := otherSide entry inv inside data ident bit
        obtain ⟨more,next,last⟩ := advance entry adv inside data
        obtain ⟨rest,found,obs⟩ := tail next
        simpa [loopSites,loopTrace,scan,lookup_cons,qualifies,ident,bit] using compose pre more rest found first last obs
    · obtain ⟨pre,adv,first⟩ := otherID entry inv inside data ident
      obtain ⟨more,next,last⟩ := advance entry adv inside data
      obtain ⟨rest,found,obs⟩ := tail next
      simpa [loopSites,loopTrace,scan,lookup_cons,qualifies,ident] using compose pre more rest found first last obs

end Libp2p.MuxFind.X86_64
