import Proofs.PeerReleaseX86_64Segments
import Proofs.PeerReleaseReference
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PeerRelease.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

theorem touched_owned {s : Cpu} {q : Request} {a : Val} (h : touched s q a) : owned s q a := by
  rcases h with ⟨j, hj, rfl⟩ | h
  · exact .inl ⟨4+j,by omega,by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · exact .inr h

theorem inside_cell {s : Cpu} {q : Request} {i : Nat} (hi : i < q.count) {a : Val}
    (h : Region (cell s.regs.rsi i) 8 a) : touched s q a := by
  obtain ⟨j,hj,rfl⟩ := h
  exact .inr ⟨i*8+j, by unfold Request.span; omega, by
    simp [cell, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Val) (s : Cpu) (q : Request) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  outside : ∀ a, ¬touched s q a → m.read a = s.mem.read a

theorem Ready.update {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m n : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (same : ∀ a, ¬touched s q a → n.read a = m.read a) :
    Ready base s q n := by
  constructor
  · unfold ImageLoaded
    rw [← r.code]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    exact same _ (fun h => (entry.separate _ (touched_owned h)).1 ⟨i,List.mem_range.mp inside,rfl⟩)
  · rw [← r.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact same _ (fun h => (entry.separate _ (touched_owned h)).2.2 ⟨i,hi,rfl⟩)
  · exact fun a h => (same a h).trans (r.outside a h)

theorem Ready.state {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q) :
    Ready base s q (m.writeSize .d (s.regs.rdx + 4) 0) := by
  apply r.update entry
  intro a h
  exact VarintLength.X86_64.writeN_outside _ _ _ _ _ (fun i hi eq => h (.inl ⟨i,hi,eq⟩))

theorem Ready.word {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem} {i : Nat}
    (r : Ready base s q m) (entry : Boundary rights base s q) (hi : i < q.count) :
    Ready base s q (m.writeSize .q (cell s.regs.rsi i) 0) := by
  apply r.update entry
  intro a h
  exact patchOutside _ _ _ _ (fun region => h (inside_cell hi region))

def loopSites : Nat → List Nat
  | 0 => [3,4,9,10]
  | n+1 => [3,4,5,6,7,8] ++ loopSites n

structure Invariant (base : Val) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base + 15#64
  live : t.ms = none
  ready : Ready base s q t.mem
  query : t.regs.rsi = cell s.regs.rsi i
  cursor : t.regs.rax = displacement i
  length : t.regs.rcx = BitVec.ofNat 64 q.count
  stack : t.regs.rsp = s.regs.rsp

private theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

private def foldWith (d : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d (stepEffectWith d s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith backDelta t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem oneState (d : Val) (back : 37#64 + d = 15#64)
    {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights base s q) (inv : Invariant base s q t i)
    (inside : i < q.count) :
    let path := [3,4,5,6,7,8]
    let p := cell s.regs.rsi i
    Invariant base s q (foldWith d t path) (i+1) ∧
    (foldWith d t path).mem = t.mem.writeSize .q p 0 := by
  have after := inv.ready.word entry inside
  have ne := displacement_ne entry.valid inside
  dsimp only
  constructor
  all_goals try apply Invariant.mk
  all_goals
    simp [foldWith, stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, inv.pc, inv.live, inv.cursor, inv.query, cell_next, inv.length, inv.stack,
      eqFlag, ne, BitVec.add_assoc, back, entry.branches.loop, after, displacement_next]
  all_goals first | exact after | exact cell_next _ i | exact displacement_next i

private theorem one {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights base s q) (inv : Invariant base s q t i)
    (inside : i < q.count) :
    let path := [3,4,5,6,7,8]
    let p := cell s.regs.rsi i
    Located rights base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.writeSize .q p 0 ∧
    eventPath t path = [plain base 15 3, plain base 18 2, ⟨base+20,7,none,some (p,8)⟩,
      plain base 27 4, plain base 31 4, plain base 35 2] := by
  have after := inv.ready.word entry inside
  have grant := entry.write i inside
  have ne := displacement_ne entry.valid inside
  have state := oneState backDelta (by decide +kernel) entry inv inside
  dsimp only at state ⊢
  rw [fold_eq] at state
  refine ⟨?_, state.1, state.2, ?_⟩
  all_goals
    simp [Located, offsets, permits, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, inv.pc, inv.live, inv.cursor, inv.query, cell_next, inv.length, inv.stack,
      eqFlag, ne, BitVec.add_assoc, inv.ready.code, grant, after.code]
  all_goals repeat' first | apply And.intro | exact after.code | exact grant

theorem clearBody {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i n : Nat}
    (entry : Boundary rights base s q) (inv : Invariant base s q t i)
    (left : i + n = q.count) :
    let f := roll t (loopSites n)
    let p := s.regs.rsi
    Located rights base t (loopSites n) ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
    f.regs.rax = 0#64 ∧ f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧
    Ready base s q f.mem ∧ f.mem = clear store p i t.mem n ∧ eventPath t (loopSites n) = loopTrace base p s.regs.rsp i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.count := by rw [Nat.add_zero] at left; rw [left]; rfl
    simp [loopSites, loopTrace, Located, offsets, permits, roll, eventPath, observationAt, plain,
      instructions, sites, stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, zero, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth, inv.pc, inv.live, inv.stack, inv.cursor,
      inv.length, eqFlag, eq, inv.ready, inv.ready.code, inv.ready.link, entry.branches.finish, entry.canonicalRet,
      entry.readReturn, widened, clear, BitVec.add_assoc, show Value.trunc .d 0#64 = 0#64 from by decide]
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry inv (by omega)
    obtain ⟨post, pc, result, live, sp, ready, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, eventPath_append, loopTrace, obs, trace, finish, mem, clear, store]
    rw [finish, mem] at ready
    exact ⟨pre.append post, pc, result, live, sp, ready, rfl, rfl⟩

end Libp2p.PeerRelease.X86_64
