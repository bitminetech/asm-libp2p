import Proofs.ShellEventX86_64Segments
import Proofs.ShellEventReference
import Requirements.ShellEventX86_64Equal

namespace Libp2p.ShellEvent.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

theorem target_inside {q : Request} {s p a : Val} (valid : Valid q) (ok : Fits q)
    (target : Target s q p) (inside : Region p 8 a) : Region s q.extent a := by
  obtain ⟨off,h,rfl⟩ := bounded valid ok target
  obtain ⟨j,hj,rfl⟩ := inside
  exact ⟨off+j,by omega,by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Val) (s : Cpu) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp

theorem Ready.patch {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem} {p : Val}
    (ready : Ready base s m) (entry : Boundary rights base s q) (ok : Fits q)
    (target : Target s.regs.rdi q p) (v : Val) : Ready base s (m.writeSize .q p v) := by
  have separate (a : Val) (hit : Region p 8 a) := entry.separate a (target_inside entry.valid ok target hit)
  constructor
  · unfold ImageLoaded
    rw [← ready.code]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    apply patchOutside
    exact fun overlaps => (separate _ overlaps).1 ⟨i,List.mem_range.mp inside,rfl⟩
  · rw [← ready.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact patchOutside _ _ _ _ (fun overlaps => (separate _ overlaps).2.2 ⟨i,hi,rfl⟩)

def loopSites : Nat → List Nat
  | 0 => [15,16,20,21]
  | n+1 => [15,16,17,18,19] ++ loopSites n

structure Invariant (base : Val) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base + 51#64
  live : t.ms = none
  ready : Ready base s t.mem
  cursor : t.regs.rax = displacement i
  address : t.regs.r8 = dest s.regs.rdi q
  length : t.regs.rcx = BitVec.ofNat 64 q.length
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

private theorem oneState (d : Val) (back : 70#64 + d = 51#64)
    {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights base s q) (ok : Fits q) (inv : Invariant base s q t i)
    (inside : i < q.words) :
    let path := [15,16,17,18,19]
    let p := dest s.regs.rdi q + displacement i
    Invariant base s q (foldWith d t path) (i+1) ∧
    (foldWith d t path).mem = t.mem.writeSize .q p 0 := by
  have after := inv.ready.patch entry ok (.body i inside) 0
  have ne := displacement_ne entry.valid inside
  dsimp only
  constructor
  all_goals try apply Invariant.mk
  all_goals
    simp [foldWith, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, inv.pc, inv.live, inv.cursor, inv.address, inv.length, inv.stack,
      eqFlag, ne, BitVec.add_assoc, back, entry.branches.loop, after, displacement_next]
  all_goals first | exact after | exact displacement_next i

private theorem one {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights base s q) (ok : Fits q) (inv : Invariant base s q t i)
    (inside : i < q.words) :
    let path := [15,16,17,18,19]
    let p := dest s.regs.rdi q + displacement i
    Located rights base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.writeSize .q p 0 ∧
    eventPath t path = [plain base 51 3, plain base 54 2, ⟨base+56,8,none,some (p,8)⟩,
      plain base 64 4, plain base 68 2] := by
  have after := inv.ready.patch entry ok (.body i inside) 0
  have grant := entry.write ok _ (.body i inside)
  have ne := displacement_ne entry.valid inside
  have state := oneState backDelta (by decide +kernel) entry ok inv inside
  dsimp only at state ⊢
  rw [fold_eq] at state
  refine ⟨?_, state.1, state.2, ?_⟩
  all_goals
    simp [Located, offsets, permits, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, inv.pc, inv.live, inv.cursor, inv.address, inv.length, inv.stack,
      eqFlag, ne, BitVec.add_assoc, inv.ready.code, grant, after.code]
  all_goals repeat' first | apply And.intro | exact after.code | exact grant

theorem clear {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i n : Nat}
    (entry : Boundary rights base s q) (ok : Fits q) (inv : Invariant base s q t i)
    (left : i + n = q.words) :
    let f := roll t (loopSites n)
    let p := dest s.regs.rdi q
    Located rights base t (loopSites n) ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
    f.regs.rax = 0#64 ∧ f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧
    f.mem = fill store p i t.mem n ∧ eventPath t (loopSites n) = loopTrace base p s.regs.rsp i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.length := by rw [Nat.add_zero] at left; rw [left]; rfl
    simp [loopSites, loopTrace, Located, offsets, permits, roll, eventPath, observationAt, plain,
      instructions, sites, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, zero, Regs.set, Value.writeView, inv.pc, inv.live, inv.stack, inv.cursor,
      inv.length, eqFlag, eq, inv.ready.code, inv.ready.link, entry.branches.finish, entry.canonicalRet,
      entry.readReturn, widened, fill, BitVec.add_assoc, show Value.trunc .d 0#64 = 0#64 from by decide]
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry ok inv (by omega)
    obtain ⟨post, pc, result, live, sp, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, eventPath_append, loopTrace, obs, trace, finish, mem, fill]
    exact ⟨pre.append post, pc, result, live, sp, rfl, rfl⟩

end Libp2p.ShellEvent.X86_64
