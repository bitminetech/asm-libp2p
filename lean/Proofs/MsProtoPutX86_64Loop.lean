import Proofs.MsProtoPutX86_64Segments
import Proofs.MsProtoPutReference
import Requirements.MsProtoPutX86_64Equal

namespace Libp2p.MsProtoPut.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

theorem input_inside {q : Request} {i : Nat} (r : Word) (hi : i < q.count) :
    Region r q.span (source r q + displacement i) :=
  ⟨q.offset + i, by unfold Request.span; omega, by
    simp only [source, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem output_inside {q : Request} {i : Nat} (dst : Word) (v : Valid q) (hi : i < q.count) :
    Region dst 144 (dest dst q + displacement i) := by
  have cap := (bounds v).2
  unfold Request.total Request.length at cap
  exact ⟨8 + q.width + i, by omega, by
    simp only [dest, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem newline_inside {q : Request} {i : Nat} (dst : Word) (v : Valid q) (hi : i = q.count) :
    Region dst 144 (dest dst q + displacement i) := by
  have cap := (bounds v).2
  unfold Request.total Request.length at cap
  exact ⟨8 + q.width + i, by omega, by
    simp only [dest, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Val) (s : Cpu) (q : Request) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  body : ∀ i, i < q.count → m.read (source s.regs.rsi q + displacement i) = q.payload i
  outside : ∀ a, ¬Region s.regs.rdx 144 a → m.read a = s.mem.read a

theorem Ready.update {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m n : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (same : ∀ a, ¬Region s.regs.rdx 144 a → n.read a = m.read a) :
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
  · intro i hi
    rw [← r.body i hi]
    exact same _ (fun h => (entry.separate _ h).2.1 (input_inside _ hi))
  · exact fun a h => (same a h).trans (r.outside a h)

theorem Ready.byte {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem} {p : Val}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (target : Region s.regs.rdx 144 p) (v : BitVec 8) : Ready base s q (m.write p v) := by
  apply r.update entry
  intro a h
  exact Mem.read_write_ne _ _ _ _ (fun e => h (e.symm ▸ target))

theorem Ready.size {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q) (v : Val) :
    Ready base s q (m.writeSize .q s.regs.rdx v) := by
  apply r.update entry
  intro a h
  apply patchOutside
  rintro ⟨i,hi,eq⟩
  exact h ⟨i,by omega,eq⟩

def loopSites : Nat → List Nat
  | 0 => [16,17,22,23,24]
  | n+1 => [16,17,18,19,20,21] ++ loopSites n

structure Invariant (base : Val) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base + 62#64
  live : t.ms = none
  ready : Ready base s q t.mem
  query : t.regs.rsi = source s.regs.rsi q
  cursor : t.regs.rax = displacement i
  address : t.regs.r9 = dest s.regs.rdx q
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

private theorem oneState (d : Val) (back : 82#64 + d = 62#64)
    {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights base s q) (inv : Invariant base s q t i)
    (inside : i < q.count) :
    let path := [16,17,18,19,20,21]
    let p := dest s.regs.rdx q + displacement i
    Invariant base s q (foldWith d t path) (i+1) ∧
    (foldWith d t path).mem = t.mem.write p (q.payload i) := by
  have after := inv.ready.byte entry (output_inside _ entry.valid inside) (q.payload i)
  have ne := displacement_ne entry.valid inside
  dsimp only
  constructor
  all_goals try apply Invariant.mk
  all_goals
    simp [foldWith, stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, inv.pc, inv.live, inv.cursor, inv.query, inv.ready.body i inside, entry.readBody i inside, inv.address, inv.length, inv.stack,
      eqFlag, ne, BitVec.add_assoc, back, entry.branches.loop, after, displacement_next]
  all_goals first | exact after | exact displacement_next i

private theorem one {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights base s q) (inv : Invariant base s q t i)
    (inside : i < q.count) :
    let path := [16,17,18,19,20,21]
    let p := dest s.regs.rdx q + displacement i
    Located rights base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.write p (q.payload i) ∧
    eventPath t path = [plain base 62 3, plain base 65 2,
      ⟨base+67,5,some (source s.regs.rsi q + displacement i,1),none⟩, ⟨base+72,4,none,some (p,1)⟩,
      plain base 76 4, plain base 80 2] := by
  have after := inv.ready.byte entry (output_inside _ entry.valid inside) (q.payload i)
  have grant := entry.write _ (output_inside _ entry.valid inside)
  have ne := displacement_ne entry.valid inside
  have state := oneState backDelta (by decide +kernel) entry inv inside
  dsimp only at state ⊢
  rw [fold_eq] at state
  refine ⟨?_, state.1, state.2, ?_⟩
  all_goals
    simp [Located, offsets, permits, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, inv.pc, inv.live, inv.cursor, inv.query, inv.ready.body i inside, entry.readBody i inside, inv.address, inv.length, inv.stack,
      eqFlag, ne, BitVec.add_assoc, inv.ready.code, grant, after.code]
  all_goals repeat' first | apply And.intro | exact after.code | exact grant

theorem copyBody {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {i n : Nat}
    (entry : Boundary rights base s q) (inv : Invariant base s q t i)
    (left : i + n = q.count) :
    let f := roll t (loopSites n)
    let p := dest s.regs.rdx q
    Located rights base t (loopSites n) ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
    f.regs.rax = 0#64 ∧ f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧
    Ready base s q f.mem ∧ f.mem = fill q Mem.write p i t.mem n ∧ eventPath t (loopSites n) = loopTrace base (source s.regs.rsi q) p s.regs.rsp i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.count := by rw [Nat.add_zero] at left; rw [left]; rfl
    have hit := newline_inside s.regs.rdx entry.valid (by omega : i = q.count)
    have after := inv.ready.byte entry hit 10#8
    have grant := entry.write _ hit
    rw [eq] at after grant
    simp [loopSites, loopTrace, Located, offsets, permits, roll, eventPath, observationAt, plain,
      instructions, sites, stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, zero, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth, inv.pc, inv.live, inv.stack, inv.cursor,
      inv.length, eqFlag, eq, inv.ready, inv.ready.code, inv.ready.link, entry.branches.finish, entry.canonicalRet,
      entry.readReturn, widened, fill, inv.address, after.code, after.link, after, grant, BitVec.add_assoc, show Value.trunc .d 0#64 = 0#64 from by decide]
    all_goals repeat' first | apply And.intro | exact after | exact after.code | exact grant
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry inv (by omega)
    obtain ⟨post, pc, result, live, sp, ready, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, eventPath_append, loopTrace, obs, trace, finish, mem, fill]
    rw [finish, mem] at ready
    exact ⟨pre.append post, pc, result, live, sp, ready, rfl, rfl⟩

end Libp2p.MsProtoPut.X86_64
