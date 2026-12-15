import Proofs.PromiseAddX86_64Found
import Requirements.PromiseAddX86_64Equal

namespace Libp2p.PromiseAdd.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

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

def loopSites : List Bool → List Nat
  | [] => [2,3,26,27]
  | v :: tail => if v then [2,3,4,5,6] ++ foundSites else [2,3,4,5,6,7,8,9] ++ loopSites tail

structure Invariant (b : Val) (s t : Cpu) (p : Val) (n : Nat) : Prop where
  pc : t.rip = b + 12
  live : t.ms = none
  input : t.regs.rdi = s.regs.rdi
  output : t.regs.rsi = p
  link : t.regs.rsp = s.regs.rsp
  count : t.regs.rcx = BitVec.ofNat 64 n
  none : t.regs.r8 = free
  same : t.mem = s.mem

private theorem hit {rights : Rights} {b : Val} {s t : Cpu} {q : Request} {p peer : Val} {n : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s t p (n+1))
    (bound : n+1 ≤ capacity) (inside : InTable s.regs.rsi p)
    (value : s.mem.readSize .q p = peer) (matchPeer : peer = free) :
    let path := [2, 3, 4, 5, 6]
    let u := roll t path
    Located rights b t path ∧ eventPath t path = [plain b 12 4,
      plain b 16 2,
      ⟨(b + 18),3,some (p,8),none⟩,
      plain b 21 3,
      plain b 24 2] ∧
    u.rip = b + 36 ∧
    u.ms = none ∧
    u.regs.rdi = s.regs.rdi ∧
    u.regs.rsi = p ∧
    u.regs.rsp = s.regs.rsp ∧
    u.mem = s.mem := by
  have grant := entry.readRow p inside
  have nonzero := remaining bound
  simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same,
      entry.codeImage, eqFlag, entry.branches.loop, entry.branches.found, BitVec.add_assoc, grant, nonzero, value, matchPeer]

private theorem advance (d : Val) (back : 36#64 + d = 12#64)
    {rights : Rights} {b : Val} {s t : Cpu} {q : Request} {p peer : Val} {n : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s t p (n+1))
    (bound : n+1 ≤ capacity) (_inside : InTable s.regs.rsi p)
    (value : s.mem.readSize .q p = peer) (matchPeer : peer ≠ free) :
    Invariant b s (foldWith d t [2, 3, 4, 5, 6, 7, 8, 9]) (p + 56) n := by
  have nonzero := remaining bound
  constructor <;>
    simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same,
      entry.codeImage, eqFlag, entry.branches.loop, entry.branches.found, BitVec.add_assoc, nonzero, value, matchPeer, back]
  all_goals exact decrease n

private theorem miss {rights : Rights} {b : Val} {s t : Cpu} {q : Request} {p peer : Val} {n : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s t p (n+1))
    (bound : n+1 ≤ capacity) (inside : InTable s.regs.rsi p)
    (value : s.mem.readSize .q p = peer) (matchPeer : peer ≠ free) :
    let path := [2, 3, 4, 5, 6, 7, 8, 9]
    let u := roll t path
    Located rights b t path ∧ eventPath t path = [plain b 12 4,
      plain b 16 2,
      ⟨(b + 18),3,some (p,8),none⟩,
      plain b 21 3,
      plain b 24 2,
      plain b 26 4,
      plain b 30 4,
      plain b 34 2] ∧
    Invariant b s u (p + 56) n := by
  have grant := entry.readRow p inside
  have nonzero := remaining bound
  have after := advance backDelta (by decide +kernel) entry inv bound inside value matchPeer
  rw [fold_eq] at after
  refine ⟨?_, ?_, after⟩
  all_goals
    simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same,
      entry.codeImage, eqFlag, entry.branches.loop, entry.branches.found, BitVec.add_assoc, grant, nonzero, value, matchPeer]

theorem scan_table {rights : Rights} {b : Val} {s t : Cpu} {q : Request} {p : Val}
    (entry : Boundary rights b s q) (peers : List Word) (inv : Invariant b s t p peers.length)
    (idx : Nat) (atRow : p = record s.regs.rsi idx) (remaining : idx + peers.length = capacity)
    (rows : Table (s.mem.readSize .q) p peers) :
    let flags := peers.map (· == free)
    let path := loopSites flags
    let f := roll t path
    Located rights b t path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧
    Ready b s q f.mem ∧ f.mem = (match vacancy p peers with
      | none => s.mem
      | some row => insert store row q s.mem) ∧
    eventPath t path = loopTrace b s.regs.rdi p s.regs.rsp flags := by
  induction peers generalizing t p idx with
  | nil =>
    have init : Ready b s q s.mem := ⟨entry.codeImage, rfl, fun _ _ => rfl⟩
    simp [loopSites, loopTrace, vacancy, scan, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide,
      inv.pc, inv.count, inv.live, inv.same, inv.link, init, BitVec.add_assoc,
      entry.codeImage, entry.branches.finish, entry.readReturn, entry.canonicalRet, eqFlag]
  | cons peer tail ih =>
    simp only [List.length_cons] at remaining inv
    obtain ⟨value,rest⟩ := rows
    have inside : InTable s.regs.rsi p := ⟨idx,by omega,atRow⟩
    by_cases matchPeer : peer = free
    · obtain ⟨pre,trace,pc,live,input,output,link,same⟩ :=
        hit entry inv (by omega) inside value matchPeer
      have post := found entry inside pc live input output link same
      obtain ⟨path,done⟩ := post
      simp only [List.map_cons, loopSites, beq_iff_eq, matchPeer, ↓reduceIte, vacancy,
        roll_append, eventPath_append, trace, loopTrace, scan] at done ⊢
      exact ⟨pre.append path, done.1, done.2.1, done.2.2.1, done.2.2.2.1, done.2.2.2.2.1,
        done.2.2.2.2.2.1, by rw [done.2.2.2.2.2.2]⟩
    · obtain ⟨pre,trace,after⟩ := miss entry inv (by omega) inside value matchPeer
      have post := ih after (idx+1) (by rw [atRow]; exact next _ _) (by omega) rest
      obtain ⟨path,done⟩ := post
      simp only [List.map_cons, loopSites, beq_iff_eq, matchPeer, ↓reduceIte, vacancy,
        roll_append, eventPath_append, trace, loopTrace, scan] at done ⊢
      exact ⟨pre.append path, done.1, done.2.1, done.2.2.1, done.2.2.2.1, done.2.2.2.2.1,
        done.2.2.2.2.2.1, by rw [done.2.2.2.2.2.2]; rfl⟩

end Libp2p.PromiseAdd.X86_64
