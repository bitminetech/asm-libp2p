import Proofs.PromiseDropPeerX86_64Steps
import Models.PromiseDropPeerX86_64Contract

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open PeerOther.X86_64 (load cmp branch zero)
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

open Libp2p.VarintPut.X86_64 (Observation)

def roll (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

def eventPath (s : Cpu) : List Nat → List Observation
  | [] => []
  | i :: rest => observationAt s i :: eventPath (stepEffect s i) rest

theorem eventPath_length (s : Cpu) (path : List Nat) :
    (eventPath s path).length = path.length := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih => simp [eventPath, ih]

theorem eventPath_append (s : Cpu) (front back : List Nat) :
    eventPath s (front ++ back) = eventPath s front ++ eventPath (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, eventPath, roll, ih]

def Located (rights : Rights) (base : Val) (s : Cpu) : List Nat → Prop
  | [] => True
  | i :: rest =>
      i < offsets.length ∧ s.rip = base + BitVec.ofNat 64 offsets[i]! ∧ permits rights s i ∧
      ImageLoaded base s.mem ∧ s.ms = none ∧
      Located rights base (stepEffect s i) rest

theorem roll_append (s : Cpu) (front back : List Nat) :
    roll s (front ++ back) = roll (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

theorem Located.append {rights : Rights} {base : Val} {s : Cpu} {front back : List Nat}
    (left : Located rights base s front) (right : Located rights base (roll s front) back) :
    Located rights base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨bound, pc, permit, image, live, next⟩ := left
    exact ⟨bound, pc, permit, image, live, ih next right⟩

theorem Located.firstReturn {rights : Rights} {base stop : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) (finishes : (roll s path).rip = stop)
    (code : CodeRights rights base)
    (outside : ∀ i ∈ offsets, base + BitVec.ofNat 64 i ≠ stop) :
    FirstReturn rights base stop s (eventPath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done s finishes
  | cons i rest ih =>
    obtain ⟨bound, pc, permits, loaded, live, next⟩ := ready
    have bound14 : i < 14 := bound
    have offset : offsets[i]! ∈ offsets := by rw [getElem!_pos offsets i bound]; exact List.getElem_mem bound
    have hit := fetch_site base s i bound loaded (by simpa only [getElem!_pos offsets i bound] using pc)
    have before : s.rip ≠ stop := pc ▸ outside _ offset
    exact .next ⟨i, bound14⟩ before live hit permits (by rw [pc]; exact code ⟨i,bound14⟩)
      (by change FirstReturn rights base stop (step instructions[i]! s) _ _
          rw [getElem!_pos instructions i (show i < instructions.length from bound14)]
          have effect : step instructions[i] s = stepEffect s i := instruction_effect ⟨i, bound14⟩ s live
          exact effect.symm ▸ ih next finishes)

private theorem preservedStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 14) :
    Preserved s (stepEffectWith back s i) := by
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Preserved, stepEffectWith, load, cmp, branch, zero, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem Preserved.trans {a b c : Cpu} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := ab
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bc
  exact ⟨b0.trans a0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16⟩

theorem Located.preserved {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) : Preserved s (roll s path) := by
  induction path generalizing s with
  | nil => simp [roll, Preserved]
  | cons i rest ih =>
    obtain ⟨bound, _, _, _, _, tail⟩ := ready
    exact (preservedStep s backDelta i bound).trans (ih tail)

theorem setup {r : Rights} {b : Val} {s : Cpu} {n o : Nat}
    (e : Boundary r b s n o) :
    let t := roll s [0,1,2,3]
    Located r b s [0,1,2,3] ∧ t.rip = b + 18#64 ∧ t.ms = none ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rax = table s o ∧
    t.regs.rcx = BitVec.ofNat 64 capacity ∧ t.regs.rsi = peer s ∧
    eventPath s [0,1,2,3] = setupTrace b s.regs.rdi s.regs.rsi := by
  simp [Located, offsets, permits, roll, stepEffect, stepEffectWith, load, Cpu.setReg,
    Cpu.setRip, Cpu.setFlags, Regs.set, Value.writeView, BitVec.add_assoc,
    e.entry, e.live, e.codeImage, e.readKey,
    peer, capacity, table, eventPath, observationAt, setupTrace, instructions, sites]
  refine ⟨e.readOffset,?_,by decide +kernel⟩
  have h : s.mem.readSize .q (s.regs.rdi + 1440#64) = BitVec.ofNat 64 o := e.headerOffset
  rw [h,BitVec.add_comm]

end Libp2p.PromiseDropPeer.X86_64
