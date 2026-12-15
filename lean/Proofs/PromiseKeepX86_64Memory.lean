import Proofs.PromiseKeepX86_64Segments
import Proofs.PromiseKeepReference
import Requirements.PromiseKeepX86_64Equal

namespace Libp2p.PromiseKeep.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

structure Ready (base : Val) (s : Cpu) (q : Request) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  outside : ∀ a, ¬owned s q a → m.read a = s.mem.read a

theorem Ready.update {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m n : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (same : ∀ a, ¬owned s q a → n.read a = m.read a) :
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
    exact same _ (fun h => (entry.separate _ h).2.2 ⟨i,hi,rfl⟩)
  · exact fun a h => (same a h).trans (r.outside a h)

theorem Ready.store {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (b : Boundary rights base s q) {p : Val}
    (inside : InTable s.regs.rsi p) (d : Nat) (hd : d ≤ 48) (v : Val) :
    Ready base s q (m.writeSize .q (p + BitVec.ofNat 64 d) v) := by
  apply r.update b
  intro a outside
  apply patchOutside
  rintro ⟨j,hj,rfl⟩
  exact outside (fits inside hd hj)

def Unseen (s : Cpu) (m : Mem) (idx : Nat) : Prop :=
  ∀ a, Ahead s.regs.rsi idx a → m.read a = s.mem.read a

theorem Ready.mark {rights : Rights} {b : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready b s q m) (entry : Boundary rights b s q) {p : Val}
    (inside : InTable s.regs.rsi p) :
    Ready b s q (m.writeSize .q p free) := by
  simpa using r.store entry inside 0 (by decide) free

theorem Unseen.mark {s : Cpu} {m : Mem} {idx : Nat} {p : Val}
    (u : Unseen s m idx) (atRow : p = record s.regs.rsi idx) :
    Unseen s (m.writeSize .q p free) (idx+1) := by
  intro a h
  refine Eq.trans ?_ (u a h.weaken)
  apply patchOutside
  rintro ⟨j,hj,eq⟩
  exact h.apart atRow hj eq

theorem Unseen.readRow {rights : Rights} {b : Val} {s : Cpu} {q : Request} {m : Mem} {idx : Nat} {p : Val}
    (u : Unseen s m idx) (_entry : Boundary rights b s q) (atRow : p = record s.regs.rsi idx)
    (lt : idx < capacity) :
    m.readSize .q p = s.mem.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  exact u _ ⟨idx,Nat.le_refl _,lt,0+j,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem Unseen.readLength {rights : Rights} {b : Val} {s : Cpu} {q : Request} {m : Mem} {idx : Nat} {p : Val}
    (u : Unseen s m idx) (_entry : Boundary rights b s q) (atRow : p = record s.regs.rsi idx)
    (lt : idx < capacity) :
    m.readSize .q (p+16) = s.mem.readSize .q (p+16) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  exact u _ ⟨idx,Nat.le_refl _,lt,16+j,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem Ready.readByte {rights : Rights} {b : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready b s q m) (entry : Boundary rights b s q) (i : Nat) (hi : i < q.count) :
    m.read (s.regs.rdi + BitVec.ofNat 64 i + 8) = s.mem.read (s.regs.rdi + BitVec.ofNat 64 i + 8) := by
  have upper := entry.valid.2.1
  exact r.outside _ (fun h => (entry.separate _ h).2.1
    ⟨i+8,by omega,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩)

theorem Unseen.readID {rights : Rights} {b : Val} {s : Cpu} {q : Request} {m : Mem} {idx : Nat} {p : Val}
    (u : Unseen s m idx) (entry : Boundary rights b s q) (atRow : p = record s.regs.rsi idx)
    (lt : idx < capacity) (i : Nat) (hi : i < q.count) :
    m.read (p + BitVec.ofNat 64 i + 24) = s.mem.read (p + BitVec.ofNat 64 i + 24) := by
  have upper := entry.valid.2.1
  exact u _ ⟨idx,Nat.le_refl _,lt,i+24,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩

end Libp2p.PromiseKeep.X86_64
