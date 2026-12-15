import Proofs.PromiseAddX86_64Segments
import Proofs.PromiseAddReference
import Requirements.PromiseAddX86_64Equal

namespace Libp2p.PromiseAdd.X86_64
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

theorem Ready.field {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (b : Boundary rights base s q)
    (d : Nat) (align : d % 8 = 0) (h : d < 64) :
    m.readSize .q (s.regs.rdi + BitVec.ofNat 64 d) = q.word d := by
  rw [← b.fields d align h]
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  exact r.outside _ (fun owned => (b.separate _ owned).2.1
    ⟨d+j,by omega,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩)

end Libp2p.PromiseAdd.X86_64
