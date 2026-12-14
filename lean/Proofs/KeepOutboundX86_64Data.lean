import Proofs.KeepOutboundX86_64Memory
import Proofs.KeepOutboundX86_64Blocks

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)

structure Core (c : Context) (s : Cpu) (ps : List Peer) (m : Mem) : Prop where
  outside : Outside c s.mem m
  contents : Contents c m ps
  perm : ps.Perm c.input.peers

theorem Core.initial (e : Entry c s) : Core c s c.input.peers s.mem :=
  ⟨fun _ _ _ => rfl,e.list,.refl _⟩

theorem Core.push (h : Core c s ps m) (e : Entry c s) (hk : k < 14) (v : Val) :
    Core c s ps (m.writeSize .q (c.slot k) v) :=
  ⟨h.outside.push hk v,h.contents.push e hk v h.perm.length_eq,h.perm⟩

def saved (s : Cpu) : Nat → Val
  | 8 => s.regs.r15
  | 9 => s.regs.r14
  | 10 => s.regs.r13
  | 11 => s.regs.r12
  | 12 => s.regs.rbp
  | _ => s.regs.rbx

def Saved (c : Context) (s : Cpu) (m : Mem) : Prop :=
  ∀ i, 8 ≤ i → i < 14 → m.readSize .q (c.slot i) = saved s i

theorem Saved.push (h : Saved c s m) (hk : k < 8) (v : Val) :
    Saved c s (m.writeSize .q (c.slot k) v) := by
  intro i lo hi
  rw [unchanged _ _ (by omega) (by omega) (by omega)]
  exact h i lo hi

structure Data (c : Context) (s : Cpu) (ps : List Peer) (m : Mem) : Prop extends Core c s ps m where
  savedRegs : Saved c s m
  node : m.readSize .q (c.slot 4) = c.node
  quota : (m.readSize .q (c.slot 3)).toNat = c.input.quota

theorem Data.push (h : Data c s ps m) (e : Entry c s)
    (hk : k < 8) (n3 : k ≠ 3) (n4 : k ≠ 4) (v : Val) :
    Data c s ps (m.writeSize .q (c.slot k) v) := by
  refine ⟨h.toCore.push e (by omega) _,h.savedRegs.push hk _,?_,?_⟩
  · rw [unchanged _ _ (by omega) (by omega) (by omega),h.node]
  · rw [unchanged _ _ (by omega) (by omega) (by omega),h.quota]

structure Live (c : Context) (s : Cpu) (ps : List Peer) (t : Cpu) : Prop where
  data : Data c s ps t.mem
  running : t.ms = none
  sp : t.regs.rsp = c.slot 1
  kept : Kept s t

structure Body (c : Context) (s : Cpu) (q : Cursor) (t : Cpu) : Prop extends Live c s q.peers t where
  array : t.regs.rbx = c.array
  held : t.regs.rbp.toNat = prefixSize c.input
  size : t.regs.r12.toNat = c.input.peers.length
  total : t.regs.r13.toNat = q.total
  forward : (t.mem.readSize .q (c.slot 1)).toNat = q.i
  reverse : q.phase ≠ .count → (t.mem.readSize .q (c.slot 2)).toNat = q.j

def headPC : Phase → Val
  | .count => 56
  | .forward => 116
  | .reverse => 174

def Inv (c : Context) (s : Cpu) (q : Cursor) (t : Cpu) :=
  Body c s q t ∧ t.rip = c.base + headPC q.phase

def Done (c : Context) (s : Cpu) (ps : List Peer) (t : Cpu) :=
  Live c s ps t ∧ t.rip = c.base + 263

theorem Body.loaded (h : Body c s q t) (e : Entry c s) : ImageLoaded c.base t.mem :=
  h.data.outside.loaded e

theorem Body.same (h : Body c s q t) (live : u.ms = none) (mem : u.mem = t.mem)
    (kept : Kept t u) (sp : u.regs.rsp = t.regs.rsp) (array : u.regs.rbx = t.regs.rbx)
    (held : u.regs.rbp = t.regs.rbp) (size : u.regs.r12 = t.regs.r12)
    (total : u.regs.r13 = t.regs.r13) : Body c s q u := by
  refine ⟨⟨mem.symm ▸ h.data,live,sp.trans h.sp,h.kept.trans kept⟩,array.trans h.array,
    congrArg BitVec.toNat held |>.trans h.held,congrArg BitVec.toNat size |>.trans h.size,
    congrArg BitVec.toNat total |>.trans h.total,?_,?_⟩
  · rw [mem,h.forward]
  · rw [mem];exact h.reverse

end Libp2p.KeepOutbound.X86_64
