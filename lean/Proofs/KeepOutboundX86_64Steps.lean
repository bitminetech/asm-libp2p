import Proofs.KeepOutboundX86_64Memory
import Proofs.KeepOutboundX86_64Blocks
import Requirements.KeepOutboundX86_64Access

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}

def plain (c : Context) (off : Val) : Event := (c.base+off,[])
def slotOp (c : Context) (off : Val) (w : Bool) (slot : Nat) : Event :=
  (c.base+off,[(w,c.slot slot,8)])
def element (c : Context) (off : Val) (w : Bool) (i : Nat) : Event :=
  (c.base+off,[(w,c.cell i,4)])
def incIndex (c : Context) (off : Val) : Event :=
  (c.base+off,[(false,c.slot 1,8),(true,c.slot 1,8)])

structure Steps (c : Context) (tr : List Event) (s t : Cpu) : Prop where
  run : Retires c.base tr s t
  safe : Safe c tr
  kept : Kept s t

theorem Steps.join {x y : List Event} (h : Steps c x s t) (r : Steps c y t u) :
    Steps c (x++y) s u := by
  refine ⟨h.run.append r.run,?_,h.kept.trans r.kept⟩
  intro ev mem
  exact (List.mem_append.mp mem).elim (h.safe ev) (r.safe ev)

theorem runBlock {pc pc' : Val} {r : Regs} {tr : List Event}
    (h : Block c.base pc t.regs t.mem tr pc' r m) (rip : t.rip = pc)
    (live : t.ms = none) (loaded : ImageLoaded c.base t.mem) :
    ∃ u, Retires c.base tr t u ∧ At pc' r m u ∧ Kept t u :=
  h t ⟨rip,live,rfl,rfl⟩ loaded

theorem slot_next (c : Context) (k : Nat) : c.slot k + 8 = c.slot (k+1) := by
  simp only [Context.slot,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem slot_prev (c : Context) (k : Nat) : c.slot (k+1) - 8 = c.slot k := by
  rw [← slot_next,BitVec.add_sub_cancel]

theorem slotPlus (c : Context) (i j : Nat) :
    c.slot i + BitVec.ofNat 64 (8*j) = c.slot (i+j) := by
  rw [Context.slot,Context.slot,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

end Libp2p.KeepOutbound.X86_64
