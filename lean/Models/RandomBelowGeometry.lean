import Models.RandomBlockBounds
import Reference.RandomBelow

namespace Libp2p.RandomBelow
open Crypto.Baseline (Region)

structure Layout where
  wrapper : Region
  child : RandomBlock.Layout
  slot : Word
  size : Nat

namespace Layout

def pack (q : Layout) := q.child.dst
def selection (q : Layout) : Region := ⟨q.slot, 8⟩
def localArea (q : Layout) : Region := ⟨q.pack, q.size⟩

structure Valid (q : Layout) : Prop where
  wrapper : q.wrapper.Valid
  child : q.child.Valid
  aligned : q.slot.toNat % 8 = 0
  slot : q.selection.Valid
  localArea : q.localArea.Valid
  disjoint : q.wrapper.Disjoint q.child.wrapper
  code : q.wrapper.Disjoint q.child.callee
  textStack : q.wrapper.Disjoint q.child.owned
  textState : q.wrapper.Disjoint q.child.input
  textSlot : q.wrapper.Disjoint q.selection
  textLocal : q.wrapper.Disjoint q.localArea
  slotState : q.selection.Disjoint q.child.input
  slotLocal : q.selection.Disjoint q.localArea
  slotStack : q.selection.Disjoint q.child.owned
  slotDraw : q.selection.Disjoint q.child.wrapper
  slotSHA : q.selection.Disjoint q.child.callee
  localState : q.localArea.Disjoint q.child.input
  localStack : q.localArea.Disjoint q.child.owned
  localDraw : q.localArea.Disjoint q.child.wrapper
  localSHA : q.localArea.Disjoint q.child.callee

structure Access (q : Layout) (m : Arm64.Memory) : Prop where
  child : q.child.Access m
  localRead : ∀ a, q.localArea.Contains a → m.canRead a 1 = true
  localWrite : ∀ a, q.localArea.Contains a → m.canWrite a 1 = true
  read : ∀ a, q.selection.Contains a → m.canRead a 1 = true
  write : ∀ a, q.selection.Contains a → m.canWrite a 1 = true

end Layout
end Libp2p.RandomBelow
