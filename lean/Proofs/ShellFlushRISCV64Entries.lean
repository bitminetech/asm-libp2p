import Models.ShellFlushRISCV64Report
import Proofs.ShellConnEventRISCV64Equal
import Proofs.ShellDropRISCV64Equal
import Proofs.ShellFlushRISCV64Hold
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

structure Header (p : Placement) (q : Args) (t : Machine) (n : Nat) : Prop where
  extent : readAt p t q.events = word q.request.extent
  offset : readAt p t (q.events+8) = word q.request.offset
  count : readAt p t (q.events+16) = word n

theorem eventEntry (b : Boundary p s base state stop) (linked : Linked p s base state)
    (l : Live p s base t 59) (same : Same (owned p state) s t)
    (space : 64 ≤ state.request.room) {n : Nat} (fit : n ≤ state.used)
    (sp : t.regs.get? .x2 = some state.frame)
    (a : t.regs.get? .x10 = some state.events)
    (d : t.regs.get? .x11 = some (descriptor state))
    (h : Header p state t (sentEvent state.request n).count)
    (kind : readAt p t (state.frame+word 112) = 5#64)
    (handle : readAt p t (state.frame+word 120) = state.request.handle)
    (value : readAt p t (state.frame+word 128) = word n) :
    ShellConnEvent.RISCV64.Boundary p (invoked59 base t) (eventBase base) state.events
      (descriptor state) (base+240) (sentEvent state.request n) := by
  have grants := linked.eventAccess _ (invoked59Stable (base := base) l.stable) n fit
  have ok := reserved b.valid space n 0
  have md := descriptorPos b
  have hi := linked.addressable
  unfold Args.extent at hi
  refine ⟨ok.1,b.eventExtent,b.eventAligned,linked.eventExtent,?_,?_,?_,
    ?_,?_,invoked59Link base t,⟨state.frame,?_,stack16 b⟩,?_,evenOffset base 240 b.even (by decide),
    eventOutside base,md.2,h.extent,h.offset,h.count,kind,?_,?_,
    grants.profile,grants.fetch,grants.read,grants.readUnmasked,grants.dataProfile,
    grants.write,grants.contiguous,grants.ordinaryOutput,grants.outputCodeApart,
    grants.outputQueryApart,grants.outputReturnApart,b.eventDistinct⟩
  · change (descriptor state).toNat + 24 ≤ 2^64; omega
  · intro i bound
    exact (Same.code same linked.eventFree i bound).trans (linked.eventCode i bound)
  · rw [invoked59,read_put]
  · exact (invoked59Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans a
  · exact (invoked59Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans d
  · exact (invoked59Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans sp
  · have ev := b.even
    rw [eventBase,BitVec.toNat_sub]
    change (2^64 - 192 + base.toNat)%2^64%2 = 0
    omega

  · change readAt p t (state.frame + 112#64 + 8#64) = state.request.handle
    rw [BitVec.add_assoc]
    exact handle
  · change readAt p t (state.frame + 112#64 + 16#64) = word n
    rw [BitVec.add_assoc]
    exact value

theorem dropEntry (b : Boundary p s base state stop) (linked : Linked p s base state)
    (l : Live p s base t 69) (same : Same (owned p state) s t)
    (space : 64 ≤ state.request.room) {n e : Nat} (fit : n ≤ state.used)
    (sp : t.regs.get? .x2 = some state.frame)
    (a : t.regs.get? .x10 = some state.ctx)
    (d : t.regs.get? .x11 = some state.events)
    (h : Header p state t (closedEvent state.request n e).count)
    (addr : t.regs.get? .x12 = some (descriptor state))
    (socket : readAt p t state.ctx = state.lease.socket)
    (handle : readAt p t (state.ctx+8) = state.request.handle)
    (value : readAt p t (state.frame+word 112) = word e) :
    ShellDrop.RISCV64.Boundary p (invoked69 base t) (dropBase base) state.events
      state.ctx (descriptor state) (base+280) (closedEvent state.request n e) state.lease := by
  have grants := linked.dropAccess _ (invoked69Stable (base := base) l.stable) n e fit
  have ok := reserved b.valid space n e
  have md := descriptorPos b
  have hi := linked.addressable
  unfold Args.extent at hi
  refine ⟨ok.2.2.1,rfl,b.eligible,md.2,?_,?_,b.eventExtent,b.eventAligned,linked.dropExtent,?_,?_,?_,
    ?_,?_,invoked69Link base t,⟨state.frame,?_,stack16 b⟩,?_,evenOffset base 280 b.even (by decide),
    dropOutside base,b.stateAligned,h.extent,h.offset,h.count,socket,handle,value,
    grants.profile,grants.fetch,grants.read,grants.readUnmasked,grants.dataProfile,
    grants.write,grants.contiguous,grants.ordinaryOutput,grants.outputCodeApart,
    grants.outputErrorApart,grants.outputReturnApart,?_,?_,b.eventDistinct⟩
  · change (descriptor state).toNat + 8 ≤ 2^64; omega
  · exact (invoked69Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans addr
  · change state.ctx.toNat + 32 ≤ 2^64; omega
  · intro i bound
    exact (Same.code same linked.dropFree i bound).trans (linked.dropCode i bound)
  · rw [invoked69,read_put]
  · exact (invoked69Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans d
  · exact (invoked69Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans a
  · exact (invoked69Regs (base := base) (t := t) _ (by decide) (by decide) (by decide)).trans sp
  · have ev := b.even
    rw [dropBase,BitVec.toNat_sub]
    change (2^64 - 128 + base.toNat)%2^64%2 = 0
    omega

  · intro i hi j hj eq
    exact (b.eventSeparate _ ⟨i,hi,rfl⟩).1 ⟨j,by unfold Args.extent; omega,eq⟩
  · intro i hi j hj eq
    exact b.distinct i (by unfold Args.extent; omega) j (by unfold Args.extent; omega) eq

end Libp2p.ShellFlush.RISCV64
