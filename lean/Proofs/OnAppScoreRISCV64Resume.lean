import Proofs.OnAppScoreRISCV64Child
import Proofs.PeerRISCV64Equal

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

theorem stack_loaded {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (loaded : Loaded c p s) (out : Outside p s t [c.stack]) : Loaded c p t := by
  have unchanged (text : Region) (away : physicalApart p c.stack text)
      (address : Address) (inside : text.Contains address) :
      (p.view t).byteAt address = (p.view s).byteAt address := by
    change (t.mem[(p.physical address).toNat]?).getD 0 = (s.mem[(p.physical address).toNat]?).getD 0
    rw [out]
    intro region mem
    simp only [List.mem_singleton] at mem
    subst region
    rintro ⟨a, ha, eq⟩
    exact away a ha address inside eq
  constructor
  · intro i hi
    exact (unchanged c.text b.stackText _ (region_contains_offset _ b.textValid i (by
      rw [image_length] at hi; change i < 44; omega))).trans (loaded.wrapper i hi)
  · intro i hi
    exact (unchanged c.peerText b.stackPeer _ (region_contains_offset _ b.peerValid i (by
      rw [Peer.RISCV64.image_length] at hi; change i < 72; omega))).trans (loaded.peer i hi)
  · intro i hi
    have len : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    exact (unchanged c.slotText b.stackSlot _ (region_contains_offset _ b.slotValid i (by
      change i < Slot.RISCV64.executableExtent; omega))).trans (loaded.slot i hi)

theorem after_child {c : Call} {p : Mapping} {s t u : Machine}
    (b : Boundary c p s) (pre : Prepared c p s t)
    (outside : Outside p t u [(child c p s).frame, (child c p s).out]) :
    Outside p s u [c.stack] := by
  apply pre.outside.trans
  intro a untouched
  apply outside
  intro reg member
  rintro ⟨addr,inside,eq⟩
  apply untouched c.stack (by simp)
  refine ⟨addr,?_,eq⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact childFrameSub inside
  · exact childOutSub b.stackValid inside

theorem keep_saved {c : Call} {p : Mapping} {s t u : Machine}
    (b : Boundary c p s) (outside : Outside p t u [(child c p s).frame, (child c p s).out])
    (off : Nat) (allowed : off = 0 ∨ off = 8 ∨ off = 24) :
    mappedBytes (p.view u) (c.frame + BitVec.ofNat 64 off) 8 =
    mappedBytes (p.view t) (c.frame + BitVec.ofNat 64 off) 8 := by
  apply outside.word_agree
  intro i hi reg hreg
  rintro ⟨a,ha,eq⟩
  rw [frame_offset, address_offset] at eq
  have fits : 64 + off + i < c.stack.size := by change _ < 96; omega
  have here := region_contains_offset _ b.stackValid _ fits
  have pos : (c.stack.base + BitVec.ofNat 64 (64 + off + i)).toNat =
      c.stack.base.toNat + (64 + off + i) := by
    have lim : c.stack.base.toNat + 96 ≤ 2^64 := b.stackValid
    change 64 + off + i < 96 at fits
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hreg
  rcases hreg with rfl | rfl
  · apply b.stackInjective _ _ (childFrameSub ha) here _ eq
    intro same
    have bound := ha.2
    rw [childFrameBase] at bound
    change a.toNat < c.stack.base.toNat + 64 at bound
    rw [same, pos] at bound
    omega
  · apply b.stackInjective _ _ (childOutSub b.stackValid ha) here _ eq
    intro same
    obtain ⟨lo,hi'⟩ := ha
    rw [childOutBase b.stackValid, same, pos] at lo hi'
    change _ < c.stack.base.toNat + 80 + 8 at hi'
    omega

structure Resumed (c : Call) (p : Mapping) (s u : Machine) : Prop where
  active : Active c p s u 6
  output : mappedBytes (p.view u) c.out 8 = c.score p s
  savedLink : mappedBytes (p.view u) (c.frame + 24#64) 8 = c.caller
  savedNode : mappedBytes (p.view u) c.frame 8 = c.node
  savedInput : mappedBytes (p.view u) (c.frame + 8#64) 8 = c.input
  outside : Outside p s u [c.stack]

theorem invoke_peer {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (loaded : Loaded c p s) (pre : Prepared c p s t) :
    ∃ u, Peer.RISCV64.ClosedExecution (child c p s) p (Peer.RISCV64.trace (child c p s) p t) t u ∧
      Resumed c p s u := by
  obtain ⟨u, steps, st, pc, _, sp, _, output, out⟩ :=
    Peer.RISCV64.traced_execution ⟨pre.boundary b, pre.loaded.peer, pre.loaded.slot⟩
  have frame := after_child b pre out
  have atPC : u.regs.get? .PC = some (sitePC c.base 6) := by
    change u.regs.get? .PC = some (sequential c.base 5) at pc
    rw [pc, pc_next c.base 5 6 rfl]
  refine ⟨u,steps,⟨pre.stable.trans (.ofChild st),stack_loaded b loaded frame,atPC,sp⟩,
    output.trans (pre.result b),?_,?_,?_,frame⟩
  · exact (keep_saved b out 24 (by decide)).trans pre.savedLink
  · simpa using (keep_saved b out 0 (by decide)).trans (by simpa using pre.savedNode :
      mappedBytes (p.view t) (c.frame + BitVec.ofNat 64 0) 8 = c.node)
  · exact (keep_saved b out 8 (by decide)).trans pre.savedInput

end Libp2p.OnAppScore.RISCV64
