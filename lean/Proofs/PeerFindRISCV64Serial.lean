import Requirements.PeerFindRISCV64Equal
import Proofs.PeerFindRISCV64Header

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

def trace (base : Address) (a : Args) (id : PeerID) (es : List Entry) : List Event :=
  (((plain base 0 :: spillTrace base a.sp 13) ++ headerTrace base a.node a.size) ++
    loopTrace base a.sp a.node a.query id a.table es) ++ exitTrace base a.sp a.out

variable {l : Layout} {a : Args} {ra : Address} {id : PeerID} {es : List Entry} {s : Machine}

theorem Invocation.spillApart (h : Invocation l a ra id es s) :
    ∀ k < 13, ∀ x < 8, ∀ y < 8, l.p.physical (a.out + BitVec.ofNat 64 x) ≠
      l.p.physical (slot a.sp k + BitVec.ofNat 64 y) := by
  intro k hk x hx y hy
  apply h.separate x hx
  have fit := h.stackRoom
  have room := BitVec.isLt a.top
  unfold Args.stackRegion Region.Contains slot Args.sp
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  rw [show (192 : Address).toNat = 192 from rfl, show (176 : Address).toNat = 176 from rfl]
  omega

set_option maxHeartbeats 1600000 in
theorem serial (h : Invocation l a ra id es s) :
    ∃ t, Segment l s t (490 * es.length + 40) (trace l.base a id es) ∧
      Frame l.p l.writes s t ∧ ABI l s t a.top ra ∧ ResultOK l a id es t := by
  have start : At l s 0 s := ⟨h.code,⟨Stable.refl _ _,fun _ _ => rfl⟩,h.pc⟩
  obtain ⟨u,entry,h14,saved,ptr,same⟩ := allocate start h.stackTop h.registers h.stack
  obtain ⟨v,loads,h21,live⟩ := header h14 ptr saved
    ((same .x10 (by decide)).trans h.node) ((same .x11 (by decide)).trans h.query)
    ((same .x12 (by decide)).trans h.size) ((same .x13 (by decide)).trans h.out)
    h.length h.offset h.count
  obtain ⟨w,scan,answer⟩ := loop h.stack h.input es a.table h21 live h.rows h.layout.countFits
  obtain ⟨t,exit,frame,abi,status,result⟩ := publish answer.pc h.stack answer.ptr h.returnPC
    h.returnEven answer.saved answer.output answer.result h.output h.spillApart
  rw [search_reference] at result
  exact ⟨t,(((entry.append loads).append scan).append exit).weaken (by omega),
    frame,abi,status,result⟩

#print axioms serial

end Libp2p.PeerFind.RISCV64
