import Proofs.KeepOutboundARM64Body

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

def indexed (r : Reg) : AddrMode := .RegOffset (.gpr 19) r .UXTX 2

theorem cellAddress (arr : t.readReg64 (.gpr 19) = c.array) (r : Reg)
    (ix : (t.readReg64 r).toNat = i) : (evalAddrMode t (indexed r)).1 = c.cell i := by
  change t.readReg64 (.gpr 19) + (t.readReg64 r <<< (2:Nat)) = _
  rw [arr,Context.cell,← ix,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  change c.array + t.readReg64 r * 4 = c.array + 4 * t.readReg64 r
  rw [BitVec.mul_comm]

theorem loadPeer (e : Entry c s) (h : Body c s q t) (site : Fin words.length)
    (pc : t.pc = atSite c.base site.val) (r dest : Reg) (ix : (t.readReg64 r).toNat = i)
    {v : Peer} (cell : q.peers[i]? = some v)
    (decode : instructions[site.val]! = .ldr .W32 .W32 false dest (indexed r)) :
    Steps c [element c site.val i false] t ((t.writeReg64 dest (v.setWidth 64)).advancePC) := by
  have addr := cellAddress h.array r ix
  have lt : i < c.input.peers.length := h.data.perm.length_eq ▸ (List.getElem?_eq_some_iff.mp cell).choose
  have grant : t.mem.canRead (evalAddrMode t (indexed r)).1 4 = true := by
    rw [addr];exact h.data.frame.readable _ _ (e.listRead i lt)
  have step := stepAt h.data.frame.image h.running site pc decode grant
  have effect : (program c.base).evalInst (.ldr .W32 .W32 false dest (indexed r)) t =
      (t.writeReg64 dest (v.setWidth 64)).advancePC := by
    change (if !t.mem.canRead (evalAddrMode t (indexed r)).1 4 then _ else _) = _
    simp only [grant,Bool.not_true,Bool.false_eq_true,if_false]
    change (t.writeReg .W32 dest (t.mem.readSized .W32 false (evalAddrMode t (indexed r)).1)).advancePC = _
    rw [addr]
    simp [Memory.readSized,State.writeReg,h.data.contents i v cell]
  rw [effect] at step
  apply Step.element lt
  change Step c.base site.val _ _ (some ⟨(evalAddrMode t (indexed r)).1,4,false⟩) at step
  rw [addr] at step
  exact step

theorem storePeer (e : Entry c s) (fr : Frame c s t.mem) (live : t.status = .Running)
    (arr : t.readReg64 (.gpr 19) = c.array) (site : Fin words.length)
    (pc : t.pc = atSite c.base site.val) (r src : Reg) (ix : (t.readReg64 r).toNat = i)
    (lt : i < c.input.peers.length) {v : Peer} (val : t.readReg64 src = v.setWidth 64)
    (decode : instructions[site.val]! = .str .W32 src (indexed r)) :
    Steps c [element c site.val i true] t ((t.setMem (t.mem.write32 (c.cell i) v)).advancePC) := by
  have addr := cellAddress arr r ix
  have grant : t.mem.canWrite (evalAddrMode t (indexed r)).1 4 = true := by
    rw [addr];exact fr.writable _ _ (e.listWrite i lt)
  have step := stepAt fr.image live site pc decode grant
  have effect : (program c.base).evalInst (.str .W32 src (indexed r)) t =
      (t.setMem (t.mem.write32 (c.cell i) v)).advancePC := by
    change (if !t.mem.canWrite (evalAddrMode t (indexed r)).1 4 then _ else _) = _
    simp only [grant,Bool.not_true,Bool.false_eq_true,if_false]
    change (t.setMem (t.mem.write32 (evalAddrMode t (indexed r)).1
      ((t.readReg64 src).setWidth 32))).advancePC = _
    rw [addr,val]
    simp
  rw [effect] at step
  apply Step.element lt
  change Step c.base site.val _ _ (some ⟨(evalAddrMode t (indexed r)).1,4,true⟩) at step
  rw [addr] at step
  exact step

end Libp2p.KeepOutbound.ARM64
