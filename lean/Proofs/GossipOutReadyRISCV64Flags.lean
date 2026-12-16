import Proofs.GossipOutReadyRISCV64Saved
import Proofs.GossipOutReadyRISCV64Transfer
import Proofs.GossipOutReadyReference
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)

theorem localStore (e : Boundary c p s) {i : Nat} (hi : i+8 ≤ 128)
    (ok : c.writable (c.frame+word i)) {m : Machine} (d : Delta p c.localMem.Contains m t) (v : Word) :
    Delta p c.localMem.Contains m (storeWord p t (c.frame+word i) v) :=
  Delta.set e d ok (fun _ h => framePart e hi h) v

theorem readData (e : Boundary c p s) {m : Machine} (d : Delta p c.localMem.Contains m t)
    (off : Word) (fit : off.toNat+8 ≤ c.q.size) :
    loadWord p t (c.state+off) = loadWord p m (c.state+off) := by
  apply mapped_equal
  intro i hi
  apply d.view
  intro a ha
  apply e.dataApart _ ha
  have same : off = word off.toNat := by simp [word]
  rw [same]
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show off.toNat + i < c.q.size by omega)

theorem flagRead (e : Boundary c p s) :
    loadWord p (storeWord p (spills c p s) (c.frame+88) c.q.peer) (c.state+c.q.peer+72) = c.q.flags := by
  have here : ∀ x, AtByte c.frame 8 x → c.localMem.Contains x :=
    fun _ h => framePart (i:=0) e (by decide) (by simpa [word] using h)
  have a := Delta.set e (Delta.refl p c.localMem.Contains s) (ok0 c) here c.caller
  have b := localStore (i:=8) e (by decide) (ok8 c) a c.state
  have d := localStore (i:=16) e (by decide) (ok16 c) b c.request
  have h := localStore (i:=88) e (by decide) (ok88 c) d c.q.peer
  have z := readData e h (c.q.peer+72) (by have := e.valid.peer.2.2; bv_omega)
  rw [← BitVec.add_assoc] at z
  exact z.trans e.flags

theorem savedMark (e : Boundary c p s) : Saved c p s (marked c p s) := by
  have st := savedStart e
  have da := Delta.word e st.delta (ok88 c) (wordOwned e (ok88 c)) c.q.peer
  have db := Delta.word e da (okPeer c) (wordOwned e (okPeer c)) (c.q.flags ||| mask c.q)
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      loadWord p (marked c p s) (c.frame+word i) = loadWord p (spills c p s) (c.frame+word i) := by
    have sep : ∀ x, AtByte (c.frame+word i) 8 x → ¬AtByte (c.state+c.q.peer+72) 8 x := by
      rintro a ha ⟨⟨k,hk⟩,eq⟩
      exact e.reserved _ (SeenFind.subrange i hi ha) (.inl ⟨k,hk,eq⟩)
    have h := preserved (m:=storeWord p (spills c p s) (c.frame+88) c.q.peer) e (okPeer c)
      (a:=c.frame+word i) (fun _ ha => .inl (framePart e (by omega) ha)) sep (c.q.flags ||| mask c.q)
    exact h.trans (keepSlot (i:=i) (j:=88) e (by omega) (by decide) (by omega) (ok88 c) _)
  have z := keep 0 (by decide)
  simp [word] at z
  exact ⟨db,z.trans st.link,(keep 8 (by decide)).trans st.state,(keep 16 (by decide)).trans st.request⟩

theorem execute_and (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x &&& y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .AND).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem execute_or (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem execute_srli2 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (2 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 2 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (2 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (2 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_srli3 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (3 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 3 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (3 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (3 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


end Libp2p.GossipOutReady.RISCV64
