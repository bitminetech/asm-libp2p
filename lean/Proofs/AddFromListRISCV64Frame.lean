import Proofs.QFinRISCV64Ops
import Proofs.AddFromListRISCV64Delta
import Proofs.SeenFindTransport
import Proofs.MeshAddRISCV64Equal
noncomputable section
namespace Libp2p.AddFromList.RISCV64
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


theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 := by
  exact e.aligned _ (.inr ⟨rfl,ok⟩)

theorem alignRead (e : Boundary c p s) {x : Address} (ok : c.readable x 8) : x.toNat % 8 = 0 :=
  e.aligned _ (.inl ok)

open SeenFind (AtByte)

theorem framePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ 112) {x : Address}
    (ha : AtByte (c.frame+word i) 8 x) : c.localMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  change c.localMem.Contains (address (address c.frame i) j)
  unfold address word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show i+j < 112 by omega)



structure Ready (c : Call) (p : Mapping) (s t : Machine) (i : Fin 27) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = m.mem

theorem Live.load32 (l : Live c p s t i) (e : Boundary c p s)
    {ptr a word : Address} (src dst : regidx) (imm : BitVec 12) (reg : Register)
    (castWord : Address → RegisterType reg)
    (shape : (siteAt i).scalar = .LOAD (imm,src,dst,true,4))
    (ok : c.readable a 4) (align : a.toNat % 4 = 0)
    (effective : ptr + sign_extend (m := 64) imm = a)
    (pointer : (rX_bits src).run (prepared c.base i t) = .ok ptr (prepared c.base i t))
    (value : (mappedBytes (p.view t) a 4).setWidth 64 = word)
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w)))
    (changed : volatile reg = true) (other : .nextPC ≠ reg)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t reg (castWord word)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e reg _ changed other seq
  have prep : Stable p s (prepared c.base i t) := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have read := PeerConns.RISCV64.phase_vmem_from_RAM src status mode ms mprv user translation
    (e.read _ prep a 4 ok).ordinary align pointer effective (e.readUnmasked _ prep a 4 ok)
  rw [shape,← value]
  exact ShellAddress.RISCV64.executeUnsignedLoad _ _ imm src dst 4 (Or.inr (Or.inl rfl)) _ read (write _ _)

end Libp2p.AddFromList.RISCV64
