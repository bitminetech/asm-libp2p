import Proofs.PeerConnsRISCV64RAM
import Proofs.ShellAddressRISCV64Operands
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Steps
import Proofs.QFinRISCV64Boundary
import Proofs.IdxFindRISCV64Ops
import Proofs.MplexHeaderRISCV64
import Proofs.RoomRISCV64Steps
import Proofs.ConnHandleRISCV64Registers

noncomputable section
namespace Libp2p.QFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return)
set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 25}

def Edge (c : Call) (i : Fin 25) (t u : Machine) : Prop :=
  ∀ {es v}, Segment c.base c.caller u es v →
    Segment c.base c.caller t (observe c.base (siteAt i) t :: es) v

structure Live (c : Call) (p : Mapping) (s t : Machine) (i : Fin 25) : Prop where
  stable : Stable p s t
  loaded : ImageMapped (p.view t) c.base
  pc : t.regs.get? .PC = some (sitePC c.base i)

theorem pc_next (base : Address) (i j : Fin 25) (eq : sequentialTarget 0 i = sitePC 0 j) :
    sequentialTarget base i = sitePC base j := by
  change (base + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    base + BitVec.ofNat 64 (siteAt j).offset
  change (0#64 + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    0#64 + BitVec.ofNat 64 (siteAt j).offset at eq
  rw [BitVec.zero_add, BitVec.zero_add] at eq
  rw [BitVec.add_assoc, eq]

theorem prepare_read {base : Address} {s : Machine} {i : Fin 25} {reg : Register}
    (other : reg ≠ .nextPC) :
    (prepared base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ other

theorem advance_known (base : Address) (i : Fin 25) (s : Machine) (reg : Register)
    (v : RegisterType reg) (apart : reg ≠ .PC) :
    (advanceRegister base i s reg v).regs.get? reg = some v := by
  rw [advanceRegister, read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem advance_other (base : Address) (i : Fin 25) (s : Machine) (reg other : Register)
    (v : RegisterType reg) (pc : other ≠ .PC) (next : other ≠ .nextPC) (changed : other ≠ reg) :
    (advanceRegister base i s reg v).regs.get? other = s.regs.get? other := by
  rw [advanceRegister, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed]
  exact prepare_read next

theorem Live.step (l : Live c p s t i) (e : Boundary c p s) {target : Address}
    (effect : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) u) (next : u.regs.get? .nextPC = some target) :
    Edge c i t (put u .PC target) := by
  intro _ _ tail
  exact step_for_boundary e l.stable l.loaded (List.getElem_mem i.isLt) l.pc effect next tail

theorem Live.writeReg (l : Live c p s t i) (e : Boundary c p s) (r : Register) (v : RegisterType r)
    (changed : volatile r = true) (other : .nextPC ≠ r) (seq : sequentialTarget 0 i = sitePC 0 j)
    (effect : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) r v)) :
    let n := advanceRegister c.base i t r v
    Edge c i t n ∧ Live c p s n j := by
  refine ⟨l.step e effect ?_,advance_stable l.stable _ i r v changed,l.loaded,?_⟩
  · rw [read_put_other _ _ _ _ other]; exact read_put _ _ _
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))

theorem Live.load (l : Live c p s t i) (e : Boundary c p s)
    {ptr a word : Address} (src dst : regidx) (imm : BitVec 12) (reg : Register)
    (castWord : Address → RegisterType reg)
    (shape : (siteAt i).scalar = .LOAD (imm,src,dst,false,8))
    (ok : c.readable a 8) (align : a.toNat % 8 = 0)
    (effective : ptr + sign_extend (m := 64) imm = a)
    (pointer : (rX_bits src).run (prepared c.base i t) = .ok ptr (prepared c.base i t))
    (value : mappedBytes (p.view t) a 8 = word)
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w)))
    (changed : volatile reg = true) (other : .nextPC ≠ reg)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t reg (castWord word)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e reg _ changed other seq
  have prep : Stable p s (prepared c.base i t) := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have read := IdxFind.RISCV64.field_vmem_from_RAM src status mode ms mprv user translation
    (e.read _ prep a 8 ok).ordinary align pointer effective (e.readUnmasked _ prep a 8 ok)
  rw [shape,← value]
  exact IdxFind.RISCV64.load64 _ _ imm src dst _ read (write _ _)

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

end Libp2p.QFin.RISCV64
