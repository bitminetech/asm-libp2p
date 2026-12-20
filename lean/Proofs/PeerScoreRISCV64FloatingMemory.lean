import Proofs.PeerScoreRISCV64Writeback
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return)
set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 166}

theorem Live.storeD (file : Binary64.File) (l : Live c p s t i) (e : Boundary c p s)
    {word ptr a : Address} (src : BitVec 5) (dst : regidx) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .STORE_FP (imm,.Fregidx src,dst,8))
    (ok : c.writable a) (align : a.toNat % 8 = 0)
    (effective : ptr + sign_extend (m := 64) imm = a)
    (pointer : (rX_bits dst).run (prepared c.base i t) = .ok ptr (prepared c.base i t))
    (value : file src = word)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := storeAdvanced p c.base i t a word
    EdgeD c i t n file file ∧ Live c p s n j := by
  have prep : Stable p s (prepared c.base i t) := l.stable.put .nextPC _ rfl
  have grant := QEvent.RISCV64.output_vmem (value := word) imm effective
    (e.write _ prep _ ok) align pointer
  have effect := store_run file src (prepared c.base i t)
    (patchWord (prepared c.base i t) (p.physical a) word) dst imm (by rw [value]; exact grant)
  have next : (patchWord (prepared c.base i t) (p.physical a) word).regs.get? .nextPC =
      some (sequentialTarget c.base i) := read_put _ _ _
  refine ⟨l.stepD e (by rw [shape]; exact effect) next,
    (prep.patch _ _ (ordinaryWord e ok)).put .PC _ rfl,?_,?_⟩
  · have same : SameOn p t (patchWord t (p.physical a) word) c.text := by
      exact patchAway e ok word
    intro k hk
    have len : image.length ≤ executableExtent := by decide +kernel
    exact (same _ (region_contains_offset _ e.textValid k (Nat.lt_of_lt_of_le hk len))).trans (l.loaded k hk)
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))

theorem Live.loadD (file : Binary64.File) (l : Live c p s t i) (e : Boundary c p s)
    {ptr a word : Address} (src : regidx) (imm : BitVec 12) (d : Destination)
    (shape : (siteAt i).scalar = .LOAD_FP (imm,src,.Fregidx d.idx,8))
    (ok : c.access a 8) (align : a.toNat % 8 = 0)
    (effective : ptr + sign_extend (m := 64) imm = a)
    (pointer : (rX_bits src).run (prepared c.base i t) = .ok ptr (prepared c.base i t))
    (value : mappedBytes (p.view t) a 8 = word)
    {status : Word} (ms0 : t.regs.get? .mstatus = some status)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := withValue c.base i t d status word
    EdgeD c i t n file (Binary64.write file (.Fregidx d.idx) word) ∧ Live c p s n j := by
  apply l.value e d _ ms0 _ seq
  have prep : Stable p s (prepared c.base i t) := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have read := IdxFind.RISCV64.field_vmem_from_RAM src status mode ms mprv user translation
    (e.read _ prep a 8 ok).ordinary align pointer effective (e.readUnmasked _ prep a 8 ok)
  rw [shape]
  apply load_run file d (prepared c.base i t) _ word ((prepare_read (by decide)).trans ms0) src imm
  rw [← value]
  exact read

end Libp2p.PeerScore.RISCV64
