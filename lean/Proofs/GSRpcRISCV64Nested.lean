import Proofs.GSRpcRISCV64Transfer
import Proofs.GSRpcRISCV64Spills

noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem Stable.callee (st : Stable p s t) (leaf : GSAlloc.RISCV64.Stable p t u) :
    Stable p s u := by
  apply st.trans
  refine ⟨fun r h => leaf.registers r ?_,leaf.tags,leaf.effects,leaf.cycles,leaf.choices,leaf.ordinary⟩
  cases r <;> first | rfl | contradiction


open SeenFind (AtByte)

theorem leafRead {a : Address} {n : Nat} (h : c.leaf.readable a n) : c.readable a n := by
  rcases h with ⟨rfl,h|h⟩
  · exact ⟨rfl,.inl (.inr (.inl (.inr (.inl h))))⟩
  exact ⟨rfl,.inl (.inr (.inr h))⟩

theorem leafWrite {a : Address} (h : c.leaf.writable a) : c.writable a := by
  rcases h with h|h
  · exact .inr (.inl (.inl h))
  exact .inr (.inr h)

theorem leafOwned (e : Boundary c p s) {a : Address} (h : c.leaf.owned a) : c.owned a := by
  obtain ⟨w,hw,j,hj,rfl⟩ := h
  exact wordOwned e (leafWrite hw) j hj

theorem leafSeparate (e : Boundary c p s) {a : Address} (h : c.leaf.owned a)
    {x : Address} (prot : c.leaf.protected x) : p.physical x ≠ p.physical a := by
  rcases prot with text|⟨j,hj,rfl⟩|⟨i,hi,rfl⟩
  · exact e.apart _ (leafOwned e h) _ (.inr (.inl text))
  · have inp : AtByte (c.input+8) 8 (address c.leaf.input j) := ⟨⟨_,hj⟩,rfl⟩
    intro eq
    have equality := e.injective _ _ (.inr (.inr (argPart e (i:=8) (by decide) inp))) (leafOwned e h) eq
    obtain ⟨w,hw,k,hk,rfl⟩ := h
    rw [equality] at inp
    rcases hw with ho|⟨i,si,ho⟩
    · rw [ho] at inp
      exact separateWords (p:=c.input) (i:=8) (j:=0) (by decide) (by decide) (by decide) inp
        ⟨⟨_,hk⟩,by simp [Call.leaf,address,word,GSAlloc.word]⟩
    rw [ho] at inp
    exact e.distinct _ (.inl (heapByte e si hk)) (argPart e (i:=8) (by decide) inp)
  · apply e.apart _ (leafOwned e h)
    left
    change c.text.Contains (address (address c.base 64) i)
    unfold address word GSAlloc.word
    rw [address_offset]
    exact region_contains_offset _ e.textValid _ (show 64 + i < 208 by omega)

theorem boundary (e : Boundary c p s) (a : Staged c p s t) :
    GSAlloc.RISCV64.Boundary c.leaf p t := by
  have span : c.input.toNat + 40 ≤ 2^64 := e.argValid
  have align := e.stackAligned
  refine ⟨a.pc,a.state,a.arg,e.inputAligned,aligned_offset _ 8 e.inputAligned (by decide),
    a.sp,a.ra,e.valid.heap,e.leafValid,e.heapValid,?_,?_,?_,?_,e.leafEven,
    e.resumeEven,e.resumeOutside,e.stateAligned,?_,?_,e.resume,
    fun _ h => e.profile _ (a.stable.callee h),fun _ h => e.fetchLeaf _ (a.stable.callee h),
    fun _ h x n g => e.read _ (a.stable.callee h) x n (leafRead g),
    fun _ h x n g => e.readUnmasked _ (a.stable.callee h) x n (leafRead g),
    fun _ h => e.dataProfile _ (a.stable.callee h),
    fun _ h x g => e.write _ (a.stable.callee h) x (leafWrite g),
    fun x g => e.contiguous x (leafWrite g),fun x g => e.ordinary x (leafOwned e g),
    fun x y hx hy => e.injective x y (leafOwned e hx) (leafOwned e hy),fun _ h _ => leafSeparate e h⟩
  · change (c.input+8).toNat + 8 ≤ 2^64
    bv_omega
  · change c.input.toNat + 16 ≤ 2^64
    omega
  · intro i hi
    have fit : GSAlloc.RISCV64.image.length ≤ GSAlloc.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ e.leafValid i (Nat.lt_of_lt_of_le hi fit)
    have same := Delta.outside e ((preparedDelta e).same a.mem) preOwned (.inr (.inl text))
    exact same.trans (e.callee i hi)
  · intro i si j hj k hk eq
    have g := headPart e (x:=address c.leaf.output j) ⟨⟨_,hj⟩,rfl⟩
    change address c.leaf.output j = address (c.state+word i) k at eq
    rw [eq] at g
    exact e.distinct _ (.inl (heapByte e si hk)) g
  · change (c.stack-32).toNat % 16 = 0
    bv_omega
  · change GSAlloc.Inputs (loadWord p t) c.state (c.input+8) c.q.heap
    rw [sameRead p a.mem]
    exact heapInput e

end Libp2p.GSRpc.RISCV64
