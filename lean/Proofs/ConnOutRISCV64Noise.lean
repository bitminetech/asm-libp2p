import Proofs.ConnOutRISCV64Between

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem lengths (v : Valid c.q) : c.noise.lengths = c.q.lengths := by
  have hu : c.q.used ≤ 768 := v.2.usedWithin
  have hr : c.q.raw ≤ c.q.used := v.2.rawWithin
  simp only [Call.noise,NoiseOut.RISCV64.Call.lengths,Request.lengths,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c.q.used < 2^64),Nat.mod_eq_of_lt (by omega : c.q.raw < 2^64)]

theorem request (v : Valid c.q) : c.noise.request.toNat = c.q.message.total := by
  have := (size v).2
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))

theorem mode (e : Boundary c p s) : c.noise.transport = c.q.transport := by
  have h := e.inputs.2.2.2.2.2
  dsimp only at h
  rw [e.flagsWord] at h; exact h

theorem clear (e : Boundary c p s) (k : Nat) (hk : k+8 ≤ 1680) :
    mappedBytes (p.view (stage c p s)) (address c.conn k) 8 =
    mappedBytes (p.view s) (address c.conn k) 8 := by
  apply mapped_equal
  intro j hj
  exact (stagedDelta e).view fun x h => Ne.symm (e.privateStack x h _ (connWord e k hk j hj))

theorem stagedWire (e : Boundary c p s) :
    mappedBytes (p.view (stage c p s)) c.buf 8 = BitVec.ofNat 64 c.q.message.total ∧
      ∀ i < c.q.message.total, (p.view (stage c p s)).byteAt (address c.buf (8 + i)) = payload c.q i :=
  staged (laws p c.buf (stageDistinct e) (e.contiguous _ (.inr (.inr (.inl rfl))))) e.valid (saved c p s)

def AlignedWord (c : Call) (a : Address) := a.toNat % 8 = 0 ∧ ∀ j < 8, c.owned (address a j)

theorem alignedWrite (e : Boundary c p s) {a : Address} (h : NoiseOut.RISCV64.Writable c.noise a) :
    AlignedWord c a := by
  refine ⟨?_,wordOwned e (.inr (.inr (.inr h)))⟩
  rcases h with rfl|rfl|rfl
  · exact aligned_offset _ 152 e.connAligned (by decide)
  · exact aligned_offset _ 1624 e.connAligned (by decide)
  · exact aligned e 24 (by decide)

theorem alignedRead (e : Boundary c p s) {a : Address} (h : NoiseOut.RISCV64.Readable c.noise a 8) :
    AlignedWord c a := by
  rcases h.2 with rfl|rfl|rfl
  · exact ⟨aligned e 32 (by decide),fun j hj => .inl (frameWord e 32 (by decide) j hj)⟩
  · exact ⟨aligned_offset _ 152 e.connAligned (by decide),
      fun j hj => .inr (connWord e 152 (by decide) j hj)⟩
  · exact ⟨aligned_offset _ 8 e.connAligned (by decide),
      fun j hj => .inr (connWord e 8 (by decide) j hj)⟩

theorem separateWords (e : Boundary c p s) {a b : Address} (ha : NoiseOut.RISCV64.Writable c.noise a)
    (hb : AlignedWord c b) (ne : a ≠ b) (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
    p.physical (address b i) ≠ address (p.physical a) j := by
  have w := alignedWrite e ha
  rw [← e.contiguous a (.inr (.inr (.inr ha))) j hj]
  intro eq
  have same := e.injective _ _ (hb.2 _ hi) (w.2 _ hj) eq
  have identical : i = j := by
    have z := congrArg BitVec.toNat same
    have := hb.1
    have := w.1
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : j < 2^64)] at z
    omega
  subst j
  unfold address at same
  exact ne (by bv_omega)

theorem noiseBoundary (e : Boundary c p s) (h : NoiseArgs c p s t) :
    NoiseOut.RISCV64.Entry c.noise p t := by
  have d := (stagedDelta e).same h.mem
  have img : NoiseOut.RISCV64.ImageMapped (p.view t) c.noise.base := by
    intro j hj
    have len : NoiseOut.RISCV64.image.length ≤ NoiseOut.RISCV64.executableExtent := by decide +kernel
    exact (Delta.outside e d (fun _ => Or.inl) (.inr (.inr (.inl
      (region_contains_offset _ e.noiseValid _ (Nat.lt_of_lt_of_le hj len)))))).trans (e.noiseImage j hj)
  have valid : NoiseOut.Valid c.noise.lengths := by rw [lengths e.valid];exact e.valid.2
  refine ⟨⟨e.noiseValid,?_,?_,h.pc,h.ret,⟨_,h.sp,frame16 e⟩,valid,h.conn,h.input,h.output,
    ?_,?_,?_,?_,?_,VarintLength.RISCV64.aligned_offset _ e.even 40 (by decide),?_,
    fun _ v => e.profile _ (stableNoise h.stable v),
    fun _ v _ _ w span => e.fetch _ (stableNoise h.stable v) _ _ w (.inr (.inr span)),
    fun _ v _ _ x => e.read _ (stableNoise h.stable v) _ _ (.noise x),
    fun _ v _ _ x => e.readUnmasked _ (stableNoise h.stable v) _ _ (.noise x),
    fun _ v => e.dataProfile _ (stableNoise h.stable v),
    fun _ v _ ha => e.write _ (stableNoise h.stable v) _ (.inr (.inr (.inr ha))),
    fun _ ha => e.contiguous _ (.inr (.inr (.inr ha))),
    fun _ ha => ordinaryWord e (.inr (.inr (.inr ha))),?_,?_,
    fun _ ha _ hb => separateWords e ha (alignedRead e hb),
    fun _ ha _ hb => separateWords e ha (alignedWrite e hb)⟩,img,e.resumeExecutable⟩
  · intro x hx
    simp [NoiseOut.RISCV64.Call.args] at hx
    rcases hx with rfl|rfl|rfl
    · exact e.connValid
    · exact stackExtent e 32 8 (by decide)
    · exact stackExtent e 24 8 (by decide)
  · intro x hx
    simp [NoiseOut.RISCV64.Call.args] at hx
    rcases hx with rfl|rfl|rfl
    · exact e.connAligned
    · exact aligned e 32 (by decide)
    · exact aligned e 24 (by decide)
  · exact (sameMem p h.mem _ _).trans ((clear e 152 (by decide)).trans e.inputs.2.2.2.1)
  · exact (sameMem p h.mem _ _).trans ((clear e 1624 (by decide)).trans e.inputs.2.2.2.2.1)
  · exact (sameMem p h.mem _ _).trans (stagedWire e).1
  · exact (sameMem p h.mem _ _).trans ((clear e 8 (by decide)).trans e.flagsWord)
  · have := e.even
    simp [Call.noise,BitVec.toNat_sub];omega
  · intro site member bad
    have lim : site.offset + 4 ≤ 42 := (NoiseOut.RISCV64.site_bounds member).1
    change c.base - 9648#64 + BitVec.ofNat 64 site.offset = c.base + 40#64 at bad
    have wrong : BitVec.ofNat 64 site.offset = 9688#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    simp at den;omega
  · intro a ha i hi j hj
    exact fun eq => e.apart _ ((alignedWrite e ha).2 _ hj) _
      (.inr (.inr (.inl (region_contains_offset _ e.noiseValid i hi))))
      (eq.trans (e.contiguous _ (.inr (.inr (.inr ha))) j hj).symm)
  · intro a ha i hi j hj
    exact fun eq => e.apart _ ((alignedWrite e ha).2 _ hj) _ (.inl (codeSpan e 40 (by decide) i hi))
      (eq.trans (e.contiguous _ (.inr (.inr (.inr ha))) j hj).symm)

end Libp2p.ConnOut.RISCV64
