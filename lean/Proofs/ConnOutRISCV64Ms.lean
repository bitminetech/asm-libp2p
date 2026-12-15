import Proofs.ConnOutRISCV64Delta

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


open SeenFind (AtByte subrange)

theorem stackExtent (e : Boundary c p s) (i n : Nat) (fit : i+n ≤ 176) :
    (⟨address c.frameBase i,n⟩ : Region).Valid := by
  have h : c.frameBase.toNat + 176 ≤ 2^64 := e.frameValid
  simp [Region.Valid,address,BitVec.toNat_add];omega

theorem codeSpan (e : Boundary c p s) (k : Nat) (hk : k+2 ≤ 112) :
    Span c.text (address c.base k) 2 := by
  intro i hi
  rw [address,address_offset]
  exact region_contains_offset _ e.textValid _ (by change (k + i < 112);omega)

theorem msBoundary (e : Boundary c p s) (h : MsArgs c p s t) :
    MsPut.RISCV64.Boundary p t c.encoder c.slice c.src c.buf (c.base+24) c.q.message := by
  have d := (savedDelta e).same h.mem
  have keep {a : Address} (ha : c.protected a) : (p.view t).byteAt a = (p.view s).byteAt a :=
    Delta.outside e d (fun _ => Or.inl) ha
  have even : c.encoder.toNat % 2 = 0 := by
    have := e.even
    simp [Call.encoder,BitVec.toNat_sub];omega
  have dest {a : Address} (ha : MsPut.RISCV64.OutByte c.buf a) : c.owned a := by
    obtain ⟨j,hj,rfl⟩ := ha
    exact .inl (stageInside e (atAddr _ hj))
  refine ⟨e.valid.1,e.headValid,stackExtent e 32 144 (by decide),aligned e 32 (by decide),
    h.buf,e.sliceAligned,e.msValid,e.bodyValid,?_,h.pc,h.slice,h.src,h.ret,
    ⟨_,h.sp,frame16 e⟩,even,VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide),
    ?_,e.srcAligned,?_,?_,?_,fun _ v => e.profile _ (stableMs h.stable v),
    fun _ v _ _ w span => e.fetch _ (stableMs h.stable v) _ _ w (.inr (.inl span)),
    fun _ v _ _ x => e.read _ (stableMs h.stable v) _ _ (.ms x),
    fun _ v _ _ x => e.readUnmasked _ (stableMs h.stable v) _ _ (.ms x),
    fun _ v => e.dataProfile _ (stableMs h.stable v),
    fun _ v => e.write _ (stableMs h.stable v) _ (.inr (.inr (.inl rfl))),
    fun _ ha _ v => e.writeByte _ (stableMs h.stable v) _ (dest ha),
    e.contiguous _ (.inr (.inr (.inl rfl))),fun _ ha => e.ordinary _ (dest ha),?_,?_,?_,?_,stageDistinct e⟩
  · intro i hi
    have len : MsPut.RISCV64.image.length ≤ MsPut.RISCV64.executableExtent := by decide +kernel
    exact (keep (.inr (.inl (region_contains_offset _ e.msValid i (Nat.lt_of_lt_of_le hi len))))).trans
      (e.msImage _ hi)
  · intro site member bad
    have lim : site.offset + 4 ≤ 70 := (MsPut.RISCV64.site_bounds member).1
    unfold Call.encoder at bad
    have wrong : BitVec.ofNat 64 site.offset = 1192#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    simp at den;omega
  · refine (mapped_equal 8 ?_).trans e.inputs.1
    exact fun i hi => keep (.inr (.inr (.inr (.inl (region_contains_offset _ e.headValid _
      (by change i < 16;omega))))))
  · refine (mapped_equal 8 ?_).trans e.inputs.2.1
    intro i hi
    have span : Span c.head (c.slice+8#64) 8 := by
      intro j hj
      change c.head.Contains (address (address c.slice 8) j)
      rw [addr_add]
      exact region_contains_offset _ e.headValid _ (by change 8+j < 16;omega)
    exact keep (.inr (.inr (.inr (.inl (span i hi)))))
  · intro i hi
    have hsrc : c.body.Contains (address (MsPut.source c.src c.q.message) i) := by
      obtain ⟨j,eq⟩ := sourceWithin c.src hi
      rw [eq]
      exact region_contains_offset _ e.bodyValid _ j.isLt
    exact (keep (.inr (.inr (.inr (.inr (.inl hsrc)))))).trans (e.inputs.2.2.1 _ hi)
  · exact fun _ ha i hi => e.apart _ (dest ha) _ (.inr (.inl (region_contains_offset _ e.msValid i hi)))
  · exact fun _ ha i hi => e.apart _ (dest ha) _
      (.inr (.inr (.inr (.inr (.inl (region_contains_offset _ e.bodyValid i hi))))))
  · exact fun _ ha i hi => e.apart _ (dest ha) _
      (.inr (.inr (.inr (.inl (region_contains_offset _ e.headValid i hi)))))
  · exact fun _ ha i hi => e.apart _ (dest ha) _ (.inl (codeSpan e 24 (by decide) _ hi))

structure Framed (c : Call) (p : Mapping) (s t : Machine) : Prop where
  live : Live c p s t 6
  mem : t.mem = (stage c p s).mem
  sp : t.regs.get? .x2 = some c.frameBase

theorem encode (e : Boundary c p s) (h : MsArgs c p s t)
    (cb : MsPut.RISCV64.Boundary p t c.encoder c.slice c.src c.buf (c.base+24) c.q.message) :
    ∃ u, MsPut.RISCV64.Run t u c.encoder c.slice c.src c.buf (c.base+24) c.q.message ∧
      Framed c p s u := by
  obtain ⟨u,run,stable,_,mem⟩ := MsPut.RISCV64.call cb
  have ends {b r : Address} {x y : Machine} {xs : List MsPut.RISCV64.Observation}
      (z : MsPut.RISCV64.FirstReturn b r x xs y) : y.regs.get? .PC = some r := by
    induction z with
    | done _ ret => exact ret
    | next _ _ _ _ _ _ _ _ ih => exact ih
  have m := mem.trans (stageMem e.valid h.mem)
  exact ⟨u,run.serial,⟨stableMs h.stable stable,keepImage e ((stagedDelta e).same m)
    (fun _ => Or.inl),ends run.serial⟩,m,(stable.registers .x2 rfl).trans h.sp⟩

end Libp2p.ConnOut.RISCV64
