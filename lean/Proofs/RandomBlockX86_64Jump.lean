import Proofs.RandomBlockX86_64Prefix

namespace Libp2p.RandomBlock.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {b : Val} {d : Relocation} {s t : Cpu}

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (write64_cells_outside caller_region_contains_offset caller_outside_delta)

theorem progress (e : Entry b d s) :
    ∃ t, Progress b d s t 17 85 9 (item s 7 + 1) (buffers b d s).pack := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3⟩ := pack2 e h2
  obtain ⟨t4,h4⟩ := pack3 e h3
  obtain ⟨t5,h5⟩ := pack4 e h4
  obtain ⟨t6,h6⟩ := pack5 e h5
  obtain ⟨t7,h7⟩ := pack6 e h6
  obtain ⟨t8,h8⟩ := pack7 e h7
  obtain ⟨t9,h9⟩ := pack8 e h8
  obtain ⟨t10,h10⟩ := pack9 e h9
  obtain ⟨t11,h11⟩ := pack10 e h10
  obtain ⟨t12,h12⟩ := pack11 e h11
  obtain ⟨t13,h13⟩ := pack12 e h12
  obtain ⟨t14,h14⟩ := pack13 e h13
  obtain ⟨t15,h15⟩ := pack14 e h14
  obtain ⟨t16,h16⟩ := pack15 e h15
  exact pack16 e h16

theorem belowPack {q : Layout} (g : q.Valid) (enough : 8 ≤ q.below) :
    (Region.mk (q.pack-8) 8).Valid ∧
    (∀ a, (Region.mk (q.pack-8) 8).Contains a → q.child.Contains a) := by
  have := g.low
  have eq : (q.pack-8).toNat = q.pack.toNat - 8 := by
    rw [BitVec.toNat_sub, show (8 : Val).toNat = 8 by rfl]
    omega
  refine ⟨?_,?_⟩
  · change (q.pack-8).toNat + 8 ≤ 2^64
    omega
  · intro a ha
    change (q.pack-8).toNat ≤ a.toNat ∧ a.toNat < (q.pack-8).toNat + 8 at ha
    change (q.pack-word q.below).toNat ≤ a.toNat ∧ a.toNat < (q.pack-word q.below).toNat + q.below
    rw [g.bottom]
    constructor <;> omega

theorem pushPack {q : Layout} (g : q.Valid) (enough : 8 ≤ q.below)
    {before m : Arm64.Memory} (pack : Packed before m q.pack q.drbg) (v : Val) :
    Packed before (m.write64 (q.pack-8) v) q.pack q.drbg := by
  obtain ⟨ok,inside⟩ := belowPack g enough
  have same (n : Nat) (hn : n+8 ≤ 64) :
      (m.write64 (q.pack-8) v).read64 (q.pack+word n) = m.read64 (q.pack+word n) := by
    apply cell64
    intro i
    apply write64_cells_outside
    apply caller_outside_delta _ ok
    intro hit
    apply g.belowTemp _ ⟨inside _ hit,?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ g.temp _ (by change n+i.val < 64; omega)
  refine ⟨?_, (same 8 (by decide)).trans pack.start, (same 16 (by decide)).trans pack.count,
    fun i => (same _ (by omega)).trans (pack.seed i)⟩
  simpa [word] using (same 0 (by decide)).trans (by simpa [word] using pack.total : m.read64 _ = 64)

theorem reach (e : Entry b d s) :
    ∃ u, Segment b d (buffers b d s) 0 s 18 u ∧ Ready b d s u ∧ saved s u ∧
      u.mem.readSize .q s.regs.rsp = returningTo s := by
  obtain ⟨t,h⟩ := progress e
  have st := h.changed e (by decide)
  have f := fetch_step e 17 (by decide) h.pc h.live st (by
    change some [Crypto.ARM64.Imported.DataAccess.mk true (t.regs.rsp - 8) 8] = _
    rw [h.regs]; rfl)
  have addr : t.rip + 5 = b + 90 := by rw [h.pc,BitVec.add_assoc]; rfl
  have can : canonical (t.rip + 5 + d.signExtend 64) = true := by
    rw [addr]
    apply e.shaCanonical
    have c := caller_region_contains_offset _ e.valid.callee 0 (by decide : 0 < 1200)
    change (buffers b d s).callee.Contains ((buffers b d s).callee.base + word 0) at c
    simpa [word,buffers,Crypto.X86_64.imageRegion,sha] using c
  let u := step ⟨.call (.rel (d.signExtend 64)),5⟩ t
  obtain ⟨regs,mem,pc,live,plat⟩ := enter t h.live _ can
  have sp : t.regs.rsp = (buffers b d s).pack := by rw [h.regs]
  have mem' : byteView u.mem =
      (byteView t.mem).write64 ((buffers b d s).pack - 8) (b+90) := by
    exact (congrArg byteView mem).trans (by rw [byteView_write64,sp,addr])
  have rsp : u.regs.rsp = (buffers b d s).pack - 8 := by
    exact (congrArg (·.rsp) regs).trans (congrArg (· - 8) sp)
  have lo : 8 ≤ (buffers b d s).below := by change 8 ≤ 512; decide
  obtain ⟨ok,inside⟩ := belowPack e.valid lo
  refine ⟨u, .snoc h.steps f, ⟨pc.trans (congrArg (· + d.signExtend 64) addr),live,rsp,
    ?_,?_,?_,?_,?_,?_⟩, ⟨plat.trans h.platform,?_⟩,?_⟩
  · exact (congrArg (·.rdi) regs).trans (by rw [h.regs])
  · exact (congrArg (·.rsi) regs).trans (by rw [h.regs])
  · rw [byteView_read64,mem',rsp,store_load]
  · rw [mem']
    exact st.store _ _ ok fun a ha => e.valid.inChild a (inside a ha)
  · rw [mem']
    refine Eq.trans ?_ (show (byteView t.mem).read64 ((buffers b d s).drbg + 32) = _ by
      rw [h.mem,if_pos rfl]; exact store_load _ _ _)
    apply cell64
    intro i
    apply write64_cells_outside
    exact caller_outside_delta _ ok _ fun hit => (e.valid.countFree i).2 (inside _ hit)
  · rw [mem']
    apply pushPack e.valid lo
    rw [h.mem,if_pos rfl]
    exact commitPacked e.valid (packed_fill _ _ _ _)
  · intro i
    refine (congrArg (fun r : Regs => r.get (savedReg i)) regs).trans ?_
    rw [h.regs]
    exact preserved _ _ _ _ _
  · have target : s.regs.rsp = (buffers b d s).pack + word 72 :=
      (BitVec.sub_add_cancel _ _).symm
    unfold returningTo
    rw [byteView_read64,byteView_read64,mem',h.mem,if_pos rfl,target]
    apply cell64
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have localAddr : (Region.mk (buffers b d s).pack (buffers b d s).above).Contains
        ((buffers b d s).pack + word (72+i.val)) :=
      caller_region_contains_offset (Region.mk (buffers b d s).pack (buffers b d s).above) e.valid.high _ (by change 72+i.val < 80; omega)
    rw [write64_cells_outside]
    · unfold commit
      erw [write64_cells_outside _ _ _ _ (caller_outside_delta _ e.valid.countValid _ (fun hit =>
        e.valid.stackDrbg _ ⟨e.valid.inLocal _ localAddr,e.valid.inCount _ hit⟩))]
      apply (fill_frame _ _ _ _).frame
      unfold Off
      rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
      omega
    · apply caller_outside_delta _ ok
      intro hit
      have below := (inside _ hit).2
      change _ < ((buffers b d s).pack - word (buffers b d s).below).toNat + (buffers b d s).below at below
      rw [e.valid.bottom] at below
      have le := e.valid.low
      have ge : (buffers b d s).pack.toNat ≤ ((buffers b d s).pack + word (72+i.val)).toNat :=
        localAddr.1
      exact Nat.not_lt_of_ge ge (Nat.lt_of_lt_of_le below (by omega))

end Libp2p.RandomBlock.X86_64
