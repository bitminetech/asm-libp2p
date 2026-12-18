import Proofs.PeerIdProtoX86_64Prefix
import Proofs.PeerIdProtoLocals

namespace Libp2p.PeerIdProto.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {b : Val} {d : Relocation} {s t : Cpu}

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (write64_cells_outside caller_region_contains_offset caller_outside_delta)

theorem inlinePath (e : Entry b d s) (size : (count s).toNat ≤ 42) :
    ∃ u, Progress b d s u 19 71 7 0 s.regs.rsi := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3,flag⟩ := pack2 e h2
  obtain ⟨t4,h4⟩ := routeProgress e h3 flag size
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
  obtain ⟨t17,h17⟩ := pack16 e h16
  obtain ⟨t18,h18⟩ := pack17 e h17
  exact pack18 e h18

theorem progress (e : Entry b d s) (size : 42 < (count s).toNat) :
    ∃ u, Long b d s u 23 90 1 tag (s.regs.rsi + 8) := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3,flag⟩ := pack2 e h2
  obtain ⟨t20,h20⟩ := routeLong e h3 flag size
  obtain ⟨t21,h21⟩ := pack20 e h20
  obtain ⟨t22,h22⟩ := pack21 e h21
  exact pack22 e h22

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

theorem reach (e : Entry b d s) (size : 42 < (count s).toNat) :
    ∃ u, (∃ start, Segment b d (buffers b d s) 0 s 4 start ∧ Segment b d (buffers b d s) 20 start 24 u) ∧ Ready b d s u ∧ saved s u ∧
      (byteView u.mem).read64 s.regs.rsi = tag ∧ u.mem.readSize .q s.regs.rsp = returningTo s := by
  obtain ⟨t,h⟩ := progress e size
  have st := h.stable e (by decide)
  have f := fetch_step e 23 (by decide) h.pc h.live st (by
    change some [Crypto.ARM64.Imported.DataAccess.mk true (t.regs.rsp - 8) 8] = _
    rw [h.regs]; rfl)
  have addr : t.rip + 5 = b + 95 := by rw [h.pc,BitVec.add_assoc]; rfl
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
      (byteView t.mem).write64 ((buffers b d s).pack - 8) (b+95) := by
    exact (congrArg byteView mem).trans (by rw [byteView_write64,sp,addr])
  have rsp : u.regs.rsp = (buffers b d s).pack - 8 := by
    exact (congrArg (·.rsp) regs).trans (congrArg (· - 8) sp)
  have lo : 8 ≤ (buffers b d s).below := by change 8 ≤ 512; decide
  obtain ⟨ok,inside⟩ := belowPack e.valid lo
  obtain ⟨start,first,rest⟩ := h.steps
  refine ⟨u, ⟨start,first,.snoc rest f⟩, ⟨pc.trans (congrArg (· + d.signExtend 64) addr),live,rsp,
    ?_,?_,?_,?_,?_⟩, ⟨plat.trans h.platform,?_⟩,?_,?_⟩
  · exact (congrArg (·.rdi) regs).trans (by rw [h.regs])
  · exact (congrArg (·.rsi) regs).trans (by rw [h.regs])
  · rw [byteView_read64,mem',rsp,store_load]
  · rw [mem']
    exact st.store _ _ ok fun a ha => e.valid.inChild a (inside a ha)
  · rw [mem']
    apply (st.store _ _ ok (fun a ha => e.valid.inChild a (inside a ha))).packed e.valid e.header
  · intro i
    refine (congrArg (fun r : Regs => r.get (savedReg i)) regs).trans ?_
    rw [h.regs]
    exact preserved _ _ _ _ _
  · rw [mem']
    refine Eq.trans (cell64 (m := byteView t.mem) ?_) ?_
    · intro i
      apply write64_cells_outside
      apply caller_outside_delta _ ok
      exact fun hit => e.valid.stackDst _ ⟨e.valid.inChild _ (inside _ hit),
        caller_region_contains_offset _ e.valid.dst i.val (by change _ < 56; omega)⟩
    · rw [h.mem,fill,fill]
      simp [word,buffers,store_load]
  · have target : s.regs.rsp = (buffers b d s).pack + word 8 :=
      (BitVec.sub_add_cancel _ _).symm
    unfold returningTo
    rw [byteView_read64,byteView_read64,mem',h.mem,target]
    apply cell64
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have localAddr : (Region.mk (buffers b d s).pack (buffers b d s).above).Contains
        ((buffers b d s).pack + word (8+i.val)) :=
      caller_region_contains_offset (Region.mk (buffers b d s).pack (buffers b d s).above) e.valid.high _ (by change 8+i.val < 16; omega)
    rw [write64_cells_outside]
    · apply (fill_frame _ _ _ _).frame
      apply Nat.le_trans (by decide : 8*1 ≤ 56)
      apply caller_outside_delta _ e.valid.dst
      exact fun hit => e.valid.stackDst _ ⟨e.valid.inLocal _ localAddr,hit⟩
    · apply caller_outside_delta _ ok
      intro hit
      have below := (inside _ hit).2
      change _ < ((buffers b d s).pack - word (buffers b d s).below).toNat + (buffers b d s).below at below
      rw [e.valid.bottom] at below
      have le := e.valid.low
      have ge : (buffers b d s).pack.toNat ≤ ((buffers b d s).pack + word (8+i.val)).toNat :=
        localAddr.1
      exact Nat.not_lt_of_ge ge (Nat.lt_of_lt_of_le below (by omega))

end Libp2p.PeerIdProto.X86_64
