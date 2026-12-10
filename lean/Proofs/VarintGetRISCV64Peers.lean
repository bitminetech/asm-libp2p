import Proofs.VarintGetRISCV64Call
import Proofs.VarintPutRISCV64Concurrency

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintPut.RISCV64 (patchByte patchWord patchWord_regs applyPeerWrites mappedBytes_patch_peer
  view_patch_peer patchWord_commute_peer)

abbrev PeerWrite := Address × BitVec 8

structure PeerSafe (p : Placement) (base source extent output : Address) (len : Nat) (a : Address) : Prop where
  ordinary : p.ordinary a
  code : ∀ i < executableExtent, p.physical (base + BitVec.ofNat 64 i) ≠ a
  data : ∀ i < len, p.physical (source + BitVec.ofNat 64 i) ≠ a
  extent : ∀ i < 16, p.physical (extent + BitVec.ofNat 64 i) ≠ a
  output : ¬OutputRegion p output a

theorem Stable.patchByte {p : Placement} {s t : Machine} (stable : Stable p s t) (w : PeerWrite)
    (ordinary : p.ordinary w.1) : Stable p s (patchByte t w.1 w.2) :=
  ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2.trans (RAMFrame.insert ordinary w.2)⟩

theorem Context.peer {p : Placement} {initial s : Machine} {base source extent output : Address}
    {len : Nat} (ctx : Context p initial s base) (w : PeerWrite)
    (safe : PeerSafe p base source extent output len w.1) :
    Context p initial (patchByte s w.1 w.2) base := by
  refine ⟨ctx.stable.patchByte w safe.ordinary, ?_⟩
  intro i hi
  have fit : Libp2p.VarintGet.RISCV64.image.length ≤ executableExtent := by decide +kernel
  rw [view_patch_peer _ _ _ _ _ (safe.code _ (Nat.lt_of_lt_of_le hi fit))]
  exact ctx.image i hi

theorem register_peer (base : Address) (i : Index) (s : Machine) (r : Register) (v : RegisterType r)
    (w : PeerWrite) : registerStep base i (patchByte s w.1 w.2) r v =
      patchByte (registerStep base i s r v) w.1 w.2 := rfl

theorem branch_peer (base : Address) (i : Index) (s : Machine) (target : Address) (w : PeerWrite) :
    branchStep base i (patchByte s w.1 w.2) target = patchByte (branchStep base i s target) w.1 w.2 := rfl

theorem next_peer (base : Address) (i : Index) (s : Machine) (w : PeerWrite) :
    retireNext base i (patchByte s w.1 w.2) = patchByte (retireNext base i s) w.1 w.2 := rfl

theorem conditional_peer (base : Address) (i : Index) (s : Machine) (target : Address)
    (w : PeerWrite) (take : Prop) [Decidable take] :
    (if take then branchStep base i (patchByte s w.1 w.2) target else retireNext base i (patchByte s w.1 w.2)) =
      patchByte (if take then branchStep base i s target else retireNext base i s) w.1 w.2 := by
  split <;> rfl

theorem store_peer (base physical word : Address) (i : Index) (s : Machine) (w : PeerWrite)
    (apart : ∀ j < 8, w.1 ≠ physical + BitVec.ofNat 64 j) :
    storeStep base physical word i (patchByte s w.1 w.2) =
      patchByte (storeStep base physical word i s) w.1 w.2 := by
  unfold storeStep
  change put (patchWord (patchByte (prepared base i s) w.1 w.2) physical word) .PC (sequential base i) = _
  rw [patchWord_commute_peer _ _ _ _ _ apart]
  rfl

theorem observe_peer (base : Address) (i : Index) (s : Machine) (w : PeerWrite) :
    observe base i (patchByte s w.1 w.2) = observe base i s := rfl

theorem observed_peer {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (b : Boundary p initial base source extent output stop len) (ctx : Context p initial s base)
    (i : Index) (pc : atPC base i s) (w : PeerWrite) (safe : PeerSafe p base source extent output len w.1)
    (retired : Retired i (patchByte s w.1 w.2) (patchByte t w.1 w.2)) :
    ObservedStep base stop (patchByte s w.1 w.2) (patchByte t w.1 w.2) (observe base i s) := by
  have patched := ctx.peer w safe
  simpa only [observe_peer] using observed b patched.stable patched.image i pc retired

def gprUsed : List Register := [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def KnownGPR (s : Machine) : Prop := ∀ r ∈ gprUsed, (s.regs.get? r).isSome = true

theorem KnownGPR.put (s : Machine) (known : KnownGPR s) (r : Register) (value : RegisterType r) :
    KnownGPR (put s r value) := by
  intro q member
  by_cases same : q = r
  · subst q
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ same]
    exact known q member

theorem KnownGPR.write (s : Machine) (known : KnownGPR s) (base : Address) (i : Index)
    (r : Register) (v : RegisterType r) : KnownGPR (registerStep base i s r v) :=
  (((known.put s .nextPC (sequential base i)).put _ r v).put _ .PC (sequential base i))

theorem KnownGPR.branch (s : Machine) (known : KnownGPR s) (base : Address) (i : Index)
    (target : Address) : KnownGPR (branchStep base i s target) :=
  (((known.put s .nextPC (sequential base i)).put _ .nextPC target).put _ .PC target)

theorem KnownGPR.next (s : Machine) (known : KnownGPR s) (base : Address) (i : Index) :
    KnownGPR (retireNext base i s) :=
  ((known.put s .nextPC (sequential base i)).put _ .PC (sequential base i))

theorem KnownGPR.store (s : Machine) (known : KnownGPR s) (base physical word : Address) (i : Index) :
    KnownGPR (storeStep base physical word i s) := by
  have middle : KnownGPR (patchWord (prepared base i s) physical word) := by
    intro r member
    rw [patchWord_regs]
    exact known.put s .nextPC _ r member
  exact middle.put _ .PC _

theorem KnownGPR.get {s : Machine} (known : KnownGPR s) (r : Register) (member : r ∈ gprUsed) :
    ∃ value, s.regs.get? r = some value := Option.isSome_iff_exists.mp (known r member)

structure StepFrame (p : Placement) (initial state : Machine) (base : Address) : Prop where
  ctx : Context p initial state base
  gpr : KnownGPR state

structure Local (p : Placement) (initial s t : Machine) (base source extent output stop : Address)
    (len : Nat) (i : Index) : Prop where
  frame : StepFrame p initial t base
  peer : ∀ w : PeerWrite, PeerSafe p base source extent output len w.1 →
    Retired i (patchByte s w.1 w.2) (patchByte t w.1 w.2)

theorem local_write {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (i : Index) (r : Register) (value : RegisterType r)
    (frame : StepFrame p initial s base) (allowed : volatile r = true)
    (retired : Retired i s t) (baseline : Retired i s (registerStep base i s r value))
    (patched : ∀ w : PeerWrite, PeerSafe p base source extent output len w.1 →
      Retired i (patchByte s w.1 w.2) (registerStep base i (patchByte s w.1 w.2) r value)) :
    Local p initial s t base source extent output stop len i := by
  have eq := (EStateM.Result.ok.inj (retired.symm.trans baseline)).2
  subst t
  refine ⟨⟨⟨frame.ctx.stable.registerStep _ _ _ _ allowed,
    memory_image rfl frame.ctx.image⟩, frame.gpr.write s base i r value⟩, ?_⟩
  intro w safe
  simpa only [register_peer] using patched w safe

theorem local_branch {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (i : Index) (target : Address) (take : Prop) [Decidable take]
    (frame : StepFrame p initial s base)
    (retired : Retired i s t)
    (baseline : Retired i s (if take then branchStep base i s target else retireNext base i s))
    (patched : ∀ w : PeerWrite, PeerSafe p base source extent output len w.1 →
      Retired i (patchByte s w.1 w.2)
        (if take then branchStep base i (patchByte s w.1 w.2) target else retireNext base i (patchByte s w.1 w.2))) :
    Local p initial s t base source extent output stop len i := by
  have eq := (EStateM.Result.ok.inj (retired.symm.trans baseline)).2
  subst t
  refine ⟨?_, ?_⟩
  · split
    · exact ⟨⟨frame.ctx.stable.branchStep _ _ _, memory_image rfl frame.ctx.image⟩,
        frame.gpr.branch s base i target⟩
    · exact ⟨⟨frame.ctx.stable.retireNext _ _, memory_image rfl frame.ctx.image⟩,
        frame.gpr.next s base i⟩
  · intro w safe
    simpa only [conditional_peer] using patched w safe

theorem local_jump {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (i : Index) (target : Address)
    (frame : StepFrame p initial s base) (retired : Retired i s t)
    (baseline : Retired i s (branchStep base i s target))
    (patched : ∀ w : PeerWrite, PeerSafe p base source extent output len w.1 →
      Retired i (patchByte s w.1 w.2) (branchStep base i (patchByte s w.1 w.2) target)) :
    Local p initial s t base source extent output stop len i :=
  local_branch i target True frame retired baseline patched

theorem local_pure {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (b : Boundary p initial base source extent output stop len)
    (i : Index) (pc : atPC base i s) (frame : StepFrame p initial s base)
    (link : s.regs.get? .x1 = some stop) (retired : Retired i s t)
    (pure : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 28 ∧ i ≠ 29) :
    Local p initial s t base source extent output stop len i := by
  have exhaustive : ∀ i : Index, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by decide +kernel
  rcases exhaustive i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((pure.1) rfl)
  · exact False.elim ((pure.2.1) rfl)
  · refine local_write 2 .x13 _ frame rfl retired (retire2 base s pc) ?_
    intro w _
    exact retire2 base (patchByte s w.1 w.2) pc
  · refine local_write 3 .x14 _ frame rfl retired (retire3 base s pc) ?_
    intro w _
    exact retire3 base (patchByte s w.1 w.2) pc
  · refine local_write 4 .x15 _ frame rfl retired (retire4 base s pc) ?_
    intro w _
    exact retire4 base (patchByte s w.1 w.2) pc
  · refine local_write 5 .x16 _ frame rfl retired (retire5 base s pc) ?_
    intro w _
    exact retire5 base (patchByte s w.1 w.2) pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x13 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x11 (by decide +kernel)
    refine local_branch 6 (sitePC base 26) (y.toNat ≤ x.toNat) frame retired ?_ ?_
    · exact retire6 base s x y hx hy pc (b.profile _ (frame.ctx.stable.prepare base 6)).1 (jump_aligned b 26)
    · intro w safe
      exact retire6 base (patchByte s w.1 w.2) x y hx hy pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 6)).1 (jump_aligned b 26)
  · obtain ⟨x, hx⟩ := frame.gpr.get .x10 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x13 (by decide +kernel)
    refine local_write 7 .x5 _ frame rfl retired (retire7 base s x y hx hy pc) ?_
    intro w _
    exact retire7 base (patchByte s w.1 w.2) x y hx hy pc
  · exact False.elim ((pure.2.2.1) rfl)
  · obtain ⟨x, hx⟩ := frame.gpr.get .x13 (by decide +kernel)
    refine local_write 9 .x13 _ frame rfl retired (retire9 base s x hx pc) ?_
    intro w _
    exact retire9 base (patchByte s w.1 w.2) x hx pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x13 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x16 (by decide +kernel)
    refine local_branch 10 (sitePC base 18) (x = y) frame retired ?_ ?_
    · exact retire10 base s x y hx hy pc (b.profile _ (frame.ctx.stable.prepare base 10)).1 (jump_aligned b 18)
    · intro w safe
      exact retire10 base (patchByte s w.1 w.2) x y hx hy pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 10)).1 (jump_aligned b 18)
  · obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    refine local_write 11 .x6 _ frame rfl retired (retire11 base s x hx pc) ?_
    intro w _
    exact retire11 base (patchByte s w.1 w.2) x hx pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x6 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x14 (by decide +kernel)
    refine local_write 12 .x6 _ frame rfl retired (retire12 base s x y hx hy pc) ?_
    intro w _
    exact retire12 base (patchByte s w.1 w.2) x y hx hy pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x15 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x6 (by decide +kernel)
    refine local_write 13 .x15 _ frame rfl retired (retire13 base s x y hx hy pc) ?_
    intro w _
    exact retire13 base (patchByte s w.1 w.2) x y hx hy pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x14 (by decide +kernel)
    refine local_write 14 .x14 _ frame rfl retired (retire14 base s x hx pc) ?_
    intro w _
    exact retire14 base (patchByte s w.1 w.2) x hx pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    refine local_write 15 .x5 _ frame rfl retired (retire15 base s x hx pc) ?_
    intro w _
    exact retire15 base (patchByte s w.1 w.2) x hx pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    refine local_branch 16 (sitePC base 6) (x ≠ 0) frame retired ?_ ?_
    · exact retire16 base s x hx pc (b.profile _ (frame.ctx.stable.prepare base 16)).1 (jump_aligned b 6)
    · intro w safe
      exact retire16 base (patchByte s w.1 w.2) x hx pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 16)).1 (jump_aligned b 6)
  · refine local_jump 17 (sitePC base 28) frame retired ?_ ?_
    · exact retire17 base s pc (b.profile _ (frame.ctx.stable.prepare base 17)).1 (jump_aligned b 28)
    · intro w safe
      exact retire17 base (patchByte s w.1 w.2) pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 17)).1 (jump_aligned b 28)
  · obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    refine local_branch 18 (sitePC base 28) (x = 0) frame retired ?_ ?_
    · exact retire18 base s x hx pc (b.profile _ (frame.ctx.stable.prepare base 18)).1 (jump_aligned b 28)
    · intro w safe
      exact retire18 base (patchByte s w.1 w.2) x hx pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 18)).1 (jump_aligned b 28)
  · obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    refine local_write 19 .x5 _ frame rfl retired (retire19 base s x hx pc) ?_
    intro w _
    exact retire19 base (patchByte s w.1 w.2) x hx pc
  · refine local_write 20 .x6 _ frame rfl retired (retire20 base s pc) ?_
    intro w _
    exact retire20 base (patchByte s w.1 w.2) pc
  · obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x6 (by decide +kernel)
    refine local_branch 21 (sitePC base 23) (x ≠ y) frame retired ?_ ?_
    · exact retire21 base s x y hx hy pc (b.profile _ (frame.ctx.stable.prepare base 21)).1 (jump_aligned b 23)
    · intro w safe
      exact retire21 base (patchByte s w.1 w.2) x y hx hy pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 21)).1 (jump_aligned b 23)
  · obtain ⟨x, hx⟩ := frame.gpr.get .x17 (by decide +kernel)
    obtain ⟨y, hy⟩ := frame.gpr.get .x16 (by decide +kernel)
    refine local_branch 22 (sitePC base 26) (x = y) frame retired ?_ ?_
    · exact retire22 base s x y hx hy pc (b.profile _ (frame.ctx.stable.prepare base 22)).1 (jump_aligned b 26)
    · intro w safe
      exact retire22 base (patchByte s w.1 w.2) x y hx hy pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 22)).1 (jump_aligned b 26)
  · refine local_write 23 .x15 _ frame rfl retired (retire23 base s pc) ?_
    intro w _
    exact retire23 base (patchByte s w.1 w.2) pc
  · refine local_write 24 .x13 _ frame rfl retired (retire24 base s pc) ?_
    intro w _
    exact retire24 base (patchByte s w.1 w.2) pc
  · refine local_jump 25 (sitePC base 28) frame retired ?_ ?_
    · exact retire25 base s pc (b.profile _ (frame.ctx.stable.prepare base 25)).1 (jump_aligned b 28)
    · intro w safe
      exact retire25 base (patchByte s w.1 w.2) pc (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 25)).1 (jump_aligned b 28)
  · refine local_write 26 .x15 _ frame rfl retired (retire26 base s pc) ?_
    intro w _
    exact retire26 base (patchByte s w.1 w.2) pc
  · refine local_write 27 .x13 _ frame rfl retired (retire27 base s pc) ?_
    intro w _
    exact retire27 base (patchByte s w.1 w.2) pc
  · exact False.elim ((pure.2.2.2.1) rfl)
  · exact False.elim ((pure.2.2.2.2) rfl)
  · refine local_write 30 .x10 _ frame rfl retired (retire30 base s pc) ?_
    intro w _
    exact retire30 base (patchByte s w.1 w.2) pc
  · refine local_jump 31 stop frame retired ?_ ?_
    · exact retireReturn base stop s pc link b.returnEven (b.profile _ (frame.ctx.stable.prepare base 31)).1 (b.profile _ (frame.ctx.stable.prepare base 31)).2.1
    · intro w safe
      exact retireReturn base stop (patchByte s w.1 w.2) pc link b.returnEven (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 31)).1 (b.profile _ ((frame.ctx.peer w safe).stable.prepare base 31)).2.1


theorem extent_word {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (b : Boundary p initial base source extent output stop len) (stable : Stable p initial s)
    (i : Index) (x offset a : Address) (pointer : s.regs.get? .x11 = some x) (sum : x + offset = a)
    (inside : a = extent ∨ a = extent + 8) :
    (vmem_read (.Regidx 11) offset 8 (.Load .Data) false false false).run (prepared base i s) =
      .ok (.Ok (mappedBytes (p.view s) a 8)) (prepared base i s) := by
  let t := prepared base i s
  have st := stable.prepare base i
  have readReg := read_x11 t x ((prepared_other base i s .x11 (by decide)).trans pointer)
  have aligned : a.toNat % 8 = 0 := by
    rcases inside with rfl | rfl
    · exact b.extAligned
    · exact b.extSecondAligned
  have unmasked := b.readUnmasked t st a (inside.elim Or.inl (fun h => .inr (.inl h)))
  exact vmem_read_address readReg sum unmasked
    ((b.profile t st).2.2.readWord (b.extentRead t st a inside).ordinary aligned)

theorem extent_word_peer {p : Placement} {s : Machine} {base source extent output a : Address}
    {len : Nat} (w : PeerWrite) (safe : PeerSafe p base source extent output len w.1)
    (inside : a = extent ∨ a = extent + 8) :
    mappedBytes (p.view (patchByte s w.1 w.2)) a 8 = mappedBytes (p.view s) a 8 := by
  apply mappedBytes_patch_peer
  intro j hj
  rcases inside with rfl | rfl
  · exact safe.extent j (by omega)
  · rw [BitVec.add_assoc]
    have add : (8 : Address) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.ofNat_add]
      rfl
    rw [add]
    exact safe.extent (8 + j) (by omega)

theorem output_word {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (b : Boundary p initial base source extent output stop len) (stable : Stable p initial s)
    (i : Index) (x offset word : Address) (part : Bool)
    (pointer : s.regs.get? .x12 = some x) (sum : x + offset = outputAddress output part) :
    (vmem_write (.Regidx 12) offset 8 word (.Store .Data) false false false).run (prepared base i s) =
      .ok (.Ok true) (patchWord (prepared base i s) (p.physical (outputAddress output part)) word) := by
  let t := prepared base i s
  have readReg := read_x12 t x ((prepared_other base i s .x12 (by decide)).trans pointer)
  exact vmem_write_address readReg sum (b.write t (stable.prepare base i) part) (b.outAligned part)

theorem local_store {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (b : Boundary p initial base source extent output stop len)
    (i : Index) (part : Bool) (word : Address) (frame : StepFrame p initial s base)
    (retired : Retired i s t)
    (baseline : Retired i s (storeStep base (p.physical (outputAddress output part)) word i s))
    (patched : ∀ w : PeerWrite, PeerSafe p base source extent output len w.1 →
      Retired i (patchByte s w.1 w.2)
        (storeStep base (p.physical (outputAddress output part)) word i (patchByte s w.1 w.2))) :
    Local p initial s t base source extent output stop len i := by
  have eq := (EStateM.Result.ok.inj (retired.symm.trans baseline)).2
  subst t
  refine ⟨⟨⟨frame.ctx.stable.storeStep _ _ _ _ (b.ordinaryOutput part),
    store_image b frame.ctx.image part i word⟩, frame.gpr.store s _ _ _ _⟩, ?_⟩
  intro w safe
  have apart : ∀ j < 8, w.1 ≠ p.physical (outputAddress output part) + BitVec.ofNat 64 j :=
    fun j hi eq => safe.output ⟨part, j, hi, eq⟩
  rw [← store_peer _ _ _ _ _ _ apart]
  exact patched w safe


def OwnedAccess (source extent output : Address) (len : Nat) (access : Access) : Prop :=
  (∃ a, (a = extent ∨ a = extent + 8) ∧ access = ⟨a, 8, false⟩) ∨
  (∃ i < len, access = ⟨source + BitVec.ofNat 64 i, 1, false⟩) ∨
  (∃ part, access = ⟨outputAddress output part, 8, true⟩)

def OwnedEvent (source extent output : Address) (len : Nat) (event : Observation) : Prop :=
  ∀ access, event.access = some access → OwnedAccess source extent output len access

theorem OwnedAccess.extentAddress {source extent output addr : Address} {len : Nat}
    (owned : OwnedAccess source extent output len ⟨addr, 8, false⟩) :
    addr = extent ∨ addr = extent + 8 := by
  rcases owned with ⟨a, inside, eq⟩ | ⟨j, hj, eq⟩ | ⟨part, eq⟩
  · cases eq
    exact inside
  · cases eq
  · cases eq

theorem OwnedAccess.sourceAddress {source extent output addr : Address} {len : Nat}
    (owned : OwnedAccess source extent output len ⟨addr, 1, false⟩) :
    ∃ j < len, addr = source + BitVec.ofNat 64 j := by
  rcases owned with ⟨a, inside, eq⟩ | ⟨j, hj, eq⟩ | ⟨part, eq⟩
  · cases eq
  · cases eq
    exact ⟨j, hj, rfl⟩
  · cases eq

theorem OwnedAccess.outputPart {source extent output addr : Address} {len : Nat}
    (owned : OwnedAccess source extent output len ⟨addr, 8, true⟩) :
    ∃ part, addr = outputAddress output part := by
  rcases owned with ⟨a, inside, eq⟩ | ⟨j, hj, eq⟩ | ⟨part, eq⟩
  · cases eq
  · cases eq
  · cases eq
    exact ⟨part, rfl⟩

theorem owned_prefix {source extent output : Address} {len n start : Nat} {access : Access}
    (fits : start + n ≤ len) (member : access ∈ prefixAccesses source start n) :
    OwnedAccess source extent output len access := by
  induction n generalizing start with
  | zero => simp [prefixAccesses] at member
  | succ n ih =>
    simp only [prefixAccesses, List.mem_cons] at member
    rcases member with rfl | tail
    · exact .inr (.inl ⟨start, by omega, rfl⟩)
    · exact ih (start := start + 1) (by omega) tail

theorem owned_call {source extent output : Address} {bytes : List UInt8} {events : List Observation}
    (trace : accesses events = callAccesses source extent output bytes) :
    ∀ event ∈ events, OwnedEvent source extent output (staged bytes).length event := by
  intro event member access observed
  have used : access ∈ accesses events :=
    List.mem_filterMap.mpr ⟨event, member, observed⟩
  rw [trace] at used
  simp only [callAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with ((rfl | rfl) | prefMember) | rfl | rfl
  · exact .inl ⟨extent + 8, .inr rfl, rfl⟩
  · exact .inl ⟨extent, .inl rfl, rfl⟩
  · exact owned_prefix (by simpa only [Nat.zero_add] using (reads_le 9 (staged bytes)).1) prefMember
  · exact .inr (.inr ⟨false, rfl⟩)
  · exact .inr (.inr ⟨true, rfl⟩)

set_option maxHeartbeats 600000 in
theorem local_step {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} (b : Boundary p initial base source extent output stop len)
    (i : Index) (pc : atPC base i s) (frame : StepFrame p initial s base)
    (link : s.regs.get? .x1 = some stop) (retired : Retired i s t)
    (owned : OwnedEvent source extent output len (observe base i s)) :
    Local p initial s t base source extent output stop len i := by
  by_cases a0 : i = 0
  · subst i
    obtain ⟨x, hx⟩ := frame.gpr.get .x11 (by decide +kernel)
    have inside := (owned ⟨x + 8, 8, false⟩ (by simp [observe, dataAt, hx])).extentAddress
    refine local_write 0 .x17 _ frame rfl retired
      (retire0 base s _ pc (extent_word b frame.ctx.stable 0 x 8 _ hx rfl inside)) ?_
    intro w safe
    have read := extent_word b (frame.ctx.peer w safe).stable 0 x 8 _ hx rfl inside
    rw [extent_word_peer w safe inside] at read
    exact retire0 base (patchByte s w.1 w.2) _ pc read
  by_cases a1 : i = 1
  · subst i
    obtain ⟨x, hx⟩ := frame.gpr.get .x11 (by decide +kernel)
    have inside := (owned ⟨x, 8, false⟩ (by simp [observe, dataAt, hx])).extentAddress
    refine local_write 1 .x11 _ frame rfl retired
      (retire1 base s _ pc (extent_word b frame.ctx.stable 1 x 0 x hx (BitVec.add_zero _) inside)) ?_
    intro w safe
    have read := extent_word b (frame.ctx.peer w safe).stable 1 x 0 x hx (BitVec.add_zero _) inside
    rw [extent_word_peer w safe inside] at read
    exact retire1 base (patchByte s w.1 w.2) _ pc read
  by_cases a8 : i = 8
  · subst i
    obtain ⟨x, hx⟩ := frame.gpr.get .x5 (by decide +kernel)
    obtain ⟨j, hj, eq⟩ := (owned ⟨x, 1, false⟩ (by simp [observe, dataAt, hx])).sourceAddress
    subst x
    refine local_write 8 .x5 _ frame rfl retired (retire8 base s _ pc (source_access b frame.ctx.stable j hj hx)) ?_
    intro w safe
    have read := source_access b (frame.ctx.peer w safe).stable j hj hx
    rw [view_patch_peer _ _ _ _ _ (safe.data j hj)] at read
    exact retire8 base (patchByte s w.1 w.2) _ pc read
  by_cases a28 : i = 28
  · subst i
    obtain ⟨x, hx⟩ := frame.gpr.get .x12 (by decide +kernel)
    obtain ⟨word, val⟩ := frame.gpr.get .x15 (by decide +kernel)
    obtain ⟨part, eq⟩ := (owned ⟨x, 8, true⟩ (by simp [observe, dataAt, hx])).outputPart
    have sum := (BitVec.add_zero x).trans eq
    refine local_store b 28 part word frame retired
      (retire28 _ _ _ _ pc val (output_word b frame.ctx.stable 28 x 0 word part hx sum)) ?_
    intro w safe
    exact retire28 _ _ _ _ pc val (output_word b (frame.ctx.peer w safe).stable 28 x 0 word part hx sum)
  by_cases a29 : i = 29
  · subst i
    obtain ⟨x, hx⟩ := frame.gpr.get .x12 (by decide +kernel)
    obtain ⟨word, val⟩ := frame.gpr.get .x13 (by decide +kernel)
    obtain ⟨part, sum⟩ := (owned ⟨x + 8, 8, true⟩ (by simp [observe, dataAt, hx])).outputPart
    refine local_store b 29 part word frame retired
      (retire29 _ _ _ _ pc val (output_word b frame.ctx.stable 29 x 8 word part hx sum)) ?_
    intro w safe
    exact retire29 _ _ _ _ pc val (output_word b (frame.ctx.peer w safe).stable 29 x 8 word part hx sum)
  exact local_pure b i pc frame link retired ⟨a0, a1, a8, a28, a29⟩


def SafeBatch (p : Placement) (base source extent output : Address) (len : Nat)
    (batch : List PeerWrite) : Prop :=
  ∀ w ∈ batch, PeerSafe p base source extent output len w.1

theorem StepFrame.peer {p : Placement} {initial s : Machine} {base source extent output : Address}
    {len : Nat} (frame : StepFrame p initial s base) (w : PeerWrite)
    (safe : PeerSafe p base source extent output len w.1) :
    StepFrame p initial (patchByte s w.1 w.2) base :=
  ⟨frame.ctx.peer w safe, frame.gpr⟩

theorem StepFrame.peers {p : Placement} {initial s : Machine} {base source extent output : Address}
    {len : Nat} (frame : StepFrame p initial s base) (writes : List PeerWrite)
    (safe : SafeBatch p base source extent output len writes) :
    StepFrame p initial (applyPeerWrites s writes) base := by
  induction writes generalizing s with
  | nil => exact frame
  | cons w rest ih =>
    exact ih (frame.peer w (safe w (by simp))) (fun q h => safe q (by simp [h]))

theorem ObservedStep.locality {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} {event : Observation} (one : ObservedStep base stop s t event)
    (b : Boundary p initial base source extent output stop len)
    (initialLink : initial.regs.get? .x1 = some stop) (frame : StepFrame p initial s base)
    (owned : OwnedEvent source extent output len event) :
    StepFrame p initial t base ∧
      ∀ w : PeerWrite, PeerSafe p base source extent output len w.1 →
        ObservedStep base stop (patchByte s w.1 w.2) (patchByte t w.1 w.2) event := by
  obtain ⟨i, pc, _, _, _, retired, rfl⟩ := one.index
  have link := (frame.ctx.stable.1.registers .x1 rfl).trans initialLink
  have eff := local_step b i pc frame link retired owned
  exact ⟨eff.frame, fun w safe => observed_peer b frame.ctx i pc w safe (eff.peer w safe)⟩

theorem Run.peer {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} {events : List Observation} (run : Run base stop s events t)
    (b : Boundary p initial base source extent output stop len)
    (initialLink : initial.regs.get? .x1 = some stop) (frame : StepFrame p initial s base)
    (owned : ∀ event ∈ events, OwnedEvent source extent output len event)
    (w : PeerWrite) (safe : PeerSafe p base source extent output len w.1) :
    Run base stop (patchByte s w.1 w.2) events (patchByte t w.1 w.2) := by
  induction run with
  | done s => exact .done _
  | next one rest ih =>
    have eff := one.locality b initialLink frame (owned _ (by simp))
    exact .next (eff.2 w safe) (ih eff.1 (fun e member => owned e (by simp [member])))

theorem Run.peers {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} {events : List Observation} (run : Run base stop s events t)
    (b : Boundary p initial base source extent output stop len)
    (initialLink : initial.regs.get? .x1 = some stop) (frame : StepFrame p initial s base)
    (owned : ∀ event ∈ events, OwnedEvent source extent output len event)
    (batch : List PeerWrite) (safe : SafeBatch p base source extent output len batch) :
    Run base stop (applyPeerWrites s batch) events (applyPeerWrites t batch) := by
  induction batch generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    have wSafe := safe w (by simp)
    exact ih (run.peer b initialLink frame owned w wSafe) (frame.peer w wSafe)
      (fun q h => safe q (by simp [h]))

inductive ScheduledReturn (base stop : Address) :
    Machine → List (List PeerWrite) → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some stop) : ScheduledReturn base stop s [] [] s
  | next {s t u : Machine} {batch : List PeerWrite} {batches : List (List PeerWrite)}
      {event : Observation} {events : List Observation}
      (one : ObservedStep base stop (applyPeerWrites s batch) t event)
      (rest : ScheduledReturn base stop t batches events u) :
      ScheduledReturn base stop s (batch :: batches) (event :: events) u

@[simp] theorem applyPeerWrites_regs (s : Machine) (writes : List PeerWrite) :
    (applyPeerWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    exact ih (patchByte s w.1 w.2)

theorem applyPeerWrites_concat (s : Machine) (a b : List PeerWrite) :
    applyPeerWrites (applyPeerWrites s a) b = applyPeerWrites s (a ++ b) :=
  (List.foldl_append ..).symm

theorem Run.schedule {p : Placement} {initial s t : Machine} {base source extent output stop : Address}
    {len : Nat} {events : List Observation} (run : Run base stop s events t)
    (b : Boundary p initial base source extent output stop len)
    (initialLink : initial.regs.get? .x1 = some stop) (frame : StepFrame p initial s base)
    (owned : ∀ event ∈ events, OwnedEvent source extent output len event)
    (returned : t.regs.get? .PC = some stop)
    (batches : List (List PeerWrite)) (count : batches.length = events.length)
    (safe : ∀ batch ∈ batches, SafeBatch p base source extent output len batch) :
    ScheduledReturn base stop s batches events (applyPeerWrites t batches.flatten) := by
  induction events generalizing s t batches with
  | nil =>
    cases run
    cases batches with
    | nil => exact .done _ returned
    | cons batch tail => simp at count
  | cons event events ih =>
    cases batches with
    | nil => simp at count
    | cons batch tail =>
      have grant := safe batch (by simp)
      have patched := run.peers b initialLink frame owned batch grant
      cases patched with
      | next one rest =>
        have stepFrame := (one.locality b initialLink (frame.peers batch grant) (owned event (by simp))).1
        have restOwned : ∀ e ∈ events, OwnedEvent source extent output len e :=
          fun e member => owned e (by simp [member])
        have restReturned : (applyPeerWrites t batch).regs.get? .PC = some stop := by simpa using returned
        have result := ih rest stepFrame restOwned restReturned tail
          (Nat.succ.inj count) (fun next member => safe next (by simp [member]))
        have execution := ScheduledReturn.next one result
        rw [applyPeerWrites_concat] at execution
        exact execution


theorem equal {p : Placement} {s : Machine} {base source extent output stop : Address}
    {bytes : List UInt8} (call : CallInput p s base source extent output stop bytes) (known : KnownGPR s) :
    ∃ events final, Run base stop s events final ∧ Kept s final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = resultMemory p s output bytes ∧
      (∀ a, ¬OutputRegion p output a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      events.length ≤ 132 ∧ accesses events = callAccesses source extent output bytes ∧
      (∀ slots : List (List PeerWrite), slots.length = events.length →
        SafeBatch p base source extent output (staged bytes).length slots.flatten →
        ScheduledReturn base stop s slots events (applyPeerWrites final slots.flatten)) := by
  obtain ⟨events, final, run, kept, returned, status, memory, frame, bound, trace⟩ := exact_call call
  refine ⟨events, final, run, kept, returned, status, memory, frame, bound, trace, ?_⟩
  intro slots count safe
  exact run.schedule call.boundary call.returnReg ⟨⟨Stable.refl p s, call.image⟩, known⟩
    (owned_call trace) returned slots count
    (fun batch member w inBatch => safe w (List.mem_flatten.mpr ⟨batch, member, inBatch⟩))

#print axioms equal

end Libp2p.VarintGet.RISCV64
