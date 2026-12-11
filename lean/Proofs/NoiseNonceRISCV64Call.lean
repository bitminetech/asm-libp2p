import Proofs.NoiseNonceRISCV64Boundary
import Proofs.VarintLengthRISCV64Concurrency
import Proofs.NoiseNonce

set_option linter.unusedSimpArgs false

noncomputable section
namespace Libp2p.NoiseNonce.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (Machine Frame patchWord patchByte Observation patchWord_mem_congr patchWord_byte)


def stored (p : Placement) (base : Address) (site : Fin 7)
    (s : Machine) (pointer value : Address) : Machine :=
  put (patchWord (prepared base site s) (p.physical pointer) value) .PC (sequentialTarget base site)

def returned (base : Address) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base 6 s) .nextPC target) .PC target

theorem observe_pc (base : Address) (site : VarintLength.RISCV64.Site) (s : Machine) :
    (observe base site s).pc = base + BitVec.ofNat 64 site.offset := rfl

theorem Replay.toFirstReturn {base stop : Address} {s t : Machine} {events : List Observation}
    (run : Replay base s events t) (ret : t.regs.get? .PC = some stop)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop) :
    FirstReturn base stop s events t := by
  induction run with
  | done => exact .done _ ret
  | next site member pc fetch decode retire rest ih =>
    exact .next site (by rw [pc]; exact fun eq => outside site member (Option.some.inj eq))
      member pc fetch decode retire (ih ret)

open VarintLength.RISCV64 (Stable applyPeerWrites applyPeerWrites_regs put_peers
  patchWord_commute_peers stable_peers mappedBytes_peers view_patch_peer)

theorem Boundary.rebase {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (stable : Stable p s t) : Boundary p t base inputs output where
  profile u h := boundary.profile u (stable.trans h)
  fetch u h := boundary.fetch u (stable.trans h)
  read u h := boundary.read u (stable.trans h)
  readUnmasked u h := boundary.readUnmasked u (stable.trans h)
  dataProfile u h := boundary.dataProfile u (stable.trans h)
  write u h := boundary.write u (stable.trans h)
  contiguousOutput := boundary.contiguousOutput
  ordinaryOutput := boundary.ordinaryOutput
  separateCode := boundary.separateCode
  distinctOutput := boundary.distinctOutput

theorem prepared_peers (base : Address) (site : Fin 7) (s : Machine)
    (writes : List (Address × BitVec 8)) :
    prepared base site (applyPeerWrites s writes) = applyPeerWrites (prepared base site s) writes := by
  simp only [prepared, put_peers]

theorem observe_peers (s : Machine) (base : Address) (site : VarintLength.RISCV64.Site)
    (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp only [observe, applyPeerWrites_regs]

def PeerSafe (p : Placement) (base input out peer : Address) : Prop :=
  p.ordinary peer ∧
  (∀ i < executableExtent, p.physical (base + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 8, p.physical (input + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 8, peer ≠ p.physical out + BitVec.ofNat 64 i) ∧
  (∀ i < 8, peer ≠ p.physical (out + 8) + BitVec.ofNat 64 i)

theorem applyPeerWrites_append (s : Machine) (a b : List (Address × BitVec 8)) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]

/-- Each instruction remains local after every finite prefix of permitted peer writes. -/
inductive ClosedReplay (base : Address) (safe : Address → Prop) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : ClosedReplay base safe s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, safe w.1) →
        Replay base (applyPeerWrites s writes) [event] (applyPeerWrites t writes))
      (rest : ClosedReplay base safe t events u) : ClosedReplay base safe s (event :: events) u

theorem ClosedReplay.prefix {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (run : ClosedReplay base safe s events t)
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, safe w.1) :
    ClosedReplay base safe (applyPeerWrites s writes) events (applyPeerWrites t writes) := by
  induction run with
  | done _ => exact .done _
  | next step rest ih =>
    apply ClosedReplay.next ?_ ih
    intro later permitted
    have both : ∀ w ∈ writes ++ later, safe w.1 := by
      intro w member
      simp only [List.mem_append] at member
      exact member.elim (allowed w) (permitted w)
    simpa only [applyPeerWrites_append] using step (writes ++ later) both

/-- A scheduler may insert arbitrary permitted peer byte stores between instructions. -/
inductive Interleaves (base : Address) (safe : Address → Prop) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Interleaves base safe s [] s
  | cpu {s t u : Machine} {event : Observation} {events : List Observation}
      (step : Replay base s [event] t) (rest : Interleaves base safe t events u) :
      Interleaves base safe s (event :: events) u
  | peer {s t : Machine} {events : List Observation} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves base safe (patchByte s a b) events t) :
      Interleaves base safe s events t

theorem Interleaves.peers_before {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (writes : List (Address × BitVec 8))
    (allowed : ∀ w ∈ writes, safe w.1)
    (run : Interleaves base safe (applyPeerWrites s writes) events t) : Interleaves base safe s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    apply Interleaves.peer w.1 w.2 (allowed w (by simp))
    apply ih (by intro v member; exact allowed v (by simp [member]))
    exact run

/-- Given proved closed locality, all finite slots of peer stores have the serial result. -/
theorem ClosedReplay.schedule {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (run : ClosedReplay base safe s events t)
    (slots : List (List (Address × BitVec 8))) (size : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, safe w.1) :
    Interleaves base safe s events (applyPeerWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have nil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply Interleaves.peers_before first
        · intro w member; apply allowed w; simp [member]
        · exact .done _
  | cons event events ih =>
    cases run with
    | next step rest =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, safe w.1 := by intro w member; apply allowed w; simp [member]
        have laterAllowed : ∀ w ∈ later.flatten, safe w.1 := by intro w member; apply allowed w; simp [member]
        have prefixed := rest.prefix first firstAllowed
        have scheduled := ih prefixed later laterSize laterAllowed
        have one := Interleaves.cpu (step first firstAllowed) scheduled
        have all := Interleaves.peers_before first firstAllowed one
        simpa only [List.flatten_cons, applyPeerWrites_append] using all

theorem ClosedReplay.trans {base : Address} {safe : Address → Prop} {s t u : Machine}
    {xs ys : List Observation} (left : ClosedReplay base safe s xs t)
    (right : ClosedReplay base safe t ys u) : ClosedReplay base safe s (xs ++ ys) u := by
  induction left with
  | done _ => exact right
  | next step rest ih => exact .next step (ih right)

theorem imageMapped_peers (p : Placement) (s : Machine) (base : Address)
    (writes : List (Address × BitVec 8)) (loaded : ImageMapped (p.view s) base)
    (apart : ∀ w ∈ writes, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) base
    apply ih _ ?_ tail
    intro i hi
    rw [view_patch_peer p s w.1 (base + BitVec.ofNat 64 i) w.2 (head i hi)]
    exact loaded i hi

set_option maxHeartbeats 1600000 in
theorem execution {p : Placement} {s : Machine} {base input outputAddr target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (inputReg : s.regs.get? .x10 = some input) (outputReg : s.regs.get? .x11 = some outputAddr)
    (linkReg : s.regs.get? .x1 = some target) (aligned : input.toNat % 8 = 0)
    (outAligned : outputAddr.toNat % 8 = 0) (hiAligned : (outputAddr + 8).toNat % 8 = 0)
    (linkAligned : Sail.BitVec.access target 0 = 0#1) (loan : ∃ r ∈ inputs, Span r input 8)
    (lowLoan : Span output outputAddr 8) (highLoan : Span output (outputAddr + 8) 8) :
    ∃ t, Replay base s (trace base input outputAddr) t ∧
      ClosedReplay base (PeerSafe p base input outputAddr) s (trace base input outputAddr) t ∧
      Frame p output s t ∧
      t.regs.get? .x10 = some 0#64 ∧ t.regs.get? .PC = some target ∧
      t.mem = (patchWord (patchWord s (p.physical outputAddr) (lowWord (mappedBytes (p.view s) input 8)))
        (p.physical (outputAddr + 8)) (highWord (mappedBytes (p.view s) input 8))).mem := by
  let n := mappedBytes (p.view s) input 8
  let a := writeAdvanced base 0 s .x5 n
  have pointer : (prepared base 0 s).regs.get? .x10 = some input := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using inputReg
  obtain ⟨h0, f0⟩ := frameLoad boundary (Frame.refl p output s) valid loaded even pc aligned loan pointer
  have pc1 : a.regs.get? .PC = some (sitePC base 1) := by
    simp [a, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, VarintLength.RISCV64.Encoding.width]
  have val1 : a.regs.get? .x5 = some n := by
    simp [a, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  let b := writeAdvanced base 1 a .x6 (lowWord n)
  obtain ⟨h1, f1⟩ := frameShiftLeft boundary f0 valid loaded even n pc1 val1
  have pc2 : b.regs.get? .PC = some (sitePC base 2) := by
    simp [b, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites,
      VarintLength.RISCV64.Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have valLow : b.regs.get? .x6 = some (lowWord n) := by
    simp [b, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have outB : b.regs.get? .x11 = some outputAddr := by
    rw [f1.stable.1.registers .x11 rfl, outputReg]
  have ptr2 : (prepared base 2 b).regs.get? .x11 = some outputAddr := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using outB
  let c := stored p base 2 b outputAddr (lowWord n)
  obtain ⟨h2, f2⟩ := frameStoreLow boundary f1 valid loaded even (lowWord n) pc2 valLow outAligned lowLoan ptr2
  have pc3 : c.regs.get? .PC = some (sitePC base 3) := by
    simp [c, stored, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites,
      VarintLength.RISCV64.Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have val3 : c.regs.get? .x5 = some n := by
    change (put (prepared base 2 b) .PC (sequentialTarget base 2)).regs.get? .x5 = some n
    simpa [b, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using val1
  let d := writeAdvanced base 3 c .x5 (highWord n)
  obtain ⟨h3, f3⟩ := frameShiftRight boundary f2 valid loaded even n pc3 val3
  have pc4 : d.regs.get? .PC = some (sitePC base 4) := by
    simp [d, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites,
      VarintLength.RISCV64.Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have valHigh : d.regs.get? .x5 = some (highWord n) := by
    simp [d, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have outD : d.regs.get? .x11 = some outputAddr := by
    have kept := f3.stable.1.registers .x11 rfl
    change d.regs.get? .x11 = s.regs.get? .x11 at kept
    exact kept.trans outputReg
  have ptr4 : (prepared base 4 d).regs.get? .x11 = some (outputAddr + 8 - 8) := by
    rw [BitVec.add_sub_cancel]
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using outD
  let e := stored p base 4 d (outputAddr + 8) (highWord n)
  obtain ⟨h4, f4⟩ := frameStoreHigh boundary f3 valid loaded even (highWord n) pc4 valHigh hiAligned highLoan ptr4
  have pc5 : e.regs.get? .PC = some (sitePC base 5) := by
    simp [e, stored, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites,
      VarintLength.RISCV64.Encoding.width, BitVec.add_assoc] <;> decide +kernel
  let f := writeAdvanced base 5 e .x10 0#64
  obtain ⟨h5, f5⟩ := frameZero boundary f4 valid loaded even pc5
  have pc6 : f.regs.get? .PC = some (sitePC base 6) := by
    simp [f, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites,
      VarintLength.RISCV64.Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have link6 : f.regs.get? .x1 = some target := by
    have kept := f5.stable.1.registers .x1 rfl
    change f.regs.get? .x1 = s.regs.get? .x1 at kept
    exact kept.trans linkReg
  let t := returned base f target
  obtain ⟨h6, f6⟩ := frameReturn boundary f5 valid loaded even target pc6 link6 linkAligned
  have o0 : observe base (siteAt 0) s = event base 0 (some input) := by
    change Observation.mk _ _ (s.regs.get? .x10) = Observation.mk _ _ (some input)
    rw [inputReg]
    rfl
  have o2 : observe base (siteAt 2) b = event base 2 (some outputAddr) := by
    change Observation.mk _ _ ((b.regs.get? .x11).map (· + 0#64)) = Observation.mk _ _ (some outputAddr)
    rw [outB]
    simp only [Option.map_some, BitVec.add_zero]
    rfl
  have o4 : observe base (siteAt 4) d = event base 4 (some (outputAddr + 8)) := by
    change Observation.mk _ _ ((d.regs.get? .x11).map (· + 8#64)) = Observation.mk _ _ (some (outputAddr + 8))
    rw [outD]
    rfl
  change Replay base s [observe base (siteAt 0) s] a at h0
  change Replay base b [observe base (siteAt 2) b] c at h2
  change Replay base d [observe base (siteAt 4) d] e at h4
  rw [o0] at h0
  rw [o2] at h2
  rw [o4] at h4
  refine ⟨t, ?_, ?_, f6, ?_, ?_, ?_⟩
  · exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
  · have context {q : Machine} (frame : Frame p output s q)
        (writes : List (Address × BitVec 8))
        (safe : ∀ w ∈ writes, PeerSafe p base input outputAddr w.1) :
        Boundary p (applyPeerWrites q writes) base inputs output ∧
          ImageMapped (p.view (applyPeerWrites q writes)) base := by
      have stable := frame.stable.trans (stable_peers p q writes (fun w hw => (safe w hw).1))
      refine ⟨boundary.rebase stable, imageMapped_peers p q base writes (frameImage boundary frame loaded) ?_⟩
      intro w hw j hj
      exact (safe w hw).2.1 j (by change j < 24 at hj; change j < 26; omega)
    refine ClosedReplay.next (t := a) ?_ (ClosedReplay.next (t := b) ?_
      (ClosedReplay.next (t := c) ?_ (ClosedReplay.next (t := d) ?_
      (ClosedReplay.next (t := e) ?_ (ClosedReplay.next (t := f) ?_
      (ClosedReplay.next (t := t) ?_ (.done t)))))))

    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context (Frame.refl p output s) writes safe
      have run := frameLoad borrowing (Frame.refl p output (applyPeerWrites s writes)) valid imageLoaded even
        (by simpa only [applyPeerWrites_regs] using pc) aligned loan
        (by simpa only [prepared_peers, applyPeerWrites_regs] using pointer)
      have inputSame := mappedBytes_peers p s input 8 writes (fun w hw => (safe w hw).2.2.1)
      simpa only [a, n, observe_peers, o0, inputSame, writeAdvanced, prepared_peers, put_peers] using run.1
    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context f0 writes safe
      have run := frameShiftLeft borrowing (Frame.refl p output (applyPeerWrites a writes)) valid imageLoaded even n
        (by simpa only [applyPeerWrites_regs] using pc1) (by simpa only [applyPeerWrites_regs] using val1)
      simpa only [b, observe_peers, writeAdvanced, prepared_peers, put_peers] using run.1
    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context f1 writes safe
      have run := frameStoreLow borrowing (Frame.refl p output (applyPeerWrites b writes)) valid imageLoaded even
        (lowWord n) (by simpa only [applyPeerWrites_regs] using pc2)
        (by simpa only [applyPeerWrites_regs] using valLow) outAligned lowLoan
        (by simpa only [prepared_peers, applyPeerWrites_regs] using ptr2)
      have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical outputAddr + BitVec.ofNat 64 i :=
        fun w hw => (safe w hw).2.2.2.1
      simpa only [c, stored, observe_peers, o2, prepared_peers,
        patchWord_commute_peers _ _ _ writes apart, put_peers] using run.1
    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context f2 writes safe
      have run := frameShiftRight borrowing (Frame.refl p output (applyPeerWrites c writes)) valid imageLoaded even n
        (by simpa only [applyPeerWrites_regs] using pc3) (by simpa only [applyPeerWrites_regs] using val3)
      simpa only [d, observe_peers, writeAdvanced, prepared_peers, put_peers] using run.1
    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context f3 writes safe
      have run := frameStoreHigh borrowing (Frame.refl p output (applyPeerWrites d writes)) valid imageLoaded even
        (highWord n) (by simpa only [applyPeerWrites_regs] using pc4)
        (by simpa only [applyPeerWrites_regs] using valHigh) hiAligned highLoan
        (by simpa only [prepared_peers, applyPeerWrites_regs] using ptr4)
      have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical (outputAddr + 8) + BitVec.ofNat 64 i :=
        fun w hw => (safe w hw).2.2.2.2
      simpa only [e, stored, observe_peers, o4, prepared_peers,
        patchWord_commute_peers _ _ _ writes apart, put_peers] using run.1
    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context f4 writes safe
      have run := frameZero borrowing (Frame.refl p output (applyPeerWrites e writes)) valid imageLoaded even
        (by simpa only [applyPeerWrites_regs] using pc5)
      simpa only [f, observe_peers, writeAdvanced, prepared_peers, put_peers] using run.1
    · intro writes safe
      obtain ⟨borrowing, imageLoaded⟩ := context f5 writes safe
      have run := frameReturn borrowing (Frame.refl p output (applyPeerWrites f writes)) valid imageLoaded even target
        (by simpa only [applyPeerWrites_regs] using pc6) (by simpa only [applyPeerWrites_regs] using link6) linkAligned
      simpa only [t, returned, observe_peers, prepared_peers, put_peers] using run.1
  · simp [t, f, returned, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  · simp [t, returned, prepared, put, Std.ExtDHashMap.get?_insert]
  · have firstMem : c.mem = (patchWord s (p.physical outputAddr) (lowWord n)).mem := by
      apply patchWord_mem_congr
      rfl
    have secondMem : t.mem = (patchWord (patchWord s (p.physical outputAddr) (lowWord n))
        (p.physical (outputAddr + 8)) (highWord n)).mem := by
      apply patchWord_mem_congr
      exact firstMem
    exact secondMem

end Libp2p.NoiseNonce.RISCV64
