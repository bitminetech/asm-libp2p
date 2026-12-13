import Proofs.DecayRISCV64Refine
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchWord applyPeerWrites applyPeerWrites_regs
  applyPeerWrites_append mappedBytes_peers view_patch_peer patchWord_commute_peers put_peers)

structure PeerSafe (c : Call) (p : Placement) (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ i < executableExtent, p.physical (addressAt c.base i) ≠ peer
  buffers : ∀ arg ∈ c.buffers, ∀ i < 8, p.physical (addressAt arg i) ≠ peer
  returnCode : ∀ i < 2, p.physical (addressAt c.back i) ≠ peer

structure Observation where
  pc : Address
  granules : List (Address × Nat)
  data : Option (Bool × Address × Nat)

def observed (c : Call) (site : Site) (s : Machine) : Observation :=
  let address := addressAt c.base site.offset
  let encoding : VarintLength.RISCV64.Encoding := match site.encoding with
    | .compressed word => .compressed word
    | .base word => .base word
  ⟨address, VarintLength.RISCV64.granulesAt address encoding,
    match site.scalar with
    | .LOAD (_, src, _, _, bytes) => (projectReg s src).map fun a => (false, a, bytes.toNat)
    | .STORE (_, _, dst, bytes) => (projectReg s dst).map fun a => (true, a, bytes.toNat)
    | _ => none⟩

theorem project_peers (s : Machine) (writes : List (Address × BitVec 8)) (r : regidx) :
    projectReg (applyPeerWrites s writes) r = projectReg s r := by
  cases r
  simp only [projectReg, applyPeerWrites_regs]

theorem observe_peers (c : Call) (site : Site) (s : Machine) (writes : List (Address × BitVec 8)) :
    observed c site (applyPeerWrites s writes) = observed c site s := by
  unfold observed
  split <;> simp only [project_peers]

structure ObservedStep (c : Call) (event : Observation) (s t : Machine) : Prop where
  linked : ∃ site ∈ sites, Single c site s t ∧ event = observed c site s

inductive Closed (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.back) : Closed c p s [] s
  | next {s t final : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        ObservedStep c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : Closed c p t events final) : Closed c p s (event :: events) final

inductive Interleaves (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.back) : Interleaves c p s [] s
  | cpu {s t final : Machine} {event : Observation} {events : List Observation}
      (step : ObservedStep c event s t) (rest : Interleaves c p t events final) :
      Interleaves c p s (event :: events) final
  | peer {s final : Machine} {events : List Observation} (address : Address) (byte : BitVec 8)
      (allowed : PeerSafe c p address) (rest : Interleaves c p (patchByte s address byte) events final) :
      Interleaves c p s events final

theorem Closed.prefix {c : Call} {p : Placement} {s final : Machine} {events : List Observation}
    (run : Closed c p s events final)
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    Closed c p (applyPeerWrites s writes) events (applyPeerWrites final writes) := by
  induction run with
  | done state returned => exact .done _ (by simpa only [applyPeerWrites_regs] using returned)
  | next step rest ih =>
    apply Closed.next ?_ ih
    intro later permitted
    have safe : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permitted w)
    simpa only [applyPeerWrites_append] using step (writes ++ later) safe

theorem Interleaves.peers {c : Call} {p : Placement} {s final : Machine} {events : List Observation}
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, PeerSafe c p w.1)
    (run : Interleaves c p (applyPeerWrites s writes) events final) :
    Interleaves c p s events final := by
  induction writes generalizing s with
  | nil => exact run
  | cons write rest ih =>
    apply Interleaves.peer write.1 write.2 (allowed write (by simp))
    exact ih (by intro w member; exact allowed w (by simp [member])) run

theorem Closed.schedule {c : Call} {p : Placement} {s final : Machine} {events : List Observation}
    (run : Closed c p s events final) (slots : List (List (Address × BitVec 8)))
    (size : slots.length = events.length + 1) (safe : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c p s events (applyPeerWrites final slots.flatten) := by
  induction events generalizing s final slots with
  | nil =>
    cases run with
    | done state returned =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have empty : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact Interleaves.peers first (fun w member => safe w (by simp [member]))
          (.done _ (by simpa only [applyPeerWrites_regs] using returned))
  | cons event events ih =>
    cases run with
    | next step rest =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstSafe : ∀ w ∈ first, PeerSafe c p w.1 := fun w member => safe w (by simp [member])
        have laterSafe : ∀ w ∈ later.flatten, PeerSafe c p w.1 := fun w member => safe w (by simp [member])
        have shifted := rest.prefix first firstSafe
        have resumed := ih shifted later laterSize laterSafe
        have execution := Interleaves.peers first firstSafe (.cpu (step first firstSafe) resumed)
        simpa only [List.flatten_cons, applyPeerWrites_append] using execution

theorem Stable.peer {c : Call} {p : Placement} {initial s : Machine}
    (stable : Stable p initial s) (address : Address) (byte : BitVec 8)
    (safe : PeerSafe c p address) : Stable p initial (patchByte s address byte) := by
  refine ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩,
    stable.2.trans ?_⟩
  exact RAMFrame.insert safe.ordinary byte

theorem Stable.peers {c : Call} {p : Placement} {initial s : Machine}
    (stable : Stable p initial s) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Stable p initial (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact stable
  | cons w rest ih =>
    exact ih (stable.peer w.1 w.2 (safe w (by simp))) (fun k member => safe k (by simp [member]))

theorem image_peers {c : Call} {p : Placement} {s : Machine} (rom : ImageMapped (p.view s) c.base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) c.base := by
  induction writes generalizing s with
  | nil => exact rom
  | cons w rest ih =>
    apply ih ?_ (fun k member => safe k (by simp [member]))
    intro i valid
    have fits : imageBits.length ≤ executableExtent := by decide +kernel
    exact (view_patch_peer p s w.1 _ w.2 ((safe w (by simp)).code i (by omega))).trans (rom i valid)

theorem buffer_peers {c : Call} {p : Placement} (s : Machine) (a : Address)
    (input : a ∈ c.buffers) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    mappedBytes (p.view (applyPeerWrites s writes)) a 8 = mappedBytes (p.view s) a 8 :=
  mappedBytes_peers p s a 8 writes (fun w member i bound => (safe w member).buffers a input i bound)

theorem replace_peers (s : Machine) (writes : List (Address × BitVec 8)) (reg : regidx) (v : Word) :
    replaceReg (applyPeerWrites s writes) v reg = applyPeerWrites (replaceReg s v reg) writes := by
  cases reg with
  | Regidx index =>
    by_cases h : index = 0#5
    · simp [replaceReg, h]
    · simpa only [replaceReg, h, if_false] using put_peers s _ _ writes

theorem put_with_peers (s : Machine) (writes : List (Address × BitVec 8))
    (reg : Register) (v : RegisterType reg) :
    put (applyPeerWrites s writes) reg v = applyPeerWrites (put s reg v) writes :=
  put_peers s reg v writes

theorem prepared_peers (c : Call) (site : Site) (s : Machine) (writes : List (Address × BitVec 8)) :
    prepared c site (applyPeerWrites s writes) = applyPeerWrites (prepared c site s) writes :=
  put_peers s .nextPC _ writes

theorem registerView_peers {s : Machine} {t : ScalarState} (view : RegisterView s t)
    (writes : List (Address × BitVec 8)) : RegisterView (applyPeerWrites s writes) t := by
  intro reg
  rw [project_peers]
  exact view reg

theorem arithmetic_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} {dst : regidx} {word : Word}
    (view : RegisterView m s) (effect : ArithmeticEffect s site.scalar dst word)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ObservedStep c (observed c site m) (applyPeerWrites m writes)
      (applyPeerWrites (put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)) writes) := by
  have actual := (retire_arithmetic entry (stable.peers writes safe) member (image_peers rom writes safe)
    (by simpa only [applyPeerWrites_regs] using pc) (registerView_peers view writes) effect).1
  rw [prepared_peers, replace_peers, put_with_peers] at actual
  exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

theorem load_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s) (src dst : regidx)
    (kind : site.scalar = .LOAD (0, src, dst, false, 8))
    (input : s.read src ∈ c.buffers)
    (agrees : mappedBytes (p.view m) (s.read src) 8 = s.readWord (s.read src))
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ObservedStep c (observed c site m) (applyPeerWrites m writes)
      (applyPeerWrites (put (replaceReg (prepared c site m) (s.readWord (s.read src)) dst)
        .PC (nextAddress c site)) writes) := by
  have value := (buffer_peers m (s.read src) input writes safe).trans agrees
  have actual := (retire_load entry (stable.peers writes safe) member (image_peers rom writes safe)
    (by simpa only [applyPeerWrites_regs] using pc) (registerView_peers view writes) src dst kind input value).1
  rw [prepared_peers, replace_peers, put_with_peers] at actual
  exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

theorem jump_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s) (imm : BitVec 21)
    (kind : site.scalar = .JAL (imm, zreg))
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    let next := addressAt c.base (Int.ofNat site.offset + imm.toInt).toNat
    ObservedStep c (observed c site m) (applyPeerWrites m writes)
      (applyPeerWrites (put (put (prepared c site m) .nextPC next) .PC next) writes) := by
  have actual := (retire_jump entry (stable.peers writes safe) member (image_peers rom writes safe)
    (by simpa only [applyPeerWrites_regs] using pc) (registerView_peers view writes) imm kind).1
  rw [prepared_peers, put_with_peers, put_with_peers] at actual
  exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

theorem branch_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s) (lhs rhs : regidx) (imm : BitVec 13) (op : bop)
    (kind : site.scalar = .BTYPE (imm, rhs, lhs, op))
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    let next := if branchTaken op (s.read lhs) (s.read rhs) then
      (Int.ofNat site.offset + imm.toInt).toNat else site.offset + site.encoding.width
    let stage := if branchTaken op (s.read lhs) (s.read rhs) then
      put (prepared c site m) .nextPC (addressAt c.base next) else prepared c site m
    ObservedStep c (observed c site m) (applyPeerWrites m writes)
      (applyPeerWrites (put stage .PC (addressAt c.base next)) writes) := by
  have actual := (retire_branch entry (stable.peers writes safe) member (image_peers rom writes safe)
    (by simpa only [applyPeerWrites_regs] using pc) (registerView_peers view writes) lhs rhs imm op kind).1
  dsimp only at actual ⊢
  by_cases taken : (branchTaken op (s.read lhs) (s.read rhs)) = true
  · simp only [if_pos taken, prepared_peers, put_with_peers] at actual ⊢
    exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩
  · simp only [if_neg taken, prepared_peers, put_with_peers] at actual ⊢
    exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

theorem return_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s)
    (kind : site.scalar = .JALR (0, .Regidx 1, zreg))
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ObservedStep c (observed c site m) (applyPeerWrites m writes)
      (applyPeerWrites (put (put (prepared c site m) .nextPC c.back) .PC c.back) writes) := by
  have actual := (retire_back entry (stable.peers writes safe) member (image_peers rom writes safe)
    (by simpa only [applyPeerWrites_regs] using pc) (registerView_peers view writes) kind).1
  rw [prepared_peers, put_with_peers, put_with_peers] at actual
  exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

theorem store_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s)
    (kind : site.scalar = .STORE (0, .Regidx 5, .Regidx 10, 8))
    (pointer : m.regs.get? .x10 = some c.counter)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ObservedStep c (observed c site m) (applyPeerWrites m writes)
      (applyPeerWrites (put (patchWord (prepared c site m) (p.physical c.counter) (s.read (.Regidx 5)))
        .PC (nextAddress c site)) writes) := by
  have e := (registerView_peers view writes).set_next_pc (nextAddress c site)
  have actual := retire_store entry (stable.peers writes safe) member (image_peers rom writes safe)
    (by simpa only [applyPeerWrites_regs] using pc) kind
    (by simpa only [applyPeerWrites_regs] using pointer) _ (e.read (.Regidx 5))
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical c.counter + BitVec.ofNat 64 i := by
    intro w member i bound
    have separation := ((safe w member).buffers c.counter (by simp [Call.buffers]) i bound).symm
    rwa [entry.writableContiguous i bound] at separation
  rw [prepared_peers, patchWord_commute_peers _ _ _ writes apart, put_with_peers] at actual
  exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

private theorem fflags_peers (m : Machine) (control : BitVec 32) (status : BitVec 64)
    (flags : BitVec 5) (writes : List (Address × BitVec 8)) :
    Libp2p.RISCV64.FFlags.withFflags (applyPeerWrites m writes) control status flags =
      applyPeerWrites (Libp2p.RISCV64.FFlags.withFflags m control status flags) writes := by
  let rounding := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let sticky := Sail.BitVec.updateSubrange rounding 4 0 flags
  let dirty := Sail.BitVec.updateSubrange status 14 13 3#2
  let sd := Sail.BitVec.updateSubrange dirty 63 63 1#1
  change put (put (put (put (applyPeerWrites m writes) .fcsr rounding) .fcsr sticky) .mstatus dirty) .mstatus sd =
    applyPeerWrites (put (put (put (put m .fcsr rounding) .fcsr sticky) .mstatus dirty) .mstatus sd) writes
  simp only [put_with_peers]

theorem fflags_local {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    {s : ScalarState} (view : RegisterView m s)
    (kind : site.scalar = .CSRReg (1, .Regidx 17, zreg, .CSRRS))
    (control : BitVec 32) (status : BitVec 64)
    (fcsr : m.regs.get? .fcsr = some control) (statusRead : m.regs.get? .mstatus = some status)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    let flags := _get_Fcsr_FFLAGS control ||| (s.read (.Regidx 17)).setWidth 5
    let after := put (Libp2p.RISCV64.FFlags.withFflags (prepared c site m) control status flags)
      .PC (nextAddress c site)
    ObservedStep c (observed c site m) (applyPeerWrites m writes) (applyPeerWrites after writes) := by
  have e := (registerView_peers view writes).set_next_pc (nextAddress c site)
  obtain ⟨actualControl, actualStatus, controlPeer, statusPeer, actual⟩ :=
    retire_flags entry (stable.peers writes safe) member (image_peers rom writes safe)
      (by simpa only [applyPeerWrites_regs] using pc) kind _ (e.read (.Regidx 17))
  rw [applyPeerWrites_regs, fcsr] at controlPeer
  rw [applyPeerWrites_regs, statusRead] at statusPeer
  cases Option.some.inj controlPeer
  cases Option.some.inj statusPeer
  rw [prepared_peers, fflags_peers, put_with_peers] at actual
  exact ⟨site, member, actual, (observe_peers c site m writes).symm⟩

end Libp2p.Decay.RISCV64
