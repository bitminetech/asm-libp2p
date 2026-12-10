import Proofs.PBSizeRISCV64Boundary
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchWord view_patch_peer put_patch_commute)

theorem ClosedRun.trans {p : Placement} {base f l o : Address} {s t u : Machine} {xs ys}
    (one : ClosedRun p base f l o xs s t) (two : ClosedRun p base f l o ys t u) :
    ClosedRun p base f l o (xs ++ ys) s u := by
  induction one with
  | refl => exact two
  | next head _ ih => exact .next head (ih two)

theorem ClosedRun.serial {p : Placement} {base f l o : Address} {s t : Machine} {sites}
    (run : ClosedRun p base f l o sites s t) : Run base sites s t := by
  induction run with
  | refl => exact .refl _
  | next head _ ih => exact .next (head.2 [] (by simp)) ih

theorem ClosedRun.observe {p : Placement} {base f l o : Address} {s t : Machine} {sites}
    (run : ClosedRun p base f l o sites s t) :
    Observed base (publicTrace f l o sites) s t := by
  induction run with
  | refl => exact .refl _
  | @next i tail start mid final head _ ih =>
    have live := head.2 [] (by simp)
    change Observed base ((i, publicAddress f l o i) :: publicTrace f l o tail) start final
    rw [← head.1]
    exact .next live ih

theorem peers_regs (s : Machine) (writes : Writes) : (applyPeerWrites s writes).regs = s.regs :=
  VarintLength.RISCV64.applyPeerWrites_regs _ _

theorem peers_append (s : Machine) (left right : Writes) :
    applyPeerWrites (applyPeerWrites s left) right = applyPeerWrites s (left ++ right) := by
  simp only [applyPeerWrites, List.foldl_append]

theorem peers_put (s : Machine) (r : Register) (v : RegisterType r) (writes : Writes) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change put (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (put s r v) w.1 w.2) rest
    rw [ih]
    exact congrArg (fun t => applyPeerWrites t rest) (put_patch_commute s w.1 w.2 r v)

theorem peers_prepared_regs (base : Address) (i : Fin 22) (s : Machine) (writes : Writes) :
    (prepared base i (applyPeerWrites s writes)).regs = (prepared base i s).regs := by
  simp only [prepared, peers_put, peers_regs]

theorem ClosedStep.peers {p : Placement} {base f l o : Address} {s t : Machine} {i}
    (closed : ClosedStep p base f l o i s t) (earlier : Writes)
    (safe : ∀ w ∈ earlier, PeerSafe p base f l o w.1) :
    ClosedStep p base f l o i (applyPeerWrites s earlier) (applyPeerWrites t earlier) := by
  refine ⟨?_, ?_⟩
  · simpa only [access, peers_regs] using closed.1
  · intro tail okay
    rw [peers_append, peers_append]
    exact closed.2 (earlier ++ tail) (fun w h => (List.mem_append.mp h).elim (safe w) (okay w))

theorem ClosedRun.peers {p : Placement} {base f l o : Address} {s t : Machine} {sites}
    (closed : ClosedRun p base f l o sites s t) (writes : Writes)
    (safe : ∀ w ∈ writes, PeerSafe p base f l o w.1) :
    ClosedRun p base f l o sites (applyPeerWrites s writes) (applyPeerWrites t writes) := by
  induction closed with
  | refl => exact .refl _
  | next head _ ih => exact .next (head.peers writes safe) ih

theorem ClosedRun.schedule {p : Placement} {base f l o : Address} {s t : Machine} {sites}
    (run : ClosedRun p base f l o sites s t) (slots : List Writes) (count : slots.length = sites.length + 1)
    (safe : ∀ w ∈ slots.flatten, PeerSafe p base f l o w.1) :
    Interleaves base (publicTrace f l o sites) slots s (applyPeerWrites t slots.flatten) := by
  induction sites generalizing slots s t with
  | nil =>
    cases run
    cases slots with
    | nil => simp at count
    | cons peer rest =>
      cases rest with
      | nil => simpa using Interleaves.done (base := base) s peer
      | cons _ _ => simp at count
  | cons i sites ih =>
    cases slots with
    | nil => simp at count
    | cons peer rest =>
      have pilot := run.peers peer (fun w h => safe w (by simp [h]))
      cases pilot with
      | next head tail =>
        have count' : rest.length = sites.length + 1 := by simp at count; omega
        have scheduled := ih tail rest count' (fun w h => safe w (by simp [h]))
        simp only [publicTrace, List.map_cons, ← head.1, List.flatten_cons, ← peers_append]
        exact .next peer (head.2 [] (by simp)) scheduled

theorem stable_peers {p : Placement} {s t : Machine} (stable : Stable p s t)
    (writes : Writes) (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites t writes) := by
  induction writes generalizing t with
  | nil => exact stable
  | cons w rest ih =>
    apply ih ?_ (fun w h => ordinary w (List.mem_cons_of_mem _ h))
    have head := ordinary w List.mem_cons_self
    refine ⟨?_, stable.2.trans (RAMFrame.insert head w.2)⟩
    exact ⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

theorem image_peers {p : Placement} {s : Machine} {base : Address}
    (loaded : ImageMapped (p.view s) base) (writes : Writes)
    (apart : ∀ w ∈ writes, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    apply ih ?_ (fun w h => apart w (List.mem_cons_of_mem _ h))
    intro i bound
    change (p.view (patchByte s w.1 w.2)).byteAt _ = _
    rw [view_patch_peer _ _ _ _ _ (apart w List.mem_cons_self i bound)]
    exact loaded i bound

theorem local_context {p : Placement} {initial s : Machine} {base f l o : Address}
    (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (writes : Writes) (safe : ∀ w ∈ writes, PeerSafe p base f l o w.1) :
    Stable p initial (applyPeerWrites s writes) ∧ ImageMapped (p.view (applyPeerWrites s writes)) base :=
  ⟨stable_peers stable writes (fun w h => (safe w h).1),
    image_peers loaded writes (fun w h i bound =>
      (safe w h).2.1 i (Nat.lt_of_lt_of_le bound (by decide : image.length ≤ executableExtent)))⟩

abbrev NoAccess (i : Fin 22) := i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 17

theorem no_access {f l o : Address} (s : Machine) (i : Fin 22) (pure : NoAccess i) :
    access s i = publicAddress f l o i := by
  simp [access, publicAddress, pure.1, pure.2.1, pure.2.2]

theorem closed_write {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22)
    (pc : s.regs.get? .PC = some (sitePC base i)) (r : Register) (v : RegisterType r)
    (notPC : r ≠ .nextPC) (accessed : access s i = publicAddress f l o i)
    (scalar : ∀ writes : Writes, (∀ w ∈ writes, PeerSafe p base f l o w.1) →
      let u := prepared base i (applyPeerWrites s writes)
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedStep p base f l o i s (writeAdvanced base i s r v) := by
  refine ⟨accessed, ?_⟩
  intro writes safe
  obtain ⟨stillStable, stillLoaded⟩ := local_context stable loaded writes safe
  have nextPC : (applyPeerWrites s writes).regs.get? .PC = some (sitePC base i) := by
    rw [peers_regs, pc]
  have retired := retire_write b stillStable stillLoaded i nextPC r v notPC (scalar writes safe)
  simpa only [writeAdvanced, prepared, peers_put] using retired

theorem closed_write_reg {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22)
    (pc : s.regs.get? .PC = some (sitePC base i)) (r : Register) (v : RegisterType r)
    (notPC : r ≠ .nextPC) (pure : NoAccess i)
    (scalar : ∀ u : Machine, u.regs = (prepared base i s).regs →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedStep p base f l o i s (writeAdvanced base i s r v) :=
  closed_write b stable loaded i pc r v notPC (no_access s i pure)
    (fun _ _ => scalar _ (peers_prepared_regs _ _ _ _))

theorem closed_jump {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22) (pure : NoAccess i)
    (pc : s.regs.get? .PC = some (sitePC base i)) (target : Address)
    (scalar : ∀ writes : Writes, (∀ w ∈ writes, PeerSafe p base f l o w.1) →
      let u := prepared base i (applyPeerWrites s writes)
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u .nextPC target)) :
    ClosedStep p base f l o i s (jumpAdvanced base i s target) := by
  refine ⟨no_access s i pure, ?_⟩
  intro writes safe
  obtain ⟨stillStable, stillLoaded⟩ := local_context stable loaded writes safe
  have nextPC : (applyPeerWrites s writes).regs.get? .PC = some (sitePC base i) := by
    rw [peers_regs, pc]
  have retired := retire_jump b stillStable stillLoaded i nextPC target (scalar writes safe)
  simpa only [jumpAdvanced, prepared, peers_put] using retired

theorem closed_fallthrough {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22) (pure : NoAccess i)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (scalar : ∀ writes : Writes, (∀ w ∈ writes, PeerSafe p base f l o w.1) →
      let u := prepared base i (applyPeerWrites s writes)
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) u) :
    ClosedStep p base f l o i s (fallthrough base i s) := by
  refine ⟨no_access s i pure, ?_⟩
  intro writes safe
  obtain ⟨stillStable, stillLoaded⟩ := local_context stable loaded writes safe
  have nextPC : (applyPeerWrites s writes).regs.get? .PC = some (sitePC base i) := by
    rw [peers_regs, pc]
  have retired := retire_fallthrough b stillStable stillLoaded i nextPC (scalar writes safe)
  simpa only [fallthrough, prepared, peers_put] using retired

end Libp2p.PBSize.RISCV64
