import Proofs.VarintGetRISCV64Observed

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Path (p : Placement) (base stop : Address) (s t : Machine) (events : List Observation) : Prop where
  run : Run base stop s events t
  stable : Stable p s t
  memory : t.mem = s.mem

theorem Stable.trans {p : Placement} {s t u : Machine} (a : Stable p s t) (b : Stable p t u) :
    Stable p s u := ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem Path.append {p : Placement} {base stop : Address} {s t u : Machine}
    {pre tail : List Observation} (a : Path p base stop s t pre) (b : Path p base stop t u tail) :
    Path p base stop s u (pre ++ tail) :=
  ⟨a.run.append b.run, a.stable.trans b.stable, b.memory.trans a.memory⟩

theorem register_path {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (i : Index) (r : Register) (v : RegisterType r) (allowed : volatile r = true)
    (pc : atPC base i s) (retired : Retired i s (registerStep base i s r v)) :
    Path p base stop s (registerStep base i s r v) [observe base i s] :=
  ⟨.next (observed boundary stable loaded i pc retired) (.done _),
    (Stable.refl p s).registerStep base i r v allowed, rfl⟩

theorem branch_path {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (i : Index) (target : Address) (pc : atPC base i s) (retired : Retired i s (branchStep base i s target)) :
    Path p base stop s (branchStep base i s target) [observe base i s] :=
  ⟨.next (observed boundary stable loaded i pc retired) (.done _),
    (Stable.refl p s).branchStep base i target, rfl⟩

theorem next_path {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (i : Index) (pc : atPC base i s) (retired : Retired i s (retireNext base i s)) :
    Path p base stop s (retireNext base i s) [observe base i s] :=
  ⟨.next (observed boundary stable loaded i pc retired) (.done _),
    (Stable.refl p s).retireNext base i, rfl⟩

theorem nextPC (base : Address) (i j : Index) (s : Machine)
    (next : sequential base i = sitePC base j) : atPC base j (retireNext base i s) :=
  (read_put _ _ _).trans (congrArg some next)

theorem writePC (base : Address) (i j : Index) (s : Machine) (r : Register) (v : RegisterType r)
    (next : sequential base i = sitePC base j) : atPC base j (registerStep base i s r v) :=
  (registerPC base i s r v).trans (congrArg some next)

theorem branchPC (base : Address) (i j : Index) (s : Machine) :
    atPC base j (branchStep base i s (sitePC base j)) := read_put _ _ _

theorem branch_other (base target : Address) (i : Index) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (npc : r ≠ .nextPC) :
    (branchStep base i s target).regs.get? r = s.regs.get? r := by
  unfold branchStep
  rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ npc, prepared_other _ _ _ _ npc]

theorem next_other (base : Address) (i : Index) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (npc : r ≠ .nextPC) :
    (retireNext base i s).regs.get? r = s.regs.get? r := by
  unfold retireNext
  rw [read_put_other _ _ _ _ pc, prepared_other _ _ _ _ npc]

theorem sequential_next (base : Address) (i j : Index)
    (offset : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]

def accesses (events : List Observation) : List Access :=
  events.filterMap Observation.access

theorem accesses_append (pre tail : List Observation) : accesses (pre ++ tail) = accesses pre ++ accesses tail :=
  List.filterMap_append

end Libp2p.VarintGet.RISCV64
