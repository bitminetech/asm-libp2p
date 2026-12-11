import Proofs.ByteEqualityX86_64Frame

namespace Libp2p.ByteEquality.X86_64

open X86

def fixedData (job out stack : Val) (site : Site) : List Access :=
  match site.val with
  | 0 => [(false, job, 8)]
  | 1 => [(false, job + 8#64, 8)]
  | 5 => [(false, job + 32#64, 8)]
  | 9 => [(false, job + 16#64, 8)]
  | 10 => [(false, job + 24#64, 8)]
  | 31 => [(true, out, 8)]
  | 35 | 37 => [(false, stack, 8)]
  | _ => []

private theorem fixedAccess (s : Cpu) (site : Site) (noLeft : site ≠ 21) (noRight : site ≠ 22) :
    access (observe s instructions[site.val]!) =
      fixedData s.regs.rdi s.regs.rcx s.regs.rsp site := by
  have bound : site.val < 38 := site.isLt
  have valid : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨ site.val = 24 ∨
    site.val = 25 ∨ site.val = 26 ∨ site.val = 27 ∨ site.val = 28 ∨ site.val = 29 ∨
    site.val = 30 ∨ site.val = 31 ∨ site.val = 32 ∨ site.val = 33 ∨ site.val = 34 ∨
    site.val = 35 ∨ site.val = 36 ∨ site.val = 37 := by omega
  rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    first
    | exact False.elim (noLeft (Fin.ext h))
    | exact False.elim (noRight (Fin.ext h))
    | simp [fixedData, instructions, h, access, observe, Ea.addr, Ea.offset, Regs.get]

def FixedSites : List Site → Prop
  | [] => True
  | i :: rest => i ≠ 21 ∧ i ≠ 22 ∧
      ((i = 35 ∨ i = 37) → rest = []) ∧ FixedSites rest

theorem Run.fixedData {base : Val} {sites : List Site} {s t : Cpu}
    (run : Run base sites s t) (fixed : FixedSites sites) :
    dataLog sites s = sites.flatMap (fixedData s.regs.rdi s.regs.rcx s.regs.rsp) := by
  induction run with
  | refl => rfl
  | @next i s u t rest one tail ih =>
    rcases fixed with ⟨left, right, atEnd, nextFixed⟩
    have append := ih nextFixed
    cases one with
    | exec _ live _ =>
      simp only [dataLog, logEvents, List.flatMap_cons]
      rw [fixedAccess s i left right]
      change _ ++ dataLog rest (step instructions[i.val]! s) = _
      rw [append]
      by_cases terminal : i = 35 ∨ i = 37
      · simp only [atEnd terminal, List.flatMap_nil]
      · have nonSuccess : i ≠ 35 := fun h => terminal (.inl h)
        have nonReject : i ≠ 37 := fun h => terminal (.inr h)
        have kept := stepSaves s live i
        rw [kept.2.2.2.2.2.2.1, kept.2.2.2.2.2.2.2, stepStack s live i nonSuccess nonReject]

theorem setupFixed (j : Descriptor) : FixedSites (setupSites j) := by
  unfold setupSites
  repeat' split
  all_goals simp [FixedSites]

end Libp2p.ByteEquality.X86_64
