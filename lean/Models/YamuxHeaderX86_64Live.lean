import Proofs.YamuxHeaderX86_64Replay

namespace Libp2p.YamuxHeader.X86_64
open X86

def siteAt (offset : Nat) : Option (Fin 14) :=
  (List.finRange 14).find? (fun site => offsets[site.val]! == offset)

def codeBytes (memory : Mem) (address : Val) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (memory.read (address + BitVec.ofNat 64 i)))

def siteBytes (site : Fin 14) : List UInt8 :=
  (image.drop offsets[site.val]!).take instructions[site.val]!.len

/-- The modeled byte memory contains the relocated code image. Execute
    permissions are an external platform grant; the pinned x86 model has
    total byte memory. Decoder correctness remains independently trusted. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site : Fin 14,
    codeBytes memory (base + BitVec.ofNat 64 offsets[site.val]!) instructions[site.val]!.len =
      siteBytes site

def liveFetch (base : Val) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip instructions[site.val]!.len)

def instructionAt (site : Fin 14) : Instr := instructions[site.val]!
def sitePC (base : Val) (site : Fin 14) : Val := base + BitVec.ofNat 64 offsets[site.val]!

theorem site_lookup (site : Fin 14) : siteAt offsets[site.val]! = some site := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> decide +revert +kernel

theorem site_decode (site : Fin 14) : decode (siteBytes site) = some (instructionAt site) := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> decide +revert +kernel

theorem liveFetch_site {base : Val} {s : Cpu} (site : Fin 14)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = sitePC base site) :
    liveFetch base s = some (instructionAt site) := by
  unfold liveFetch
  rw [pc]
  have off : (sitePC base site - base).toNat = offsets[site.val]! := by
    rw [sitePC, BitVec.add_comm, BitVec.add_sub_cancel]
    simp [offsets]
    obtain ⟨i, bound⟩ := site
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> simp
  rw [off, site_lookup]
  change decode (codeBytes s.mem (base + BitVec.ofNat 64 offsets[site.val]!) instructions[site.val]!.len) = _
  rw [loaded site]
  exact site_decode site

end Libp2p.YamuxHeader.X86_64
