import Models.RISCV64RAMFrame

namespace Discv5.RISCV64.LinuxRAM

open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline

/-- Fixed platform translation and permission classifications for ordinary RAM. -/
structure Placement where
  physical : Address → Address
  executable : Address → Prop
  readable : Address → Prop
  writable : Address → Prop
  ordinary : Address → Prop

/-- Virtual bytes are projected from the current physical RAM, rather than a
    static snapshot. The platform boundary separately supplies translation and
    access grants for every state that preserves its mapping metadata. -/
def Placement.view (p : Placement) (s : RAMMachine) : LinuxMapping :=
  ⟨fun a => (s.mem.get? (p.physical a).toNat).getD 0, p.executable, p.readable⟩

theorem Placement.view_insert_same (p : Placement) (s : RAMMachine) (a : Address) (v : BitVec 8) :
    (p.view { s with mem := s.mem.insert (p.physical a).toNat v }).byteAt a = v := by
  simp [Placement.view, Std.ExtHashMap.getElem?_insert]

theorem Placement.view_insert_other (p : Placement) (s : RAMMachine) (a b : Address) (v : BitVec 8)
    (different : p.physical a ≠ p.physical b) :
    (p.view { s with mem := s.mem.insert (p.physical a).toNat v }).byteAt b = (p.view s).byteAt b := by
  have differentNat : (p.physical a).toNat ≠ (p.physical b).toNat :=
    fun eq => different (BitVec.eq_of_toNat_eq eq)
  simp [Placement.view, Std.ExtHashMap.getElem?_insert, differentNat]

theorem Placement.frame_insert (p : Placement) (s : RAMMachine) (a : Address) (v : BitVec 8)
    (ordinary : p.ordinary (p.physical a)) :
    RAMFrame p.ordinary s { s with mem := s.mem.insert (p.physical a).toNat v } :=
  RAMFrame.insert ordinary v

end Discv5.RISCV64.LinuxRAM
