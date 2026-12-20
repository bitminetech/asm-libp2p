import Proofs.PeerScoreX86_64Scalar
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site180 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[180]! s = effect 180 s := by
    have op : instructions[180]! = ⟨.pop .q (.reg .rbx), 1⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.popValue, Regs.get, Cpu.readMem, Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site181 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[181]! s = effect 181 s := by
    have op : instructions[181]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect5 (i : Fin 182) (s : Cpu) (running : s.ms = none)
    (_mask : BehaviourPenalty.X86_64.Masked s)
    (reserve : i.val ∈ [16, 22, 28, 36, 42, 53, 64, 69, 75, 82, 86, 87, 89, 91, 97, 101, 126, 131, 134, 135, 137, 139, 149, 154, 164, 170] → canonical (destination i.val s) = true)
    (returning : i.val = 181 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 180 ≤ i.val ∧ i.val < 182) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 180 ∨ i = 181 := by omega
  rcases idx with rfl | rfl
  · exact site180 s running
  · exact site181 s running (returning rfl)

end Libp2p.PeerScore.X86_64
