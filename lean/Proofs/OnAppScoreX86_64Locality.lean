import Proofs.OnAppScoreX86_64Serial
import Requirements.OnAppScoreX86_64Equal

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Span)
open Peer.X86_64 (PeerSafe testRax zeroFinish)
open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

macro "scoreMplexLocal " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ decl.getId))

omit placement peerPlacement in
private theorem local_read {s t : Cpu} {a : Val} {b : BitVec 8}
    (h : RelatedPatch s t a b) (p : Val) (safe : ∀ j < 8, p + BitVec.ofNat 64 j ≠ a) :
    t.mem.readSize .q p = s.mem.readSize .q p := by
  apply may_readN
  intro i hi
  rw [h.2, Mem.read_write_ne _ _ _ _ (safe i hi)]

omit placement peerPlacement in
private theorem instruction_observe (s : Cpu) (m : Mem) (i : Instr) :
    Peer.X86_64.observation {s with mem := m} i = Peer.X86_64.observation s i := by
  cases i with
  | mk op width => cases op <;> rfl

omit peerPlacement in
private theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (outside : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i,List.mem_range.mp member,hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

omit peerPlacement in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (live : s.ms = none) (i : Fin 15)
    (safe : PeerSafe (Peer.X86_64.observation s instructions[i.val]!) a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  have liveT : t.ms = none := (congrArg Cpu.ms related.1).trans live
  obtain ⟨j, fits⟩ := i
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (scoreMplexLocal peer_neutral) related live .rsp false 56
  · apply (scoreMplexLocal peer_spill) related live .rdi 32 5
    intro k hk
    exact (safe true _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]) k hk).symm
  · apply (scoreMplexLocal peer_spill) related live .rsi 40 5
    intro k hk
    exact (safe true _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]) k hk).symm
  · change RelatedPatch (step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s)
      (step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ t) a b
    rw [related.1]
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get]
    exact ⟨rfl,related.2⟩
  · apply (scoreMplexLocal peer_call) related live callDelta
    intro k hk
    exact (safe true _ 8 List.mem_cons_self k hk).symm
  · apply (scoreMplexLocal peer_reload) related live .rax 48 5
    exact safe false _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup, finish,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get])
  · change RelatedPatch (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s)
      (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ t) a b
    rw [Peer.X86_64.test_rax s live, Peer.X86_64.test_rax t liveT, related.1]
    exact ⟨rfl, related.2⟩
  · change RelatedPatch (step ⟨.jcc .e 18, 2⟩ s) (step ⟨.jcc .e 18, 2⟩ t) a b
    rw [Peer.X86_64.branch_absent s live, Peer.X86_64.branch_absent t liveT, related.1]
    split
    · unfold Cpu.setRipChecked
      split <;> simp only [Cpu.halt, live] <;> exact ⟨rfl, related.2⟩
    · exact ⟨rfl, related.2⟩
  · change RelatedPatch (step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s)
      (step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ t) a b
    have same := local_read related (s.regs.rsp + 32#64) (safe false _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup, finish,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]))
    rw [add_node s live, add_node t liveT, related.1]
    rw [related.1] at same
    exact ⟨by simp [same, Cpu.setReg, Cpu.setFlags, Cpu.setRip], related.2⟩
  · apply (scoreMplexLocal peer_reload) related live .rcx 40 5
    exact safe false _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup, finish,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get])
  · change RelatedPatch (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 8}), 4⟩ s)
      (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 8}), 4⟩ t) a b
    have same := local_read related (s.regs.rcx + 8#64) (safe false _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup, finish,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]))
    rw [fetch_score s live, fetch_score t liveT, related.1]
    rw [related.1] at same
    exact ⟨by simp [same, Cpu.setReg, Cpu.setRip], related.2⟩
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rax, disp := 120}) (.reg .rdx), 4⟩ s)
      (step ⟨.mov .q (.mem {base := some .rax, disp := 120}) (.reg .rdx), 4⟩ t) a b
    rw [store_score s live, store_score t liveT, related.1]
    refine ⟨rfl, writeN_commute related.2 _ _ 8 ?_⟩
    intro j hj eq
    exact safe true _ 8 (by
      simp [Peer.X86_64.observation, Slot.X86_64.observation, instructions, sites, setup, finish,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]) j hj eq.symm
  · change RelatedPatch (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s)
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ t) a b
    rw [Peer.X86_64.zero_finish s live, Peer.X86_64.zero_finish t liveT, related.1]
    exact ⟨rfl, related.2⟩
  · exact (scoreMplexLocal peer_neutral) related live .rsp true 56
  · exact (scoreMplexLocal peer_return) related live (safe false s.regs.rsp 8 List.mem_cons_self)

theorem Step.patch {base s after t event} {a : Val} {b : BitVec 8}
    (current : Step base s after event) (related : RelatedPatch s t a b)
    (code : CodeSafe base a) (data : PeerSafe event a) :
    ∃ next, Step base t next event ∧ RelatedPatch after next a b := by
  cases current with
  | wrapper i live pc fetched =>
    have run : t.ms = none := (congrArg Cpu.ms related.1).trans live
    have sitePC := (congrArg Cpu.rip related.1).trans pc
    have fetched' := (fetch_peer related code.1).trans fetched
    have equal : Peer.X86_64.observation t instructions[i.val]! =
        Peer.X86_64.observation s instructions[i.val]! := by rw [related.1, instruction_observe]
    refine ⟨step instructions[i.val]! t, ?_, instruction_patch related live i data⟩
    rw [← equal]
    exact .wrapper i run sitePC fetched'
  | peer edge =>
    obtain ⟨next, replay, agreement⟩ := edge.patch related code.2 data
    exact ⟨next,.peer replay,agreement⟩

end Libp2p.OnAppScore.X86_64
