import Proofs.OnAppScoreX86_64Steps

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (subspan)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (loadFinish testRax)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def hitTrace (base : Val) (s : Cpu) (g : Peer.Geometry) : List Event :=
  [(site base 8, [(false, frame s + 32, 8)]), (site base 9, [(false, frame s + 40, 8)]),
   (site base 10, [(false, input s + 8, 8)]), (site base 11, [(true, scoreAddress s g, 8)])]

theorem hit_steps {base s t extent g} (e : Entry base s extent g)
    (pc : t.rip = site base 7) (sp : t.regs.rsp = frame s)
    (value : t.regs.rax = result s g) (mem : t.mem = peerMemory base s g)
    (live : t.ms = none) (flags : t.flags.zf = false) (hit : result s g ≠ 0) :
    let a := hitStates t
    Retires base ((site base 7, []) :: hitTrace base s g) t a.2.2.2.2 ∧
    a.2.2.2.2.rip = site base 12 ∧ a.2.2.2.2.regs.rsp = frame s ∧
    a.2.2.2.2.mem = updated base s g ∧ a.2.2.2.2.ms = none := by
  let a := (hitStates t).1
  let b := (hitStates t).2.1
  let c := (hitStates t).2.2.1
  let d := (hitStates t).2.2.2.1
  let f := (hitStates t).2.2.2.2
  have pa : a.rip = site base 8 := by
    change t.rip + 2#64 = _
    rw [pc, site, BitVec.add_assoc]
    rfl
  have pb : b.rip = site base 9 := by
    change a.rip + 5#64 = _
    rw [pa, site, BitVec.add_assoc]
    rfl
  have pc' : c.rip = site base 10 := by
    change b.rip + 5#64 = _
    rw [pb, site, BitVec.add_assoc]
    rfl
  have pd : d.rip = site base 11 := by
    change c.rip + 4#64 = _
    rw [pc', site, BitVec.add_assoc]
    rfl
  have pf : f.rip = site base 12 := by
    change d.rip + 4#64 = _
    rw [pd, site, BitVec.add_assoc]
    rfl
  have addresses : c.regs.rcx = input s ∧ d.regs.rax = node s + result s g := by
    constructor
    · change t.mem.readSize .q (t.regs.rsp + 40#64) = _
      rw [mem, sp]
      exact saved_read base s g 1
    · change t.regs.rax + t.mem.readSize .q (t.regs.rsp + 32#64) = _
      rw [mem, sp, value, show (peerMemory base s g).readSize .q (frame s + 32#64) = node s
        from saved_read base s g 0, BitVec.add_comm]
  have payload : d.regs.rdx = bits s := by
    have stable := peer_agree base s g e.inputStack
    have score : Agree (peerMemory base s g) s.mem (input s + 8#64) 8 :=
      fun a word => stable a (subspan (offset := 8) (by decide) word)
    change t.mem.readSize .q (c.regs.rcx + 8#64) = _
    rw [addresses.1, mem]
    exact score.readWord
  have image : HasImage base t.mem := mem.symm ▸ peer_loaded e
  have first : Step base t a (site base 7, []) := by
    refine atSite 7 image live pc ?_ (congrArg (fun v : Val => (v,[])) pc)
    change step ⟨.jcc .e 18, 2⟩ t = _
    rw [Peer.X86_64.branch_absent t live]
    simp [flags, a, hitStates]
  have second : Step base a b (site base 8, [(false, frame s + 32, 8)]) := by
    refine atSite 8 image live pa (add_node a live) ?_
    change Slot.X86_64.observation a
      (Instr.mk (.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32})) 5) = _
    have whereSP : a.regs.rsp = frame s := sp
    simp [Slot.X86_64.observation, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, Size.bytes, pa, whereSP]
  have third : Step base b c (site base 9, [(false, frame s + 40, 8)]) := by
    refine atSite 9 image live pb (Peer.X86_64.load_finish b live .rcx 40) ?_
    change Slot.X86_64.observation b
      (Instr.mk (.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40})) 5) = _
    have whereSP : b.regs.rsp = frame s := sp
    simp [Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes, pb, whereSP]
  have fourth : Step base c d (site base 10, [(false, input s + 8, 8)]) := by
    refine atSite 10 image live pc' (fetch_score c live) ?_
    change Slot.X86_64.observation c
      (Instr.mk (.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 8})) 4) = _
    simp [Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes, pc', addresses.1]
  have fifth : Step base d f (site base 11, [(true, scoreAddress s g, 8)]) := by
    refine atSite 11 image live pd (store_score d live) ?_
    change Slot.X86_64.observation d
      (Instr.mk (.mov .q (.mem {base := some .rax, disp := 120}) (.reg .rdx)) 4) = _
    simp [Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes, pd, addresses.2, scoreAddress]
  have finalMem : f.mem = updated base s g := by
    change t.mem.writeSize .q (d.regs.rax + 120#64) d.regs.rdx = _
    rw [mem, addresses.2, payload, updated, if_neg hit]
    rfl
  exact ⟨.next first (.next second (.next third (.next fourth (.next fifth (.done _))))), pf, sp, finalMem, live⟩

end Libp2p.OnAppScore.X86_64
