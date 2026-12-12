import Proofs.OnAppScoreX86_64Hit

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Span)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (loadFinish testRax zeroFinish)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem selected_steps {base s t extent g} (e : Entry base s extent g)
    (pc : t.rip = site base 5) (sp : t.regs.rsp = frame s)
    (live : t.ms = none) (mem : t.mem = peerMemory base s g) :
    let u := selected base s t g
    Retires base ([(site base 5, [(false, output s, 8)]), (site base 6, []), (site base 7, [])] ++
      (if result s g = 0 then [] else hitTrace base s g)) t u ∧
    u.rip = site base 12 ∧ u.regs.rsp = frame s ∧ u.mem = updated base s g ∧ u.ms = none := by
  obtain ⟨beforeBranch, branchPC, branchSP, value, branchMemory, running⟩ :=
    postcall_prefix e pc sp live mem
  let a := afterTest t
  have flags : a.flags.zf = (result s g == 0) := by
    change (testRax (loadFinish t .rax 48)).flags.zf = _
    rw [Peer.X86_64.test_zero]
    exact congrArg (fun p : Val => p == 0) value
  dsimp only
  by_cases miss : result s g = 0
  · rw [selected, if_pos miss, if_pos miss, updated, if_pos miss]
    have target : a.rip + 2#64 + 18#64 = site base 12 := by
      rw [branchPC, site, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have jump : Step base a (a.setRip (site base 12)) (site base 7, []) := by
      refine atSite 7 (branchMemory.symm ▸ peer_loaded e) running branchPC ?_
        (congrArg (fun p : Val => (p,[])) branchPC)
      change step ⟨.jcc .e 18, 2⟩ a = _
      have taken : a.flags.zf = true := by rw [flags, miss]; rfl
      rw [Peer.X86_64.branch_absent a running, if_pos taken, target]
      have canonical : X86.canonical (site base 12) = true := e.missPC
      simp [Cpu.setRipChecked, Cpu.setRip, canonical]
    exact ⟨beforeBranch.append (.next jump (.done _)),rfl,branchSP,branchMemory,running⟩
  · rw [selected, if_neg miss, if_neg miss]
    have skips : a.flags.zf = false := by rw [flags]; exact beq_eq_false_iff_ne.mpr miss
    obtain ⟨taken, dest, stack, memory, running⟩ :=
      hit_steps e branchPC branchSP value branchMemory running skips miss
    exact ⟨beforeBranch.append taken,dest,stack,memory,running⟩

theorem epilogue {base s t extent g} (e : Entry base s extent g)
    (pc : t.rip = site base 12) (sp : t.regs.rsp = frame s)
    (mem : t.mem = updated base s g) (live : t.ms = none) :
    let z := zeroFinish t .rax
    let a := step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ z
    let f := step ⟨.ret, 1⟩ a
    Retires base [(site base 12, []),(site base 13, []),(site base 14, [(false,s.regs.rsp,8)])] t f ∧
      f.rip = ret s ∧ f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧ f.regs.rax = 0 ∧
      f.mem = updated base s g := by
  let z := zeroFinish t .rax
  let a := step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ z
  let f := step ⟨.ret, 1⟩ a
  have hz : z.rip = site base 13 := by
    change t.rip + 2#64 = _
    rw [pc,site,BitVec.add_assoc]; rfl
  have hzlive : z.ms = none := live
  have effects := MplexHeader.X86_64.add_effect z hzlive .rsp 56
  have ar : a.regs = z.regs.set .rsp (z.regs.rsp + 56#64) := effects.1
  have am : a.mem = updated base s g := effects.2.1.trans mem
  have al : a.ms = none := effects.2.2.2
  have ap : a.rip = site base 14 := by
    change a.rip = _
    rw [effects.2.2.1,hz,site,BitVec.add_assoc]; rfl
  have as' : a.regs.rsp = s.regs.rsp := by
    rw [ar]
    change t.regs.rsp + 56#64 = s.regs.rsp
    rw [sp]
    change s.regs.rsp - 56#64 + 56#64 = s.regs.rsp
    apply BitVec.sub_add_cancel
  have dest : a.mem.readSize .q a.regs.rsp = ret s := by
    rw [as', am]
    exact return_read e
  have last := VarintPut.X86_64.return_effect a al (dest.symm ▸ e.returnPC)
  have first : Step base t z (site base 12,[]) :=
    atSite 12 (mem.symm ▸ updated_loaded e) live pc (Peer.X86_64.zero_finish t live .rax)
      (congrArg (fun p : Val => (p,[])) pc)
  have second : Step base z a (site base 13,[]) :=
    atSite 13 (show HasImage base z.mem from mem.symm ▸ updated_loaded e) hzlive hz rfl
      (congrArg (fun p : Val => (p,[])) hz)
  have third : Step base a f (site base 14,[(false,s.regs.rsp,8)]) := by
    refine atSite 14 (am.symm ▸ updated_loaded e) al ap rfl ?_
    change (a.rip, [(false,a.regs.rsp,8)]) = _
    rw [ap,as']
  refine ⟨.next first (.next second (.next third (.done _))), last.1.trans dest, ?_,
    last.2.2.2, ?_, last.2.1.trans am⟩
  · change f.regs.rsp = _
    rw [last.2.2.1]
    change a.regs.rsp + 8#64 = _
    rw [as']
    rfl
  · change f.regs.rax = 0
    rw [last.2.2.1, ar]
    rfl

def finalState (base : Val) (s : Cpu) (g : Peer.Geometry) : Cpu :=
  finishState base s (Peer.X86_64.finalState (ready base s) g) g

theorem serial {base s extent g} (e : Entry base s extent g) :
    let f := finalState base s g
    Retires base (fullTrace base s g) s f ∧
      f.rip = ret s ∧ f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧ f.regs.rax = 0 ∧
      f.mem = updated base s g := by
  let child := Peer.X86_64.finalState (ready base s) g
  have checked := compose_peer e
  obtain ⟨core, childPC, childSP', live, _, memory⟩ := Peer.X86_64.serial checked
  have addr : child.rip = site base 5 := childPC.trans (readSize_writeSize_q _ _ _)
  have stack : child.regs.rsp = frame s := by
    change _ = _
    rw [childSP']
    change childSP s + 8#64 = _
    rw [child_from_frame]
    apply BitVec.sub_add_cancel
  obtain ⟨path, pc, sp, mem, run⟩ := selected_steps e addr stack live memory
  obtain ⟨tail, status⟩ := epilogue e pc sp mem run
  refine ⟨?_, status⟩
  have result := (checked_setup e).1.append ((peer_steps core).append (path.append tail))
  simpa only [fullTrace, tailTrace, hitTrace, List.append_assoc, List.cons_append, List.nil_append] using result

omit placement peerPlacement in
theorem result_is_offset {s : Cpu} {g : Peer.Geometry} {extent : Nat}
    (valid : Peer.Valid extent g) :
    result s g = 0 ↔ Peer.lookup g (header s) (handle s) = 0 := by
  unfold result
  have fits : Peer.lookup g (header s) (handle s) < 2^64 := by
    by_cases miss : Peer.lookup g (header s) (handle s) = 0
    · simp [miss]
    · let offset := Peer.lookup g (header s) (handle s) + fieldOffset
      have hit : update g (header s) ⟨handle s, bits s⟩ = some (offset, bits s) := by simp [update, offset, miss]
      have bound := (update_in_state valid (header s) ⟨handle s, bits s⟩ hit).2.1
      have large := valid.extentFits
      change Peer.lookup g (header s) (handle s) + fieldOffset + 8 ≤ extent at bound
      omega
  constructor
  · intro matchZero
    have p := congrArg BitVec.toNat matchZero
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using p
  · intro miss
    simp [miss]

theorem reference {base s extent g} (e : Entry base s extent g) :
    let f := finalState base s g
    f.regs.rax = 0 ∧
      match update g (header s) ⟨handle s, bits s⟩ with
      | none => Agree f.mem s.mem (node s) extent
      | some (off,v) =>
        let p := node s + BitVec.ofNat 64 off
        f.mem.readSize .q p = v ∧ ∀ a, Span (node s) extent a → ¬ Span p 8 a →
          f.mem.read a = s.mem.read a := by
  obtain ⟨_,_,_,_,status,mem⟩ := serial e
  refine ⟨status,?_⟩
  rw [mem]
  have matchOffset := result_is_offset (s := s) e.valid
  by_cases miss : result s g = 0
  · rw [update, if_pos (matchOffset.mp miss), updated, if_pos miss]
    exact peer_agree base s g e.stateStack
  · rw [update, if_neg (fun absent => miss (matchOffset.mpr absent)), updated, if_neg miss]
    have addr : node s + BitVec.ofNat 64 (Peer.lookup g (header s) (handle s) + fieldOffset) =
        scoreAddress s g := by
      unfold scoreAddress result fieldOffset
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    change (_ : Val) = _ ∧ _
    rw [addr]
    refine ⟨readSize_writeSize_q _ _ _, fun a region outside => ?_⟩
    have read := VarintPut.X86_64.writeN_frame (peerMemory base s g) (scoreAddress s g) a (bits s) 8
      (fun i hi ac => outside ⟨i,hi,ac⟩)
    exact read.trans (peer_agree base s g e.stateStack a region)

#print axioms serial
#print axioms reference

end Libp2p.OnAppScore.X86_64
