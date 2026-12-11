import Requirements.HandleX86_64
import Proofs.HandleReference
import Proofs.HandleX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Handle.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)
open Libp2p.Slot.X86_64 (writtenDouble trunc_double)
open Libp2p.Slot (low32)

private theorem observeAt {base : Val} {s : Cpu} (i : Fin 12)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (ret : i.val = 11 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ObservedStep base s (effect i s) (observation s instructions[i.val]) := by
  have decoded := fetch_site base s i.val i.isLt loaded pc
  rw [getElem!_pos instructions i.val i.isLt] at decoded
  rw [← instruction_effect i s running ret]
  exact .exec i running decoded

private theorem cut_index (word : Val) :
    low32 (word >>> (5 : Nat)) = (word.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]

private theorem cut_generation (word : Val) : low32 word <<< (32 : Nat) = word <<< (32 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have rest : i - 32 < 32 := by omega
  have rest64 : i - 32 < 64 := by omega
  simp [low32, rest, hi, rest64, BitVec.getLsbD_eq_getElem]

private theorem writeLeavesImage {base : Val} {s : Cpu} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (v : Val) : ImageLoaded base (s.mem.writeSize .q s.regs.rdx v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn {base : Val} {s : Cpu} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.stackSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

def beforeStore (s : Cpu) : Cpu :=
  effect 8 (effect 7 (effect 6 (effect 5 (effect 4 (effect 3 (effect 2 (effect 1 (effect 0 s))))))))

def finalState (s : Cpu) : Cpu := effect 11 (effect 10 (effect 9 (beforeStore s)))

private theorem returned (s : Cpu) :
    (effect 11 s).rip = s.mem.readSize .q s.regs.rsp ∧
    (effect 11 s).regs.rsp = s.regs.rsp + 8 ∧ (effect 11 s).ms = s.ms :=
  ⟨rfl, rfl, rfl⟩

private theorem zero_rax (s : Cpu) : (effect 10 s).regs.rax = 0 := rfl

private theorem return_rax (s : Cpu) : (effect 11 s).regs.rax = s.regs.rax := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1700000 in
theorem refinement {base : Val} {s : Cpu} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    let final := finalState s
    Retires base (trace base s pick) s final ∧ final.regs.rax = 0 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.ms = none ∧ final.mem = referenceMemory s pick ∧ ambient final = ambient s ∧
      final.oracle.bits = s.oracle.bits ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → final.regs.get r = s.regs.get r) := by
  let p1 := effect 0 s
  let p2 := effect 1 p1
  let p3 := effect 2 p2
  let p4 := effect 3 p3
  let p5 := effect 4 p4
  let p6 := effect 5 p5
  let p7 := effect 6 p6
  let p8 := effect 7 p7
  let p9 := effect 8 p8
  let p10 := effect 9 p9
  let p11 := effect 10 p10
  let p12 := effect 11 p11
  have f0 := frame_0 s
  have m0 := mem_0 s
  have f1 := frame_1 p1
  have m1 := mem_1 p1
  have f2 := frame_2 p2
  have m2 := mem_2 p2
  have f3 := frame_3 p3
  have m3 := mem_3 p3
  have f4 := frame_4 p4
  have m4 := mem_4 p4
  have f5 := frame_5 p5
  have m5 := mem_5 p5
  have f6 := frame_6 p6
  have m6 := mem_6 p6
  have f7 := frame_7 p7
  have m7 := mem_7 p7
  have f8 := frame_8 p8
  have m8 := mem_8 p8
  have f9 := frame_9 p9
  have f10 := frame_10 p10
  have m10 := mem_10 p10
  have index : p6.regs.rax = ((scaled (offset pick) (BitVec.ofNat 64 pick.table.start)
      (BitVec.ofNat 64 (scale pick.table.kind))).extractLsb' 5 32).setWidth 64 := by
    change (p5.setReg .d .rax (Value.trunc .d p5.regs.rax)).regs.get .rax = _
    rw [writtenDouble, trunc_double]
    have raw : p5.regs.rax =
      scaled (s.mem.readSize .q s.regs.rsi) (s.mem.readSize .q (s.regs.rsi + 8))
        (s.mem.readSize .q (s.regs.rsi + 16)) >>> (5 : Nat) := rfl
    have idem (word : Val) : low32 (low32 word) = low32 word := by
      unfold low32
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [idem, raw, cut_index, entry.descriptor0, entry.descriptor1, entry.descriptor2]
  have generation : p8.regs.rcx = header s pick <<< (32 : Nat) := by
    change (p6.setReg .d .rcx (s.mem.readSize .d (s.regs.rdi +
      s.mem.readSize .q s.regs.rsi))).regs.get .rcx <<< (32 : Nat) = _
    rw [writtenDouble, cut_generation, entry.descriptor0]
    rfl
  have value : p9.regs.rax = result s pick := by
    change p6.regs.rax ||| p8.regs.rcx = _
    rw [index, generation]
    exact machine_reference pick (header s pick)
  have written : p10.mem = referenceMemory s pick := by
    change s.mem.writeSize .q s.regs.rdx p9.regs.rax = _
    rw [value]
    rfl
  have code : ImageLoaded base p10.mem := by
    rw [written]
    exact writeLeavesImage entry _
  have stackFrame : p11.regs.rsp = s.regs.rsp :=
    f10.sp.trans (f9.sp.trans (f8.sp.trans (f7.sp.trans (f6.sp.trans (f5.sp.trans
      (f4.sp.trans (f3.sp.trans (f2.sp.trans (f1.sp.trans f0.sp)))))))))
  have returnMemory : p11.mem = p10.mem := m10
  have ret : p11.mem.readSize .q p11.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    calc
      _ = p11.mem.readSize .q s.regs.rsp := congrArg (p11.mem.readSize .q) stackFrame
      _ = (referenceMemory s pick).readSize .q s.regs.rsp :=
        congrArg (fun memory => memory.readSize .q s.regs.rsp) (returnMemory.trans written)
      _ = _ := writeLeavesReturn entry _

  have pc0 : s.rip = base + BitVec.ofNat 64 0 := by
    change s.rip = _
    rw [entry.pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have site0 := observeAt 0 (s := s) entry.loaded entry.running pc0 (fun bad => False.elim ((by decide : 0 ≠ 11) bad))
  have event0 : observation s instructions[(↑(0 : Fin 12) : Nat)] = expect base s pick 0 := by
    change (s.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    change (s.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) =
      (base + 0#64, [(false, s.regs.rsi, 8)])
    rw [pc0]
    simp only [BitVec.add_zero]
  rw [event0] at site0
  have pc1 : p1.rip = base + BitVec.ofNat 64 3 := by
    rw [f0.pc, pc0, BitVec.add_assoc]
    rfl
  have site1 := observeAt 1 (s := p1) (by rw [m0]; exact entry.loaded) (by rw [f0.running]; exact entry.running) pc1 (fun bad => False.elim ((by decide : 1 ≠ 11) bad))
  have event1 : observation p1 instructions[(↑(1 : Fin 12) : Nat)] = expect base s pick 1 := by
    change (p1.rip, []) = _
    rw [pc1]
    rfl
  rw [event1] at site1
  have pc2 : p2.rip = base + BitVec.ofNat 64 6 := by
    rw [f1.pc, pc1, BitVec.add_assoc]
    rfl
  have site2 := observeAt 2 (s := p2) (by rw [m1, m0]; exact entry.loaded) (by rw [f1.running, f0.running]; exact entry.running) pc2 (fun bad => False.elim ((by decide : 2 ≠ 11) bad))
  have event2 : observation p2 instructions[(↑(2 : Fin 12) : Nat)] = expect base s pick 2 := by
    change (p2.rip, [(false, s.regs.rsi + 0#64 + 8#64, 8)]) = _
    rw [pc2]
    simp only [BitVec.add_zero]
    try rfl
  rw [event2] at site2
  have pc3 : p3.rip = base + BitVec.ofNat 64 10 := by
    rw [f2.pc, pc2, BitVec.add_assoc]
    rfl
  have site3 := observeAt 3 (s := p3) (by rw [m2, m1, m0]; exact entry.loaded) (by rw [f2.running, f1.running, f0.running]; exact entry.running) pc3 (fun bad => False.elim ((by decide : 3 ≠ 11) bad))
  have event3 : observation p3 instructions[(↑(3 : Fin 12) : Nat)] = expect base s pick 3 := by
    change (p3.rip, [(false, s.regs.rsi + 0#64 + 16#64, 8)]) = _
    rw [pc3]
    simp only [BitVec.add_zero]
    try rfl
  rw [event3] at site3
  have pc4 : p4.rip = base + BitVec.ofNat 64 15 := by
    rw [f3.pc, pc3, BitVec.add_assoc]
    rfl
  have site4 := observeAt 4 (s := p4) (by rw [m3, m2, m1, m0]; exact entry.loaded) (by rw [f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc4 (fun bad => False.elim ((by decide : 4 ≠ 11) bad))
  have event4 : observation p4 instructions[(↑(4 : Fin 12) : Nat)] = expect base s pick 4 := by
    change (p4.rip, []) = _
    rw [pc4]
    rfl
  rw [event4] at site4
  have pc5 : p5.rip = base + BitVec.ofNat 64 19 := by
    rw [f4.pc, pc4, BitVec.add_assoc]
    rfl
  have site5 := observeAt 5 (s := p5) (by rw [m4, m3, m2, m1, m0]; exact entry.loaded) (by rw [f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc5 (fun bad => False.elim ((by decide : 5 ≠ 11) bad))
  have event5 : observation p5 instructions[(↑(5 : Fin 12) : Nat)] = expect base s pick 5 := by
    change (p5.rip, []) = _
    rw [pc5]
    rfl
  rw [event5] at site5
  have pc6 : p6.rip = base + BitVec.ofNat 64 21 := by
    rw [f5.pc, pc5, BitVec.add_assoc]
    rfl
  have site6 := observeAt 6 (s := p6) (by rw [m5, m4, m3, m2, m1, m0]; exact entry.loaded) (by rw [f5.running, f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc6 (fun bad => False.elim ((by decide : 6 ≠ 11) bad))
  have event6 : observation p6 instructions[(↑(6 : Fin 12) : Nat)] = expect base s pick 6 := by
    change (p6.rip, [(false, s.regs.rdi + s.mem.readSize .q s.regs.rsi * 1#64 + 0#64, 4)]) = _
    rw [pc6]
    rw [entry.descriptor0, BitVec.mul_one, BitVec.add_zero]
    rfl
  rw [event6] at site6
  have pc7 : p7.rip = base + BitVec.ofNat 64 24 := by
    rw [f6.pc, pc6, BitVec.add_assoc]
    rfl
  have site7 := observeAt 7 (s := p7) (by rw [m6, m5, m4, m3, m2, m1, m0]; exact entry.loaded) (by rw [f6.running, f5.running, f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc7 (fun bad => False.elim ((by decide : 7 ≠ 11) bad))
  have event7 : observation p7 instructions[(↑(7 : Fin 12) : Nat)] = expect base s pick 7 := by
    change (p7.rip, []) = _
    rw [pc7]
    rfl
  rw [event7] at site7
  have pc8 : p8.rip = base + BitVec.ofNat 64 28 := by
    rw [f7.pc, pc7, BitVec.add_assoc]
    rfl
  have site8 := observeAt 8 (s := p8) (by rw [m7, m6, m5, m4, m3, m2, m1, m0]; exact entry.loaded) (by rw [f7.running, f6.running, f5.running, f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc8 (fun bad => False.elim ((by decide : 8 ≠ 11) bad))
  have event8 : observation p8 instructions[(↑(8 : Fin 12) : Nat)] = expect base s pick 8 := by
    change (p8.rip, []) = _
    rw [pc8]
    rfl
  rw [event8] at site8
  have pc9 : p9.rip = base + BitVec.ofNat 64 31 := by
    rw [f8.pc, pc8, BitVec.add_assoc]
    rfl
  have site9 := observeAt 9 (s := p9) (by rw [m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact entry.loaded) (by rw [f8.running, f7.running, f6.running, f5.running, f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc9 (fun bad => False.elim ((by decide : 9 ≠ 11) bad))
  have event9 : observation p9 instructions[(↑(9 : Fin 12) : Nat)] = expect base s pick 9 := by
    change (p9.rip, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc9]
    simp only [BitVec.add_zero]
    try rfl
  rw [event9] at site9
  have pc10 : p10.rip = base + BitVec.ofNat 64 34 := by
    rw [f9.pc, pc9, BitVec.add_assoc]
    rfl
  have site10 := observeAt 10 (s := p10) code (by rw [f9.running, f8.running, f7.running, f6.running, f5.running, f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc10 (fun bad => False.elim ((by decide : 10 ≠ 11) bad))
  have event10 : observation p10 instructions[(↑(10 : Fin 12) : Nat)] = expect base s pick 10 := by
    change (p10.rip, []) = _
    rw [pc10]
    rfl
  rw [event10] at site10
  have pc11 : p11.rip = base + BitVec.ofNat 64 36 := by
    rw [f10.pc, pc10, BitVec.add_assoc]
    rfl
  have site11 := observeAt 11 (s := p11) (by rw [m10]; exact code) (by rw [f10.running, f9.running, f8.running, f7.running, f6.running, f5.running, f4.running, f3.running, f2.running, f1.running, f0.running]; exact entry.running) pc11 (fun _ => ret.symm ▸ entry.returnCanonical)
  have event11 : observation p11 instructions[(↑(11 : Fin 12) : Nat)] = expect base s pick 11 := by
    change (p11.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc11]
    rfl
  rw [event11] at site11
  have live : p11.ms = s.ms := by
    rw [f10.running, f9.running, f8.running, f7.running, f6.running, f5.running,
      f4.running, f3.running, f2.running, f1.running, f0.running]
  have retFields := returned p11
  have body : Retires base (trace base s pick) s p12 := by
    change Retires base _ s p12
    exact .next site0 <| .next site1 <| .next site2 <| .next site3 <| .next site4 <| .next site5 <| .next site6 <| .next site7 <| .next site8 <| .next site9 <| .next site10 <| .next site11 <| .done _
  have zero : p12.regs.rax = 0 := (return_rax p11).trans (zero_rax p10)
  have pc : p12.rip = s.mem.readSize .q s.regs.rsp := retFields.1.trans ret
  have sp : p12.regs.rsp = s.regs.rsp + 8 :=
    retFields.2.1.trans (congrArg (· + 8#64) stackFrame)
  have status : p12.ms = none := retFields.2.2.trans (live.trans entry.running)
  have mem : p12.mem = referenceMemory s pick := (mem_11 p11).trans (returnMemory.trans written)
  have effects : ambient p12 = ambient s := rfl
  have oracle : p12.oracle.bits = s.oracle.bits := rfl
  refine ⟨body, zero, pc, sp, status, mem, effects, oracle, ?_⟩
  intro r kept
  cases r <;> simp_all <;> rfl

end Libp2p.Handle.X86_64
