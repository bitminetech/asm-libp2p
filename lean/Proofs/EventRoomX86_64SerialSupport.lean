import Proofs.EventRoomX86_64Steps
import Requirements.EventRoomX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.EventRoom.X86_64
open X86
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdx v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

theorem writeLeavesReturn (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

theorem observeAt {base state input queue output stack : Val} {s : Cpu} (i : Fin 37)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base state input queue output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base state input queue output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

theorem compare_z (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).zf = (left == right) := by
  simp only [Flags.sub, Flags.subResult, Flags.fromResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, show (0 : Val) + right = right from BitVec.zero_add right, beq_iff_eq]

theorem retiresAt {base state input queue output stack : Val} {s t final : Cpu} {events : List Event}
    (i : Fin 37) (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base state input queue output stack i.val)
    (evaluated : step instructions[i.val]! s = t) (tail : Retires base events t final) :
    Retires base (eventAt base state input queue output stack i.val :: events) s final :=
  .next (evaluated ▸ observeAt i running fetched event) tail

theorem pcAdd {p base : Val} {a b : Nat} (known : p = base + BitVec.ofNat 64 a) :
    p + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [known, BitVec.add_assoc, BitVec.ofNat_add]

theorem tagNat (word : Val) (n : Nat) (bound : n < 2 ^ 64) :
    word.toNat = n ↔ word = BitVec.ofNat 64 n := by
  constructor
  · intro tag
    exact (BitVec.ofNat_toNat 64 word).symm.trans (congrArg (BitVec.ofNat 64) tag)
  · intro tag
    rw [tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem shiftedRoom (w addend : Val) :
    (w <<< (4 : Nat)) + addend = BitVec.ofNat 64 (addend.toNat + 16 * w.toNat) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.mul_comm, BitVec.add_comm]
  rfl

theorem datagram_word {base : Val} {s : Cpu} (entry : Entry base s) (tag : kind s = 24#64) :
    (if size s ≤ quicSize s - 24#64 - quicUsed s then 0#64 else 0xffffffffffffffff#64) =
      result s := by
  have kindNat := (tagNat _ 24 (by decide)).mpr tag
  obtain ⟨_, valid, _⟩ := entry.inputSpan
  have queue := valid.quic kindNat
  have alloc := queue.allocation
  have bound := queue.usedBound
  change (quicSize s).toNat = byteListHeader + quicEventCapacity at alloc
  change (quicUsed s).toNat ≤ quicEventCapacity at bound
  have first : (24#64 : Val) ≤ quicSize s := by
    change 24 ≤ (quicSize s).toNat
    unfold byteListHeader at alloc
    omega
  have next : quicUsed s ≤ quicSize s - 24#64 := by
    change (quicUsed s).toNat ≤ (quicSize s - 24#64).toNat
    rw [BitVec.toNat_sub_of_le first]
    unfold byteListHeader at alloc
    change (quicUsed s).toNat ≤ (quicSize s).toNat - 24
    omega
  have below : size s ≤ quicSize s - 24#64 - quicUsed s ↔
      (input s).size ≤ (input s).quicSize - byteListHeader - (input s).quicUsed := by
    change (size s).toNat ≤ (quicSize s - 24#64 - quicUsed s).toNat ↔
      (size s).toNat ≤ (quicSize s).toNat - 24 - (quicUsed s).toNat
    rw [BitVec.toNat_sub_of_le next, BitVec.toNat_sub_of_le first]
    rfl
  rw [result, ← datagramFits (events := queue) kindNat]
  by_cases room : size s ≤ quicSize s - 24#64 - quicUsed s
  · simp [room, below.mp room]
  · have miss : ¬ (input s).size ≤ (input s).quicSize - byteListHeader - (input s).quicUsed :=
      fun h => room (below.mpr h)
    rw [if_neg room, if_neg miss]
    rfl

theorem nextBranch (t : Cpu) (c : Cc) (d : Val) (taken : Bool)
    (known : c.eval t.flags = taken) :
    branch t c d = t.setRip (t.rip + (2#64 + if taken then d else 0#64)) := by
  unfold branch
  rw [known, BitVec.add_assoc]
  rfl

def Kept (s t : Cpu) : Prop :=
  ∀ r : GPR, r ∉ ([.rax, .rsp, .rcx, .r8, .r9, .r10] : List GPR) →
    t.regs.get r = s.regs.get r

theorem Kept.trans {s t u : Cpu} (a : Kept s t) (b : Kept t u) : Kept s u :=
  fun r keep => (b r keep).trans (a r keep)


theorem compare_cf (a b : Val) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a < b) := by
  simp [Flags.sub, Flags.fromResult, Value.trunc_q, Flags.subResult, Flags.subCF, Value.uval, BitVec.lt_def]

theorem atEffect (base : Val) (s : Cpu) (entry : Entry base s)
    (i : Fin 37) (t : Cpu) (pc : t.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (running : t.ms = none) (beforeReturn : i.val ≠ 36 := by decide) :
    step instructions[i.val]! t = effect i t := by
  rw [getElem!_pos instructions i.val i.isLt]
  apply instruction_effect i t running _ (fun eq => False.elim (beforeReturn eq))
  intro delta taken
  have target : ∃ off ∈ offsets, BitVec.ofNat 64 offsets[i.val]! + delta = BitVec.ofNat 64 off := by
    have graph : ∀ index : Fin 37, ∀ d : Fin (branchDest index.val).toList.length,
        ∃ j : Fin offsets.length,
          BitVec.ofNat 64 offsets[index.val]! + (branchDest index.val).toList[d.val] =
            BitVec.ofNat 64 offsets[j.val] := by decide +kernel
    have atHead : 0 < (branchDest i.val).toList.length := by rw [taken]; exact Nat.zero_lt_succ 0
    obtain ⟨j, valid⟩ := graph i ⟨0, atHead⟩
    refine ⟨offsets[j.val], List.getElem_mem j.isLt, ?_⟩
    simpa only [taken, Option.toList_some, List.getElem_cons_zero] using valid
  obtain ⟨off, member, address⟩ := target
  rw [pc, BitVec.add_assoc, address]
  exact entry.codeCanonical off member

theorem default_value (s : Cpu)
    (n24 : kind s ≠ 24#64) (n4 : kind s ≠ 4#64) (n21 : kind s ≠ 21#64)
    (n6 : kind s ≠ 6#64) (n3 : kind s ≠ 3#64) (n8 : kind s ≠ 8#64) :
    result s = 1024#64 := by
  unfold result bytesNeeded
  have n (k : Nat) (small : k < 2^64) (other : kind s ≠ BitVec.ofNat 64 k) :
      (input s).kind ≠ k := fun same => other ((tagNat _ k small).mp same)
  have a := n 4 (by decide) n4
  have b := n 3 (by decide) n3
  have c := n 6 (by decide) n6
  have d := n 8 (by decide) n8
  have e := n 21 (by decide) n21
  have f := n 24 (by decide) n24
  split <;> first | contradiction | rfl


structure Snapshot (s t : Cpu) : Prop where
  running : t.ms = s.ms
  mem : t.mem = s.mem
  regs : Kept s t
  stack : t.regs.rsp = s.regs.rsp
  frame : ambient t = ambient s
  bits : t.oracle.bits = s.oracle.bits

theorem Snapshot.refl (s : Cpu) : Snapshot s s :=
  ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Snapshot.trans {s t u : Cpu} (left : Snapshot s t) (right : Snapshot t u) : Snapshot s u :=
  ⟨right.running.trans left.running, right.mem.trans left.mem, left.regs.trans right.regs,
    right.stack.trans left.stack, right.frame.trans left.frame, right.bits.trans left.bits⟩

theorem Snapshot.rsi {s t : Cpu} (keep : Snapshot s t) : t.regs.rsi = s.regs.rsi := keep.regs .rsi (by simp)
theorem Snapshot.rdi {s t : Cpu} (keep : Snapshot s t) : t.regs.rdi = s.regs.rdi := keep.regs .rdi (by simp)
theorem Snapshot.rdx {s t : Cpu} (keep : Snapshot s t) : t.regs.rdx = s.regs.rdx := keep.regs .rdx (by simp)

set_option maxHeartbeats 2500000 in
theorem prefixFrame (i : Fin 37) (s : Cpu) (early : i.val < 34) : Snapshot s (effect i s) := by
  obtain ⟨i, bound⟩ := i
  change i < 34 at early
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩ <;>
    intro r kept <;> cases r <;> first | rfl | simp_all

theorem genericEvent {base : Val} {s t : Cpu} (i : Fin 37) (snap : Snapshot s t)
    (pc : t.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (queue : i.val = 5 ∨ i.val = 7 → t.regs.r9 = quicAddress s) :
    observation t instructions[i.val]! =
      eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [observation, instructions, sites, eventAt, offsets, getElem!_pos, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, BitVec.add_zero, pc,
      snap.rsi, snap.rdi, snap.rdx, snap.stack, queue]


theorem prefixStep {base : Val} {s t : Cpu} {events : List Event} {final : Cpu} (entry : Entry base s)
    (i : Fin 37) (snap : Snapshot s t) (pc : t.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (early : i.val < 34) (queue : i.val = 5 ∨ i.val = 7 → t.regs.r9 = quicAddress s)
    (tail : Retires base events (effect i t) final) :
    Retires base (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp i.val :: events) t final := by
  have running := snap.running.trans entry.running
  have loaded : ImageLoaded base t.mem := snap.mem.symm ▸ entry.loaded
  have loc : t.rip = base + BitVec.ofNat 64 offsets[i.val] := by simpa only [getElem!_pos offsets i.val i.isLt] using pc
  exact retiresAt i running (fetch_site base t i.val i.isLt loaded loc) (genericEvent i snap pc queue)
    (atEffect base s entry i t pc running (by omega)) tail

end Libp2p.EventRoom.X86_64
