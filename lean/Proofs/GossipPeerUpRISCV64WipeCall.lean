import Proofs.ZeroRISCV64Equal
import Proofs.GossipPeerUpRISCV64Stages
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)


theorem manyEq (p : Mapping) (n : Nat) (a : Word) (eq : s.mem = t.mem) :
    (Zero.RISCV64.storeMany p true n a s).mem = (Zero.RISCV64.storeMany p true n a t).mem := by
  induction n generalizing a s t with
  | zero => exact eq
  | succ n ih => exact ih _ (storeEq eq a 0 p)

theorem descriptorRead (e : Boundary c p s) (mem : t.mem = (wipeMem c p s).mem) :
    Zero.RISCV64.readJob p t c.jobPtr = zeroJob c.q := by
  have size := congrFun (sameRead p mem) (c.frame+56)
  have start := congrFun (sameRead p mem) (c.frame+64)
  have count := congrFun (sameRead p mem) (c.frame+72)
  unfold wipeMem descriptor at size start count
  have a := size
  have a := a.trans (readLater e _ 56 72 (by decide) (by decide) (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (word (bytes c.q)))
  have a := a.trans (readLater e _ 56 64 (by decide) (by decide) (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64)) (0#64))
  have sz := a.trans (latest e (located c p s) (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56)) (word (bytes c.q)))
  have a := start
  have a := a.trans (readLater e _ 64 72 (by decide) (by decide) (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (word (bytes c.q)))
  have st := a.trans (latest e _ (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64)) 0)
  have n := count.trans (latest e _ (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (word (bytes c.q)))
  unfold Zero.RISCV64.readJob Zero.RISCV64.descriptorWord zeroJob
  change Zero.WordJob.mk (extend_value false (loadWord p t (c.frame+56+0#64)))
    (extend_value false (loadWord p t (c.frame+56+8)))
    (extend_value false (loadWord p t (c.frame+56+16))) = _
  rw [BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc]
  rw [show (56:Word)+8 = 64 by decide,show (56:Word)+16 = 72 by decide,sz,st,n]
  have ext (x : Word) : extend_value false x = x := by
    change x.signExtend 64 = x
    simp
  rw [ext,ext]

theorem wipeCall (e : Boundary c p s) (h : Stable p s t) (args : wipeArgs c p s t) :
    ∃ u, Piece c p t u .wipe ∧ Live c p s u 28 ∧ u.mem = (cleared c p s).mem ∧
      Delta p c.rest (spills c p s) u ∧ u.regs.get? .x2 = some c.frame := by
  have entry := e.wipeEntry t h args
  have job := descriptorRead e args.2
  obtain ⟨u, path, frame, pc, status, mem⟩ := Zero.RISCV64.call entry.boundary entry.code entry.pc
    entry.argument entry.destination entry.stateAligned (Zero.RISCV64.entryReads entry)
    entry.link entry.even (Zero.RISCV64.entryRange entry)
  have first := path.path.run.firstReturn pc entry.outside
  have kept := frame.stable.1
  have stable : Stable p t u := ⟨fun r hr => kept.registers r (by cases r <;> first | rfl | contradiction),
    kept.tags,kept.effects,kept.cycles,kept.choices,frame.stable.2⟩
  have d : Delta p c.rest t u := by
    intro a ha
    apply frame.outside
    rintro ⟨x,hx,rfl⟩
    rw [job,show (zeroJob c.q).extent.toNat = bytes c.q from bytesLimit e.valid] at hx
    exact ha x (.inr (.inl (e.ringInside x hx))) rfl
  have rest := ((wipeRest e).same args.2).chain d (fun _ h => h)
  refine ⟨u,⟨entry,job,first,path.trace⟩,nextLive e (h.trans stable) rest pc,?_,rest,
    (kept.registers .x2 rfl).trans args.1.2.2.1⟩
  rw [mem,job,Zero.RISCV64.resultMemory,if_pos (zeroGood _)]
  rw [show (zeroJob c.q).count = word (bytes c.q) from rfl,show (zeroJob c.q).offset = 0#64 from rfl,show Zero.RISCV64.wide 0#64 = true by decide]
  rw [bytesLimit e.valid,BitVec.add_zero]
  unfold Zero.RISCV64.payloadMem
  simp only [if_true,alignedSize,Nat.sub_self,Zero.RISCV64.storeMany]
  exact manyEq p _ _ args.2

end Libp2p.GossipPeerUp.RISCV64
