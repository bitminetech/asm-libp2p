import Proofs.ShellUdpReadRISCV64Enter
import Proofs.ShellUdpReadRISCV64Index
import Proofs.ShellUdpReadRISCV64Room
import Proofs.ShellUdpReadRISCV64Ok
import Proofs.ShellUdpReadRISCV64Leave
import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem Same.stackWrite (b : Boundary p s base state stop)
    (h : Same (Temp p state) t u) (value : Word) (i : Nat) (hi : i+8 ≤ 208) (align : i%8 = 0) :
    Same (Temp p state) t (store p u (state.frame+word i) value) :=
  Same.write b h (scratch b i hi align) ⟨i,hi,rfl⟩

structure Saved (p : Placement) (state : Args) (stop : Word) (v : Machine) : Prop where
  s0 : readAt p v (state.frame+word 0) = stop
  s1 : readAt p v (state.frame+word 8) = state.saved .x9
  s2 : readAt p v (state.frame+word 16) = state.saved .x18
  s3 : readAt p v (state.frame+word 24) = state.saved .x19
  s4 : readAt p v (state.frame+word 32) = state.saved .x20
  s5 : readAt p v (state.frame+word 40) = state.saved .x21
  s6 : readAt p v (state.frame+word 48) = state.saved .x22

theorem Saved.congr (h : Saved p state stop t) (eq : u.mem = t.mem) :
    Saved p state stop u := by
  have all : Same (fun _ => False) t u := fun _ _ => by rw [eq]
  exact ⟨(all.read (fun _ _ z => z)).trans h.s0,
    (all.read (fun _ _ z => z)).trans h.s1,
    (all.read (fun _ _ z => z)).trans h.s2,
    (all.read (fun _ _ z => z)).trans h.s3,
    (all.read (fun _ _ z => z)).trans h.s4,
    (all.read (fun _ _ z => z)).trans h.s5,
    (all.read (fun _ _ z => z)).trans h.s6⟩

theorem Saved.scratchWrite (b : Boundary p s base state stop) (h : Saved p state stop t)
    (i : Nat) (fit : i+8 ≤ 208) (sep : 56 ≤ i) (align : i%8 = 0) (x : Word) :
    Saved p state stop (store p t (state.frame+word i) x) := by
  constructor
  · exact (otherStack b i 0 fit (by decide) align (by omega) t x).trans h.s0
  · exact (otherStack b i 8 fit (by decide) align (by omega) t x).trans h.s1
  · exact (otherStack b i 16 fit (by decide) align (by omega) t x).trans h.s2
  · exact (otherStack b i 24 fit (by decide) align (by omega) t x).trans h.s3
  · exact (otherStack b i 32 fit (by decide) align (by omega) t x).trans h.s4
  · exact (otherStack b i 40 fit (by decide) align (by omega) t x).trans h.s5
  · exact (otherStack b i 48 fit (by decide) align (by omega) t x).trans h.s6

def savedFrame (p : Placement) (state : Args) (stop : Address) (t : Machine) :=
  let m0 := store p t (state.frame+word 0) (stop)
  let m1 := store p m0 (state.frame+word 8) (state.saved .x9)
  let m2 := store p m1 (state.frame+word 16) (state.saved .x18)
  let m3 := store p m2 (state.frame+word 24) (state.saved .x19)
  let m4 := store p m3 (state.frame+word 32) (state.saved .x20)
  let m5 := store p m4 (state.frame+word 40) (state.saved .x21)
  let m6 := store p m5 (state.frame+word 48) (state.saved .x22)
  m6

theorem saving (b : Boundary p s base state stop) :
    Saved p state stop (savedFrame p state stop s) ∧
    Same (Temp p state) s (savedFrame p state stop s) := by
  unfold savedFrame
  dsimp only
  constructor
  · constructor
    · unfold readAt
      rw [otherStack b 48 0 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 40 0 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 32 0 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 24 0 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 16 0 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 8 0 (by decide) (by decide) (by decide) (by decide)]
      exact onStack b _ _ 0 (by decide) (by decide)
    · unfold readAt
      rw [otherStack b 48 8 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 40 8 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 32 8 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 24 8 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 16 8 (by decide) (by decide) (by decide) (by decide)]
      exact onStack b _ _ 8 (by decide) (by decide)
    · unfold readAt
      rw [otherStack b 48 16 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 40 16 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 32 16 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 24 16 (by decide) (by decide) (by decide) (by decide)]
      exact onStack b _ _ 16 (by decide) (by decide)
    · unfold readAt
      rw [otherStack b 48 24 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 40 24 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 32 24 (by decide) (by decide) (by decide) (by decide)]
      exact onStack b _ _ 24 (by decide) (by decide)
    · unfold readAt
      rw [otherStack b 48 32 (by decide) (by decide) (by decide) (by decide)]
      rw [otherStack b 40 32 (by decide) (by decide) (by decide) (by decide)]
      exact onStack b _ _ 32 (by decide) (by decide)
    · unfold readAt
      rw [otherStack b 48 40 (by decide) (by decide) (by decide) (by decide)]
      exact onStack b _ _ 40 (by decide) (by decide)
    · unfold readAt
      exact onStack b _ _ 48 (by decide) (by decide)
  · have h0 : Same (Temp p state) s s := fun _ _ => rfl
    have h1 := Same.stackWrite b h0 (stop) 0 (by decide) (by decide)
    have h2 := Same.stackWrite b h1 (state.saved .x9) 8 (by decide) (by decide)
    have h3 := Same.stackWrite b h2 (state.saved .x18) 16 (by decide) (by decide)
    have h4 := Same.stackWrite b h3 (state.saved .x19) 24 (by decide) (by decide)
    have h5 := Same.stackWrite b h4 (state.saved .x20) 32 (by decide) (by decide)
    have h6 := Same.stackWrite b h5 (state.saved .x21) 40 (by decide) (by decide)
    have h7 := Same.stackWrite b h6 (state.saved .x22) 48 (by decide) (by decide)
    exact h7

theorem Same.entryWord (b : Boundary p s base state stop) (h : Same (Temp p state) s t)
    (i : Nat) (hi : i+8 ≤ 32) :
    readAt p t (state.ctx+word i) = readAt p s (state.ctx+word i) := by
  apply Same.read h
  rintro x ⟨j,hj,addr⟩ temp
  apply b.stackSeparate x temp
  exact ⟨i+j,by unfold Args.extent;omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using addr⟩

theorem Same.listWord (b : Boundary p s base state stop) (h : Same (Temp p state) s t)
    (i : Nat) (hi : i+8 ≤ 24) :
    readAt p t (state.events+word i) = readAt p s (state.events+word i) := by
  apply Same.read h
  rintro x ⟨j,hj,addr⟩ temp
  have lo := b.valid.header
  have len := b.valid.bounded
  unfold Request.cursor at len
  exact (b.eventSeparate x ⟨i+j,by omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using addr⟩).2 temp

theorem setup (b : Boundary p s base state stop) :
    ∃ t, Prefix p base stop state s (enterTrace base state) t ∧
      Live p s base t 15 ∧ t.regs.get? .x2 = some state.frame ∧
      t.regs.get? .x9 = some state.ctx ∧ t.regs.get? .x18 = some state.events ∧
      t.regs.get? .x19 = some (word state.request.index) ∧
      t.regs.get? .x20 = some state.request.socket ∧ Saved p state stop t ∧ Same (Temp p state) s t ∧
      t.mem = (savedFrame p state stop s).mem := by
  have pc : s.regs.get? .PC = some (sitePC base 0) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero,b.pc]
  obtain ⟨u,path,ul,sp,entry,events,ind,mem⟩ :=
    doEnter b ⟨Stable.refl p s,b.image,pc⟩ b.returnPointer b.stack b.statePointer b.eventPointer b.indexPointer
      b.save9 b.save18 b.save19 b.save20 b.save21 b.save22
  have eq : u.mem = (savedFrame p state stop s).mem := by
    simpa only [savedFrame,word,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using mem
  have same := (saving b).2.congr eq
  have slot : readAt p u state.socketPtr = state.request.socket := by
    refine Eq.trans (Same.read same ?_) b.socketRead
    rintro x ⟨j,hj,addr⟩ temp
    apply b.stackSeparate x temp
    have fit := b.valid.slot
    refine ⟨104+state.request.index*8+j,by unfold Args.extent;omega,?_⟩
    rw [addr]
    simp only [Args.socketPtr,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc,BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have ix : readAt p u state.index = word state.request.index :=
    (same.read (fun x hit used => b.indexSeparate x hit (.inl used))).trans b.indexRead
  obtain ⟨v,more,vl,vs,ve,vq,vi,sock,vm⟩ :=
    doIndex b ul sp entry events ind ix slot
  exact ⟨v,path.append more,vl,vs,ve,vq,vi,sock,(saving b).1.congr (vm.trans eq),same.congr vm,vm.trans eq⟩

end Libp2p.ShellUdpRead.RISCV64
