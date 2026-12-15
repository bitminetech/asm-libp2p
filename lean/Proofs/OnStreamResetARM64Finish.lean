import Proofs.OnStreamResetARM64Memory
import Proofs.OnStreamResetARM64Call
import Proofs.StreamResetARM64Equal
namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


abbrev Grows := Stable (fun _ => True)

theorem edits (p : Word) (xs : List HeapFree.Edit) (h : Grows m n) :
    Grows m (HeapFree.applyEdits Memory.write64 p n xs) := by
  induction xs generalizing n with
  | nil => exact h
  | cons _ xs ih => exact ih (h.word (fun _ _ => trivial))

theorem grows (t : State) (q : StreamReset.Request) (xs : List StreamReset.Node) (h : Grows m n) :
    Grows m (StreamReset.reference Memory.write64 (StreamReset.ARM64.marshal t) (ptr t) q xs n) := by
  induction xs generalizing n with
  | nil => exact ((h.word (fun _ _ => trivial)).word (fun _ _ => trivial)).word (fun _ _ => trivial)
  | cons j xs ih =>
    rw [StreamReset.reference]
    apply ih
    exact edits _ _ ((h.word (fun _ _ => trivial)).word (fun _ _ => trivial))

theorem childStable (mem : u.mem = StreamReset.ARM64.result t q.reset)
    (foot : StreamReset.ARM64.Footprint t u q.reset) :
    Stable (StreamReset.ARM64.owned t q.reset) t.mem u.mem := by
  have g : Grows t.mem u.mem := by
    rw [mem]
    exact grows t _ _ (StreamReset.ARM64.widen (StreamReset.ARM64.spilled t q.reset) (fun _ _ => trivial))
  exact ⟨foot.1,g.2.1,g.2.2.1,foot.2⟩

theorem finish (e : CallBoundary b s q) (live : t.status = .Running)
    (regs : StreamReset.ARM64.Kept s t) (pc : t.pc = b+100) (stacked : t.sp = frame s)
    (other : ambient t = ambient {s with sp := frame s})
    (st : Stable (owned s q) s.mem t.mem)
    (fp : t.mem.read64 (frame s) = s.readReg64 .x29)
    (lr : t.mem.read64 (frame s+8) = s.readReg64 .lr) :
    ∃ f, Segment b t (resume b s) f ∧ Preserved s f ∧ ptr f = 0 ∧
      f.mem = t.mem ∧ Footprint s f q := by
  have im := loaded e st
  have d := spAlignedOf ({s with sp := frame s} : State) (aligned e)
  have g0 := st.2.1 _ _ (stack e 0 (by decide)).1
  have g1 := st.2.1 _ _ (stack e 8 (by decide)).1
  let path : List (Fin 28) := [25,26,27]
  have sp : frame s + 32#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [State.spAligned,State.readReg64,RegFile.read,word,HeapFree.word] at d fp lr g0 g1
  have loc : Located b t path := by
    simp [path,Located,scalar,address,r64,State.readReg64,RegFile.read,RegFile.write,allowed,State.setPC,State.writeReg64,
      live,pc,stacked,im,State.spAligned,g0,g1,d]
  have recd : trace b t path = resume b s := by
    simp [path,trace,resume,scalar,accesses,instructions,PeerRelease.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.writeReg64,State.readReg64,pc,stacked,RegFile.read,RegFile.write]
  have eq : (roll b t path).mem = t.mem := by simp [path,roll,scalar,State.setPC,State.writeReg64]
  refine ⟨roll b t path,recd ▸ loc.run,⟨?_,?_,?_⟩,?_,eq,?_⟩
  · simp [path,roll,scalar,address,r64,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,stacked,lr]
  · simp [ambient,stacked] at other
    simpa [path,roll,scalar,address,r64,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,ambient,stacked,sp] using other
  · intro j hj
    by_cases last : j = 31#5
    · subst j; rfl
    have ne : j ≠ 0#5 := by intro bad; subst j; exact (by decide : ¬ 16 ≤ (0#5).toNat) hj
    have nine : j ≠ 9#5 := by intro bad; subst j; contradiction
    have ten : j ≠ 10#5 := by intro bad; subst j; contradiction
    by_cases a : j = 29#5
    · subst j
      simp [path,roll,scalar,State.setMem,State.setPState,r64,address,State.readReg64,RegFile.read,RegFile.write,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,stacked,fp]
    by_cases c : j = 30#5
    · subst j
      simp [path,roll,scalar,State.setMem,State.setPState,r64,address,State.readReg64,RegFile.read,RegFile.write,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,stacked,lr]
    have prev := regs j hj a c last
    simp [State.readReg64,RegFile.read,last] at prev
    simp [path,roll,scalar,State.setMem,State.setPState,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,
      RegFile.write,last,a,c,ne,nine,ten,prev]
  · simp [path,roll,scalar,State.setMem,State.setPState,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64]

  · unfold Footprint
    rw [eq]
    exact ⟨st.1,st.2.2.2⟩

end Libp2p.OnStreamReset.ARM64
