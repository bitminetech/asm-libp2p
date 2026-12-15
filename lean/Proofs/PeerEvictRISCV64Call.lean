import Requirements.PeerEvictRISCV64Equal
import Proofs.MuxRstRISCV64Support
import Proofs.PeerEvictRISCV64Nested

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem leafMem {k : Nat} (hit : selected c.q = some k) (mem : t.mem = (marked c p s).mem) :
    (PeerRelease.RISCV64.expected p t (topicRow c.rows c.q k) (peer c.peers k) c.q.row).mem =
      (expected c p s).mem := by
  have clear (row : Address) (n j : Nat) (x y : Machine) (eq : x.mem = y.mem) :
      (PeerRelease.clear (PeerRelease.RISCV64.store p) row j x n).mem =
      (PeerRelease.clear (PeerRelease.RISCV64.store p) row j y n).mem := by
    induction n generalizing j x y with
    | zero => exact eq
    | succ n ih => exact ih (j+1) _ _ (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ eq)
  rw [expected,reference,hit]
  exact clear _ _ _ _ _ (MuxRst.RISCV64.patchU32_mem_congr _ _ _ _ mem)

def Delta (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Address, (∀ i, selected c.q = some i → ∀ x, PeerRelease.RISCV64.Touched c.q.row
    (topicRow c.rows c.q i) (peer c.peers i) x → a ≠ p.physical x) →
    t.mem[a.toNat]? = (marked c p s).mem[a.toNat]?

theorem Delta.protected (d : Delta c p s t) (e : Boundary c p s) {a : Address}
    (ok : c.wholeFrame.Contains a ∨ c.out.Contains a ∨ c.text.Contains a) :
    (p.view t).byteAt a = (p.view (marked c p s)).byteAt a := by
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply d
  intro i hit x hx
  apply e.slotApart i (selected_bound hit) x
  · rcases hx with ⟨j,hj,rfl⟩|h
    · refine .inl ⟨4+j,by omega,?_⟩
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    · exact .inr h
  · exact ok.imp id (fun z => z.imp id (fun hz => .inr (.inl hz)))

structure Resume (c : Call) (p : Mapping) (s t : Machine) : Prop where
  live : Live c p s t 28
  sp : t.regs.get? .x2 = some c.frameBase
  mem : t.mem = (expected c p s).mem
  delta : Delta c p s t
  safe : ∀ o ∈ inner c, Allowed c o
  bound : (inner c).length ≤ 5*c.q.row.count+6

theorem invoke (e : Boundary c p s) :
    ∃ u v, Segment c.base c.caller s (before c) u ∧ Invoke c p u v ∧ Resume c p s v := by
  obtain ⟨w,head,inv⟩ := setup e
  obtain ⟨x,body,done⟩ := loop e _ (Nat.le_refl _) inv
  obtain ⟨y,pub,h⟩ := publish e done
  cases hit : selected c.q with
  | none =>
    obtain ⟨u,last,live,sp,mem⟩ := absent e h hit
    refine ⟨u,u,?_,.inl ⟨hit,rfl⟩,live,sp,?_,?_,?_,?_⟩
    · simp only [before,dispatch,hit,if_true,List.append_nil]
      exact (head.append body).append (pub.append last)
    · simpa only [expected,reference,hit] using mem
    · intro a _; rw [mem]
    · simp [inner,hit]
    · simp [inner,hit]
  | some k =>
    obtain ⟨u,last,args⟩ := found e h hit
    have cb := nested e hit args
    obtain ⟨v,run,stable,_,mem⟩ := PeerRelease.RISCV64.call cb
    have term : PeerRelease.RISCV64.TerminationClaim := PeerRelease.RISCV64.equal.termination
    obtain ⟨_,_,bound,det,_⟩ := term _ _ _ _ _ _ _ _ cb
    have safety : PeerRelease.RISCV64.MemoryClaim := PeerRelease.RISCV64.equal.memorySafety
    obtain ⟨z,valid,outside,safe⟩ := safety _ _ _ _ _ _ _ _ cb
    have same : z = v := (det _ _ valid).1.trans (det _ _ run.serial).1.symm
    subst z
    have d : Delta c p s v := by
      intro a ha
      rw [outside a (ha k hit),args.mem]
    have target : v.regs.get? .PC = some (c.base+112) := by
      have ends {b r : Address} {x y : Machine} {xs : List Observation}
          (z : PeerRelease.RISCV64.FirstReturn b r x xs y) : y.regs.get? .PC = some r := by
        induction z with
        | done _ ret => exact ret
        | next _ _ _ _ _ _ _ _ ih => exact ih
      exact ends run.serial
    have number : inner c = PeerRelease.RISCV64.publicTrace (leaf c.base) c.shape
        (topicRow c.rows c.q k) (peer c.peers k) c.q.row := by simp [inner,hit]
    refine ⟨u,v,?_,.inr ⟨k,hit,cb,number.symm ▸ run.serial⟩,⟨args.stable.nested stable,?_,target⟩,
      (stable.registers .x2 rfl).trans args.sp,mem.trans (leafMem hit args.mem),d,?_,number.symm ▸ bound⟩
    · simp only [before,dispatch,hit,reduceCtorEq,if_false]
      exact (head.append body).append (pub.append last)
    · apply keepImage e
      exact ((spillsAway e e.frameText).trans (outAway e (result c.q) e.outputText)).trans
        (fun _ ha => d.protected e (.inr (.inr ha)))
    · rw [number]
      intro o ho a n eq
      rcases safe o ho a n eq with ⟨read,_⟩|⟨_,_,span⟩|⟨_,span⟩
      · cases read
        exact .inr (.inr (.inl (fun j hj => region_contains_offset _ e.argValid j
          (by change j < 16; omega))))
      · exact .inr (.inr (.inr ⟨k,selected_bound hit,.inl span⟩))
      · exact .inr (.inr (.inr ⟨k,selected_bound hit,.inr ⟨hit,span⟩⟩))

end Libp2p.PeerEvict.RISCV64
