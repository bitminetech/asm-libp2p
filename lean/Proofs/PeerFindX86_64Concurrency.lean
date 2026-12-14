import Proofs.PeerFindX86_64Schedule
import Proofs.PeerFindX86_64Public

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

private theorem applyStateWrites_read (s : Cpu) (writes : List (Val × BitVec 8)) (a : Val)
    (away : ∀ w ∈ writes, w.1 ≠ a) : (applyStateWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons first rest ih =>
    change (applyStateWrites {s with mem := s.mem.write first.1 first.2} rest).mem.read a = _
    rw [ih _ (fun w member => away w (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (Ne.symm (away first List.mem_cons_self))

private theorem applyStateWrites_cpu (s : Cpu) (writes : List (Val × BitVec 8)) :
    applyStateWrites s writes = {s with mem := (applyStateWrites s writes).mem} := by
  induction writes generalizing s with
  | nil => rfl
  | cons first rest ih =>
    exact ih {s with mem := s.mem.write first.1 first.2}

theorem concurrency : ConcurrencyClaim := by
  intro base s extent table id es b
  obtain ⟨t,events,run,_,result,abi,_⟩ := serial b
  refine ⟨t,events,run,abi,result,?_⟩
  intro slots count safe
  obtain ⟨u, scheduled, same⟩ := run.execution.schedule slots count
    (fun w h => (safe w h).1) (fun w h => (safe w h).2.2)
  have shape : u = {t with mem := u.mem} := by
    exact same.1.trans (congrArg (fun v : Cpu => {v with mem := u.mem})
      (applyStateWrites_cpu t slots.flatten))
  have keep : u.mem.readSize .q s.regs.rcx = t.mem.readSize .q s.regs.rcx := by
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    rw [same.2]
    apply applyStateWrites_read
    exact fun w hw eq => (safe w hw).2.1 ⟨i,hi,eq⟩
  refine ⟨u,scheduled,same,⟨?_,keep.trans result.2⟩,?_⟩
  · rw [shape]; exact result.1
  · rw [shape]; exact abi

#print axioms concurrency

end Libp2p.PeerFind.X86_64
