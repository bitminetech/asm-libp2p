import Requirements.HeapFreeX86_64Equal
import Proofs.HeapFreeX86_64Begin1
import Proofs.HeapFreeX86_64Begin0
import Proofs.HeapFreeX86_64Walk
import Proofs.HeapFreeX86_64Leave
import Proofs.HeapFreeX86_64Setup

namespace Libp2p.HeapFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open PeerEvict.X86_64 (Stable carry zeroCompare)
open VarintPut.X86_64 (Observation Region)
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {k : Block} {m n : Mem}

private theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


theorem release (e : Boundary r b s q) :
    ∃ t, Checked r b s q s (beginFree b s.regs.rsi ++ (match q.block with
      | none => []
      | some k => prepare b s.regs.rdi q k ++ walk b s.regs.rdi q (chain q k))) t ∧
      Ready b s t q 198 ∧ t.mem = result s q := by
  cases eq : q.block with
  | none =>
    obtain ⟨t,first,h,mem,_⟩ := checkBegin1 e (by simp [Request.offset,eq])
    exact ⟨t,by simpa using first,h,by simpa [result,expected,reference,eq,applyEdits] using mem⟩
  | some k =>
    have nz : q.offset ≠ 0#64 := by
      rw [Request.offset,eq]
      exact offsetNonzero e.valid (e.valid.allocated _ eq).1
    obtain ⟨t,first,h,mem,pt,off⟩ := checkBegin0 e nz
    rw [Request.offset,eq] at off
    obtain ⟨u,pre,atU,mu⟩ := checkPrepare e h eq mem pt off
    have f := e.fields.2
    rw [inputFields,eq] at f
    have l := e.valid.layout _ eq
    have fields := startFields e.valid (law e.valid _) l f.append.2 (word (q.used-k.size))
    rw [←mu] at fields
    obtain ⟨v,run,ready,mv⟩ := checkWalk e atU (maximal _ _) l fields
    refine ⟨v,first.append (pre.append run),ready,?_⟩
    rw [mv,mu,result,expected,reference,eq]
    rfl

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧ t.mem = result s q ∧
      Footprint s t q ∧ Safe s q (events b s q) := by
  obtain ⟨u,pre,h,mu⟩ := release e
  obtain ⟨t,done,abi,status,mem⟩ := checkLeave e h
  have run : Checked r b s q s (events b s q) t := pre.append done
  refine ⟨t,run.1,abi,status,mem.trans mu,?_,run.2⟩
  unfold Footprint
  rw [mem]
  exact h.intact

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,same,input,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,writeBound e.valid,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.HeapFree.X86_64
