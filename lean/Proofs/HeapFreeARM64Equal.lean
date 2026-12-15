import Requirements.HeapFreeARM64Equal
import Proofs.HeapFreeARM64ABI
import Proofs.HeapFreeARM64Walk
import Proofs.HeapFreeARM64Entry
import Proofs.HeapFreeARM64Setup

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}

theorem release (e : CallBoundary b s q) :
    ∃ t, Checked b s q s (enter b (arg s) ++ (match q.block with
      | none => []
      | some k => prepare b (ptr s) q k ++ walk b (ptr s) q (chain q k))) t ∧
      Ready b s t q 220 ∧ t.mem = result s q := by
  obtain ⟨t,first,h,mem,pt,off⟩ := checkEnter e
  cases eq : q.block with
  | none =>
    simp only [Request.offset,eq,Option.elim_none,if_true] at h
    exact ⟨t,by simpa using first,h,by simpa [result,expected,reference,eq,applyEdits] using mem⟩
  | some k =>
    have nz := offsetNonzero e.valid (e.valid.allocated _ eq).1
    simp only [Request.offset,eq,Option.elim_some,if_neg nz] at h off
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

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧
      Footprint s t q ∧ Safe s q (events b s q) := by
  obtain ⟨u,pre,h,mu⟩ := release e
  obtain ⟨t,done,mem,status,ret⟩ := checkLeave e h
  have run : Checked b s q s (events b s q) t := pre.append done
  have fixed := stableABI run.1
  have lr : u.readReg64 .lr = s.readReg64 .lr := (stableABI pre.1).2 30#5 (by decide)
  refine ⟨t,run.1,⟨ret.trans lr,fixed⟩,status,mem.trans mu,?_,run.2⟩
  unfold Footprint
  rw [mem]
  exact ⟨h.intact.1,h.intact.2.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,same,input]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,writeBound e.valid,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.HeapFree.ARM64
