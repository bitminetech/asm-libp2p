import Proofs.QFinNotifyX86_64Equal
import Requirements.QFinX86_64Equal
import Proofs.QFinX86_64Outside
import Proofs.QFinX86_64Unmapped
import Proofs.QFinX86_64Dead
import Proofs.QFinX86_64Stale
import Proofs.QFinX86_64Found
namespace Libp2p.QFin.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  by_cases h : hit q
  · obtain ⟨hi,hm,hl,hs⟩ := h
    have selected : hit q := ⟨hi,hm,hl,hs⟩
    obtain ⟨v,first,ready⟩ := found e hi hm hl hs
    obtain ⟨t,run,abi,st,mem,safe⟩ := QFinNotify.X86_64.verified (e.notify selected v ready)
    obtain ⟨mv,_,_,sp,p,d,_,kept⟩ := ready
    have tr : body b s q = QFinNotify.X86_64.events (b+81) v (fin q) := by
      simp [body,QFinNotify.X86_64.events,Cpu.setReg,Regs.set,Value.writeView,p,d,sp]
    refine ⟨t,⟨v,first,?_⟩,?_,?_,?_,?_⟩
    · rw [if_pos selected,tr]
      exact run
    · refine ⟨?_,?_,abi.2.2.1.trans (by rw [sp]),abi.2.2.2⟩
      · have other := abi.1
        simp only [QFinNotify.X86_64.Kept] at kept other
        unfold Kept
        exact ⟨other.1.trans kept.1,other.2.1.trans kept.2.1,other.2.2.1.trans kept.2.2.1,other.2.2.2.1.trans kept.2.2.2.1,other.2.2.2.2.1.trans kept.2.2.2.2.1,other.2.2.2.2.2.1.trans kept.2.2.2.2.2.1,other.2.2.2.2.2.2.1.trans kept.2.2.2.2.2.2.1,other.2.2.2.2.2.2.2.1.trans kept.2.2.2.2.2.2.2.1,other.2.2.2.2.2.2.2.2.1.trans kept.2.2.2.2.2.2.2.2.1,other.2.2.2.2.2.2.2.2.2.1.trans kept.2.2.2.2.2.2.2.2.2.1,other.2.2.2.2.2.2.2.2.2.2.trans kept.2.2.2.2.2.2.2.2.2.2⟩
      · simpa only [QFinNotify.X86_64.ret,ret,mv,sp] using abi.2.1
    · rw [status,selection,if_pos selected,if_neg (nonzero selected)]
      exact st
    · rw [result,reference,selection,if_pos selected,if_neg (nonzero selected),← recordEq]
      simpa only [QFinNotify.X86_64.result,p,d,mv] using mem
    · simpa only [Footprint,owned,selected,true_and,QFinNotify.X86_64.Footprint,QFinNotify.X86_64.owned,p,d,mv] using safe
  have miss : ∃ u, Segment r b s (visits b s q) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = s.mem := by
    by_cases hi : hasKey q
    · by_cases hm : mapped q
      · by_cases hl : live q
        · exact stale e hi hm hl (fun hs => h ⟨hi,hm,hl,hs⟩)
        exact dead e hi hm hl
      exact unmapped e hi hm
    exact outside e hi
  obtain ⟨u,step,abi,st,mem⟩ := miss
  refine ⟨u,⟨u,step,by rw [if_neg h]⟩,abi,?_,?_,?_⟩
  · simpa [status,selection,h] using st
  · simpa [result,reference,selection,h] using mem
  · simp [Footprint,mem]

theorem unique (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨v,x,hx⟩ := x
  obtain ⟨w,y,hy⟩ := y
  have same := segment_unique x y rfl
  subst w
  by_cases h : hit q
  · rw [if_pos h] at hx hy
    exact QFinNotify.X86_64.segment_unique hx hy rfl
  rw [if_neg h] at hx hy
  exact hx.trans hy.symm

theorem bound (b : Word) (s : Cpu) (q : Request) : (events b s q).length ≤ 60 := by
  have pre : (visits b s q).length ≤ 22 := by
    unfold visits route
    repeat' split
    all_goals simp
  have post : (body b s q).length ≤ 35 := QFinNotify.X86_64.bound _ _ _
  rw [events,List.length_append]
  split
  · omega
  simp; omega

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d h stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp [events,visits,body,QFinNotify.X86_64.events,Cpu.setReg,Regs.set,Value.writeView,a,d,h,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.QFin.X86_64
