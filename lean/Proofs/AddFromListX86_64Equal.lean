import Requirements.AddFromListX86_64Equal
import Proofs.AddFromListX86_64Loop
import Proofs.AddFromListReference
namespace Libp2p.AddFromList.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}
theorem loopUnique {a : Word} (x : Loop r b s a xs t u) {v : Cpu}
    (y : Loop r b s a xs t v) : u = v := by
  induction xs generalizing t a with
  | nil => exact segment_unique x y rfl
  | cons r xs ih =>
    rw [Loop] at x y
    obtain ⟨d,k,l,h,g,_,j,tail⟩ := x
    obtain ⟨d',k',l',h',g',_,j',tail'⟩ := y
    cases segment_unique h h' rfl
    cases MeshAdd.X86_64.unique g g'
    cases segment_unique j j' rfl
    exact ih tail tail'

theorem unique (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨a,r,h⟩ := x
  obtain ⟨a',r',h'⟩ := y
  cases segment_unique r r' rfl
  exact loopUnique h h'

theorem bound (v : Valid q) (run : Run r b s t q) : (events b s q).length ≤ 9 + 7047*q.rows.length := by
  have len {xs : List Entry} {a : Word} {t u : Cpu} (run : Loop r b s a xs t u)
      (members : ∀ x ∈ xs, x ∈ q.rows) : (schedule b s a xs).length ≤ 5 + 7047*xs.length := by
    induction xs generalizing a t with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      rw [Loop] at run
      obtain ⟨_,_,_,_,body,eq,_,rest⟩ := run
      have step := MeshAdd.X86_64.bound (v.slots x (members x (by simp))).2.2.2.2 body
      rw [eq] at step
      have tail := ih rest (fun _ h => members _ (List.mem_cons_of_mem _ h))
      simp only [schedule,invoke,resumeTrace,List.length_append,List.length_cons,List.length_nil]
      omega
  obtain ⟨_,_,body⟩ := run
  have h := len body (fun _ h => h)
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega

theorem traceEq (b : Word) (q : Request) (p : s.regs.rdi = t.regs.rdi) (a : s.regs.rsi = t.regs.rsi)
    (k : s.regs.rdx = t.regs.rdx) (sp : s.regs.rsp = t.regs.rsp) : events b s q = events b t q := by
  have same : frame s = frame t := by rw [frame,frame,sp]
  have loop (xs : List Entry) (c : Word) : schedule b s c xs = schedule b t c xs := by
    induction xs generalizing c with
    | nil => simp only [schedule,epilogue,same,sp]
    | cons x xs ih =>
      have mid := MeshAdd.X86_64.traceEq (s:=nested s) (t:=nested t) (b-30048) x p
        (show arg s = arg t by rw [arg,arg,same]) same
      simp only [schedule,invoke,resumeTrace,mid,same,a,ih]
  simp only [events,initial,same,a,k,loop]

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input list stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input list stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,MeshAdd.X86_64.equal⟩
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,MeshAdd.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩




end Libp2p.AddFromList.X86_64
