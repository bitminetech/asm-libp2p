import Requirements.AddFromListARM64Equal
import Proofs.AddFromListARM64Loop
import Proofs.AddFromListReference
namespace Libp2p.AddFromList.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Entry} {rs : List Entry}
theorem loopUnique {a : Word} (x : Loop b s a rs t u) {v : State}
    (y : Loop b s a rs t v) : u = v := by
  induction rs generalizing t a with
  | nil => exact segment_unique x y rfl
  | cons r rs ih =>
    rw [Loop] at x y
    obtain ⟨d,k,l,h,g,_,j,tail⟩ := x
    obtain ⟨d',k',l',h',g',_,j',tail'⟩ := y
    cases segment_unique h h' rfl
    cases MeshAdd.ARM64.unique g g'
    cases segment_unique j j' rfl
    exact ih tail tail'

theorem unique (x : Run b s t q) (y : Run b s u q) : t = u := by
  obtain ⟨a,r,h⟩ := x
  obtain ⟨a',r',h'⟩ := y
  cases segment_unique r r' rfl
  exact loopUnique h h'

theorem bound (v : Valid q) (run : Run b s t q) : (events b s q).length ≤ 9 + 7048*q.rows.length := by
  have len {xs : List Entry} {a : Word} {t u : State} (run : Loop b s a xs t u)
      (members : ∀ x ∈ xs, x ∈ q.rows) : (schedule b s a xs).length ≤ 4 + 7048*xs.length := by
    induction xs generalizing a t with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      rw [Loop] at run
      obtain ⟨_,_,_,_,body,eq,_,rest⟩ := run
      have step := MeshAdd.ARM64.bound (v.slots x (members x (by simp))).2.2.2.2 body
      rw [eq] at step
      have tail := ih rest (fun _ h => members _ (List.mem_cons_of_mem _ h))
      simp only [schedule,invoke,resumeTrace,List.length_append,List.length_cons,List.length_nil]
      omega
  obtain ⟨_,_,body⟩ := run
  have h := len body (fun _ h => h)
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega

theorem traceEq (b : Word) (q : Request) (p : ptr s = ptr t) (a : input s = input t)
    (k : listPtr s = listPtr t) (sp : s.sp = t.sp) : events b s q = events b t q := by
  have same : frame s = frame t := by rw [frame,frame,sp]
  have loop (xs : List Entry) (c : Word) : schedule b s c xs = schedule b t c xs := by
    induction xs generalizing c with
    | nil => simp only [schedule,epilogue,same]
    | cons x xs ih =>
      have mid := MeshAdd.ARM64.traceEq (s:=nested s) (t:=nested t) (b-28128) x p
        (show arg s = arg t by rw [arg,arg,same]) same
      simp only [schedule,invoke,resumeTrace,mid,same,a,ih]
  simp only [events,initial,same,a,k,loop]

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input list stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input list stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,MeshAdd.ARM64.equal⟩
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,MeshAdd.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.AddFromList.ARM64
