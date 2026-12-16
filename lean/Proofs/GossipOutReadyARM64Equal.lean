import Requirements.GossipOutReadyARM64Equal
import Proofs.GossipOutReadyARM64Loop
import Proofs.GossipOutReadyReference
namespace Libp2p.GossipOutReady.ARM64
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
private theorem deliverUnique (a : Deliver b s r t u) {v : State}
    (d : Deliver b s r t v) : u = v := by
  unfold Deliver at a d
  by_cases h : decision r = 0
  · rw [if_pos h] at a d
    exact a.symm.trans d
  rw [if_neg h] at a d
  obtain ⟨_,x,y,_⟩ := a
  obtain ⟨_,x',y',_⟩ := d
  cases segment_unique x x' rfl
  exact GSSendSub.ARM64.unique y y'

private theorem beginUnique (a : Begin b s q t u) {v : State}
    (d : Begin b s q t v) : u = v := by
  unfold Begin at a d
  by_cases h : advertise q = 0
  · rw [if_pos h] at a d
    exact a.symm.trans d
  rw [if_neg h] at a d
  obtain ⟨_,x,y,_⟩ := a
  obtain ⟨_,x',y',_⟩ := d
  cases segment_unique x x' rfl
  exact GSSendExt.ARM64.unique y y'

theorem loopUnique {a : Word} (x : Loop b s a rs t u) {v : State}
    (y : Loop b s a rs t v) : u = v := by
  induction rs generalizing t a with
  | nil => exact segment_unique x y rfl
  | cons r rs ih =>
    rw [Loop] at x y
    obtain ⟨m,n,l,h,o,j,tail⟩ := x
    obtain ⟨m',n',l',h',o',j',tail'⟩ := y
    cases segment_unique h h' rfl
    cases deliverUnique o o'
    cases segment_unique j j' rfl
    exact ih tail tail'

theorem unique (x : Run b s t q) (y : Run b s u q) : t = u := by
  obtain ⟨a,c,d,r,ex,z,h⟩ := x
  obtain ⟨a',c',d',r',ex',z',h'⟩ := y
  cases segment_unique r r' rfl
  cases beginUnique ex ex'
  cases segment_unique z z' rfl
  exact loopUnique h h'


theorem bound (v : Valid q) (run : Run b s t q) : (events b s q).length ≤ 4050 + 7050*q.rows.length := by
  have len {xs : List Entry} {a : Word} {t u : State} (run : Loop b s a xs t u)
      (members : ∀ x ∈ xs, x ∈ q.rows) : (schedule b s a xs).length ≤ 4 + 7050*xs.length := by
    induction xs generalizing a t with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      rw [Loop] at run
      obtain ⟨_,_,_,_,body,_,rest⟩ := run
      have tail := ih rest (fun _ h => members _ (List.mem_cons_of_mem _ h))
      unfold Deliver at body
      by_cases skip : decision x = 0
      · simp only [schedule,invoke,if_pos skip,resumeTrace,List.length_append,
          List.length_cons,List.length_nil]
        omega
      rw [if_neg skip] at body
      obtain ⟨_,_,send,eq⟩ := body
      have step := GSSendSub.ARM64.bound ((v.slots x (members x (by simp))).2.2.2 skip) send
      rw [eq] at step
      simp only [schedule,invoke,if_neg skip,dispatch,resumeTrace,List.length_append,
        List.length_cons,List.length_nil]
      omega
  obtain ⟨_,_,_,_,ex,_,body⟩ := run
  have h := len body (fun _ h => h)
  by_cases skip : advertise q = 0
  · simp only [events,initial,if_pos skip,enter,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [Begin,if_neg skip] at ex
  obtain ⟨_,_,send,eq⟩ := ex
  have step := GSSendExt.ARM64.bound send
  rw [eq] at step
  simp only [events,initial,if_neg skip,extensionTrace,enter,List.length_append,List.length_cons,List.length_nil]
  omega

theorem traceEq (b : Word) (q : Request) (p : ptr s = ptr t) (a : input s = input t)
    (sp : s.sp = t.sp) : events b s q = events b t q := by
  have same : frame s = frame t := by rw [frame,frame,sp]
  have loop (xs : List Entry) (c : Word) : schedule b s c xs = schedule b t c xs := by
    induction xs generalizing c with
    | nil => simp only [schedule,epilogue,same]
    | cons x xs ih =>
      have mid := GSSendSub.ARM64.traceEq (s:=nested s) (t:=nested t) (b-3632) x.sub p
        (show arg s = arg t by rw [arg,arg,same]) same
      simp only [schedule,invoke,dispatch,resumeTrace,mid,arg,same,p,a,ih]
  have adv := GSSendExt.ARM64.traceEq (s:=nested s) (t:=nested t) (b+40256) q.ext p
    (show arg s = arg t by rw [arg,arg,same]) same
  simp only [events,initial,extensionTrace,enter,same,a,p,loop,adv]

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,GSSendExt.ARM64.equal,GSSendSub.ARM64.equal⟩
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,GSSendExt.ARM64.equal.timing,GSSendSub.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.GossipOutReady.ARM64
