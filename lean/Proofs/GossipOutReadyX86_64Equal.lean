import Requirements.GossipOutReadyX86_64Equal
import Proofs.GossipOutReadyX86_64Loop
import Proofs.GossipOutReadyReference
namespace Libp2p.GossipOutReady.X86_64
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
private theorem deliverUnique (a : Deliver r b s x t u) {v : Cpu}
    (d : Deliver r b s x t v) : u = v := by
  unfold Deliver at a d
  by_cases h : decision x = 0
  · rw [if_pos h] at a d
    exact a.symm.trans d
  rw [if_neg h] at a d
  obtain ⟨_,x,y,_⟩ := a
  obtain ⟨_,x',y',_⟩ := d
  cases segment_unique x x' rfl
  exact GSSendSub.X86_64.unique y y'

private theorem beginUnique (a : Begin r b s q t u) {v : Cpu}
    (d : Begin r b s q t v) : u = v := by
  unfold Begin at a d
  by_cases h : advertise q = 0
  · rw [if_pos h] at a d
    exact a.symm.trans d
  rw [if_neg h] at a d
  obtain ⟨_,x,y,_⟩ := a
  obtain ⟨_,x',y',_⟩ := d
  cases segment_unique x x' rfl
  exact GSSendExt.X86_64.unique y y'

theorem loopUnique {a : Word} (x : Loop r b s a xs t u) {v : Cpu}
    (y : Loop r b s a xs t v) : u = v := by
  induction xs generalizing t a with
  | nil => exact segment_unique x y rfl
  | cons r xs ih =>
    rw [Loop] at x y
    obtain ⟨m,n,l,h,o,j,tail⟩ := x
    obtain ⟨m',n',l',h',o',j',tail'⟩ := y
    cases segment_unique h h' rfl
    cases deliverUnique o o'
    cases segment_unique j j' rfl
    exact ih tail tail'

theorem unique (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨a,c,d,r,ex,z,h⟩ := x
  obtain ⟨a',c',d',r',ex',z',h'⟩ := y
  cases segment_unique r r' rfl
  cases beginUnique ex ex'
  cases segment_unique z z' rfl
  exact loopUnique h h'


theorem bound (v : Valid q) (run : Run r b s t q) : (events b s q).length ≤ 4050 + 7050*q.rows.length := by
  have len {xs : List Entry} {a : Word} {t u : Cpu} (run : Loop r b s a xs t u)
      (members : ∀ x ∈ xs, x ∈ q.rows) : (schedule b s a xs).length ≤ 5 + 7050*xs.length := by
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
      have step := GSSendSub.X86_64.bound ((v.slots x (members x (by simp))).2.2.2 skip) send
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
  have step := GSSendExt.X86_64.bound send
  rw [eq] at step
  simp only [events,initial,if_neg skip,extensionTrace,enter,List.length_append,List.length_cons,List.length_nil]
  omega

theorem traceEq (b : Word) (q : Request) (p : s.regs.rdi = t.regs.rdi) (a : s.regs.rsi = t.regs.rsi)
    (sp : s.regs.rsp = t.regs.rsp) : events b s q = events b t q := by
  have same : frame s = frame t := by rw [frame,frame,sp]
  have loop (xs : List Entry) (c : Word) : schedule b s c xs = schedule b t c xs := by
    induction xs generalizing c with
    | nil => simp only [schedule,epilogue,same,sp]
    | cons x xs ih =>
      have mid := GSSendSub.X86_64.traceEq (s:=nested s) (t:=nested t) (b-3712) x.sub p
        (show arg s = arg t by rw [arg,arg,same]) same
      simp only [schedule,invoke,dispatch,resumeTrace,mid,arg,same,p,a,ih]
  have adv := GSSendExt.X86_64.traceEq (s:=nested s) (t:=nested t) (b+44000) q.ext p
    (show arg s = arg t by rw [arg,arg,same]) same
  simp only [events,initial,extensionTrace,enter,same,a,p,loop,adv]

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,GSSendExt.X86_64.equal,GSSendSub.X86_64.equal⟩
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,GSSendExt.X86_64.equal.timing,GSSendSub.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩




end Libp2p.GossipOutReady.X86_64
