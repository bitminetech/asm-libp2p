import Proofs.StreamMsProtoX86_64Finish
namespace Libp2p.StreamMsProto.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨x,y,z,w,p,c,d,f,l⟩ := h
  obtain ⟨x',y',z',w',p',c',d',f',l'⟩ := g
  cases segment_unique p p' rfl
  cases encoderUnique c c'
  cases segment_unique d d' rfl
  cases StreamQueue.X86_64.unique f f'
  exact segment_unique l l' rfl

theorem details (e : Boundary r b s q) {x y z w : Cpu} (h : Path r b s x y z w t q) :
    EncodeArgs b s x q ∧ QueueArgs b s z q := by
  obtain ⟨_,p,fx,hx⟩ := first e
  cases segment_unique p h.1 rfl
  obtain ⟨_,c,hy⟩ := encoder e fx hx
  cases encoderUnique c h.2.1
  obtain ⟨_,d,_,hz⟩ := middle e hy
  cases segment_unique d h.2.2.1 rfl
  exact ⟨hx,hz⟩

theorem bound (e : Boundary r b s q) (x y z w : Cpu) (h : Path r b s x y z w t q) :
    steps b s x z q ≤ 2700 + 6*q.bytes.length + 6*q.frame.length := by
  obtain ⟨hx,hz⟩ := details e h
  obtain ⟨_,_,m,_⟩ := (show MsProtoPut.X86_64.TerminationClaim from
    MsProtoPut.X86_64.equal.termination) (encodeRights r) _ _ _ (e.encode x hx)
  have n := StreamQueue.X86_64.bound (e.queue z hz)
  change _ ≤ 6*q.bytes.length + 21 at m
  change _ ≤ 2640 + 6*q.frame.length at n
  simp only [steps,firstTrace,middleTrace,endTrace,List.length_cons,List.length_nil]
  omega

theorem tracePublic : PublicTraceClaim := by
  intro r b s t q bytes es w len et state key stack
  obtain ⟨sf,⟨x,y,z,u,h⟩,_⟩ := verified es
  obtain ⟨tf,⟨x',y',z',u',g⟩,_⟩ := verified et
  obtain ⟨hx,hz⟩ := details es h
  obtain ⟨hx',hz'⟩ := details et g
  have fr : frame s = frame t := by simp only [frame,stack]
  have ent : q.entry = w.entry := rfl
  have size : q.slice.count = w.slice.count := len
  have count : q.frame.length = w.frame.length := by
    unfold Request.frame
    rw [(MsProtoPut.bounds es.valid.slice).1,(MsProtoPut.bounds et.valid.slice).1]
    simp only [MsProtoPut.Request.total,MsProtoPut.Request.width,MsProtoPut.Request.short,
      MsProtoPut.Request.length,size]
    rfl
  change ptr s = ptr t at state
  change arg s = arg t at key
  have ms := es.encode x hx
  have mt := et.encode x' hx'
  have qs := es.queue z hz
  have qt := et.queue z' hz'
  obtain ⟨_,_,sp,_,a,bx,c,_⟩ := hx
  obtain ⟨_,_,sp',_,a',bx',c',_⟩ := hx'
  obtain ⟨_,_,sz,_,p,j,k,_⟩ := hz
  obtain ⟨_,_,sz',_,p',j',k',_⟩ := hz'
  obtain ⟨_,_,_,_,encEq⟩ := (show MsProtoPut.X86_64.PublicTraceClaim from
    MsProtoPut.X86_64.equal.publicTrace) (encodeRights r) _ _ _ _ _ ms mt ⟨rfl,len⟩
    (a.trans (by rw [fr]; exact a'.symm)) (bx.trans (by rw [state,ent]; exact bx'.symm)) (c.trans (by rw [fr]; exact c'.symm))
    (sp.trans (by rw [slot,fr,sp',slot]))
  obtain ⟨_,_,_,_,queueEq⟩ := StreamQueue.X86_64.tracePublic r _ _ _ _ w.frame qs count
    (k.trans (by rw [fr]; exact k'.symm)) qt (p.trans (state.trans p'.symm)) (j.trans (by rw [fr]; exact j'.symm))
    (sz.trans (by rw [slot,fr,sz',slot]))
  refine ⟨x,y,z,u,sf,x',y',z',u',tf,h,g,?_⟩
  simp only [events,firstTrace,middleTrace,endTrace,encEq,queueEq,slot,fr,state,key,stack,ent]
  rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,MsProtoPut.X86_64.equal.timing,StreamQueue.X86_64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,correct e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound (t:=t) e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩
end Libp2p.StreamMsProto.X86_64
