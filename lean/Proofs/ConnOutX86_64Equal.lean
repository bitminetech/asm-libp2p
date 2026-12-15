import Proofs.ConnOutX86_64Safety

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

def path (b : Val) (s a c : Cpu) (q : Request) : Path :=
  ⟨initial b s,MsPut.X86_64.events (b-1648) a q.message,between b s,
    NoiseOut.X86_64.callTrace (b-15328) c,afterCall b s q⟩

theorem bound {rights : Rights} {a c : Cpu} (ms : MsPut.X86_64.Boundary rights (b-1648) a q.message)
    (_noise : NoiseOut.X86_64.Entry (b-15328) c) :
    (path b s a c q).count ≤ 12*q.message.count + 70 := by
  have m : MsPut.X86_64.TerminationClaim := MsPut.X86_64.equal.termination
  obtain ⟨_,_,h,_⟩ := m _ _ _ _ ms
  have g : (NoiseOut.X86_64.callTrace (b-15328) c).length ≤ 14 := by
    unfold NoiseOut.X86_64.callTrace
    rw [List.length_map]
    cases ok : NoiseOut.X86_64.fits c <;> cases mode : NoiseOut.X86_64.transport c <;>
      simp [NoiseOut.X86_64.path,ok,mode]
  have len (src dst : Val) (i k : Nat) : (copying b src dst i k).length = 6*k+2 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp [copying,ih]; omega
  have width : q.message.total ≤ q.message.count + 2 := by
    unfold MsPut.Request.total MsPut.Request.width MsPut.Request.length
    split <;> omega
  simp at h g
  by_cases f : fits q <;>
    simp [path,Path.count,initial,between,branchTrace,afterCall,f,prepare,restore,len] <;> omega

theorem verified {rights : Rights} (e : Boundary rights b s q) :
    ∃ a c t, MsArgs b s a ∧ NoiseArgs b s c q ∧ Run rights b s t q ∧
      Observed rights b s t q (path b s a c q) ∧ Preserved s t ∧ t.regs.rax = status q ∧
      t.mem = expected b s q ∧ Footprint s t q ∧ (path b s a c q).count ≤ 12*q.message.count+70 := by
  obtain ⟨a,start,m⟩ := init e
  have ms := msBoundary e m
  obtain ⟨u,enc,fr⟩ := msResult m ms
  obtain ⟨c,mid,n⟩ := betweenCalls e fr
  have ns := noiseBoundary e n
  obtain ⟨v,res,r⟩ := noiseResult e n ns
  obtain ⟨w,loop,d⟩ := commit e r
  obtain ⟨t,ret,abi,x,mem,foot⟩ := finish e d
  have tail : Segment rights b v (afterCall b s q) t := loop.append ret
  exact ⟨a,c,t,m,n,⟨a,u,c,v,start,ms,enc,mid,ns,res,tail⟩,
    ⟨a,u,c,v,start,ms,enc,mid,ns,res,tail,rfl⟩,abi,x,mem,foot,bound ms ns⟩

theorem publicTrace : PublicTraceClaim := by
  intro rights b s t q r es et same conn source slice stack
  obtain ⟨a,c,l,m,n,_,left,_⟩ := verified es
  obtain ⟨a',c',u,m',n',_,right,_⟩ := verified et
  refine ⟨l,u,_,left,?_⟩
  obtain ⟨⟨off,cnt⟩,used,mode⟩ := same
  have f := fields es n
  have g := fields et n'
  have us : (NoiseOut.X86_64.used c).toNat = q.used := congrArg NoiseOut.Lengths.used f.lengths
  have us' : (NoiseOut.X86_64.used c').toNat = r.used := congrArg NoiseOut.Lengths.used g.lengths
  have total : q.message.total = r.message.total := by
    simp only [MsPut.Request.total,MsPut.Request.width,MsPut.Request.short,MsPut.Request.length,cnt]
    split <;> rfl
  have ev : NoiseOut.X86_64.eventAt (b-15328) c = NoiseOut.X86_64.eventAt (b-15328) c' := by
    funext i; simp only [NoiseOut.X86_64.eventAt,n.conn,n.size,n.output,n'.conn,n'.size,n'.output,slot,n.stack,n'.stack,frame,stack,conn]
  have eq : path b s a c q = path b t a' c' r := by
    simp only [path,initial,between,afterCall,prepare,restore,frame,dest,fits,used,total,
      MsPut.X86_64.events,MsPut.X86_64.publicTrace,MsPut.X86_64.headerTrace,slot,m.stack,m'.stack,MsPut.source,MsPut.dest,MsPut.Request.width,
      MsPut.Request.short,MsPut.Request.length,cnt,off,m.slice,m.source,m.buffer,m'.slice,m'.source,
      m'.buffer,NoiseOut.X86_64.callTrace,NoiseOut.X86_64.path,NoiseOut.X86_64.fits,us,us',
      f.wanted,g.wanted,f.mode,g.mode,mode,ev,n.conn,n.size,n.output,
      n'.conn,n'.size,n'.output,conn,source,slice,stack]
    by_cases short : r.message.count < 128 <;> simp [short] <;> try rfl
  rw [eq]; exact right

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro rights b s q e
    obtain ⟨_,_,_,_,_,run,_,_,_,_,foot,_⟩ := verified e
    exact ⟨_,run,foot,safe e⟩
  have effects : EffectsClaim := by
    intro rights b s q e
    obtain ⟨_,_,_,_,_,run,_,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,⟨?_,MsPut.X86_64.equal,NoiseOut.X86_64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro rights b s q e
    obtain ⟨a,c,t,_,_,run,obs,abi,x,mods,foot,limit⟩ := verified e
  · refine ⟨t,run,x,mods,?_,?_⟩
    · intro f
      obtain ⟨next,rs,valid,new,_⟩ := NoiseOut.offsetAndLength q.lengths q.transport (wire q).length
        e.valid.2 (by rw [(size e.valid).1];exact f)
      exact ⟨success e.valid f,next,rs,valid,new⟩
    · intro f
      refine ⟨full e.valid f,fun a ha => foot a ?_⟩
      rintro (h|h)
      · exact e.privateStack _ h ha
      · exact f h.1
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,⟨_,obs,limit⟩,fun _ other => unique other run⟩
  · exact ⟨t,run,x,mods,abi.1⟩


end Libp2p.ConnOut.X86_64
