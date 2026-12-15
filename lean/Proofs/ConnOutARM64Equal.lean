import Proofs.ConnOutARM64Safety
import Proofs.ConnOutARM64Unique

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

def path (b : Word) (s a c : State) (q : Request) : Path :=
  ⟨initial b s,MsPut.ARM64.events (b-1568) a q.message,between b s,
    NoiseOut.ARM64.callTrace (b-14656) c,afterCall b s q⟩

theorem bound {a c : State} (ms : MsPut.ARM64.CallBoundary (b-1568) a q.message)
    (noise : NoiseOut.ARM64.Entry (b-14656) c) :
    (path b s a c q).count ≤ 12*q.message.count + 70 := by
  have m : MsPut.ARM64.TerminationClaim := MsPut.ARM64.equal.termination
  have n : NoiseOut.ARM64.TerminationClaim := NoiseOut.ARM64.equal.termination
  obtain ⟨_,_,h,_⟩ := m _ _ _ ms
  obtain ⟨_,_,_,_,_,g⟩ := n _ _ noise
  have len (src dst : Word) (i k : Nat) : (copying b src dst i k).length = 6*k+2 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp [copying,ih]; omega
  have width : q.message.total ≤ q.message.count + 2 := by
    unfold MsPut.Request.total MsPut.Request.width MsPut.Request.length
    split <;> omega
  simp at h g
  by_cases f : fits q <;>
    simp [path,Path.count,initial,between,afterCall,f,prepare,restore,len] <;> omega

theorem verified (e : CallBoundary b s q) :
    ∃ a c t, MsArgs b s a ∧ NoiseArgs b s c q ∧ Run b s t q ∧
      Observed b s t q (path b s a c q) ∧ Preserved s t ∧ t.readReg64 .x0 = status q ∧
      t.mem = expected s q ∧ Footprint s t q ∧ (path b s a c q).count ≤ 12*q.message.count+70 := by
  obtain ⟨a,start,m⟩ := init e
  have ms := msBoundary e m
  obtain ⟨u,enc,fr⟩ := msResult m ms
  obtain ⟨c,mid,n⟩ := betweenCalls e fr
  have ns := noiseBoundary e n
  obtain ⟨v,res,r⟩ := noiseResult e n ns
  obtain ⟨w,loop,d⟩ := commit e r
  obtain ⟨t,ret,abi,x,mem,foot⟩ := finish e d
  have tail : Segment b v (afterCall b s q) t := loop.append ret
  exact ⟨a,c,t,m,n,⟨a,u,c,v,start,ms,enc,mid,ns,res,tail⟩,
    ⟨a,u,c,v,start,ms,enc,mid,ns,res,tail,rfl⟩,abi,x,mem,foot,bound ms ns⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q r es et same conn source slice stack
  obtain ⟨a,c,l,m,n,_,left,_⟩ := verified es
  obtain ⟨a',c',u,m',n',_,right,_⟩ := verified et
  refine ⟨l,u,_,left,?_⟩
  obtain ⟨⟨off,cnt⟩,used,mode⟩ := same
  have f := fields es n
  have g := fields et n'
  have us : (NoiseOut.ARM64.used c).toNat = q.used := congrArg NoiseOut.Lengths.used f.lengths
  have us' : (NoiseOut.ARM64.used c').toNat = r.used := congrArg NoiseOut.Lengths.used g.lengths
  have total : q.message.total = r.message.total := by
    simp only [MsPut.Request.total,MsPut.Request.width,MsPut.Request.short,MsPut.Request.length,cnt]
    split <;> rfl
  have ev : NoiseOut.ARM64.eventAt (b-14656) c = NoiseOut.ARM64.eventAt (b-14656) c' := by
    funext i; simp only [NoiseOut.ARM64.eventAt,n.conn,n.size,n.output,n'.conn,n'.size,n'.output,frame,stack,conn]
  have eq : path b s a c q = path b t a' c' r := by
    simp only [path,initial,between,afterCall,prepare,restore,frame,dest,fits,used,total,
      MsPut.ARM64.events,MsPut.ARM64.headerTrace,MsPut.source,MsPut.dest,MsPut.Request.width,
      MsPut.Request.short,MsPut.Request.length,cnt,off,m.slice,m.source,m.buffer,m'.slice,m'.source,
      m'.buffer,NoiseOut.ARM64.callTrace,NoiseOut.ARM64.path,NoiseOut.ARM64.fits,us,us',
      f.wanted,g.wanted,f.mode,g.mode,mode,ev,n.conn,n.size,n.output,
      n'.conn,n'.size,n'.output,conn,source,slice,stack]
    by_cases short : r.message.count < 128 <;> simp [short] <;> try rfl
  rw [eq]; exact right

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,_,_,_,_,run,_,_,_,_,foot,_⟩ := verified e
    exact ⟨_,run,foot,safe e⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,_,_,_,_,run,_,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,⟨?_,MsPut.ARM64.equal,NoiseOut.ARM64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨a,c,t,_,_,run,obs,abi,x,mods,foot,limit⟩ := verified e
  · refine ⟨t,run,x,mods,?_,?_⟩
    · intro f
      obtain ⟨next,rs,valid,new,_⟩ := NoiseOut.offsetAndLength q.lengths q.transport (wire q).length
        e.valid.2 (by rw [(size e.valid).1];exact f)
      exact ⟨success e.valid f,next,rs,valid,new⟩
    · intro f
      refine ⟨full e.valid f,fun a ha => foot.2 a ?_⟩
      rintro (h|h)
      · exact e.privateStack _ h ha
      · exact f h.1
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,⟨_,obs,limit⟩,fun _ other => unique other run⟩
  · exact ⟨t,run,x,mods,by have h := congrArg State.trace abi.2.1; exact h⟩

end Libp2p.ConnOut.ARM64
