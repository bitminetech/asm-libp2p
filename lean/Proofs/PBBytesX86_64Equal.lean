import Requirements.PBBytesX86_64Equal
import Proofs.PBBytesX86_64Start
import Proofs.PBBytesX86_64Loops
import Proofs.PBBytesX86_64Load
import Proofs.PBBytesX86_64End
namespace Libp2p.PBBytes.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}


theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ Footprint s t q := by
  have dst := writable e
  have dk : Span (Writable r s q) (dest (input s) q) (wire q.key).length :=
    fun i hi => dst i (by unfold Request.total; omega)
  have dn := dst.slice (wire q.key).length ((wire q.value).length + q.count)
    (by unfold Request.total; omega)
  have dv : Span (Writable r s q) (keyEnd s q) (wire q.value).length :=
    fun i hi => dn i (by omega)
  have dx := dn.slice (wire q.value).length q.count (Nat.le_refl _)
  obtain ⟨p,init,hp,mp,sp⟩ := runstartTrace e
  rw [wire_eq] at dk
  obtain ⟨u,_,key,hu,mu,su⟩ := encode0 e 10 q.key _ _ (allFit _) (by decide) hp sp dk
  rw [← wire_eq] at key hu mu
  obtain ⟨v,len,hv,mv,sv⟩ := runload0 e hu su
  rw [wire_eq] at dv
  obtain ⟨w,_,size,hw,mw,sw⟩ := encode1 e 10 q.value _ _ (allFit _) (by decide) hv sv dv
  rw [← wire_eq] at size hw mw
  obtain ⟨x,load,hx,mx,sx⟩ := runload1 e hw sw
  obtain ⟨y,payload,hy,my,sy⟩ := copyBytes e q.bytes _ _ (countNear e.valid) hx sx
    (readable e) e.bytes dx
  have dist : address (body s q) q.count - dest (input s) q = word q.total := by
    simp only [body,keyEnd,address,Request.total,word,BitVec.ofNat_add,BitVec.add_assoc]
    bv_omega
  obtain ⟨t,tail,abi,zero,mt,foot⟩ := finish e hy sy dist
  refine ⟨t,((((((init.append key).append len).append size).append load).append payload).append tail),
    abi,zero,?_,foot⟩
  rw [mt,my,mx,mw,mv,mu,mp,result,resultLayout,length_eq,ref_eq,emit_append,emit_append]
  simp only [List.length_append,address,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem varLength0 (b d : Word) (n : Nat) :
    (varTrace (more0 b) (last0 b) d n).length = 8*n + 4 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [varTrace,ih,more0]; omega

theorem varLength1 (b d : Word) (n : Nat) :
    (varTrace (more1 b) (last1 b) d n).length = 8*n + 4 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [varTrace,ih,more1]; omega

theorem payloadLength (b a d : Word) (n : Nat) :
    (payloadTrace (copyStep b) a d n).length = 8*n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih => simp [payloadTrace,ih,copyStep]; omega

theorem bound (b : Word) (s : Cpu) (q : Request) : (events b s q).length ≤ 200 + 8*q.count := by
  have := wire_bound q.key
  have hv := wire_bound q.value
  simp only [events,List.length_append,varLength0,varLength1,payloadLength]
  simp [startTrace,load0,load1,finishTrace]
  omega

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q w es et pub req src dst stack outEq
  obtain ⟨field,count,srcOff,dstOff⟩ := pub
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  simp only [events,startTrace,load0,load1,finishTrace,body,keyEnd,source,dest,Request.key,Request.value,
    ptr,arg,input,stack,req,src,dst,outEq,field,count,srcOff,dstOff]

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
  · exact ⟨t,run,status,mods,length_eq q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩





end Libp2p.PBBytes.X86_64
