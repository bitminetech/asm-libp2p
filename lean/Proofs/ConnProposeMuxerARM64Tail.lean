import Proofs.ConnProposeMuxerARM64Loop
namespace Libp2p.ConnProposeMuxer.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem stop (e : CallBoundary b s q) (cursor : Cursor b s t q 34)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (copying b (source (arg s) q) (dest (ptr s) q) 34 0 ++ finish b s) u ∧
      Preserved s u ∧ ptr u = 0 ∧ u.mem = t.mem := by
  let path : List (Fin 29) := [19,20,27,28]
  have im := loaded e st
  obtain ⟨pc,live,⟨env,regs⟩,src,idx,count,out⟩ := cursor
  have br := zOf 34#64 34#64
  have lr := regs 30 (by decide)
  simp [ptr,arg,address,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc env src idx count out br lr
  let endTrace := copying b (source (arg s) q) (dest (ptr s) q) 34 0 ++ finish b s
  have all : Located b t path ∧ trace b t path = endTrace ∧
      Preserved s (roll b t path) ∧
      ptr (roll b t path) = 0 ∧ (roll b t path).mem = t.mem := by
    simp [path,endTrace,copying,finish,word,address,Preserved,Kept,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      pc,live,src,idx,count,out,im,lr,env,br] <;> (intro j hj; have g := regs j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 0#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,res⟩ := all
  unfold endTrace at tr
  exact ⟨_,tr ▸ loc.run,res⟩

theorem copy (e : CallBoundary b s q) (hf : fits q)
    (i n : Nat) (h : i+n = 34) (cursor : Cursor b s t q i)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (copying b (source (arg s) q) (dest (ptr s) q) i n ++ finish b s) u ∧
      Preserved s u ∧ ptr u = 0 ∧
      u.mem = emit Memory.write8 (dest (ptr s) q) q i t.mem n ∧ Stable (owned s q) s.mem u.mem := by
  induction n generalizing i t with
  | zero =>
    have last : i = 34 := by omega
    subst i
    obtain ⟨u,run,abi,zero,mem⟩ := stop e cursor st
    exact ⟨u,run,abi,zero,mem,by rw [mem]; exact st⟩
  | succ n ih =>
    obtain ⟨v,one,ready,eq,w⟩ := advance e hf (by omega) cursor st
    obtain ⟨u,rest,abi,zero,mem,stable⟩ := ih (i+1) (by omega) ready w
    rw [eq] at mem
    rw [copying,List.append_assoc]
    exact ⟨u,one.append rest,abi,zero,mem,stable⟩

end Libp2p.ConnProposeMuxer.ARM64
