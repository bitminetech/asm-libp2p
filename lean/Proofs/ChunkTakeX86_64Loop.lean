import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Copy

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem endCopy (e : Boundary r b s q) {x y : Word} (h : Held s t q (b+50) x y 0)
    (st : Stable (working s q) s.mem t.mem) :
    ∃ u, Segment r b t (book b) u ∧ Held s u q (b+73) x y 0 ∧ u.mem = t.mem := by
  obtain ⟨ip,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,pt,ar,ck,sent,amount,src,destPtr,val⟩ := h
  have im := loaded e (widen st workOwned)
  have can : canonical (b+73#64) = true := e.c73
  simp [slot,chunk] at sp ck
  let path : List (Fin 44) := [15, 16]
  have all : Located b t path ∧ trace t path = book b ∧
      (∀ o ∈ book b, permits r o) ∧
      Held s (roll t path) q (b+73) x y 0 ∧ (roll t path).mem = t.mem := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
      book,Held,im,ip,live,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,sp,pt,ar,ck,sent,amount,src,destPtr,val,can]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem loop (e : Boundary r b s q) {x y : Word} {n : Nat}
    (h : Held s t q (b+50) x y (word n)) (st : Stable (working s q) s.mem t.mem)
    (fit : n < 2^64)
    (src : ∀ j < n, stateBytes s q (x+word j) ∧ r.read (x+word j) 1)
    (dst : ∀ j < n, transport s q (y+word j) ∧ r.write (y+word j) 1) :
    ∃ u z w, Segment r b t (payloadTrace (copyStep b) x y n ++ book b) u ∧
      Held s u q (b+73) z w 0 ∧ u.mem = copy s.mem.read Mem.write x y t.mem n := by
  induction n generalizing t x y with
  | zero =>
    obtain ⟨u,sg,hu,mu⟩ := endCopy e h st
    exact ⟨u,x,y,sg,hu,mu⟩
  | succ n ih =>
    have nz : word (n+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word,HeapFree.word,Nat.mod_eq_of_lt fit] at this
    have rs := src 0 (by omega)
    have ws := dst 0 (by omega)
    simp [word,HeapFree.word] at rs ws
    obtain ⟨u,step,next,mem⟩ := one e h st nz rs.1 ws.1 rs.2 ws.2 rfl
    rw [show word (n+1)-1 = word n by
      simp [word,HeapFree.word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]] at next
    have st' : Stable (working s q) s.mem u.mem := by rw [mem]; exact byteStable st (.inr ws.1) _
    have add (p : Word) (j : Nat) : p+1+word j = p+word (1+j) := by
      simp [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨v,z,w,run,held,endMem⟩ := ih next st' (by omega)
      (fun j hj => by rw [add]; exact src _ (by omega))
      (fun j hj => by rw [add]; exact dst _ (by omega))
    rw [payloadTrace,List.append_assoc]
    exact ⟨v,z,w,step.append run,held,by rw [endMem,mem,copy]⟩

end Libp2p.ChunkTake.X86_64
