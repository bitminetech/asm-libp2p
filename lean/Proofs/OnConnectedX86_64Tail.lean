import Proofs.OnConnectedX86_64Loop
namespace Libp2p.OnConnected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem stop (e : Boundary r b s q) (cursor : Cursor b s t q 28)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (copying b s.regs.rsi (dest (record s.regs.rdi q) q) 28 0 ++ finish b s) u ∧
      Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  let path : List (Fin 41) := [31,32,39,40]
  have im := loaded e st
  obtain ⟨pc,live,kept,sp,src,idx,count,out⟩ := cursor
  have can := e.c165
  have retEq : t.mem.readSize .q s.regs.rsp = ret s :=
    st.read (fun _ h o => (e.separate _ o).2.1 h)
  have cr := e.canonicalRet
  simp [address,word,BitVec.add_assoc,ret] at can pc src idx count out retEq cr
  obtain ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩ := kept
  let endTrace := copying b s.regs.rsi (dest (record s.regs.rdi q) q) 28 0 ++ finish b s
  have all : Located b t path ∧ trace t path = endTrace ∧
      (∀ o ∈ endTrace, permits r o) ∧ Preserved s (roll t path) ∧
      (roll t path).regs.rax = 0 ∧ (roll t path).mem = t.mem := by
    simp [path,endTrace,copying,finish,word,address,Preserved,Kept,trace,Located,roll,effect,effectWith,load,store,mark,test,plus,combine,shiftLeft,OnStreamClose.X86_64.shiftRight32,OnStreamClose.X86_64.advanced,ShellSize.X86_64.multiplied,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c139,e.c159,e.c165,OnStreamClose.X86_64.aeFlag,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.logic_ne,Slot.X86_64.trunc_double,OnStreamClose.X86_64.twice,logicTest,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 28#64 = 28#64 by decide),
      pc,live,src,idx,count,out,im,retEq,cr,sp,can,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11]
  obtain ⟨loc,tr,ok,res⟩ := all
  unfold endTrace at tr
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),res⟩

theorem copy (e : Boundary r b s q) (hf : commit q)
    (i n : Nat) (h : i+n = 28) (cursor : Cursor b s t q i)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (copying b s.regs.rsi (dest (record s.regs.rdi q) q) i n ++ finish b s) u ∧
      Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = emit Mem.write (dest (record s.regs.rdi q) q) q i t.mem n ∧ Stable (owned s q) s.mem u.mem := by
  induction n generalizing i t with
  | zero =>
    have last : i = 28 := by omega
    subst i
    obtain ⟨u,run,abi,zero,mem⟩ := stop e cursor st
    exact ⟨u,run,abi,zero,mem,by rw [mem]; exact st⟩
  | succ n ih =>
    obtain ⟨v,one,ready,eq,w⟩ := advance e hf (by omega) cursor st
    obtain ⟨u,rest,abi,zero,mem,stable⟩ := ih (i+1) (by omega) ready w
    rw [eq] at mem
    rw [copying,List.append_assoc]
    exact ⟨u,one.append rest,abi,zero,mem,stable⟩

end Libp2p.OnConnected.X86_64
