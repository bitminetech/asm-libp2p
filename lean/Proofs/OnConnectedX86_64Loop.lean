import Proofs.OnConnectedX86_64Memory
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

def seq (d : Val) (t : Cpu) : List (Fin 41) → Cpu
  | [] => t
  | j::js => seq d (effectWith d j t) js

theorem seq_back (t : Cpu) (xs : List (Fin 41)) : seq back t xs = roll t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons j js ih => exact ih _

def pass (b : Word) (s : Cpu) (q : Request) (i : Nat) : List Observation :=
  [⟨b+139,3,none,none⟩,⟨b+142,2,none,none⟩,⟨b+144,5,some (address s.regs.rsi i,1),none⟩,
      ⟨b+149,4,none,some (address (dest (record s.regs.rdi q) q) i,1)⟩,⟨b+153,4,none,none⟩,⟨b+157,2,none,none⟩]

theorem advance (e : Boundary r b s q) (hf : commit q) {i : Nat} (hi : i < 28)
    (cursor : Cursor b s t q i) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (pass b s q i) u ∧ Cursor b s u q (i+1) ∧
      u.mem = Mem.write t.mem (address (dest (record s.regs.rdi q) q) i) (payload q i) ∧
      Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 41) := [31, 32, 33, 34, 35, 36]
  have im := loaded e st
  have val := copyRead e st i hi
  have dst : owned s q (address (dest (record s.regs.rdi q) q) i) := ⟨hf,.inr (.inr (.inr (.inr ⟨i,hi,rfl⟩)))⟩
  have wh := byteStable st dst (payload q i)
  have im2 := loaded e wh
  have ne : BitVec.ofNat 64 i ≠ 28#64 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp [Nat.mod_eq_of_lt (by omega : i < 2^64)] at h
    omega
  obtain ⟨pc,live,kept,sp,src,idx,count,out⟩ := cursor
  have gr := e.frameR i hi
  have gw := e.frameW hf i hi
  have j1 : 159#64 + back = 139#64 := by decide
  have j2 : 157#64 + (2#64 + back) = 139#64 := by decide
  have can := e.c139
  simp [address,word,BitVec.add_assoc] at can pc src idx count out im2 gr gw val
  obtain ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩ := kept
  have all : ∀ d : Val, 159#64 + d = 139#64 → 157#64 + (2#64 + d) = 139#64 →
      Located b t path ∧ trace t path = pass b s q i ∧
      (∀ o ∈ pass b s q i, permits r o) ∧
      Cursor b s (seq d t path) q (i+1) ∧
      (seq d t path).mem = Mem.write t.mem (address (dest (record s.regs.rdi q) q) i) (payload q i) := by
    intro d dj1 dj2
    simp [seq,path,pass,Cursor,word,BitVec.ofNat_add,address,Preserved,Kept,trace,Located,roll,effect,effectWith,load,store,mark,test,plus,combine,shiftLeft,OnStreamClose.X86_64.shiftRight32,OnStreamClose.X86_64.advanced,ShellSize.X86_64.multiplied,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c139,e.c159,e.c165,OnStreamClose.X86_64.aeFlag,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.logic_ne,Slot.X86_64.trunc_double,OnStreamClose.X86_64.twice,logicTest,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 28#64 = 28#64 by decide),
      pc,live,src,idx,count,out,ne,im,im2,val,gr,gw,sp,can,dj1,dj2,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11]
  have run := all back j1 j2
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,cur,mem⟩ := run
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),cur,mem,by rw [mem]; exact wh⟩

end Libp2p.OnConnected.X86_64
