import Proofs.GSRpcX86_64Init
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem nonzero (a : Val) (af : Bool) (f : Flags) :
    Cc.eval .ne (Flags.logic .q a af f) = decide (a ≠ 0#64) := by
  change (! Cc.eval .e (Flags.logic .q a af f)) = _
  rw [HeapFree.X86_64.zeroTest]
  simp

theorem innerTick (e : Boundary r b s q) {x acc : Word} {mem0 : Mem}
    (h : Counting s t (b+24) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (innerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+37 else b+24) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  have can := e.c24
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk pt ar z d mem im regs can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [6, 7, 8, 9]
  have all : Located b t path ∧ trace t path = innerRound b ∧
      (∀ o ∈ innerRound b, permits r o) ∧
      Counting s (roll t path) (if x >>> 7 = 0 then b+37 else b+24) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      innerRound,Counting,ip,live,stk,pt,ar,z,d,mem,im,can,nonzero,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
    all_goals split <;> simp_all
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerLoop (e : Boundary r b s q) {x acc : Word} {mem0 : Mem} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+24) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (steps (innerRound b) (innerRound b) xs.length) u ∧
      Counting s u (b+37) 0 (acc+word xs.length) mem0 := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,sg,d⟩ := innerTick e h st
    rw [if_pos ((zeroShift w).mpr small),(zeroShift w).mpr small] at d
    exact ⟨u,sg,d⟩
  | more w large enc ih =>
    obtain ⟨u,sg,d⟩ := innerTick e h st
    rw [if_neg (mt (zeroShift w).mp large)] at d
    obtain ⟨v,path,hv⟩ := ih d
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      rename_i tail
      cases tail with
      | nil => contradiction
      | cons => exact sg.append path
    · rename_i tail
      rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

theorem outerTick (e : Boundary r b s q) {x acc : Word} {mem0 : Mem}
    (h : Counting s t (b+44) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (outerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+57 else b+44) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  have can := e.c44
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk pt ar z d mem im regs can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [12, 13, 14, 15]
  have all : Located b t path ∧ trace t path = outerRound b ∧
      (∀ o ∈ outerRound b, permits r o) ∧
      Counting s (roll t path) (if x >>> 7 = 0 then b+57 else b+44) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      outerRound,Counting,ip,live,stk,pt,ar,z,d,mem,im,can,nonzero,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
    all_goals split <;> simp_all
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem outerLoop (e : Boundary r b s q) {x acc : Word} {mem0 : Mem} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+44) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (steps (outerRound b) (outerRound b) xs.length) u ∧
      Counting s u (b+57) 0 (acc+word xs.length) mem0 := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,sg,d⟩ := outerTick e h st
    rw [if_pos ((zeroShift w).mpr small),(zeroShift w).mpr small] at d
    exact ⟨u,sg,d⟩
  | more w large enc ih =>
    obtain ⟨u,sg,d⟩ := outerTick e h st
    rw [if_neg (mt (zeroShift w).mp large)] at d
    obtain ⟨v,path,hv⟩ := ih d
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      rename_i tail
      cases tail with
      | nil => contradiction
      | cons => exact sg.append path
    · rename_i tail
      rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

end Libp2p.GSRpc.X86_64
