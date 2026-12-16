import Models.GSSendPruneX86_64Run
import Proofs.GSSendPruneX86_64Init
namespace Libp2p.GSSendPrune.X86_64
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

open GSRpc (Encoding steps zeroShift)
def Counting (s t : Cpu) (pc x y : Word) (m : Mem) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rdx = x ∧ t.regs.rcx = y ∧ t.mem = m

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s q) t ∧ Counting s t (b+31) (count q) ((count q)+1) (spills s) := by
  have order : q.topic + (s.regs.rdi + 16#64) = s.regs.rdi + (q.topic + 16#64) := by rw [←BitVec.add_assoc, BitVec.add_comm q.topic, BitVec.add_assoc]
  have first := initialTopic e
  have length := initialCount e
  have h := (e.request 48 (by decide) (by decide)).1
  have g5 := e.topicRead
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have one := changed (unchanged s.mem (localBytes s)) (slot s) s.regs.rdi
    (fun _ z => stackRange (j:=8) (by decide) (by rw [slotEq] at z;exact z))
  have im0 := loaded e (widen one (fun _ z => .inl z))
  have g0 := (e.stack _ (.inr (.inl rfl))).2
  have g1 := (e.stack _ (.inr (.inr rfl))).2
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot] at length g5 im im0 first g0 g1 h
  let path : List (Fin 94) := [0, 1, 2, 3, 4, 5, 6, 7]
  have all : Located b s path ∧ trace s path = initial b s q ∧
      (∀ o ∈ initial b s q, permits r o) ∧
      Counting s (roll s path) (b+31) (count q) ((count q)+1) (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      e.codeImage,e.entry,e.live,Kept,initial,Counting,order,length,g5,im,im0,first,g0,g1,h]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerTick (e : Boundary r b s q) {x acc : Word} {mem0 : Mem}
    (h : Counting s t (b+31) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (innerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+44 else b+31) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  have can := e.c31
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk pt ar z d mem im regs can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [8, 9, 10, 11]
  have all : Located b t path ∧ trace t path = innerRound b ∧
      (∀ o ∈ innerRound b, permits r o) ∧
      Counting s (roll t path) (if x >>> 7 = 0 then b+44 else b+31) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      innerRound,Counting,ip,live,stk,pt,ar,z,d,mem,im,can,nonzero,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
    all_goals split <;> simp_all
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerLoop (e : Boundary r b s q) {x acc : Word} {mem0 : Mem} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+31) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (steps (innerRound b) (innerRound b) xs.length) u ∧
      Counting s u (b+44) 0 (acc+word xs.length) mem0 := by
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

theorem backoffTick (e : Boundary r b s q) {x acc : Word} {mem0 : Mem}
    (h : Counting s t (b+52) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (backoffRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+65 else b+52) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  have can := e.c52
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk pt ar z d mem im regs can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [14, 15, 16, 17]
  have all : Located b t path ∧ trace t path = backoffRound b ∧
      (∀ o ∈ backoffRound b, permits r o) ∧
      Counting s (roll t path) (if x >>> 7 = 0 then b+65 else b+52) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      backoffRound,Counting,ip,live,stk,pt,ar,z,d,mem,im,can,nonzero,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
    all_goals split <;> simp_all
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem backoffLoop (e : Boundary r b s q) {x acc : Word} {mem0 : Mem} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+52) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (steps (backoffRound b) (backoffRound b) xs.length) u ∧
      Counting s u (b+65) 0 (acc+word xs.length) mem0 := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,sg,d⟩ := backoffTick e h st
    rw [if_pos ((zeroShift w).mpr small),(zeroShift w).mpr small] at d
    exact ⟨u,sg,d⟩
  | more w large enc ih =>
    obtain ⟨u,sg,d⟩ := backoffTick e h st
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
    (h : Counting s t (b+76) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (outerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+89 else b+76) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  have can := e.c76
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk pt ar z d mem im regs can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [21, 22, 23, 24]
  have all : Located b t path ∧ trace t path = outerRound b ∧
      (∀ o ∈ outerRound b, permits r o) ∧
      Counting s (roll t path) (if x >>> 7 = 0 then b+89 else b+76) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      outerRound,Counting,ip,live,stk,pt,ar,z,d,mem,im,can,nonzero,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
    all_goals split <;> simp_all
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem outerLoop (e : Boundary r b s q) {x acc : Word} {mem0 : Mem} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+76) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment r b t (steps (outerRound b) (outerRound b) xs.length) u ∧
      Counting s u (b+89) 0 (acc+word xs.length) mem0 := by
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

end Libp2p.GSSendPrune.X86_64
