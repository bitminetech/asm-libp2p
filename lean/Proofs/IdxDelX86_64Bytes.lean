import Proofs.IdxDelX86_64Init
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem byteValue (m : Mem) (p : Word) :
    Value.trunc .d (Value.zext .b (m.readSize .b p)) = (m.read p).setWidth 64 := by
  rw [show m.readSize .b p = (m.read p).setWidth 64 by simp [Mem.readSize,Mem.readN,Size.bytes]]
  apply BitVec.eq_of_toNat_eq
  simp [Value.zext,Value.uval,Value.trunc,Size.mask,BitVec.toNat_and]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have := (m.read p).isLt
  omega

theorem startReduce (e : Boundary r b s q) {x : Entry} {h j p acc : Word}
    (inv : Mixing s q h j x p acc 0 t b)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (reduceTrace b) u ∧ Reducing s q h j x acc 0 64 u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,addr,count,accum⟩ := inv
  have im := loaded e st
  have targetOk : canonical (b+66#64) = true := e.branch 66 (by decide)
  let xs : List (Fin 64) := [7, 8, 16, 17]
  have check : Located b t xs ∧ trace t xs = reduceTrace b ∧
      Reducing s q h j x acc 0 64 (roll t xs) b ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,addr,count,accum,Mixing,Reducing,Hash.mix,Hash.prime,byteTrace,reduceTrace,(show word 0 = 0#64 by rfl),targetOk,byteValue,(show Value.trunc .d 64#64 = word 64 by decide)]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [reduceTrace,permits]
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

def firstTrace (b p : Word) : List Observation :=
  (byteTrace b p).take 6

def lastTrace (b : Word) : List Observation :=
  (byteTrace b 0).drop 6

def Multiplied (s : Cpu) (q : Request) (h j p acc : Word) (n : Nat) (t : Cpu) (b : Word) :=
  Frame (b+58) s q h j t ∧ t.regs.r9 = p ∧ t.regs.r10 = word (n+1) ∧ t.regs.rax = acc

theorem multiplyByte (e : Boundary r b s q) {x : Entry} {h j p acc : Word}
    {v : UInt8} {n : Nat} (hn : n < 32)
    (data : t.mem.read p = v.toBitVec)
    (grantR : r.read p 1)
    (inv : Mixing s q h j x p acc (n+1) t b)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (firstTrace b p) u ∧ Multiplied s q h j p (Hash.mix acc v) n u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,addr,count,accum⟩ := inv
  have im := loaded e st

  have nz : word (n+1) ≠ 0#64 := fun h =>
    Nat.succ_ne_zero n ((word_eq (i:=n+1) (j:=0) (by omega) (by decide)).mp h)
  let xs : List (Fin 64) := [7, 8, 9, 10, 11, 12]
  have check : Located b t xs ∧ trace t xs = firstTrace b p ∧
      Multiplied s q h j p (Hash.mix acc v) n (roll t xs) b ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,addr,count,accum,Multiplied,byteValue,data,nz,firstTrace,byteTrace,Hash.mix,Hash.prime]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [firstTrace,byteTrace,permits]
    exact grantR
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

private theorem delta_aux (s : Cpu) (d a c f : Val) (h : 2#64 + d = -32#64) :
    effectWith d a c f 15 s = s.setRipChecked (s.rip - 32#64) := by
  simp only [effectWith,fin15,BitVec.add_assoc,h,BitVec.sub_eq_add_neg]

theorem delta_step (s : Cpu) :
    effect 15 s = s.setRipChecked (s.rip - 32#64) :=
  delta_aux s (-34#64) (-38#64) (-29#64) (-51#64) (by decide +kernel)

theorem delta_back (b : Val) : b + 64#64 - 32#64 = b + 32#64 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show 64#64 + -32#64 = 32#64 by decide +kernel]

def tickTrace (b : Word) : List Observation := [⟨b+58,3,none,none⟩, ⟨b+61,3,none,none⟩]
def returnTrace (b : Word) : List Observation := [⟨b+64,2,none,none⟩]

def Counted (s : Cpu) (q : Request) (h j p acc : Word) (n : Nat) (t : Cpu) (b : Word) :=
  Frame (b+64) s q h j t ∧ t.regs.r9 = p ∧ t.regs.r10 = word n ∧ t.regs.rax = acc


theorem tick (e : Boundary r b s q) {h j p acc : Word} {n : Nat}
    (inv : Multiplied s q h j p acc n t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (tickTrace b) u ∧ Counted s q h j (p+1) acc n u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,addr,count,accum⟩ := inv
  have im := loaded e st
  have sub : word (n+1) - 1#64 = word n := by rw [word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let xs : List (Fin 64) := [13, 14]
  have check : Located b t xs ∧ trace t xs = tickTrace b ∧
      Counted s q h j (p+1) acc n (roll t xs) b ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,addr,count,accum,tickTrace,Counted,sub]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [tickTrace,permits]
  have doneSeg := loc.run e.code grant
  rw [tr] at doneSeg
  exact ⟨_,doneSeg,ready⟩

theorem oneStep (e : Boundary r b s q) (i : Fin 64) (pc : t.rip = b + BitVec.ofNat 64 offsets[i.val]!)
    (live : t.ms = none) (im : ImageLoaded b t.mem)
    (exit : i.val = 63 → canonical (ret t) = true)
    (perm : permits r (observationAt t i.val)) :
    Segment r b t [observationAt t i.val] (effect i t) := by
  have loc : Located b t [i] := ⟨pc,live,im,exit,trivial⟩
  exact loc.run e.code (by simpa [trace] using perm)

theorem goBack (e : Boundary r b s q) (x : Entry) {h j p acc : Word} {n : Nat}
    (inv : Counted s q h j p acc n t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (returnTrace b) u ∧ Mixing s q h j x p acc n u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,addr,count,accum⟩ := inv
  have im := loaded e st
  have targetOk : canonical (b+32#64) = true := e.branch 32 (by decide)
  have path := oneStep e (t:=t) 15 (by simpa [offsets] using pc) live im (by simp)
    (by simp [observationAt,permits])
  rw [delta_step,pc] at path
  simp [delta_back] at path
  simp only [Cpu.setRipChecked,targetOk,ite_true] at path
  have obs : [observationAt t 15] = returnTrace b := by
    simp [returnTrace,observationAt,pc]
  rw [obs] at path
  exact ⟨_,path,⟨⟨rfl,live,kept,idx,key,table,stack,hole,cur⟩,addr,count,accum⟩,rfl⟩

theorem advanceByte (e : Boundary r b s q) (x : Entry) {h j p acc : Word} {n : Nat}
    (inv : Multiplied s q h j p acc n t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (lastTrace b) u ∧ Mixing s q h j x (p+1) acc n u b ∧ u.mem = t.mem := by
  obtain ⟨w,l,a,f⟩ := tick e inv st
  obtain ⟨u,k,d,g⟩ := goBack e x a (by rwa [f])
  exact ⟨u,l.append k,d,g.trans f⟩

theorem mixByte (e : Boundary r b s q) {x : Entry} {h j p acc : Word}
    {v : UInt8} {n : Nat} (hn : n < 32)
    (data : t.mem.read p = v.toBitVec)
    (grantR : r.read p 1)
    (inv : Mixing s q h j x p acc (n+1) t b)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (byteTrace b p) u ∧ Mixing s q h j x (p+1) (Hash.mix acc v) n u b ∧ u.mem = t.mem := by
  obtain ⟨v1,run1,inv1,m1⟩ := multiplyByte e hn data grantR inv st
  obtain ⟨u,run2,inv2,m2⟩ := advanceByte e x inv1 (by rwa [m1])
  exact ⟨u,run1.append run2,inv2,m2.trans m1⟩

end Libp2p.IdxDel.X86_64
