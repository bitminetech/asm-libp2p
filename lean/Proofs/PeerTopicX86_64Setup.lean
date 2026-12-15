import Proofs.PeerTopicX86_64Loop
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.PeerTopic.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem short (e : Boundary r b s q) (hf : ¬fits q) :
    ∃ u, Segment r b s (events b s q) u ∧ Preserved s u ∧ u.regs.rax = 1 ∧ u.mem = s.mem := by
  obtain ⟨sz,off,cnt,len,hd,flag⟩ := e.fields
  have test : (word (room q)).toNat < (word (size q)).toNat :=
    Classical.byContradiction (mt (enough e.valid).mp hf)
  have masked : (word q.n + 47#64) &&& 18446744073709551608#64 = word (size q) := mask e.valid
  let xs : List (Fin 37) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 35, 36]
  have check : Located b s xs ∧ trace s xs = events b s q ∧
      Preserved s (roll s xs) ∧ (roll s xs).regs.rax = 1 ∧ (roll s xs).mem = s.mem := by
    simp [ret,read,write,BitVec.add_assoc,tail] at sz off cnt len
    simp [word] at test
    have ca := e.canonicalRet
    unfold ret at ca
    have can : canonical (b+122#64) = true := e.c122
    simp [Inv,Preserved,xs,events,pre,hf,header,Kept,trace,Located,roll,effect,effectWith,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 19#64 = 19#64 by decide),
      e.entry,e.live,e.codeImage,e.c99,e.c119,e.c122,e.readReturn,masked,roomEq e.valid,test,destination,counted,sz,off,cnt,len,ca,can,(show word 0 = 0#64 by rfl)]
  obtain ⟨loc,tr,out⟩ := check
  have allowed : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [events,hf,pre,permits]
    exact ⟨e.name,e.offset,e.count,e.extent,e.readReturn⟩
  exact ⟨_,tr ▸ loc.run e.code allowed,out⟩

theorem ready (e : Boundary r b s q) (hf : fits q) :
    ∃ u, Segment r b s (pre b s q) u ∧ Inv b s q 0 u ∧ u.mem = header write s.regs.rdi q s.mem := by
  obtain ⟨sz,off,cnt,len,hd,flag⟩ := e.fields
  have test : ¬(word (room q)).toNat < (word (size q)).toNat :=
    (enough e.valid).mpr hf
  have masked : (word q.n + 47#64) &&& 18446744073709551608#64 = word (size q) := mask e.valid
  let xs : List (Fin 37) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  have st0 := initial s q
  have st1 := storeStable hf st0 (x:=s.regs.rdi+16) (by simp [headerWords]) (word (q.count+size q))
  have im1 := loaded e st1
  have st2 := storeStable hf st1 (x:=(dest s.regs.rdi q)) (by simp [headerWords]) (word (size q))
  have im2 := loaded e st2
  have st3 := storeStable hf st2 (x:=(dest s.regs.rdi q)+8) (by simp [headerWords]) (19)
  have im3 := loaded e st3
  have st4 := storeStable hf st3 (x:=(dest s.regs.rdi q)+16) (by simp [headerWords]) (q.handle)
  have im4 := loaded e st4
  have st5 := storeStable hf st4 (x:=(dest s.regs.rdi q)+24) (by simp [headerWords]) (q.subscribed)
  have im5 := loaded e st5
  have st6 := storeStable hf st5 (x:=tail s.regs.rdi q) (by simp [headerWords]) (0)
  have im6 := loaded e st6
  have st7 := storeStable hf st6 (x:=(dest s.regs.rdi q)+32) (by simp [headerWords]) (word q.n)
  have im7 := loaded e st7
  have revDest : word q.offset + word q.count + s.regs.rdi = dest s.regs.rdi q :=
    (BitVec.add_comm ..).trans (destination _ _)
  have last : word (size q) + 18446744073709551608#64 = word (size q) - 8#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  have check : Located b s xs ∧ trace s xs = pre b s q ∧
      Inv b s q 0 (roll s xs) ∧ (roll s xs).mem = header write s.regs.rdi q s.mem := by
    simp [ret,read,write,BitVec.add_assoc,tail] at sz off cnt len hd flag im1 im2 im3 im4 im5 im6 im7
    simp [word] at test
    have test2 := Nat.not_lt.mpr test
    have ca := e.canonicalRet
    unfold ret at ca
    have can : canonical (b+122#64) = true := e.c122
    simp [Inv,Preserved,xs,events,pre,hf,header,Kept,trace,Located,roll,effect,effectWith,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 19#64 = 19#64 by decide),
      e.entry,e.live,e.codeImage,e.c99,e.c119,e.c122,e.readReturn,masked,roomEq e.valid,test,destination,counted,sz,off,cnt,len,hd,flag,im1,im2,im3,im4,im5,im6,im7,ca,can,revDest,test2,last,tail,(show word 0 = 0#64 by rfl)]
  obtain ⟨loc,tr,out⟩ := check
  have allowed : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [events,hf,pre,permits]
    exact ⟨e.name,e.offset,e.count,e.extent,e.handle,e.flag,e.countW hf,e.sizeW hf,e.kindW hf,e.handleW hf,e.flagW hf,e.padW hf,e.lengthW hf⟩
  exact ⟨_,tr ▸ loc.run e.code allowed,out⟩

end Libp2p.PeerTopic.X86_64
