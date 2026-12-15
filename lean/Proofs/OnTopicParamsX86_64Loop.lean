import Proofs.OnTopicParamsX86_64One
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.OnTopicParams.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem copyAll (e : Boundary r b s q) {i j n : Nat}
    (hi : i < q.entries.length) (length : j + n = 55)
    (inv : Copy (if j = 55 then b+96 else b+75) s q i j t)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (copies b s.regs.rsi (record s.regs.rdi q i) j n) u ∧
      Frame (b+96) s u (word i) ∧
      u.mem = fill q write (record s.regs.rdi q i+16) j t.mem n ∧
      Stable (owned s q) s.mem u.mem := by
  induction n generalizing t j with
  | zero =>
    have last : j = 55 := by omega
    rw [if_pos last] at inv
    exact ⟨t,.stop t,inv.1,rfl,st⟩
  | succ n ih =>
    have hj : j < 55 := by omega
    rw [if_neg (by omega)] at inv
    obtain ⟨u,step,next,mem⟩ := one e hi hj inv st
    have st' : Stable (owned s q) s.mem u.mem := by
      rw [mem]
      exact payloadStable hi hj st
    obtain ⟨v,steps,post,final,stable⟩ := ih (by omega) next st'
    rw [copies,fill,← mem]
    exact ⟨v,step.append steps,post,final,stable⟩

theorem mark (e : Boundary r b s q) {i : Nat} (hi : i < q.entries.length)
    (cur : Cursor (b+52) s q i t) :
    ∃ u, Segment r b t (markTrace b (record s.regs.rdi q i)) u ∧ Copy (b+75) s q i 0 u ∧ u.mem = header write (record s.regs.rdi q i) s.mem := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,dest,_,mem⟩ := cur
  obtain ⟨h0,h1,_⟩ := available (s := s) hi
  have grant0 := e.writes _ h0
  have grant1 := e.writes _ h1
  have st1 := storeStable (initial s q) h0 1
  have im := loaded e (initial s q)
  have im1 := loaded e st1
  have im2 := loaded e (markedStable (s := s) hi)
  have zero : displacement 0 = 0#64 := rfl
  let xs : List (Fin 35) := [15, 16, 17, 18, 19, 20]
  have check : Located b t xs ∧ trace t xs = markTrace b (record s.regs.rdi q i) ∧
      Copy (b+75) s q i 0 (roll t xs) ∧ (roll t xs).mem = header write (record s.regs.rdi q i) s.mem := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack dest mem grant0 grant1 im im1 im2 zero
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,dest,mem,grant0,grant1,im,im1,im2,zero,markTrace,header]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [markTrace,permits]
    exact ⟨e.writes _ h0,e.writes _ h1⟩
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

theorem finish (e : Boundary r b s q) {value : Word} (fr : Frame (b+96) s t value)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (finishTrace b s.regs.rdx s.regs.rsp) u ∧ Preserved s u ∧ u.regs.rax = status q ∧ u.mem = write t.mem s.regs.rdx value ∧ Footprint s u q := by
  obtain ⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩ := fr
  have stable := outStable st value
  have im := loaded e st
  have im1 := loaded e stable
  have link := returnWord e stable
  have canon := e.scan.canonicalRet
  have foot := stable
  let xs : List (Fin 35) := [26, 27, 28]
  have check : Located b t xs ∧ trace t xs = finishTrace b s.regs.rdx s.regs.rsp ∧
      Preserved s (roll t xs) ∧ (roll t xs).regs.rax = status q ∧ (roll t xs).mem = write t.mem s.regs.rdx value ∧ Footprint s (roll t xs) q := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack im im1 foot link canon
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,im,im1,foot,link,canon,finishTrace,Preserved,status,Footprint]
    exact stable
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [finishTrace,permits]
    exact ⟨e.scan.write,e.scan.readReturn⟩
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩


end Libp2p.OnTopicParams.X86_64
