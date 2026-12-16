import Proofs.OnStreamWriteX86_64Select
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem selectActive (e : Boundary r b s q) (d : Live s t (b+32))
    (mem : t.mem = checked b s q) (nz : selected q ≠ 0) (openFlag : inactive q = 0#64) : Selection r b s t q := by
  have st := restStack (checkedStable e) q
  have im := loaded e (allChanges st)
  have value := checkedValue e
  have read40 := (e.stack 40 (by decide)).1
  have done : canonical (b+154#64) = true := e.c154
  have regs := d.regs
  unfold Kept at regs
  simp [read,word] at value read40
  have nw : BitVec.ofNat 64 (selected q) ≠ 0#64 := wordNZ e.valid nz
  have x := keep0 e st
  have y := keep8 e st
  have g0 := (e.stack 0 (by decide)).1
  have g8 := (e.stack 8 (by decide)).1
  have f := flagWord e nz
  have g := e.flagsR nz
  have sw : word (selected q) + ptr s = ptr s + word (selected q) := BitVec.add_comm _ _
  have sw' (n : Word) : word (selected q) + (ptr s+n) = ptr s + (word (selected q)+n) :=
    by rw [← BitVec.add_assoc,sw,BitVec.add_assoc]
  simp [word,read,ptr,arg,BitVec.add_assoc] at x y f g g0 g8 sw sw'
  have a : Active q := ⟨nz,openFlag⟩
  have hh := (eventAt e (scratchWrites (checkedStable e)) 16 (by decide)).trans e.fields.1.1
  obtain ⟨v,w,h⟩ := fresh e a
  have gg := e.pendingR a
  have im2 := loaded e (allChanges (restStack (markedStable e) q))
  have w48 := (e.stack 48 (by decide)).2
  have ho := e.handleR
  have co := e.countR
  have lo := e.limitR
  have reject : canonical (b+126#64) = true := e.c126
  simp [marked,word,read,write,ptr,arg,BitVec.add_assoc] at hh v w h gg im2 w48 ho co lo
  let path : List (Fin 37) := [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  have which : selectPath q = path := by simp [selectPath,path,nz,openFlag]
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (resume b q) ∧ (roll t path).mem = afterSelect b s q ∧ SelectArgs s (roll t path) q := by
    by_cases high : (limit q).toNat < (total q).toNat <;>
    simp [path,live_iff,SelectArgs,resume,afterSelect,Active,marked,d.pc,d.running,d.sp,mem,ptr,arg,word,
      show flags q &&& 40#64 = inactive q from rfl,im,value,read40,done,regs,nw,x,y,g0,g8,f,g,sw,sw',nz,v,w,h,gg,im2,w48,ho,co,lo,hh,reject,openFlag,above,show pending q + count q = total q from rfl,high,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals simp only [BitVec.lt_def,BitVec.le_def]; omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  rw [which]
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.OnStreamWrite.X86_64
