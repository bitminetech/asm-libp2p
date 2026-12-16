import Proofs.ConnNewX86_64Reads
namespace Libp2p.ConnNew.X86_64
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
open StreamQueue.X86_64 (weaken self)

theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩


def Args (s t : Cpu) (q : Request) :=
  ptr t = ptr s ∧ arg t = arg s ∧ t.regs.rax = slot q

def resume (b : Word) (q : Request) :=
  if slot q = 0 then b+267 else if quic q = 0 then b+99 else b+183

theorem selectSlot (e : Boundary r b s q) (d : Live s t (b+64)) (mem : t.mem = checked b s q) :
    ∃ u, Part r b s q (selectPath q) t u ∧ Live s u (resume b q) ∧ u.mem = checked b s q ∧ (slot q ≠ 0 → Args s u q) := by
  have regs := d.regs
  unfold Kept at regs
  have st := slotRest e.valid b s
  have im := loaded e (allChanges st)
  have value := checkedValue b s q
  have x := keep0 e st
  have y := keep8 e st
  have z := keep16 e st
  have g0 := (e.stack 0 (by decide)).1
  have g8 := (e.stack 8 (by decide)).1
  have g16 := (e.stack 16 (by decide)).1
  have gr := e.resultRights.1
  have f := readArg e st 0 (by decide)
  simp [word,e.fields.flags] at f
  have g := e.flagsR
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im value x y z g0 g8 g16 gr f g
  have c267 : canonical (b+267#64) = true := e.c267
  have c183 : canonical (b+183#64) = true := e.c183
  let path := selectPath q
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (resume b q) ∧ (roll t path).mem = checked b s q ∧ (slot q ≠ 0 → Args s (roll t path) q) := by
    by_cases nz : slot q = 0#64 <;> by_cases qu : quic q = 0#64 <;> simp [path,selectPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      show q.flags &&& 1024#64 = quic q from rfl,im,value,x,y,z,g0,g8,g16,gr,f,g,resume,Args,nz,qu,c267,c183,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (selectPath q) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ConnNew.X86_64
