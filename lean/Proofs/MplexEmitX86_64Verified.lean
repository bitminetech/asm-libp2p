import Proofs.MplexEmitX86_64Deterministic
import Proofs.MplexEmitX86_64PathStart
import Proofs.MplexEmitX86_64PathNormal
import Proofs.MplexEmitX86_64PathResetFull
import Proofs.MplexEmitX86_64PathResetCall
import Proofs.MplexEmitX86_64PathResetDone
import Proofs.MplexEmitX86_64PathReady
import Proofs.MplexEmitX86_64PathOpenFull
import Proofs.MplexEmitX86_64PathOpenCall
import Proofs.MplexEmitX86_64PathOpenDone
import Proofs.MplexEmitX86_64PathEmpty
import Proofs.MplexEmitX86_64PathDataFull
import Proofs.MplexEmitX86_64PathWriteCall
import Proofs.MplexEmitX86_64PathPublish
import Proofs.MplexEmitX86_64PathTakeCall
import Proofs.MplexEmitX86_64PathAdvance
import Proofs.MplexEmitX86_64PathNoFin
import Proofs.MplexEmitX86_64PathFinSent
import Proofs.MplexEmitX86_64PathCloseFull
import Proofs.MplexEmitX86_64PathCloseCall
import Proofs.MplexEmitX86_64PathCloseDone
import Proofs.MplexEmitX86_64PathBoth
import Proofs.MplexEmitX86_64PathOne
import Proofs.MplexEmitX86_64PathRemote
import Proofs.MplexEmitX86_64PathLeave
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem steps (entry : Boundary r b s q initial) (e : Edge) : Progress r b s q initial e := by
  obtain ⟨op,c⟩ := e
  cases op with
  | start => exact step_start entry c
  | normal => exact step_normal entry c
  | resetFull => exact step_resetFull entry c
  | resetCall => exact step_resetCall entry c
  | resetDone => exact step_resetDone entry c
  | ready => exact step_ready entry c
  | openFull => exact step_openFull entry c
  | openCall => exact step_openCall entry c
  | openDone => exact step_openDone entry c
  | empty => exact step_empty entry c
  | dataFull h xs => exact step_dataFull entry c h xs
  | writeCall h xs => exact step_writeCall entry c h xs
  | publish h xs => exact step_publish entry c h xs
  | takeCall h xs => exact step_takeCall entry c h xs
  | advance h xs => exact step_advance entry c h xs
  | noFin => exact step_noFin entry c
  | finSent => exact step_finSent entry c
  | closeFull => exact step_closeFull entry c
  | closeCall => exact step_closeCall entry c
  | closeDone => exact step_closeDone entry c
  | both => exact step_both entry c
  | one => exact step_one entry c
  | remote => exact step_remote entry c
  | leave => exact step_leave entry c

theorem verified (entry : Boundary r b s q initial) :
    ∃ t, Run r b s q initial t ∧ Final s q t ∧ Agree (scratch s) (outcome s q initial) t.mem := by
  have plan := schedule q initial (entry.valid _ _ .start).transport (entry.valid _ _ .start).capacity
  have init : Inv b s q initial [] ⟨.entry,initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,used,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  obtain ⟨final,mem⟩ := done
  refine ⟨t,path,final,?_⟩
  simp only [List.nil_append,model,finalMemory,commit,flags,used] at mem
  exact mem

end Libp2p.MplexEmit.X86_64
