import Proofs.MplexEmitARM64Deterministic
import Proofs.MplexEmitARM64PathStart
import Proofs.MplexEmitARM64PathNormal
import Proofs.MplexEmitARM64PathResetFull
import Proofs.MplexEmitARM64PathResetCall
import Proofs.MplexEmitARM64PathResetDone
import Proofs.MplexEmitARM64PathReady
import Proofs.MplexEmitARM64PathOpenFull
import Proofs.MplexEmitARM64PathOpenCall
import Proofs.MplexEmitARM64PathOpenDone
import Proofs.MplexEmitARM64PathEmpty
import Proofs.MplexEmitARM64PathDataFull
import Proofs.MplexEmitARM64PathWriteCall
import Proofs.MplexEmitARM64PathPublish
import Proofs.MplexEmitARM64PathTakeCall
import Proofs.MplexEmitARM64PathAdvance
import Proofs.MplexEmitARM64PathNoFin
import Proofs.MplexEmitARM64PathFinSent
import Proofs.MplexEmitARM64PathCloseFull
import Proofs.MplexEmitARM64PathCloseCall
import Proofs.MplexEmitARM64PathCloseDone
import Proofs.MplexEmitARM64PathBoth
import Proofs.MplexEmitARM64PathOne
import Proofs.MplexEmitARM64PathRemote
import Proofs.MplexEmitARM64PathLeave
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem steps (entry : Boundary b s q initial) (e : Edge) : Progress b s q initial e := by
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

theorem verified (entry : Boundary b s q initial) :
    ∃ t, Run b s q initial t ∧ Final s q t ∧ Agree (scratch s) (outcome s q initial) t.mem := by
  have plan := schedule q initial (entry.valid _ _ .start).transport (entry.valid _ _ .start).capacity
  have init : Inv b s q initial [] ⟨.entry,initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,used,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  obtain ⟨final,mem⟩ := done
  refine ⟨t,path,final,?_⟩
  simp only [List.nil_append,model,finalMemory,commit,flags,used] at mem
  exact mem

end Libp2p.MplexEmit.ARM64
