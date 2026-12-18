import Proofs.YamuxEmitARM64Deterministic
import Proofs.YamuxEmitARM64PathStart
import Proofs.YamuxEmitARM64PathNormal
import Proofs.YamuxEmitARM64PathResetFull
import Proofs.YamuxEmitARM64PathResetCall
import Proofs.YamuxEmitARM64PathResetDone
import Proofs.YamuxEmitARM64PathReady
import Proofs.YamuxEmitARM64PathOpenFull
import Proofs.YamuxEmitARM64PathOpenCall
import Proofs.YamuxEmitARM64PathAck
import Proofs.YamuxEmitARM64PathSynOnly
import Proofs.YamuxEmitARM64PathSmall
import Proofs.YamuxEmitARM64PathUpdateFull
import Proofs.YamuxEmitARM64PathUpdateCall
import Proofs.YamuxEmitARM64PathUpdateDone
import Proofs.YamuxEmitARM64PathEmpty
import Proofs.YamuxEmitARM64PathStalled
import Proofs.YamuxEmitARM64PathDataFull
import Proofs.YamuxEmitARM64PathTakeCall
import Proofs.YamuxEmitARM64PathWriteCall
import Proofs.YamuxEmitARM64PathAdvance
import Proofs.YamuxEmitARM64PathNoFin
import Proofs.YamuxEmitARM64PathFinSent
import Proofs.YamuxEmitARM64PathCloseFull
import Proofs.YamuxEmitARM64PathCloseCall
import Proofs.YamuxEmitARM64PathCloseDone
import Proofs.YamuxEmitARM64PathBoth
import Proofs.YamuxEmitARM64PathOne
import Proofs.YamuxEmitARM64PathLeave
namespace Libp2p.YamuxEmit.ARM64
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
  | ack => exact step_ack entry c
  | synOnly => exact step_synOnly entry c
  | small => exact step_small entry c
  | updateFull => exact step_updateFull entry c
  | updateCall => exact step_updateCall entry c
  | updateDone => exact step_updateDone entry c
  | empty => exact step_empty entry c
  | stalled h xs => exact step_stalled entry c h xs
  | dataFull h xs => exact step_dataFull entry c h xs
  | takeCall h xs => exact step_takeCall entry c h xs
  | writeCall h xs => exact step_writeCall entry c h xs
  | advance h xs => exact step_advance entry c h xs
  | noFin => exact step_noFin entry c
  | finSent => exact step_finSent entry c
  | closeFull => exact step_closeFull entry c
  | closeCall => exact step_closeCall entry c
  | closeDone => exact step_closeDone entry c
  | both => exact step_both entry c
  | one => exact step_one entry c
  | leave => exact step_leave entry c

theorem verified (entry : Boundary b s q initial) :
    ∃ t, Run b s q initial t ∧ Final s q t ∧ Agree (scratch s) (outcome s q initial) t.mem := by
  have plan := schedule q initial (entry.valid _ _ .start).capacity
  have init : Inv b s q initial [] ⟨.entry,initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,used,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  obtain ⟨final,mem⟩ := done
  refine ⟨t,path,final,?_⟩
  simp only [List.nil_append,model,finalMemory,commit,flags,used] at mem
  exact mem

end Libp2p.YamuxEmit.ARM64
