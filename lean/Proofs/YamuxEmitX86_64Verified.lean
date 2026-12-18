import Proofs.YamuxEmitX86_64Deterministic
import Proofs.YamuxEmitX86_64PathStart
import Proofs.YamuxEmitX86_64PathNormal
import Proofs.YamuxEmitX86_64PathResetFull
import Proofs.YamuxEmitX86_64PathResetCall
import Proofs.YamuxEmitX86_64PathResetDone
import Proofs.YamuxEmitX86_64PathReady
import Proofs.YamuxEmitX86_64PathOpenFull
import Proofs.YamuxEmitX86_64PathOpenCall
import Proofs.YamuxEmitX86_64PathAck
import Proofs.YamuxEmitX86_64PathSynOnly
import Proofs.YamuxEmitX86_64PathSmall
import Proofs.YamuxEmitX86_64PathUpdateFull
import Proofs.YamuxEmitX86_64PathUpdateCall
import Proofs.YamuxEmitX86_64PathUpdateDone
import Proofs.YamuxEmitX86_64PathEmpty
import Proofs.YamuxEmitX86_64PathStalled
import Proofs.YamuxEmitX86_64PathDataFull
import Proofs.YamuxEmitX86_64PathTakeCall
import Proofs.YamuxEmitX86_64PathWriteCall
import Proofs.YamuxEmitX86_64PathAdvance
import Proofs.YamuxEmitX86_64PathNoFin
import Proofs.YamuxEmitX86_64PathFinSent
import Proofs.YamuxEmitX86_64PathCloseFull
import Proofs.YamuxEmitX86_64PathCloseCall
import Proofs.YamuxEmitX86_64PathCloseDone
import Proofs.YamuxEmitX86_64PathBoth
import Proofs.YamuxEmitX86_64PathOne
import Proofs.YamuxEmitX86_64PathLeave
namespace Libp2p.YamuxEmit.X86_64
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

theorem verified (entry : Boundary r b s q initial) :
    ∃ t, Run r b s q initial t ∧ Final s q t ∧ Agree (scratch s) (outcome s q initial) t.mem := by
  have plan := schedule q initial (entry.valid _ _ .start).capacity
  have init : Inv b s q initial [] ⟨.entry,initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,used,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  obtain ⟨final,mem⟩ := done
  refine ⟨t,path,final,?_⟩
  simp only [List.nil_append,model,finalMemory,commit,flags,used] at mem
  exact mem

end Libp2p.YamuxEmit.X86_64
