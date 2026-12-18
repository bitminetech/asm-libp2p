import Proofs.QuicEmitARM64Deterministic
import Proofs.QuicEmitARM64PathStart
import Proofs.QuicEmitARM64PathResetting
import Proofs.QuicEmitARM64PathNormal
import Proofs.QuicEmitARM64PathUnbound
import Proofs.QuicEmitARM64PathResetCall
import Proofs.QuicEmitARM64PathResetFull
import Proofs.QuicEmitARM64PathResetDone
import Proofs.QuicEmitARM64PathKill
import Proofs.QuicEmitARM64PathOpenedAlready
import Proofs.QuicEmitARM64PathOpenCall
import Proofs.QuicEmitARM64PathOpenFull
import Proofs.QuicEmitARM64PathHandleCall
import Proofs.QuicEmitARM64PathTag
import Proofs.QuicEmitARM64PathWaitWire
import Proofs.QuicEmitARM64PathReady
import Proofs.QuicEmitARM64PathEmpty
import Proofs.QuicEmitARM64PathStalled
import Proofs.QuicEmitARM64PathRoomCall
import Proofs.QuicEmitARM64PathRoomFull
import Proofs.QuicEmitARM64PathWriteCall
import Proofs.QuicEmitARM64PathTakeCall
import Proofs.QuicEmitARM64PathAdvance
import Proofs.QuicEmitARM64PathNoFin
import Proofs.QuicEmitARM64PathFinSent
import Proofs.QuicEmitARM64PathCloseCall
import Proofs.QuicEmitARM64PathCloseFull
import Proofs.QuicEmitARM64PathCloseDone
import Proofs.QuicEmitARM64PathBoth
import Proofs.QuicEmitARM64PathOne
import Proofs.QuicEmitARM64PathSuccess
import Proofs.QuicEmitARM64PathBlocked
import Proofs.QuicEmitARM64PathReturnOk
import Proofs.QuicEmitARM64PathReturnFull
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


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
  | resetting => exact step_resetting entry c
  | normal => exact step_normal entry c
  | unbound => exact step_unbound entry c
  | resetCall => exact step_resetCall entry c
  | resetFull => exact step_resetFull entry c
  | resetDone => exact step_resetDone entry c
  | kill => exact step_kill entry c
  | openedAlready => exact step_openedAlready entry c
  | openCall => exact step_openCall entry c
  | openFull => exact step_openFull entry c
  | handleCall => exact step_handleCall entry c
  | tag => exact step_tag entry c
  | waitWire => exact step_waitWire entry c
  | ready => exact step_ready entry c
  | empty => exact step_empty entry c
  | stalled h xs => exact step_stalled entry c h xs
  | roomCall h xs => exact step_roomCall entry c h xs
  | roomFull h xs => exact step_roomFull entry c h xs
  | writeCall h xs => exact step_writeCall entry c h xs
  | takeCall h xs => exact step_takeCall entry c h xs
  | advance h xs => exact step_advance entry c h xs
  | noFin => exact step_noFin entry c
  | finSent => exact step_finSent entry c
  | closeCall => exact step_closeCall entry c
  | closeFull => exact step_closeFull entry c
  | closeDone => exact step_closeDone entry c
  | both => exact step_both entry c
  | one => exact step_one entry c
  | success => exact step_success entry c
  | blocked => exact step_blocked entry c
  | returnOk => exact step_returnOk entry c
  | returnFull => exact step_returnFull entry c

theorem verified (entry : Boundary b s q initial) :
    ∃ t, Run b s q initial t ∧ Final s q t ∧ Agree (scratch s) (outcome s q initial) t.mem := by
  have plan := schedule q initial (entry.valid _ _ .start).valid
  have init : Inv b s q initial [] ⟨.entry,initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  rcases done with ⟨zero,last0⟩ | ⟨one,last1⟩
  · obtain ⟨final,mem⟩ := last0
    refine ⟨t,path,final,?_⟩
    change Agree (scratch s) (commit (writer (buffers s)) (ptr s) (dst s) q s.mem (reference q initial)) t.mem
    simp only [commit,zero,← flags,buffers]
    simpa only [List.nil_append,model,memory,staged,stop,blocked,commit,buffers,flags] using mem
  · obtain ⟨final,mem⟩ := last1
    refine ⟨t,path,final,?_⟩
    change Agree (scratch s) (commit (writer (buffers s)) (ptr s) (dst s) q s.mem (reference q initial)) t.mem
    simp only [commit,one,← flags,buffers]
    simpa only [List.nil_append,model,memory,staged,stop,blocked,commit,buffers,flags] using mem

end Libp2p.QuicEmit.ARM64
