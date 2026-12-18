import Proofs.QuicEmitX86_64Deterministic
import Proofs.QuicEmitX86_64PathStart
import Proofs.QuicEmitX86_64PathResetting
import Proofs.QuicEmitX86_64PathNormal
import Proofs.QuicEmitX86_64PathUnbound
import Proofs.QuicEmitX86_64PathResetCall
import Proofs.QuicEmitX86_64PathResetFull
import Proofs.QuicEmitX86_64PathResetDone
import Proofs.QuicEmitX86_64PathKill
import Proofs.QuicEmitX86_64PathOpenedAlready
import Proofs.QuicEmitX86_64PathOpenCall
import Proofs.QuicEmitX86_64PathOpenFull
import Proofs.QuicEmitX86_64PathHandleCall
import Proofs.QuicEmitX86_64PathTag
import Proofs.QuicEmitX86_64PathWaitWire
import Proofs.QuicEmitX86_64PathReady
import Proofs.QuicEmitX86_64PathEmpty
import Proofs.QuicEmitX86_64PathStalled
import Proofs.QuicEmitX86_64PathRoomCall
import Proofs.QuicEmitX86_64PathRoomFull
import Proofs.QuicEmitX86_64PathWriteCall
import Proofs.QuicEmitX86_64PathTakeCall
import Proofs.QuicEmitX86_64PathAdvance
import Proofs.QuicEmitX86_64PathNoFin
import Proofs.QuicEmitX86_64PathFinSent
import Proofs.QuicEmitX86_64PathCloseCall
import Proofs.QuicEmitX86_64PathCloseFull
import Proofs.QuicEmitX86_64PathCloseDone
import Proofs.QuicEmitX86_64PathBoth
import Proofs.QuicEmitX86_64PathOne
import Proofs.QuicEmitX86_64PathSuccess
import Proofs.QuicEmitX86_64PathBlocked
import Proofs.QuicEmitX86_64PathReturnOk
import Proofs.QuicEmitX86_64PathReturnFull
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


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

theorem verified (entry : Boundary r b s q initial) :
    ∃ t, Run r b s q initial t ∧ Final s q t ∧ Agree (scratch s) (outcome s q initial) t.mem := by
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

end Libp2p.QuicEmit.X86_64
