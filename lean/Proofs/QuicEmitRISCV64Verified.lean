import Proofs.QuicEmitRISCV64PathStart
import Proofs.QuicEmitRISCV64PathResetting
import Proofs.QuicEmitRISCV64PathNormal
import Proofs.QuicEmitRISCV64PathUnbound
import Proofs.QuicEmitRISCV64PathResetCall
import Proofs.QuicEmitRISCV64PathResetFull
import Proofs.QuicEmitRISCV64PathResetDone
import Proofs.QuicEmitRISCV64PathKill
import Proofs.QuicEmitRISCV64PathOpenedAlready
import Proofs.QuicEmitRISCV64PathOpenCall
import Proofs.QuicEmitRISCV64PathOpenFull
import Proofs.QuicEmitRISCV64PathHandleCall
import Proofs.QuicEmitRISCV64PathTag
import Proofs.QuicEmitRISCV64PathWaitWire
import Proofs.QuicEmitRISCV64PathReady
import Proofs.QuicEmitRISCV64PathEmpty
import Proofs.QuicEmitRISCV64PathStalled
import Proofs.QuicEmitRISCV64PathRoomCall
import Proofs.QuicEmitRISCV64PathRoomFull
import Proofs.QuicEmitRISCV64PathWriteCall
import Proofs.QuicEmitRISCV64PathTakeCall
import Proofs.QuicEmitRISCV64PathAdvance
import Proofs.QuicEmitRISCV64PathNoFin
import Proofs.QuicEmitRISCV64PathFinSent
import Proofs.QuicEmitRISCV64PathCloseCall
import Proofs.QuicEmitRISCV64PathCloseFull
import Proofs.QuicEmitRISCV64PathCloseDone
import Proofs.QuicEmitRISCV64PathBoth
import Proofs.QuicEmitRISCV64PathOne
import Proofs.QuicEmitRISCV64PathSuccess
import Proofs.QuicEmitRISCV64PathBlocked
import Proofs.QuicEmitRISCV64PathReturnOk
import Proofs.QuicEmitRISCV64PathReturnFull
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}


theorem steps (entry : Boundary c p s) (e : Edge) : Progress c p s e := by
  obtain ⟨op,g⟩ := e
  cases op with
  | start => exact step_start entry g
  | resetting => exact step_resetting entry g
  | normal => exact step_normal entry g
  | unbound => exact step_unbound entry g
  | resetCall => exact step_resetCall entry g
  | resetFull => exact step_resetFull entry g
  | resetDone => exact step_resetDone entry g
  | kill => exact step_kill entry g
  | openedAlready => exact step_openedAlready entry g
  | openCall => exact step_openCall entry g
  | openFull => exact step_openFull entry g
  | handleCall => exact step_handleCall entry g
  | tag => exact step_tag entry g
  | waitWire => exact step_waitWire entry g
  | ready => exact step_ready entry g
  | empty => exact step_empty entry g
  | stalled h xs => exact step_stalled entry g h xs
  | roomCall h xs => exact step_roomCall entry g h xs
  | roomFull h xs => exact step_roomFull entry g h xs
  | writeCall h xs => exact step_writeCall entry g h xs
  | takeCall h xs => exact step_takeCall entry g h xs
  | advance h xs => exact step_advance entry g h xs
  | noFin => exact step_noFin entry g
  | finSent => exact step_finSent entry g
  | closeCall => exact step_closeCall entry g
  | closeFull => exact step_closeFull entry g
  | closeDone => exact step_closeDone entry g
  | both => exact step_both entry g
  | one => exact step_one entry g
  | success => exact step_success entry g
  | blocked => exact step_blocked entry g
  | returnOk => exact step_returnOk entry g
  | returnFull => exact step_returnFull entry g

theorem verified (entry : Boundary c p s) :
    ∃ t, Run c p s t ∧ Final c p s t ∧ Agree p c.scratch (outcome c p s) t := by
  have plan := schedule c.q c.initial (entry.valid _ _ .start).valid
  have init : Inv c p s [] ⟨.entry,c.initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  rcases done with ⟨zero,last0⟩ | ⟨one,last1⟩
  · obtain ⟨final,mem⟩ := last0
    refine ⟨t,path,final,?_⟩
    change Agree p c.scratch (commit (writer p c.buffers) c.state c.actions c.q s (reference c.q c.initial)) t
    simp only [commit,zero,← flags,Call.buffers]
    simpa only [List.nil_append,model,memory,staged,stop,blocked,commit,Call.buffers,flags] using mem
  · obtain ⟨final,mem⟩ := last1
    refine ⟨t,path,final,?_⟩
    change Agree p c.scratch (commit (writer p c.buffers) c.state c.actions c.q s (reference c.q c.initial)) t
    simp only [commit,one,← flags,Call.buffers]
    simpa only [List.nil_append,model,memory,staged,stop,blocked,commit,Call.buffers,flags] using mem

end Libp2p.QuicEmit.RISCV64
