import Proofs.YamuxEmitRISCV64PathStart
import Proofs.YamuxEmitRISCV64PathNormal
import Proofs.YamuxEmitRISCV64PathResetFull
import Proofs.YamuxEmitRISCV64PathResetCall
import Proofs.YamuxEmitRISCV64PathResetDone
import Proofs.YamuxEmitRISCV64PathReady
import Proofs.YamuxEmitRISCV64PathOpenFull
import Proofs.YamuxEmitRISCV64PathOpenCall
import Proofs.YamuxEmitRISCV64PathAck
import Proofs.YamuxEmitRISCV64PathSynOnly
import Proofs.YamuxEmitRISCV64PathSmall
import Proofs.YamuxEmitRISCV64PathUpdateFull
import Proofs.YamuxEmitRISCV64PathUpdateCall
import Proofs.YamuxEmitRISCV64PathUpdateDone
import Proofs.YamuxEmitRISCV64PathEmpty
import Proofs.YamuxEmitRISCV64PathStalled
import Proofs.YamuxEmitRISCV64PathDataFull
import Proofs.YamuxEmitRISCV64PathTakeCall
import Proofs.YamuxEmitRISCV64PathWriteCall
import Proofs.YamuxEmitRISCV64PathAdvance
import Proofs.YamuxEmitRISCV64PathNoFin
import Proofs.YamuxEmitRISCV64PathFinSent
import Proofs.YamuxEmitRISCV64PathCloseFull
import Proofs.YamuxEmitRISCV64PathCloseCall
import Proofs.YamuxEmitRISCV64PathCloseDone
import Proofs.YamuxEmitRISCV64PathBoth
import Proofs.YamuxEmitRISCV64PathOne
import Proofs.YamuxEmitRISCV64PathLeave
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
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


open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem steps (entry : Boundary c p s) (e : Edge) : Progress c p s e := by
  obtain ⟨op,g⟩ := e
  cases op with
  | start => exact step_start entry g
  | normal => exact step_normal entry g
  | resetFull => exact step_resetFull entry g
  | resetCall => exact step_resetCall entry g
  | resetDone => exact step_resetDone entry g
  | ready => exact step_ready entry g
  | openFull => exact step_openFull entry g
  | openCall => exact step_openCall entry g
  | ack => exact step_ack entry g
  | synOnly => exact step_synOnly entry g
  | small => exact step_small entry g
  | updateFull => exact step_updateFull entry g
  | updateCall => exact step_updateCall entry g
  | updateDone => exact step_updateDone entry g
  | empty => exact step_empty entry g
  | stalled h xs => exact step_stalled entry g h xs
  | dataFull h xs => exact step_dataFull entry g h xs
  | takeCall h xs => exact step_takeCall entry g h xs
  | writeCall h xs => exact step_writeCall entry g h xs
  | advance h xs => exact step_advance entry g h xs
  | noFin => exact step_noFin entry g
  | finSent => exact step_finSent entry g
  | closeFull => exact step_closeFull entry g
  | closeCall => exact step_closeCall entry g
  | closeDone => exact step_closeDone entry g
  | both => exact step_both entry g
  | one => exact step_one entry g
  | leave => exact step_leave entry g

theorem verified (entry : Boundary c p s) :
    ∃ t, Run c p s t ∧ Final c p s t ∧ Agree p c.scratch (outcome c p s) t := by
  have plan := schedule c.q c.initial (entry.valid _ _ .start).capacity
  have init : Inv c p s [] ⟨.entry,c.initial⟩ s := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,path,last,flags,used,done⟩ := compose plan.1 (fun e _ => steps entry e) .start init
  obtain ⟨final,mem⟩ := done
  refine ⟨t,path,final,?_⟩
  simp only [List.nil_append,model,finalMemory,commit,flags,used] at mem
  exact mem

end Libp2p.YamuxEmit.RISCV64
