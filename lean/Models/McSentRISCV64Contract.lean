import Models.McSentRISCV64
import Reference.McSent
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.McSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

structure CallData where
  entry : Address
  query : Address
  output : Address
  peer : Address
  config : Address
  word : Address

def CallData.slot (d : CallData) : Address := counterPtr d.entry d.peer
def CallData.amount (d : CallData) : Address := bitShift d.peer
def CallData.sends (d : CallData) : Prop := allowed d.word d.peer d.config
instance (d : CallData) : Decidable d.sends := inferInstanceAs (Decidable (allowed _ _ _))
def CallData.result (d : CallData) : Address := McSent.result d.word d.peer d.config

def CallData.reference (d : CallData) (physical : Address → Address) (s : Machine) : Machine :=
  let changed := if d.sends then patchWord s (physical d.slot) (update d.word d.peer d.config) else s
  patchWord changed (physical d.output) d.result

def path (d : CallData) : List (Fin 25) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13] ++
  (if d.config.toNat < 3 then [] else [14]) ++ [15,16] ++
  (if d.sends then [17,18,19,20,21] else []) ++ [22,23,24]

def projected (base : Address) (d : CallData) (i : Fin 25) : Observation :=
  let address := sitePC base i
  ⟨address, granulesAt address (siteAt i).encoding,
    match i.val with
    | 1 => some (false, d.query + 8, 8)
    | 2 => some (false, d.query, 8)
    | 9 => some (false, d.slot, 8)
    | 20 => some (true, d.slot, 8)
    | 22 => some (true, d.output, 8)
    | _ => none⟩

def callTrace (base : Address) (d : CallData) : List Observation :=
  (path d).map (projected base d)

end Libp2p.McSent.RISCV64
