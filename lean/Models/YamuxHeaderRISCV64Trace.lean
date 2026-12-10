import Models.YamuxHeaderRISCV64Call

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Arguments where
  kind : Address
  flags : Address
  streamId : Address
  length : Address
  header : Address

def Arguments.inputAddresses (args : Arguments) : List Address :=
  [args.kind, args.flags, args.streamId, args.length]

def Arguments.inputs (args : Arguments) : List Region :=
  args.inputAddresses.map (fun address => ⟨address, 8⟩)

def Arguments.output (args : Arguments) : Region := ⟨args.header, 12⟩

inductive Access where
  | read (address : Address) (bytes : Nat)
  | write (address : Address) (bytes : Nat)

structure Observation where
  fetch : Address
  data : Option Access

/-- Each decoded scalar contributes its effective memory footprint using the
    caller's public pointers. Only byte stores and 8-byte loads occur here. -/
def Observation.ofSite (base : Address) (args : Arguments) (site : Site) : Observation :=
  ⟨base + BitVec.ofNat 64 site.offset, match site.scalar with
    | .LOAD (_, .Regidx source, _, _, _) =>
      ((args.inputAddresses)[source.toNat - 10]?).map (fun address => .read address 8)
    | .STORE (offset, _, .Regidx _, _) => some (.write (args.header + BitVec.ofNat 64 offset.toNat) 1)
    | _ => none⟩

def callTrace (base : Address) (args : Arguments) : List Observation :=
  sites.map (Observation.ofSite base args)

def addressRegister (s : Machine) : BitVec 5 → Option Address
  | 10 => s.regs.get? .x10
  | 11 => s.regs.get? .x11
  | 12 => s.regs.get? .x12
  | 13 => s.regs.get? .x13
  | 14 => s.regs.get? .x14
  | _ => none

/-- Data accesses are read from the registers of the state at retirement. -/
def observeSite (base : Address) (s : Machine) (site : Site) : Observation :=
  ⟨base + BitVec.ofNat 64 site.offset, match site.scalar with
    | .LOAD (offset, .Regidx source, _, _, _) =>
      (addressRegister s source).map (fun address => .read (address + offset.signExtend 64) 8)
    | .STORE (offset, _, .Regidx dest, _) =>
      (addressRegister s dest).map (fun address => .write (address + offset.signExtend 64) 1)
    | _ => none⟩

inductive ObservedReplay (base : Address) : Machine → List Site → List Observation → Machine → Prop
  | done (s : Machine) : ObservedReplay base s [] [] s
  | next {s t u : Machine} {site : Site} {tail : List Site} {trace : List Observation}
      (step : Replay base s [site] t)
      (rest : ObservedReplay base t tail trace u) :
      ObservedReplay base s (site :: tail) (observeSite base s site :: trace) u

end Libp2p.YamuxHeader.RISCV64
