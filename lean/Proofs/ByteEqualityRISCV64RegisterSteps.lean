import Proofs.ByteEqualityRISCV64Scalar
import Proofs.ByteEqualityRISCV64Retire

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM (put read_put)
open Libp2p.Copy.RISCV64 (GPR Word executeScalar)

theorem readStaged (r : GPR) {base : Address} {i : Index} {s : Machine} {v : Word}
    (known : r.get s = some v) : (rX_bits (.Regidx r.index)).run (staged base i s) =
      .ok v (staged base i s) :=
  r.read ((r.getNext s _).trans known)

theorem CodeAt.ofRetired {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    {base : Address} {i : Index} {s t : Machine} (code : CodeAt mapping base i s)
    (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t) :
    Fetched base i s t :=
  ⟨code.pc, fetch_site code.image code.baseEven code.compressed (siteMember i)
    code.pc code.word code.lower code.higher,
    decoded_with_extensions s code.compressed code.landing (siteMember i), retired⟩

theorem branchFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    {base : Address} {i target : Index} {s : Machine} (code : CodeAt mapping base i s)
    {left right : GPR} {disp : BitVec 13} {pred : Word → Word → Prop} {x y : Word}
    [Decidable (pred x y)]
    (which : Branch i disp (.Regidx left.index) (.Regidx right.index) target pred)
    (readLeft : left.get s = some x) (readRight : right.get s = some y)
    (even : Sail.BitVec.access (sitePC base target) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s)) :
    Fetched base i s (if pred x y then
      put (put (staged base i s) .nextPC (sitePC base target)) .PC (sitePC base target)
      else put (staged base i s) .PC (sequentialTarget base i)) :=
  code.ofRetired (retireBranch which code.pc (readStaged left readLeft) (readStaged right readRight)
    even compressed)

theorem branchZeroFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    {base : Address} {i target : Index} {s : Machine} (code : CodeAt mapping base i s)
    {left : GPR} {disp : BitVec 13} {pred : Word → Word → Prop} {x : Word}
    [Decidable (pred x 0)]
    (which : Branch i disp (.Regidx left.index) (.Regidx 0) target pred)
    (readLeft : left.get s = some x)
    (even : Sail.BitVec.access (sitePC base target) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s)) :
    Fetched base i s (if pred x 0 then
      put (put (staged base i s) .nextPC (sitePC base target)) .PC (sitePC base target)
      else put (staged base i s) .PC (sequentialTarget base i)) :=
  code.ofRetired (retireBranch which code.pc (readStaged left readLeft) rfl even compressed)

theorem jumpFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    {base : Address} {i j : Index} {s : Machine} (code : CodeAt mapping base i s) (which : JumpBack i j)
    (even : Sail.BitVec.access (sitePC base j) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s)) :
    Fetched base i s (put (put (staged base i s) .nextPC (sitePC base j)) .PC (sitePC base j)) :=
  code.ofRetired (retireJumpBack which code.pc even compressed)

theorem returnFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    {base target : Address} {i : Index} {s : Machine} (code : CodeAt mapping base i s) (which : Return i)
    (link : s.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (staged base i s) = .ok false (staged base i s)) :
    Fetched base i s (put (put (staged base i s) .nextPC target) .PC target) :=
  code.ofRetired (retireReturn which code.pc link even compressed landing)

theorem CodeAt.writeGPR {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) (dst : GPR) (v : Word)
    (effect : (executeScalar (siteAt i).scalar).run (staged base i s) =
      .ok (.Retire_Success ()) (dst.set (staged base i s) v)) :
    Fetched base i s (put (dst.set (staged base i s) v) .PC (sequentialTarget base i)) := by
  apply fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher effect
  rw [dst.setNextPC]
  exact read_put _ .nextPC _

theorem binaryFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) {left right dst : GPR}
    {op : Word → Word → Word} {x y : Word}
    (which : Binary i (.Regidx left.index) (.Regidx right.index) (.Regidx dst.index) op)
    (readLeft : left.get s = some x) (readRight : right.get s = some y) :
    Fetched base i s (put (dst.set (staged base i s) (op x y)) .PC (sequentialTarget base i)) :=
  code.writeGPR dst _ (binaryEffect which (readStaged left readLeft) (readStaged right readRight) (dst.write _ _))

theorem immediateFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) {src dst : GPR} {op : Word → Word} {v : Word}
    (which : Immediate i (.Regidx src.index) (.Regidx dst.index) op) (read : src.get s = some v) :
    Fetched base i s (put (dst.set (staged base i s) (op v)) .PC (sequentialTarget base i)) :=
  code.writeGPR dst _ (immediateEffect which (readStaged src read) (dst.write _ _))

theorem literalFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) {dst : GPR} {op : Word → Word}
    (which : Immediate i (.Regidx 0) (.Regidx dst.index) op) :
    Fetched base i s (put (dst.set (staged base i s) (op 0)) .PC (sequentialTarget base i)) :=
  code.writeGPR dst _ (immediateEffect which rfl (dst.write _ _))

theorem resultFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address}
    {s : Machine} {x : Word} (code : CodeAt mapping base 25 s) (known : GPR.mode.get s = some x) :
    Fetched base 25 s (linearState base 25 .mode (if x = 0 then 1 else 0) s) :=
  code.writeGPR .mode _ (resultEffect (readStaged .mode known) (GPR.mode.write _ _))

end Libp2p.ByteEquality.RISCV64
