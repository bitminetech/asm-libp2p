import Models.ShellFlushARM64WindowsLaunch
import Requirements.ShellMoveARM64Equal
import Requirements.ShellConnEventARM64Equal
import Requirements.ShellDropARM64WindowsEqual
namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


open ShellConnEvent (Request Fits Target)

structure MoveAccess (base : Word) (s : State) (stateExtent : Nat) : Prop where
  image : Copy.ARM64.ImageLoaded base s.mem
  descriptorAlignment : (s.readReg64 .x0).toNat % 8 = 0
  descriptorFit : (s.readReg64 .x0).toNat + 48 < 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  distinct : s.readReg64 .x1 ≠ s.readReg64 .x2
  emptySeparate : 0 = 0 →
    ¬Copy.Within (s.readReg64 .x2).toNat stateExtent (s.readReg64 .x1).toNat
  descriptorRead : Copy.ARM64.readableDescriptor s
  buffers : Copy.ARM64.BufferRights base s 0 stateExtent
  returnOutside : ∀ site : Copy.ARM64.Site, s.readReg64 .lr ≠ Copy.ARM64.sitePC base site

structure EventAccess (base : Word) (s : State) (q : Request) : Prop where
  code : ShellConnEvent.ARM64.HasImage base s.mem
  codeExtent : base.toNat + 88 ≤ 2^64
  readExtent : s.mem.canRead (s.readReg64 .x0) 8 = true
  readOffset : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  readCount : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true
  readKind : s.mem.canRead (s.readReg64 .x1) 8 = true
  readHandle : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true
  readValue : s.mem.canRead (s.readReg64 .x1 + 16) 8 = true
  write : Fits q → ∀ p, Target (s.readReg64 .x0) q p → s.mem.canWrite p 8 = true
  stateSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  stateAlignment : (s.readReg64 .x0).toNat % 8 = 0
  queryExtent : (s.readReg64 .x1).toNat + 24 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  queryAlignment : (s.readReg64 .x1).toNat % 8 = 0
  separate : ∀ a, ShellConnEvent.ARM64.Contains (s.readReg64 .x0) q.extent a →
    ¬ShellConnEvent.ARM64.Contains base 88 a ∧ ¬ShellConnEvent.ARM64.Contains (s.readReg64 .x1) 24 a ∧ ¬ShellConnEvent.ARM64.Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 22, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

structure DropAccess (b : Word) (s : State) (l : ShellDrop.Lease) (q : Request) : Prop where
  entryBounds : (ShellDrop.ARM64.Windows.entry s).toNat % 8 = 0 ∧ (ShellDrop.ARM64.Windows.entry s).toNat + 32 ≤ 2^64
  listBounds : (ShellDrop.ARM64.Windows.events s).toNat % 8 = 0 ∧ (ShellDrop.ARM64.Windows.events s).toNat + q.extent ≤ 2^64
  errorBounds : (ShellDrop.ARM64.Windows.errorPtr s).toNat % 8 = 0 ∧ (ShellDrop.ARM64.Windows.errorPtr s).toNat + 8 ≤ 2^64
  independent : ∀ p, Contains (ShellDrop.ARM64.Windows.entry s) 32 p → ¬Contains (ShellDrop.ARM64.Windows.events s) q.extent p
  inputFree : ∀ p, ShellDrop.ARM64.Windows.owned s q p → ¬Contains (ShellDrop.ARM64.Windows.errorPtr s) 8 p
  stackFree : ∀ p, ShellDrop.ARM64.Windows.body s p → ¬ShellDrop.ARM64.Windows.changed s q p
  distinct : ∀ a v, ShellDrop.ARM64.Windows.Field s l q a v → ∀ p, Contains a 8 p → ¬ShellDrop.ARM64.Windows.body s p
  read : ∀ a v, ShellDrop.ARM64.Windows.Field s l q a v → s.mem.canRead a 8 = true
  write : Fits q → ∀ a, ShellDrop.ARM64.Windows.Output s q a → s.mem.canWrite a 8 = true
  code : ShellDrop.ARM64.Windows.HasImage b s.mem
  codeExtent : b.toNat + 128 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 32, s.readReg64 .lr ≠ b+word (4*j.val)
  apiCode : s.mem.canExec (ShellDrop.ARM64.Windows.api b) 12 = true
  apiAligned : (ShellDrop.ARM64.Windows.api b).toNat % 4 = 0
  apiExtent : (ShellDrop.ARM64.Windows.api b).toNat + 12 ≤ 2^64
  separate : ∀ p, ShellDrop.ARM64.Windows.owned s q p → ¬Contains b 128 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (ShellDrop.ARM64.Windows.api b) 12 p
  stackExtent : 16 ≤ s.sp.toNat
  stack : ∀ j, j+8 ≤ 16 → s.mem.canRead (ShellDrop.ARM64.Windows.frame s+word j) 8 = true ∧
    s.mem.canWrite (ShellDrop.ARM64.Windows.frame s+word j) 8 = true

def Unchanged (s : State) (q : Request) (t : State) :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true) ∧
  (∀ a n, t.mem.canWrite a n = s.mem.canWrite a n) ∧
  (∀ p, ¬owned s q p → t.mem.cells p = s.mem.cells p)

/-- Static loader, stack and buffer grants at the three relocated targets.
    Register arguments, descriptor contents and actual calls are established
    by the execution proof. -/
structure Linked (b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) : Prop where
  moveAccess : ∀ t, Unchanged s q t → t.sp = frame s →
    t.readReg64 .lr = b+196 →
    t.readReg64 .x0 = desc s → t.readReg64 .x1 = desc s → t.readReg64 (.gpr 2) = payload s →
    MoveAccess (moveBase b) t (used s)
  eventAccess : ∀ t, Unchanged s q t → t.sp = frame s →
    t.readReg64 .lr = b+232 →
    t.readReg64 .x0 = events s → t.readReg64 .x1 = desc s →
    ∀ n, n ≤ used s → 64 ≤ q.room → EventAccess (eventBase b) t (sentEvent q n)
  dropAccess : ∀ t, Unchanged s q t → t.sp = frame s →
    t.readReg64 .lr = b+272 →
    t.readReg64 .x0 = context s → t.readReg64 .x1 = events s → t.readReg64 (.gpr 2) = desc s →
    ∀ n err, n ≤ used s → 64 ≤ q.room → DropAccess (dropBase b) t l (closedEvent q n err)

end Libp2p.ShellFlush.ARM64.Windows
