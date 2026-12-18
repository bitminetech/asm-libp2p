import Models.ShellFlushX86_64WindowsLaunch
import Requirements.ShellMoveX86_64Equal
import Requirements.ShellConnEventX86_64Equal
import Requirements.ShellDropX86_64WindowsEqual
namespace Libp2p.ShellFlush.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


open ShellConnEvent (Request Fits Target)

def eventRights (r : Rights) : ShellConnEvent.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

structure MoveAccess (base : Word) (s : Cpu) (stateExtent : Nat) : Prop where
  imageLoaded : Copy.X86_64.ImageLoaded base s.mem
  codePC : ∀ i : Copy.X86_64.Site, canonical (Copy.X86_64.sitePC base i) = true
  canReturn : canonical (Copy.X86_64.returnAddress s) = true
  returnOutside : ∀ i : Copy.X86_64.Site, Copy.X86_64.returnAddress s ≠ Copy.X86_64.sitePC base i
  descriptorAligned : s.regs.rdi.toNat % 8 = 0
  descriptorFit : s.regs.rdi.toNat + 48 < 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackFit : s.regs.rsp.toNat + 8 < 2^64
  pointersDistinct : s.regs.rsi ≠ s.regs.rdx
  emptySourceSeparate : 0 = 0 → ¬Copy.Within s.regs.rdx.toNat stateExtent s.regs.rsi.toNat
  codeSeparate : ∀ i < Copy.X86_64.image.length,
    ¬Copy.Within s.regs.rdx.toNat stateExtent (base + BitVec.ofNat 64 i).toNat
  stackSeparate : ∀ i < 8,
    ¬Copy.Within s.regs.rdx.toNat stateExtent (s.regs.rsp + BitVec.ofNat 64 i).toNat
  descriptorSeparate : ∀ i < 48,
    ¬Copy.Within s.regs.rdx.toNat stateExtent (s.regs.rdi + BitVec.ofNat 64 i).toNat

structure EventAccess (rights : ShellConnEvent.X86_64.Rights) (base : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : ShellConnEvent.X86_64.ImageLoaded base s.mem
  code : ShellConnEvent.X86_64.CodeRights rights base
  branches : ShellConnEvent.X86_64.Branches base
  upper : base.toNat + ShellConnEvent.X86_64.image.length ≤ 2^64
  query : s.regs.rsi.toNat + 24 ≤ 2^64
  state : s.regs.rdi.toNat + q.extent ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedState : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  readExtent : rights.read s.regs.rdi 8
  readOffset : rights.read (s.regs.rdi + 8) 8
  readCount : rights.read (s.regs.rdi + 16) 8
  readKind : rights.read s.regs.rsi 8
  readHandle : rights.read (s.regs.rsi + 8) 8
  readValue : rights.read (s.regs.rsi + 16) 8
  readReturn : rights.read s.regs.rsp 8
  write : Fits q → ∀ p, Target s.regs.rdi q p → rights.write p 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ ShellConnEvent.X86_64.offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdi q.extent a →
    ¬Region base ShellConnEvent.X86_64.image.length a ∧ ¬Region s.regs.rsi 24 a ∧ ¬Region s.regs.rsp 8 a

structure DropAccess (r : Rights) (b : Word) (s : Cpu) (l : ShellDrop.Lease) (q : Request) : Prop where
  entryBounds : (ShellDrop.X86_64.Windows.entry s).toNat % 8 = 0 ∧ (ShellDrop.X86_64.Windows.entry s).toNat + 32 ≤ 2^64
  listBounds : (ShellDrop.X86_64.Windows.events s).toNat % 8 = 0 ∧ (ShellDrop.X86_64.Windows.events s).toNat + q.extent ≤ 2^64
  errorBounds : (ShellDrop.X86_64.Windows.errorPtr s).toNat % 8 = 0 ∧ (ShellDrop.X86_64.Windows.errorPtr s).toNat + 8 ≤ 2^64
  independent : ∀ p, Region (ShellDrop.X86_64.Windows.entry s) 32 p → ¬Region (ShellDrop.X86_64.Windows.events s) q.extent p
  inputFree : ∀ p, ShellDrop.X86_64.Windows.owned s q p → ¬Region (ShellDrop.X86_64.Windows.errorPtr s) 8 p
  stackFree : ∀ p, ShellDrop.X86_64.Windows.body s p → ¬ShellDrop.X86_64.Windows.changed s q p
  distinct : ∀ a v, ShellDrop.X86_64.Windows.Field s l q a v → ∀ p, Region a 8 p → ¬ShellDrop.X86_64.Windows.body s p
  read : ∀ a v, ShellDrop.X86_64.Windows.Field s l q a v → r.read a 8
  write : Fits q → ∀ a, ShellDrop.X86_64.Windows.Output s q a → r.write a 8
  codeImage : ShellDrop.X86_64.Windows.ImageLoaded b s.mem
  code : ShellDrop.X86_64.Windows.CodeRights r b
  targets : ∀ j ∈ ShellDrop.X86_64.Windows.offsets, canonical (b+word j) = true
  codeExtent : b.toNat + ShellDrop.X86_64.Windows.image.length ≤ 2^64
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ShellDrop.X86_64.Windows.ret s) = true
  externalReturn : ∀ j < ShellDrop.X86_64.Windows.image.length, b + word j ≠ ShellDrop.X86_64.Windows.ret s
  retR : r.read s.regs.rsp 8
  retX : r.execute (ShellDrop.X86_64.Windows.ret s) 1
  apiCode : r.execute (ShellDrop.X86_64.Windows.api b) 6
  apiTarget : canonical (ShellDrop.X86_64.Windows.api b) = true
  apiExtent : (ShellDrop.X86_64.Windows.api b).toNat + 6 ≤ 2^64
  separate : ∀ p, ShellDrop.X86_64.Windows.owned s q p → ¬Region b ShellDrop.X86_64.Windows.image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    ¬Region (ShellDrop.X86_64.Windows.api b) 6 p
  stackExtent : 48 ≤ s.regs.rsp.toNat
  linkW : r.write (ShellDrop.X86_64.Windows.link s) 8
  linkR : r.read (ShellDrop.X86_64.Windows.link s) 8
  shadow : r.write (ShellDrop.X86_64.Windows.frame s) 32 ∧ r.read (ShellDrop.X86_64.Windows.frame s) 32

def Unchanged (s : Cpu) (q : Request) (t : Cpu) :=
  (∀ p, ¬owned s q p → t.mem.read p = s.mem.read p)

/-- Static loader, stack and buffer grants at the three relocated targets.
    Register arguments, descriptor contents and actual calls are established
    by the execution proof. -/
structure Linked (r : Rights) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) : Prop where
  moveAccess : ∀ t, Unchanged s q t → t.regs.rsp = link s →
    ret t = b+193 →
    t.regs.rdi = desc s → t.regs.rsi = desc s → t.regs.rdx = payload s →
    MoveAccess (moveBase b) t (used s)
  moveTarget : canonical (moveBase b) = true
  eventAccess : ∀ t, Unchanged s q t → t.regs.rsp = link s →
    ret t = b+237 →
    t.regs.rdi = events s → t.regs.rsi = desc s →
    ∀ n, n ≤ used s → 64 ≤ q.room → EventAccess (eventRights r) (eventBase b) t (sentEvent q n)
  eventTarget : canonical (eventBase b) = true
  dropAccess : ∀ t, Unchanged s q t → t.regs.rsp = link s →
    ret t = b+279 →
    t.regs.rdi = context s → t.regs.rsi = events s → t.regs.rdx = desc s →
    ∀ n err, n ≤ used s → 64 ≤ q.room → DropAccess r (dropBase b) t l (closedEvent q n err)
  dropTarget : canonical (dropBase b) = true

end Libp2p.ShellFlush.X86_64.Windows
