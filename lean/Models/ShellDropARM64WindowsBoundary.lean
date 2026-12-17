import Models.ShellDropARM64WindowsRun
namespace Libp2p.ShellDrop.ARM64.Windows
open ShellConnEvent
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running



def entry (s : State) := s.readReg64 .x0
def events (s : State) := s.readReg64 .x1
def errorPtr (s : State) := s.readReg64 (.gpr 2)
def api (b : Word) := b+218568
def resume (b : Word) := b+108
def frame (s : State) := s.sp-16
def body (s : State) (p : Word) := Contains (frame s) 16 p

inductive Field (s : State) (l : Lease) (q : Request) : Word → Word → Prop
  | extent : Field s l q (events s) (word q.extent)
  | offset : Field s l q (events s+8) (word q.offset)
  | count : Field s l q (events s+16) (word q.count)
  | handle : Field s l q (entry s+8) q.handle
  | error : Field s l q (errorPtr s) q.value
  | socket : Field s l q (entry s) l.socket

inductive Output (s : State) (q : Request) : Word → Prop
  | w0 : Output s q (events s+16)
  | w1 : Output s q (dest (events s) q)
  | w2 : Output s q (dest (events s) q+8)
  | w3 : Output s q (dest (events s) q+16)
  | w4 : Output s q (dest (events s) q+24)
  | w5 : Output s q (entry s)
  | w6 : Output s q (entry s+16)
  | w7 : Output s q (entry s+24)

def changed (s : State) (q : Request) (p : Word) := Fits q ∧ ∃ a, Output s q a ∧ Contains a 8 p
def owned (s : State) (q : Request) (p : Word) := body s p ∨ changed s q p

structure Boundary (b : Word) (s : State) (l : Lease) (q : Request) : Prop where
  valid : Valid q
  closed : q.kind = 6
  sole : Eligible l
  entryBounds : (entry s).toNat % 8 = 0 ∧ (entry s).toNat + 32 ≤ 2^64
  listBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  errorBounds : (errorPtr s).toNat % 8 = 0 ∧ (errorPtr s).toNat + 8 ≤ 2^64
  independent : ∀ p, Contains (entry s) 32 p → ¬Contains (events s) q.extent p
  inputFree : ∀ p, owned s q p → ¬Contains (errorPtr s) 8 p
  stackFree : ∀ p, body s p → ¬changed s q p
  distinct : ∀ a v, Field s l q a v → ∀ p, Contains a 8 p → ¬body s p
  fields : ∀ a v, Field s l q a v → s.mem.read64 a = v
  read : ∀ a v, Field s l q a v → s.mem.canRead a 8 = true
  write : Fits q → ∀ a, Output s q a → s.mem.canWrite a 8 = true
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 128 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 32, s.readReg64 .lr ≠ b+word (4*j.val)
  apiCode : s.mem.canExec (api b) 12 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 12 ≤ 2^64
  separate : ∀ p, owned s q p → ¬Contains b 128 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (api b) 12 p
  stackExtent : 16 ≤ s.sp.toNat
  stack : ∀ j, j+8 ≤ 16 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true

end Libp2p.ShellDrop.ARM64.Windows
