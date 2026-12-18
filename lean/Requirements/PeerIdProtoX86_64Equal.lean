import Models.PeerIdProtoX86_64Trace
import Models.PeerIdProtoBounds

namespace Libp2p.PeerIdProto.X86_64
open X86
open Crypto.X86_64 (CallerEntry DataWithin callRead callBorrow callEvents returnAt callSteps byteView)

def msg (s : Cpu) := material (byteView s.mem) s.regs.rdi

def Run (b : Val) (d : Relocation) (s u v t : Cpu) : Prop :=
  (if (msg s).bytes.size ≤ 42 then
    Segment b d (buffers b d s) 0 s 20 u ∧ v = u
   else
    (∃ start, Segment b d (buffers b d s) 0 s 4 start ∧ Segment b d (buffers b d s) 20 start 24 u) ∧
    returnAt (sha b d) (callSteps (msg s).bytes.size) u = some v) ∧
  Segment b d (buffers b d s) 24 v 26 t

def ABI (s t : Cpu) : Prop :=
  saved s t ∧ t.rip = returningTo s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

def Correct (b : Val) (d : Relocation) (s t : Cpu) :=
  t.regs.rax = 0 ∧ Agreement (buffers b d s) (byteView s.mem) t.mem.read

def CallSafe (b : Val) (d : Relocation) (s u v : Cpu) :=
  CallerEntry (sha b d) u (msg s) 152 ∧
  DataWithin (callRead (sha b d) u (msg s) 152) (callBorrow (sha b d) u 152).exclusive
    (callEvents (sha b d) u (msg s)) ∧
  Returned (sha b d) u v (msg s) ∧
  (∀ i : Fin 26, Covered (buffers b d s) (touches (buffers b d s) i.val))

def Safe (b : Val) (d : Relocation) (s u v : Cpu) :=
  if (msg s).bytes.size ≤ 42 then
  (∀ i : Fin 26, Covered (buffers b d s) (touches (buffers b d s) i.val))
  else CallSafe b d s u v

def Results (post : Val → Relocation → Cpu → Cpu → Cpu → Cpu → Prop) : Prop :=
  ∀ b d s, Entry b d s → ∃ u v t, Run b d s u v t ∧ post b d s u v t

def ReferenceClaim := ReferenceConformance ∧ Results (fun b d s _ _ t => Correct b d s t)
def ABIClaim := Results (fun _ _ s _ _ t => ABI s t)
def Footprint := Results (fun b d s _ _ t => Frame (buffers b d s) s.mem.read t.mem.read)
def MemoryClaim := Crypto.Baseline.Stateless.Equal Crypto.X86_64.NativeRequirements.requirements ∧
  Results (fun b d s u v _ => Safe b d s u v) ∧ Footprint
def TerminationClaim := Results (fun b d s u v t =>
  ∀ x y z, Run b d s x y z → x = u ∧ y = v ∧ z = t)

def PublicTraceClaim : Prop :=
  ∀ b d s r, Entry b d s → Entry b d r → SamePlacement (buffers b d s) (buffers b d r) →
    (msg s).bytes.size = (msg r).bytes.size →
    returningTo s = returningTo r →
    ∀ u v t x y z, Run b d s u v t → Run b d r x y z →
    (∀ i : Fin 26, touches (buffers b d s) i.val = touches (buffers b d r) i.val) ∧
    ((msg s).bytes.size ≤ 42 ↔ (msg r).bytes.size ≤ 42) ∧
    (42 < (msg s).bytes.size → callEvents (sha b d) u (msg s) = callEvents (sha b d) x (msg r)) ∧ t.rip = z.rip

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .cmp .q .. | .bin .xor .d .. | .shift .shl .q _ (.imm8 _) | .jcc .a _ | .jmp (.rel _)
  | .mov .q _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image linux
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := Footprint ∧ MemoryClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ Footprint ∧ PublicTraceClaim
  timing := (∀ d, (instructions d).all timingSafe = true) ∧
    Crypto.X86_64.NativeRequirements.Timing ∧ PublicTraceClaim
  effects := Footprint ∧ ABIClaim ∧ MemoryClaim


end Libp2p.PeerIdProto.X86_64
