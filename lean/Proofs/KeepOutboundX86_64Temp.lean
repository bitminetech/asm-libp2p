import Proofs.KeepOutboundX86_64Steps
import Proofs.KeepOutboundX86_64Data
import Proofs.KeepOutboundX86_64Inner

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)

structure Working (c : Context) (s : Cpu) (q : Cursor) (m : Mem) : Prop extends Data c s q.peers m where
  forward : (m.readSize .q (c.slot 1)).toNat = q.i
  reverse : q.phase ≠ .count → (m.readSize .q (c.slot 2)).toNat = q.j

theorem Body.work (h : Body c s q t) : Working c s q t.mem := ⟨h.data,h.forward,h.reverse⟩

theorem Working.temp (w : Working c s q m) (e : Entry c s) (k : Nat) (temp : k = 0 ∨ k = 5 ∨ k = 6)
    (v : Val) : Working c s q (m.writeSize .q (c.slot k) v) := by
  refine ⟨w.toData.push e (by omega) (by omega) (by omega) _,?_,?_⟩
  · rw [unchanged _ _ (by omega) (by omega) (by omega),w.forward]
  · rw [unchanged _ _ (by omega) (by omega) (by omega)];exact w.reverse

theorem Body.restore (h : Body c s q t) (w : Working c s q u.mem)
    (live : u.ms = none) (kept : Kept t u) (sp : u.regs.rsp = c.slot 1)
    (array : u.regs.rbx = t.regs.rbx) (held : u.regs.rbp = t.regs.rbp) (size : u.regs.r12 = t.regs.r12)
    (total : u.regs.r13 = t.regs.r13) : Body c s q u :=
  ⟨⟨w.toData,live,sp,h.kept.trans kept⟩,array.trans h.array,(congrArg BitVec.toNat held).trans h.held,
    (congrArg BitVec.toNat size).trans h.size,(congrArg BitVec.toNat total).trans h.total,
    w.forward,w.reverse⟩

def setupOff : Fin 3 → Val | 0 => 65 | 1 => 136 | 2 => 192

def callOff (call : Fin 3) : Val := BitVec.ofNat 64 offsets[(lookupIndex call).val]!

def resumeOff (call : Fin 3) := callOff call + 5

def setupTrace (c : Context) (call : Fin 3) :=
  let o := setupOff call
  [slotOp c o true 5,plain c (o+5),plain c (o+8),slotOp c (o+13) false 4,plain c (o+18)]

theorem setupSafe (c : Context) (call : Fin 3) : Safe c (setupTrace c call) := by
  intro ev he a ha
  simp only [setupTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> simp only [slotOp,plain,List.mem_singleton,List.not_mem_nil] at ha
  all_goals first | contradiction | subst a;exact .stack (by decide)

def args (r : Regs) (m : Mem) : Regs :=
  {r with rdi := r.rbx,rsi := r.rsp + 32,rdx := m.readSize .q (r.rsp + 24),rcx := r.rsp + 40}

theorem setupBlock (base : Val) (call : Fin 3) (r : Regs) (m : Mem)
    (image : ImageLoaded base (m.writeSize .q (r.rsp+32) r.rsi)) :
    let o := setupOff call
    Block base (base+o) r m [(base+o,[(true,r.rsp+32,8)]),(base+(o+5),[]),
      (base+(o+8),[]),(base+(o+13),[(false,r.rsp+24,8)]),(base+(o+18),[])]
      (base+callOff call) (args r (m.writeSize .q (r.rsp+32) r.rsi))
      (m.writeSize .q (r.rsp+32) r.rsi) := by
  have cases : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide
  rcases cases call with rfl|rfl|rfl
  · exact ((((site20 base r m).thenBlock (site21 _ _ _) image).thenBlock
      (site22 _ _ _) image).thenBlock (site23 _ _ _) image).thenBlock (site24 _ _ _) image
  · exact ((((site37 base r m).thenBlock (site38 _ _ _) image).thenBlock
      (site39 _ _ _) image).thenBlock (site40 _ _ _) image).thenBlock (site41 _ _ _) image
  · exact ((((site51 base r m).thenBlock (site52 _ _ _) image).thenBlock
      (site53 _ _ _) image).thenBlock (site54 _ _ _) image).thenBlock (site55 _ _ _) image

end Libp2p.KeepOutbound.X86_64
