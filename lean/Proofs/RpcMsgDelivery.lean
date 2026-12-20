import Proofs.RpcMsgHeapMemory

namespace Libp2p.RpcMsg
open Arm64
set_option maxHeartbeats 3500000
variable {a : Args} {q : Request} {f : Fields} {frame h x off : Word} {j : Nat} {m t s : Memory}

def outputOffset (q : Request) (f : Fields) := heapResult (messageHeap q f)
def bodySource (a : Args) (f : Fields) := a.state+word (a.q.offset+f.payload.start)
def bodyDest (a : Args) (f : Fields) := a.state+outputOffset a.q f

structure Details (a : Args) (frame : Word) (m : Memory) (f : Fields) (j : Nat) (h : Word) : Prop where
  pending : Pending a frame m f j h
  result : m.read64 (frame+472) = outputOffset a.q f
  peer : m.read64 a.input = word a.q.peer
  now : m.read64 a.now = a.q.now

theorem Geometry.input (_g : Geometry a) : a.readWord a.input :=
  Args.firstWord (n:=24) (by simp [Args.buffers]) (by decide)
theorem Geometry.clock (_g : Geometry a) : a.readWord a.now :=
  Args.firstWord (n:=8) (by simp [Args.buffers]) (by decide)

theorem Geometry.separateInputs (g : Geometry a) :
    (∀ x, covers a.input 8 x → ¬a.writes x) ∧ (∀ x, covers a.now 8 x → ¬a.writes x) := by
  have sep := g.separate
  simp only [Args.buffers,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at sep
  constructor
  · rintro x hx (a0|a1)
    · exact sep.1.1 x a0 (hx.within (by decide))
    · exact sep.2.1.1 x (hx.within (by decide)) a1
  · rintro x hx (a0|a1)
    · exact sep.1.2.2 x a0 hx
    · exact sep.2.2.1 x a1 hx

theorem payloadLen (b : Bounded q.bytes.length f) : (payload q f).length = f.payload.size := by
  have := b.payload.1
  simp only [payload,List.length_take,List.length_drop]
  omega

theorem sourceBytes (b : Bounded a.q.bytes.length f) (d : Inputs a s.read64 s.read8)
    (same : Unchanged s m (a.state+word a.q.offset) a.q.bytes.length) :
    AtBytes m (bodySource a f) (payload a.q f) := by
  apply AtBytes.iff.mpr
  intro i hi
  rw [payloadLen b] at hi
  have lim := b.payload.1
  have addr : bodySource a f+word i = a.state+word a.q.offset+word (f.payload.start+i) := by
    simp [bodySource,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr,same _ ⟨_,by omega,rfl⟩,d.bytes _ (by omega)]
  simp [payload,hi,List.getElem?_drop]

theorem sourceRead (g : Geometry a) (b : Bounded a.q.bytes.length f)
    (r : covers (bodySource a f) (payload a.q f).length x) : a.data x := by
  rw [payloadLen b] at r
  have := b.payload.1
  have := g.packet
  exact Args.data_of (p:=a.state) (n:=a.extent) (by simp [Args.buffers]) (r.slice (by omega))

theorem destRange (g : Geometry a) (b : Bounded a.q.bytes.length f) (nz : outputOffset a.q f ≠ 0) :
    (∀ x, covers (bodyDest a f) (payload a.q f).length x → a.writes x) ∧
    disjoint (bodySource a f) (payload a.q f).length (bodyDest a f) (payload a.q f).length := by
  obtain ⟨_,_,_,dest⟩ := heapPlan g b
  obtain ⟨n,eq,lim,away⟩ := dest.resolve_left nz
  rw [payloadLen b,bodyDest,outputOffset,eq]
  refine ⟨fun _ hx => .inl (hx.slice lim),?_⟩
  simpa only [bodySource,word,BitVec.ofNat_add,BitVec.add_assoc] using
    disjoint.left (i:=f.payload.start) (k:=f.payload.size) away b.payload.1

theorem Untouched.bytes (same : Untouched a m t) (p : Word) (bs : List UInt8) :
    Untouched a (storeBytes Memory.write8 m p bs) (storeBytes Memory.write8 t p bs) := by
  induction bs generalizing m t p with
  | nil => exact same
  | cons x xs ih =>
    rw [storeBytes,storeBytes]
    apply ih
    intro y hy
    by_cases eq : y = p
    · simp [Memory.read8,Memory.write8,eq]
    · simpa [Memory.read8,Memory.write8,eq] using same y hy

theorem Except.written {p v : Word} (ok : a.editWord p) (m : Memory) :
    Except m (m.write64 p v) a.writes :=
  fun x no => Except.store _ _ _ _ (fun hx => no (ok x hx))

theorem Except.more (prev : Except m t a.writes) {p : Word} (ok : a.editWord p) (v : Word) :
    Except m (t.write64 p v) a.writes :=
  fun x no => (Except.written ok _ x no).trans (prev x no)

end Libp2p.RpcMsg
