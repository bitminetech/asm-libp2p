import Proofs.YamuxEmitRISCV64Bytes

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
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)

def preview (p : Mapping) (m : Machine) (d : Word) (xs : List (BitVec 8)) : Nat → Machine
  | 0 => m
  | i+1 => MsPut.RISCV64.writeByte p (preview p m d xs i) (d+word i) xs[i]!

theorem previewHeader (p : Mapping) (m : Machine) (q : Request) (h : Header) (d : Word) :
    preview p m d (Header.bytes q h) 12 = putBytes p m d (Header.bytes q h) := by
  have split : Header.bytes q h = [(Header.bytes q h)[0]!,(Header.bytes q h)[1]!,(Header.bytes q h)[2]!,(Header.bytes q h)[3]!,(Header.bytes q h)[4]!,(Header.bytes q h)[5]!,(Header.bytes q h)[6]!,(Header.bytes q h)[7]!,(Header.bytes q h)[8]!,(Header.bytes q h)[9]!,(Header.bytes q h)[10]!,(Header.bytes q h)[11]!] := by rfl
  conv => rhs; rw [split]
  simp [preview,word,putBytes,BitVec.add_assoc]

def KeptByte (r : Register) := r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x5 ∧ r ≠ .x10

structure Copying (c : Call) (p : Mapping) (s t m : Machine) (g : Cursor) (h : Header)
    (k : Nat) (i : Fin 337) (u : Machine) : Prop where
  live : Live c p s u i
  stack : u.regs.get? .x2 = some c.frame
  dest : u.regs.get? .x10 = some (c.buffers.pos c.q g)
  kept : ∀ r, KeptByte r → u.regs.get? r = t.regs.get? r
  delta : Delta p c.actionMem.Contains t u
  same : Agree p c.scratch (preview p m (c.buffers.pos c.q g) (Header.bytes c.q h) k) u

variable {g : Cursor} {h : Header} {k : Nat} {i j r : Fin 337}

theorem Copying.next (b : Copying c p s t m g h k i u) (e : Boundary c p s)
    (enough : (g.pos c.q).toNat+12 ≤ span c.q)
    (bytes : ∀ i < 12, (p.view t).byteAt (c.buffers.args+32+word i) = (Header.bytes c.q h)[i]!)
    (hk : k < 12) (off disp : BitVec 12)
    (low : sign_extend (m:=64) off = word (144+k))
    (high : sign_extend (m:=64) disp = word k)
    (load : (siteAt i).scalar = .LOAD (off,.Regidx 2,.Regidx 5,true,1))
    (store : (siteAt j).scalar = .STORE (disp,.Regidx 5,.Regidx 10,1))
    (step : sequentialTarget 0 i = sitePC 0 j) (seq : sequentialTarget 0 j = sitePC 0 r) :
    ∃ v w, Recorded c (event c.base i (some (c.frame+word (144+k),1))) u v ∧
      Recorded c (event c.base j (some (c.buffers.pos c.q g+word k,1))) v w ∧
      Copying c p s t m g h (k+1) r w := by
  let a := c.frame+word (144+k)
  let d := c.buffers.pos c.q g
  let x := (Header.bytes c.q h)[k]!
  have localA : c.localMem.Contains a := region_contains_offset _ e.frameValid (144+k) (by change 144+k < 176;omega)
  have output : c.actionMem.Contains (d+word k) := by
    have z := region_contains_offset _ e.actionValid ((g.pos c.q).toNat+k) (by
      change (g.pos c.q).toNat+k < span c.q;omega)
    simpa only [address,BitVec.ofNat_add,BitVec.ofNat_toNat,d,Addresses.pos,Call.buffers,Call.actionMem,word,BitVec.add_assoc] using z
  have read : (p.view u).byteAt a = x := by
    have apart : ∀ y, c.actionMem.Contains y → p.physical a ≠ p.physical y := by
      intro y hy eq
      have eq' := e.injective _ _ (.inl localA) (.inr (.inr (.inr (.inl hy)))) eq
      exact e.reserved a localA (.inr (.inr (.inl (eq'.symm ▸ hy))))
    rw [b.delta.view apart]
    have atK := bytes k hk
    change (p.view t).byteAt (c.frame+112+32+word k) = x at atK
    rw [BitVec.add_assoc c.frame 112,show (112 : Word)+32 = 144 by decide] at atK
    simpa only [a,word,BitVec.ofNat_add,BitVec.add_assoc] using atK
  let v := advanceRegister c.base i u .x5 (x.setWidth 64)
  obtain ⟨one,l⟩ := loadHeaderByte e b.live off load step b.stack localA (by rw [low]) read
  have v10 : v.regs.get? .x10 = some d := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact b.dest
  have v5 : v.regs.get? .x5 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨two,next⟩ := storeHeaderByte e l disp store seq v10 output (by rw [high]) v5
  let w := storedByte c p j v (d+word k) x
  refine ⟨v,w,one,two,next,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [w,v,storedByte_other,advance_other,b.stack]
  · simp (disch := decide) only [w,storedByte_other,v10,d]
  · intro reg ok
    rw [storedByte_other _ _ _ _ _ _ _ ok.1 ok.2.1,advance_other _ _ _ _ _ _ ok.1 ok.2.1 ok.2.2.1,b.kept reg ok]
  · exact ChunkTake.RISCV64.Delta.byte (s:=t) (t:=u) (p:=p) (P:=c.actionMem.Contains) b.delta output x
  · exact b.same.byte (d+word k) x

theorem Copying.readState (b : Copying c p s t m g h k i u) (e : Boundary c p s)
    {j : Nat} (fit : Fits c.q j) :
    loadWord p u (c.state+word j) = loadWord p t (c.state+word j) :=
  b.delta.read e (fun _ y => .inr (.inr (.inr (.inl y))))
    (fun _ y => .inr (.inl (statePart e fit y))) (fun _ y z => e.actionApart _ z (statePart e fit y))

end Libp2p.YamuxEmit.RISCV64
