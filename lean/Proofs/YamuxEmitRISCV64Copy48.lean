import Proofs.YamuxEmitRISCV64Header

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

theorem copy48 (e : Boundary c p s) (g : Cursor) (h : Header)
    (enough : (g.pos c.q).toNat+12 ≤ span c.q)
    (sp : t.regs.get? .x2 = some c.frame)
    (live : Live c p s t 48)
    (ag : Agree p c.scratch m t)
    (saved : loadWord p t (c.buffers.args+48) = c.buffers.pos c.q g)
    (bytes : ∀ i < 12, (p.view t).byteAt (c.buffers.args+32+word i) = (Header.bytes c.q h)[i]!) :
    ∃ u, Segment c.base c.caller t (([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72] : List (Fin 337)).map
      (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) u ∧
      Copying c p s t m g h 12 73 u := by
  have ok : c.readable (c.frame+160) 8 := .inl ⟨rfl,.inl (.inl ⟨160,by decide,by decide,rfl⟩)⟩
  have v : loadWord p t (c.frame+160) = c.buffers.pos c.q g := by
    change loadWord p t (c.frame+112+48) = _ at saved
    rw [BitVec.add_assoc] at saved
    exact saved
  let m0 := advanceRegister c.base 48 t .x10 (c.buffers.pos c.q g)
  obtain ⟨edge,next⟩ := live.load (j:=49) (ptr:=c.frame) (a:=c.frame+160) (word:=c.buffers.pos c.q g) e
    (.Regidx 2) (.Regidx 10) 160 .x10 id rfl ok (alignRead e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) v put10 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+160,8))) t m0 := by
    apply edge.recorded
    change event c.base 48 ((t.regs.get? .x2).map (fun y => (y+160#64,8))) = _
    rw [sp]; rfl
  have p0 : Copying c p s t m g h 0 49 m0 := by
    refine ⟨next,?_,advance_known _ _ _ _ _ (by decide),?_,Delta.refl _ _ _,ag⟩
    · simp (disch := decide) only [m0,advance_other,sp]
    · intro reg ok
      exact advance_other _ _ _ _ _ _ ok.1 ok.2.1 ok.2.2.2
  obtain ⟨w0,m1,r49,r50,p1⟩ := p0.next (j:=50) (r:=51) e enough bytes (by decide)
    144 0 rfl rfl rfl rfl rfl rfl
  obtain ⟨w1,m2,r51,r52,p2⟩ := p1.next (j:=52) (r:=53) e enough bytes (by decide)
    145 1 rfl rfl rfl rfl rfl rfl
  obtain ⟨w2,m3,r53,r54,p3⟩ := p2.next (j:=54) (r:=55) e enough bytes (by decide)
    146 2 rfl rfl rfl rfl rfl rfl
  obtain ⟨w3,m4,r55,r56,p4⟩ := p3.next (j:=56) (r:=57) e enough bytes (by decide)
    147 3 rfl rfl rfl rfl rfl rfl
  obtain ⟨w4,m5,r57,r58,p5⟩ := p4.next (j:=58) (r:=59) e enough bytes (by decide)
    148 4 rfl rfl rfl rfl rfl rfl
  obtain ⟨w5,m6,r59,r60,p6⟩ := p5.next (j:=60) (r:=61) e enough bytes (by decide)
    149 5 rfl rfl rfl rfl rfl rfl
  obtain ⟨w6,m7,r61,r62,p7⟩ := p6.next (j:=62) (r:=63) e enough bytes (by decide)
    150 6 rfl rfl rfl rfl rfl rfl
  obtain ⟨w7,m8,r63,r64,p8⟩ := p7.next (j:=64) (r:=65) e enough bytes (by decide)
    151 7 rfl rfl rfl rfl rfl rfl
  obtain ⟨w8,m9,r65,r66,p9⟩ := p8.next (j:=66) (r:=67) e enough bytes (by decide)
    152 8 rfl rfl rfl rfl rfl rfl
  obtain ⟨w9,m10,r67,r68,p10⟩ := p9.next (j:=68) (r:=69) e enough bytes (by decide)
    153 9 rfl rfl rfl rfl rfl rfl
  obtain ⟨w10,m11,r69,r70,p11⟩ := p10.next (j:=70) (r:=71) e enough bytes (by decide)
    154 10 rfl rfl rfl rfl rfl rfl
  obtain ⟨w11,m12,r71,r72,p12⟩ := p11.next (j:=72) (r:=73) e enough bytes (by decide)
    155 11 rfl rfl rfl rfl rfl rfl
  refine ⟨m12,?_,p12⟩
  rw [show c.buffers.pos c.q g+word 0 = c.buffers.pos c.q g by simp [word]] at r50
  exact r48 (r49 (r50 (r51 (r52 (r53 (r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (r64 (r65 (r66 (r67 (r68 (r69 (r70 (r71 (r72 (.done _)))))))))))))))))))))))))

end Libp2p.YamuxEmit.RISCV64
