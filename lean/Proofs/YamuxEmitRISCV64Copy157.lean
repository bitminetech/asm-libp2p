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

theorem copy157 (e : Boundary c p s) (g : Cursor) (h : Header)
    (enough : (g.pos c.q).toNat+12 ≤ span c.q)
    (sp : t.regs.get? .x2 = some c.frame)
    (live : Live c p s t 157)
    (ag : Agree p c.scratch m t)
    (saved : loadWord p t (c.buffers.args+48) = c.buffers.pos c.q g)
    (bytes : ∀ i < 12, (p.view t).byteAt (c.buffers.args+32+word i) = (Header.bytes c.q h)[i]!) :
    ∃ u, Segment c.base c.caller t (([157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181] : List (Fin 337)).map
      (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) u ∧
      Copying c p s t m g h 12 182 u := by
  have ok : c.readable (c.frame+160) 8 := .inl ⟨rfl,.inl (.inl ⟨160,by decide,by decide,rfl⟩)⟩
  have v : loadWord p t (c.frame+160) = c.buffers.pos c.q g := by
    change loadWord p t (c.frame+112+48) = _ at saved
    rw [BitVec.add_assoc] at saved
    exact saved
  let m0 := advanceRegister c.base 157 t .x10 (c.buffers.pos c.q g)
  obtain ⟨edge,next⟩ := live.load (j:=158) (ptr:=c.frame) (a:=c.frame+160) (word:=c.buffers.pos c.q g) e
    (.Regidx 2) (.Regidx 10) 160 .x10 id rfl ok (alignRead e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) v put10 rfl (by decide) rfl
  have r157 : Recorded c (event c.base 157 (some (c.frame+160,8))) t m0 := by
    apply edge.recorded
    change event c.base 157 ((t.regs.get? .x2).map (fun y => (y+160#64,8))) = _
    rw [sp]; rfl
  have p0 : Copying c p s t m g h 0 158 m0 := by
    refine ⟨next,?_,advance_known _ _ _ _ _ (by decide),?_,Delta.refl _ _ _,ag⟩
    · simp (disch := decide) only [m0,advance_other,sp]
    · intro reg ok
      exact advance_other _ _ _ _ _ _ ok.1 ok.2.1 ok.2.2.2
  obtain ⟨w0,m1,r158,r159,p1⟩ := p0.next (j:=159) (r:=160) e enough bytes (by decide)
    144 0 rfl rfl rfl rfl rfl rfl
  obtain ⟨w1,m2,r160,r161,p2⟩ := p1.next (j:=161) (r:=162) e enough bytes (by decide)
    145 1 rfl rfl rfl rfl rfl rfl
  obtain ⟨w2,m3,r162,r163,p3⟩ := p2.next (j:=163) (r:=164) e enough bytes (by decide)
    146 2 rfl rfl rfl rfl rfl rfl
  obtain ⟨w3,m4,r164,r165,p4⟩ := p3.next (j:=165) (r:=166) e enough bytes (by decide)
    147 3 rfl rfl rfl rfl rfl rfl
  obtain ⟨w4,m5,r166,r167,p5⟩ := p4.next (j:=167) (r:=168) e enough bytes (by decide)
    148 4 rfl rfl rfl rfl rfl rfl
  obtain ⟨w5,m6,r168,r169,p6⟩ := p5.next (j:=169) (r:=170) e enough bytes (by decide)
    149 5 rfl rfl rfl rfl rfl rfl
  obtain ⟨w6,m7,r170,r171,p7⟩ := p6.next (j:=171) (r:=172) e enough bytes (by decide)
    150 6 rfl rfl rfl rfl rfl rfl
  obtain ⟨w7,m8,r172,r173,p8⟩ := p7.next (j:=173) (r:=174) e enough bytes (by decide)
    151 7 rfl rfl rfl rfl rfl rfl
  obtain ⟨w8,m9,r174,r175,p9⟩ := p8.next (j:=175) (r:=176) e enough bytes (by decide)
    152 8 rfl rfl rfl rfl rfl rfl
  obtain ⟨w9,m10,r176,r177,p10⟩ := p9.next (j:=177) (r:=178) e enough bytes (by decide)
    153 9 rfl rfl rfl rfl rfl rfl
  obtain ⟨w10,m11,r178,r179,p11⟩ := p10.next (j:=179) (r:=180) e enough bytes (by decide)
    154 10 rfl rfl rfl rfl rfl rfl
  obtain ⟨w11,m12,r180,r181,p12⟩ := p11.next (j:=181) (r:=182) e enough bytes (by decide)
    155 11 rfl rfl rfl rfl rfl rfl
  refine ⟨m12,?_,p12⟩
  rw [show c.buffers.pos c.q g+word 0 = c.buffers.pos c.q g by simp [word]] at r159
  exact r157 (r158 (r159 (r160 (r161 (r162 (r163 (r164 (r165 (r166 (r167 (r168 (r169 (r170 (r171 (r172 (r173 (r174 (r175 (r176 (r177 (r178 (r179 (r180 (r181 (.done _)))))))))))))))))))))))))

end Libp2p.YamuxEmit.RISCV64
