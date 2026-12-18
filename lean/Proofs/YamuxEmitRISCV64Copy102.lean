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

theorem copy102 (e : Boundary c p s) (g : Cursor) (h : Header)
    (enough : (g.pos c.q).toNat+12 ≤ span c.q)
    (sp : t.regs.get? .x2 = some c.frame)
    (live : Live c p s t 102)
    (ag : Agree p c.scratch m t)
    (saved : loadWord p t (c.buffers.args+48) = c.buffers.pos c.q g)
    (bytes : ∀ i < 12, (p.view t).byteAt (c.buffers.args+32+word i) = (Header.bytes c.q h)[i]!) :
    ∃ u, Segment c.base c.caller t (([102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126] : List (Fin 337)).map
      (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) u ∧
      Copying c p s t m g h 12 127 u := by
  have ok : c.readable (c.frame+160) 8 := .inl ⟨rfl,.inl (.inl ⟨160,by decide,by decide,rfl⟩)⟩
  have v : loadWord p t (c.frame+160) = c.buffers.pos c.q g := by
    change loadWord p t (c.frame+112+48) = _ at saved
    rw [BitVec.add_assoc] at saved
    exact saved
  let m0 := advanceRegister c.base 102 t .x10 (c.buffers.pos c.q g)
  obtain ⟨edge,next⟩ := live.load (j:=103) (ptr:=c.frame) (a:=c.frame+160) (word:=c.buffers.pos c.q g) e
    (.Regidx 2) (.Regidx 10) 160 .x10 id rfl ok (alignRead e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) v put10 rfl (by decide) rfl
  have r102 : Recorded c (event c.base 102 (some (c.frame+160,8))) t m0 := by
    apply edge.recorded
    change event c.base 102 ((t.regs.get? .x2).map (fun y => (y+160#64,8))) = _
    rw [sp]; rfl
  have p0 : Copying c p s t m g h 0 103 m0 := by
    refine ⟨next,?_,advance_known _ _ _ _ _ (by decide),?_,Delta.refl _ _ _,ag⟩
    · simp (disch := decide) only [m0,advance_other,sp]
    · intro reg ok
      exact advance_other _ _ _ _ _ _ ok.1 ok.2.1 ok.2.2.2
  obtain ⟨w0,m1,r103,r104,p1⟩ := p0.next (j:=104) (r:=105) e enough bytes (by decide)
    144 0 rfl rfl rfl rfl rfl rfl
  obtain ⟨w1,m2,r105,r106,p2⟩ := p1.next (j:=106) (r:=107) e enough bytes (by decide)
    145 1 rfl rfl rfl rfl rfl rfl
  obtain ⟨w2,m3,r107,r108,p3⟩ := p2.next (j:=108) (r:=109) e enough bytes (by decide)
    146 2 rfl rfl rfl rfl rfl rfl
  obtain ⟨w3,m4,r109,r110,p4⟩ := p3.next (j:=110) (r:=111) e enough bytes (by decide)
    147 3 rfl rfl rfl rfl rfl rfl
  obtain ⟨w4,m5,r111,r112,p5⟩ := p4.next (j:=112) (r:=113) e enough bytes (by decide)
    148 4 rfl rfl rfl rfl rfl rfl
  obtain ⟨w5,m6,r113,r114,p6⟩ := p5.next (j:=114) (r:=115) e enough bytes (by decide)
    149 5 rfl rfl rfl rfl rfl rfl
  obtain ⟨w6,m7,r115,r116,p7⟩ := p6.next (j:=116) (r:=117) e enough bytes (by decide)
    150 6 rfl rfl rfl rfl rfl rfl
  obtain ⟨w7,m8,r117,r118,p8⟩ := p7.next (j:=118) (r:=119) e enough bytes (by decide)
    151 7 rfl rfl rfl rfl rfl rfl
  obtain ⟨w8,m9,r119,r120,p9⟩ := p8.next (j:=120) (r:=121) e enough bytes (by decide)
    152 8 rfl rfl rfl rfl rfl rfl
  obtain ⟨w9,m10,r121,r122,p10⟩ := p9.next (j:=122) (r:=123) e enough bytes (by decide)
    153 9 rfl rfl rfl rfl rfl rfl
  obtain ⟨w10,m11,r123,r124,p11⟩ := p10.next (j:=124) (r:=125) e enough bytes (by decide)
    154 10 rfl rfl rfl rfl rfl rfl
  obtain ⟨w11,m12,r125,r126,p12⟩ := p11.next (j:=126) (r:=127) e enough bytes (by decide)
    155 11 rfl rfl rfl rfl rfl rfl
  refine ⟨m12,?_,p12⟩
  rw [show c.buffers.pos c.q g+word 0 = c.buffers.pos c.q g by simp [word]] at r104
  exact r102 (r103 (r104 (r105 (r106 (r107 (r108 (r109 (r110 (r111 (r112 (r113 (r114 (r115 (r116 (r117 (r118 (r119 (r120 (r121 (r122 (r123 (r124 (r125 (r126 (.done _)))))))))))))))))))))))))

end Libp2p.YamuxEmit.RISCV64
