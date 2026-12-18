import Models.ScoreDecayRISCV64
import Requirements.ScoreDecay
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def event (base : Address) (i : Fin 70) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

def decayBase (b : Word) := b+2272

def code : Edge → List (Fin 70)
  | .start => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  | .exit => [14, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]
  | .unused _ => [14, 15, 16, 17, 54, 55, 56]
  | .live _ => [14, 15, 16, 17, 18, 19, 20]
  | .absent _ _ => [21, 22, 23]
  | .unscored _ _ => [21, 22, 23, 24, 25, 26]
  | .disabled _ _ => [21, 22, 23, 24, 25, 26, 27, 28]
  | .enabled _ _ => [21, 22, 23, 24, 25, 26, 27, 28]
  | .p2 _ _ => [29, 30, 31, 32]
  | .p3 _ _ => [33, 34, 35, 36]
  | .p3b _ _ => [37, 38, 39, 40]
  | .p4 _ _ => [41, 42, 43, 44]
  | .more _ _ => [45, 46, 47, 48]
  | .p7 _ => [21, 49, 50, 51, 52]
  | .jump _ => [53]
  | .bump _ => [57, 58, 59]

def resume (b : Word) : Edge → Word
  | .p2 _ _ => b+132
  | .p3 _ _ => b+148
  | .p3b _ _ => b+164
  | .p4 _ _ => b+180
  | .p7 _ => b+212
  | _ => b

def traceAt (b base stack : Word) (q : Request) : Edge → List Observation
  | .start =>
     [event b 0,
      event b 1 (some (stack,8)),
      event b 2 (some (stack+8,8)),
      event b 3 (some (stack+16,8)),
      event b 4 (some (stack+24,8)),
      event b 5 (some (stack+32,8)),
      event b 6 (some (stack+40,8)),
      event b 7 (some (stack+48,8)),
      event b 8,
      event b 9 (some (base+1328,8)),
      event b 10,
      event b 11 (some (base+1336,8)),
      event b 12 (some (base+1360,8)),
      event b 13]
  | .exit =>
     [event b 14,
      event b 60,
      event b 61 (some (stack+48,8)),
      event b 62 (some (stack+40,8)),
      event b 63 (some (stack+32,8)),
      event b 64 (some (stack+24,8)),
      event b 65 (some (stack+16,8)),
      event b 66 (some (stack+8,8)),
      event b 67 (some (stack,8)),
      event b 68,
      event b 69]
  | .unused i =>
     [event b 14,
      event b 15 (some (base+word (peer q i),8)),
      event b 16,
      event b 17,
      event b 54 (some (base+1352,8)),
      event b 55,
      event b 56]
  | .live i =>
     [event b 14,
      event b 15 (some (base+word (peer q i),8)),
      event b 16,
      event b 17,
      event b 18 (some (base+1344,8)),
      event b 19,
      event b 20 (some (base+1352,8))]
  | .absent _ j =>
     [event b 21,
      event b 22 (some (base+word (topic q j),8)),
      event b 23]
  | .unscored _ j =>
     [event b 21,
      event b 22 (some (base+word (topic q j),8)),
      event b 23,
      event b 24 (some (base+word (topic q j)+8,8)),
      event b 25,
      event b 26]
  | .disabled _ j =>
     [event b 21,
      event b 22 (some (base+word (topic q j),8)),
      event b 23,
      event b 24 (some (base+word (topic q j)+8,8)),
      event b 25,
      event b 26,
      event b 27 (some (base+920,8)),
      event b 28]
  | .enabled _ j =>
     [event b 21,
      event b 22 (some (base+word (topic q j),8)),
      event b 23,
      event b 24 (some (base+word (topic q j)+8,8)),
      event b 25,
      event b 26,
      event b 27 (some (base+920,8)),
      event b 28]
  | .p2 _ _ =>
     [event b 29,
      event b 30,
      event b 31,
      event b 32]
  | .p3 _ _ =>
     [event b 33,
      event b 34,
      event b 35,
      event b 36]
  | .p3b _ _ =>
     [event b 37,
      event b 38,
      event b 39,
      event b 40]
  | .p4 _ _ =>
     [event b 41,
      event b 42,
      event b 43,
      event b 44]
  | .more _ _ =>
     [event b 45,
      event b 46,
      event b 47,
      event b 48]
  | .p7 _ =>
     [event b 21,
      event b 49,
      event b 50,
      event b 51,
      event b 52]
  | .jump _ =>
     [event b 53]
  | .bump _ =>
     [event b 57,
      event b 58,
      event b 59]

def decay : Operation := fun x y t => (Decay.canonical x y t).1

end Libp2p.ScoreDecay.RISCV64
