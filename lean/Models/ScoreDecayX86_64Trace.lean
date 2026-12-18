import Models.ScoreDecayX86_64Segments
import Requirements.ScoreDecay
namespace Libp2p.ScoreDecay.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def decayBase (b : Word) := b-64

def code : Edge → List (Fin 66)
  | .start => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | .exit => [9, 10, 61, 62, 63, 64, 65]
  | .unused _ => [9, 10, 11, 12, 13, 14, 55, 56, 57]
  | .live _ => [9, 10, 11, 12, 13, 14, 15, 16, 17]
  | .absent _ _ => [18, 19, 20, 21, 22]
  | .unscored _ _ => [18, 19, 20, 21, 22, 23, 24, 25, 26]
  | .disabled _ _ => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  | .enabled _ _ => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  | .p2 _ _ => [30, 31, 32, 33]
  | .p3 _ _ => [34, 35, 36, 37]
  | .p3b _ _ => [38, 39, 40, 41]
  | .p4 _ _ => [42, 43, 44, 45]
  | .more _ _ => [46, 47, 48, 49]
  | .p7 _ => [18, 19, 50, 51, 52, 53]
  | .jump _ => [54]
  | .bump _ => [58, 59, 60]

def resume (b : Word) : Edge → Word
  | .p2 _ _ => b+143
  | .p3 _ _ => b+166
  | .p3b _ _ => b+189
  | .p4 _ _ => b+212
  | .p7 _ => b+258
  | _ => b

def event (b base stack : Word) (q : Request) (i j : Nat) (site : Fin 66) : Observation :=
  let read := match site.val with
    | 4 => some (base+1328,8)
    | 6 => some (base+1336,8)
    | 7 => some (base+1360,8)
    | 11 => some (base+word (peer q i),8)
    | 15 => some (base+1344,8)
    | 17 => some (base+1352,8)
    | 20 => some (base+word (topic q j),8)
    | 23 => some (base+word (topic q j)+8,8)
    | 27 => some (base+920,8)
    | 55 => some (base+1352,8)
    | 63 => some (stack+8,8)
    | 64 => some (stack+16,8)
    | 65 => some (stack+24,8)
    | _ => none
  let write := match site.val with
    | 33 => some (stack-8,8)
    | 37 => some (stack-8,8)
    | 41 => some (stack-8,8)
    | 45 => some (stack-8,8)
    | 53 => some (stack-8,8)
    | 0 => some (stack+16,8)
    | 1 => some (stack+8,8)
    | _ => none
  ⟨b+word offsets[site.val]!,instructions[site.val]!.len,read,write⟩

def traceAt (b base stack : Word) (q : Request) (e : Edge) : List Observation :=
  (code e).map (event b base stack q (match e with | .unused i | .live i => i | _ => 0)
    (match e with | .absent _ j | .unscored _ j | .disabled _ j | .enabled _ j => j | _ => 0))

def decay : Operation := fun x y t => Decay.update (Decay.x86Product x y) t

end Libp2p.ScoreDecay.X86_64
