import Models.ScoreDecayARM64Segments
import Requirements.ScoreDecay
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)

def decayBase (b : Word) := b-48

def code : Edge → List (Fin 57)
  | .start => [0, 1, 2, 3, 4, 5, 6, 7]
  | .exit => [8, 54, 55, 56]
  | .unused _ => [8, 9, 10, 11, 48, 49, 50]
  | .live _ => [8, 9, 10, 11, 12, 13, 14]
  | .absent _ _ => [15, 16, 17]
  | .unscored _ _ => [15, 16, 17, 18, 19, 20]
  | .disabled _ _ => [15, 16, 17, 18, 19, 20, 21, 22]
  | .enabled _ _ => [15, 16, 17, 18, 19, 20, 21, 22]
  | .p2 _ _ => [23, 24, 25, 26]
  | .p3 _ _ => [27, 28, 29, 30]
  | .p3b _ _ => [31, 32, 33, 34]
  | .p4 _ _ => [35, 36, 37, 38]
  | .more _ _ => [39, 40, 41, 42]
  | .p7 _ => [15, 43, 44, 45, 46]
  | .jump _ => [47]
  | .bump _ => [51, 52, 53]

def resume (b : Word) : Edge → Word
  | .p2 _ _ => b+108
  | .p3 _ _ => b+124
  | .p3b _ _ => b+140
  | .p4 _ _ => b+156
  | .p7 _ => b+188
  | _ => b

def event (b base stack : Word) (q : Request) (i j : Nat) (site : Fin 57) : Observation :=
  let access : List Access := match site.val with
    | 3 => [.read (base+1328) 8]
    | 5 => [.read (base+1336) 8]
    | 6 => [.read (base+1360) 8]
    | 9 => [.read (base+word (peer q i)) 8]
    | 12 => [.read (base+1344) 8]
    | 14 => [.read (base+1352) 8]
    | 16 => [.read (base+word (topic q j)) 8]
    | 18 => [.read (base+word (topic q j)+8) 8]
    | 21 => [.read (base+920) 8]
    | 48 => [.read (base+1352) 8]
    | 0 => [.write (stack) 8,.write (stack+8) 8]
    | 55 => [.read (stack) 8,.read (stack+8) 8]
    | _ => []
  (b+word (4 * site.val),access)

def traceAt (b base stack : Word) (q : Request) (e : Edge) : List Observation :=
  (code e).map (event b base stack q (match e with | .unused i | .live i => i | _ => 0)
    (match e with | .absent _ j | .unscored _ j | .disabled _ j | .enabled _ j => j | _ => 0))

def decay : Operation := fun x y t => Decay.update (Decay.armProduct x y) t

end Libp2p.ScoreDecay.ARM64
