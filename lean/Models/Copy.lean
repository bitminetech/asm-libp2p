import Reference.Copy

namespace Libp2p.Copy

def put (memory : Memory) (address : Nat) (byte : Byte) : Memory :=
  fun p => if p = address then byte else memory p

def loop (source destination : Nat) : Nat → Nat → Memory → Memory
  | _, 0, memory => memory
  | index, left + 1, memory =>
      loop source destination (index + 1) left
        (put memory (destination + index) (memory (source + index)))

end Libp2p.Copy
