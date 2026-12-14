import Proofs.PeerFindX86_64Steps
import Proofs.PeerFindX86_64Control
import Proofs.PeerFindX86_64Frame

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)

def headerEvents (base size node : Val) : List Observation :=
  [pcEvent (base + 10) 4, pcEvent (base + 14) 3, pcEvent (base + 17) 3,
   readEvent (base + 20) 3 size, pcEvent (base + 23) 3,
   readEvent (base + 26) 7 (node + 1328), pcEvent (base + 33) 3,
   readEvent (base + 36) 7 (node + 1336)]

def headerRegs (r : Regs) (m : Mem) : Regs :=
  {r with
    rsp := r.rsp - 104, r15 := r.rdi, rbx := r.rsi,
    rbp := m.readSize .q r.rdx, r14 := r.rcx,
    r12 := m.readSize .q (r.rdi + 1328) + r.rdi, r13 := m.readSize .q (r.rdi + 1336)}

theorem header (base : Val) (r : Regs) (m : Mem) (code : HasImage base m) :
    Block base (base + 10) r m (headerEvents base r.rdx r.rdi) (base + 43)
      (headerRegs r m) m := by
  have b6 := site6 base r m
  have b7 := b6.thenBlock (site7 _ _ _) code
  have b8 := b7.thenBlock (site8 _ _ _) code
  have b9 := b8.thenBlock (site9 _ _ _) code
  have b10 := b9.thenBlock (site10 _ _ _) code
  have b11 := b10.thenBlock (site11 _ _ _) code
  have b12 := b11.thenBlock (site12 _ _ _) code
  have b13 := b12.thenBlock (site13 _ _ _) code
  exact b13

def prepareEvents (base row : Val) : List Observation :=
  [pcEvent (base + 60) 5, readEvent (base + 65) 5 (row + 16),
   pcEvent (base + 70) 3, pcEvent (base + 73) 3]

def prepareRegs (r : Regs) (m : Mem) : Regs :=
  {r with
    rdi := r.r12 + 24, rsi := m.readSize .q (r.r12 + 16),
    rdx := r.rbx, rcx := r.rbp}

theorem prepare (base : Val) (r : Regs) (m : Mem) (code : HasImage base m) :
    Block base (base + 60) r m (prepareEvents base r.r12) (base + 76)
      (prepareRegs r m) m := by
  have b18 := site18 base r m
  have b19 := b18.thenBlock (site19 _ _ _) code
  have b20 := b19.thenBlock (site20 _ _ _) code
  have b21 := b20.thenBlock (site21 _ _ _) code
  exact b21

def advanceEvents (base : Val) : List Observation :=
  [pcEvent (base + 167) 7, pcEvent (base + 174) 3, pcEvent (base + 177) 5]

theorem advance (base : Val) (r : Regs) (m : Mem) (code : HasImage base m)
    (target : canonical (base + 43#64) = true) :
    Block base (base + 167) r m (advanceEvents base) (base + 43)
      {r with r12 := r.r12 + 184, r13 := r.r13 - 1} m := by
  have b39 := site39 base r m
  have b40 := b39.thenBlock (site40 _ _ _) code
  have b41 := b40.thenBlock (site41 _ _ _ target) code
  exact b41

def foundEvents (base : Val) : List Observation :=
  [pcEvent (base + 159) 3, pcEvent (base + 162) 3, pcEvent (base + 165) 2]

theorem found (base : Val) (r : Regs) (m : Mem) (code : HasImage base m)
    (target : canonical (base + 184#64) = true) :
    Block base (base + 159) r m (foundEvents base) (base + 184)
      {r with rax := r.r12 - r.r15} m := by
  have b36 := site36 base r m
  have b37 := b36.thenBlock (site37 _ _ _) code
  have b38 := b37.thenBlock (site38 _ _ _ target) code
  exact b38

end Libp2p.PeerFind.X86_64
