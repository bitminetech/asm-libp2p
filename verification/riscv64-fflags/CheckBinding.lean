import Models.RISCV64FFlags

open LeanRV64D LeanRV64D.Functions
open Libp2p.RISCV64.FFlags

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

-- The definitionally equal terms are checked without assigning any value to
-- the seed hook present in an unrelated branch of the generic CSR reader.
example (source : regidx) :
    execute_CSRReg 1#12 source zreg .CSRRS = csrSetFFlags source :=
  Eq.refl (csrSetFFlags source)

#print axioms csrSetFFlags
