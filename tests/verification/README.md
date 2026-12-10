# Instruction-image regression checks

`check-object-images.py` compares the per-symbol, per-ISA manifest against the
seven relocatable objects. It checks all instruction encodings through the
return, including RISC-V branch relocation kinds, sites and local targets.

`check-linked-images.py` compares the corresponding local function in each
linked test runner. For ELF and PE, it uses the executable's local symbol. For
Mach-O, the linker strips the local symbol, so the runner link writes a map;
the checker requires one symbol in that map from `libp2p.o`, then disassembles
its mapped address. The log records that address, byte length and runner SHA-256.
The RISC-V linked image contains resolved branch immediates, distinct from the
relocatable image. The macOS runner and link map are retained as CI artifacts.

These checks do not prove the function correct or bind another consumer's linked
library. They trust the pinned compiler, linker, `llvm-nm`, `llvm-objdump`,
map generation, manifest and checker. The loaded execution must map the logged
linked bytes at the corresponding image-relative addresses without rewriting
them; the local leaf has no calls or dynamic targets. Re-linking requires a new
check. Model-to-image equality, theorem closure, kernel replay and the remaining
section 8 guarantees are separate obligations.
