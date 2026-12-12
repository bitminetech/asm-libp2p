import Reference.Hash

open Libp2p.Hash

example : digest [] = 0xcbf29ce484222325 := by decide +kernel
example : digest [97] = 0xaf63dc4c8601ec8c := by decide +kernel
example : digest [102, 111, 111, 98, 97, 114] = 0x85944171f73967e8 := by decide +kernel

def main : IO Unit := IO.println "Reference FNV-1a-64 vectors pass"
