import Models.ShellAcceptPendingPlan

open Libp2p Libp2p.ShellAcceptPending

def main : IO Unit := do
  for os in [ShellSockaddr.Layout.linux,.macos,.windows] do
    for i in [:2048] do
      let slot := i % 17
      let count := i%5*8
      let space := if i%7 = 0 then 48 else if i%7 = 1 then 56 else 112
      let slots := fun j => if j ≥ slot then ShellAcceptOne.invalid else word (100+j)
      let q : Request := ⟨24+count+space,24,count,i%4,53,slots,0⟩
      let fails := i%5 < (if os = .windows then 2 else 4)
      let raw := i*315 + (if os = .windows && i%2 = 1 then 2^40 else 0)
      let key := if fails then ShellAcceptOne.invalid else word raw
      let peer : ShellAddress.NativeValue :=
        ⟨if i%11 = 0 then 15 else 16,if os = .macos then 0x210 else 2,0x3412,0x0100007f,0,0⟩
      let d : Reply := ⟨key,peer⟩
      let out := reference os q d
      let ready := space ≥ 56 && slot < 16
      unless reserve q == (if ready then some slot else none) &&
          checkedSlots q == (if space < 56 then 0 else min 16 (slot+1)) do
        throw (IO.userError s!"search {i}")
      if ready && !fails then
        let some a := out | throw (IO.userError s!"missing {i}")
        let address := if i%11 = 0 then [0,0,0,0] else [4,0x1234,0x0100007f,0]
        unless a.slot == slot && record a == [56,1,word raw] ++ address &&
            slotValue q out slot == word raw && newCount q out == count+56 do
          throw (IO.userError s!"publication {i}")
      else
        unless out.isNone && newCount q out == count do
          throw (IO.userError s!"unexpected change {i}")
  IO.println "PASS 6144 reference cases for pending socket acceptance"
