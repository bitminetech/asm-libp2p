import Models.ShellListenContract

open Libp2p Libp2p.ShellListen

def main : IO Unit := do
  for os in [ShellSockaddr.Layout.linux,.macos,.windows] do
    for i in [:2048] do
      let v6 := i % 2 == 1
      let count := i / 2 % 5
      let q : Request := ⟨count,⟨if v6 then 6 else 4,0,0,0⟩,0⟩
      let raw := i*315 + (if os = .windows then 2^40 else 0)
      let fd := word raw
      let native : ShellAddress.NativeValue :=
        ⟨if i%11 = 0 then 15 else if v6 then 28 else 16,
          ShellSockaddr.familyPrefix os v6,0x3412,0x0100007f,12,13⟩
      let d : Response := match i/10%5 with
        | 0 => .openError 13
        | 1 => .bindError fd 48
        | 2 => .listenError fd 12
        | 3 => .nameError fd 22
        | _ => .bound fd native
      let out := reference os q d
      let err : Word := if count ≥ 4 then (if os = .windows then 10022 else 22)
        else match i/10%5 with
        | 0 => 13
        | 1 => 48
        | 2 => 12
        | 3 => 22
        | _ => 0
      let transfer := if count ≥ 4 || i/10%5 = 0 then Resource.unchanged
        else if i/10%5 = 4 then .install count fd else .close fd
      unless out.resource == transfer && (options q).length == (if v6 then 2 else 1) do
        throw (IO.userError s!"ownership {i}")
      if err = 0 then
        let addr := if i%11 = 0 then [0,0,0,0] else if v6 then [6,0x1234,12,13] else [4,0x1234,0x0100007f,0]
        unless resultWords out == [0] ++ addr && newCount q out == count+1 do
          throw (IO.userError s!"publication {i}")
      else
        unless resultWords out == [err,0,0,0,0] && newCount q out == count do
          throw (IO.userError s!"unexpected change {i}")
  IO.println "PASS 6144 reference cases for TCP listener setup"
