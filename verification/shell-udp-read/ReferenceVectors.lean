import Models.ShellUdpReadPlan

open Libp2p Libp2p.ShellUdpRead

def packet (i : Nat) (layout : ShellSockaddr.Layout) (valid : Bool) : Reply :=
  let n := if i%16 = 0 then 0 else if i%16 = 1 then 2048 else i*239%2048
  let header := if layout = .macos then 0x210 else 2
  let src : ShellAddress.NativeValue := ⟨if valid then 16 else 15, header,0x3412,0x0100007f,0,0⟩
  ⟨(List.range n).map (fun j => BitVec.ofNat 8 (i+j)), some src⟩

def main : IO Unit := do
  for os in [ShellSockaddr.Layout.linux,.macos,.windows] do
    for i in [:512] do
      let d := packet i os true
      let n := d.bytes.length
      let count := if i%3 = 0 then 2 else 1
      let sz := (n+71)/8*8
      let q : Request := ⟨24+4224,24,0,i%4,53⟩
      let missing : Reply := ⟨[],none⟩
      let service : Service := fun c => if c < 24+count*sz then d else missing
      let drain := reference os q service
      let bad := reference os q (fun _ => packet i os false)
      let short := reference os {q with extent := 2128} service
      let more := decide (count*sz ≤ 2112)
      unless attempts short = 0 && attempts bad = 1 && (finalRequest bad q).count = 0 &&
          attempts drain = count + (if more then 1 else 0) &&
          (finalRequest drain q).count = count*sz do
        throw (IO.userError s!"receive count {i}")
      let mut walk := drain
      for _ in [:count] do
        match walk with
        | .received r a tail =>
          unless record q a r.bytes.length == [word sz,24,word (i%4),4,0x1234,0x0100007f,0,word n] &&
              r.bytes == d.bytes do
            throw (IO.userError s!"datagram {i}")
          walk := tail
        | _ => throw (IO.userError s!"early stop {i}")
  IO.println "PASS 1536 UDP reference cases (short list, invalid sender, one or two datagrams)"
