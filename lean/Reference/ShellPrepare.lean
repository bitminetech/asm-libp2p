import Reference.ShellFcntl

namespace Libp2p.ShellPrepare

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Flags := ShellFcntl.Flags
abbrev Code := BitVec 32

inductive Stage | nonblock | cloexec | noSigpipe
  deriving DecidableEq

def setter (fd : Word) (first : Bool) : ShellFcntl.Request :=
  if first then ⟨fd,4,4⟩ else ⟨fd,2,1⟩

structure Options where
  descriptor : Flags
  noSigpipe : Bool
  deriving DecidableEq

structure Result where
  value : Word
  options : Options
  error : Option Code
  deriving DecidableEq

def finish (old : Options) (rc err : Code) : Result :=
  ⟨rc.setWidth 64, if rc = 0 then {old with noSigpipe := true} else old,
   if rc = 0 then none else some err⟩

def change (fd : Word) (first : Bool) (old : Options) (rc err : Code) : Result :=
  let r := ShellFcntl.reference (setter fd first) old.descriptor rc err
  ⟨r.result, {old with descriptor := r.flags}, r.error⟩

inductive Action
  | control (request : ShellFcntl.Request)
  | setNoSigpipe (fd : Word)
  deriving DecidableEq

inductive Conversation
  | done (result : Result)
  | issue (action : Action) (resume : Code → Code → Conversation)

def finalOption (fd : Word) (old : Options) :=
  Conversation.issue (.setNoSigpipe fd) (fun rc err => .done (finish old rc err))

def control (fd : Word) (first : Bool) (old : Options) (next : Options → Conversation) :=
  Conversation.issue (.control (setter fd first)) fun rc err =>
    let r := change fd first old rc err
    if rc = 0 then next r.options else .done r

def second (fd : Word) (old : Options) := control fd false old (finalOption fd)
def reference (fd : Word) (old : Options) := control fd true old (second fd)

end Libp2p.ShellPrepare
