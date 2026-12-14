import Reference.ShellEvent

namespace Libp2p.ActionReserve

/-- Action and event lists share the aligned record format. Reserving storage
    does not publish an action or transfer ownership to a consumer. -/
abbrev Request := ShellEvent.Request
abbrev status := ShellEvent.status
abbrev reference := ShellEvent.reference
abbrev appendRecord {M : Type} := @ShellEvent.appendRecord M

end Libp2p.ActionReserve
