module

public import Mettapedia.GSLT.Compilation.DispatchSourceResolution
public import Mettapedia.GSLT.Compilation.FiniteServiceReplies

/-! # Universal publication at the source of a dispatch -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchSourceResolution
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open FiniteServiceReplies (EveryReply)

/-- All maximal source executions must receive a suitable first reply at
each requested service. An infinite wait in a guard can violate this
judgment even when every published result satisfies the final predicate. -/
def MustResolve (s : Source) : List String → Pattern → (Result → Prop) → Prop
  | [],w,accept => accept (.exhausted,w)
  | arm::rest,w,accept => EveryReply (Step s.env s.language) s.guardReply (s.guardTerm arm w) fun
    | .pending => accept (.pending arm,w)
    | .no => MustResolve s rest w accept
    | .yes => EveryReply (Step s.env s.language) s.trialReply (s.trialTerm arm w) fun
      | (none,v) => MustResolve s rest (s.mode.isolation.afterFailure w v) accept
      | (some a,v) => accept (.commit arm a,s.mode.afterSuccess w v)

end Mettapedia.GSLT.Compilation.DispatchSourceResolution
