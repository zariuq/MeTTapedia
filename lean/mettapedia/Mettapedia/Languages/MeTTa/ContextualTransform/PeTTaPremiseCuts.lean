module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaBoundPremises
public import Mettapedia.GSLT.Dynamics.EditableContinuation

/-!
# A cut after a producer and before its consumer

The local packet is the saved environment paired with the particular
answer. The rest of the producer is still a search. It is resumed in
the world left by this consumer. An edit changes only the consumer of
this occurrence. The earlier bindings can themselves be open values.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaPremiseCuts

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Bindings
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open Mettapedia.GSLT.Dynamics.EditableContinuation (Cut Ticket)
open PeTTaWorldSemantics.Search (pure)
open PeTTaBoundPremises (perform)
open Interpretation (Handler)

variable {Op : Type → Type → Type 1} {Γ R S U V : Type}
  (H : Handler Op (Search S))

/-- Drop proof records only at the return to a value observer. -/
def invoke (p : Body Op Γ R) (g : Γ) : Search S R :=
  (perform H p g).bind fun t => pure (RuleSyntax.Bindings.Search.Last p t)

theorem ret (e : Expr Γ R) (g : Γ) : invoke H (.ret e) g = pure (e.get g) :=
  PeTTaWorldSemantics.Search.pure_bind _ _

theorem bind (op : Op U V) (x : Expr Γ U) (rest : Body Op (Γ × V) R) (g : Γ) :
    invoke H (.bind op x rest) g =
      (H op (x.get g)).bind (fun v => invoke H rest (g,v)) := by
  let tr := fun v => perform H rest (g,v)
  let cons : V → RuleSyntax.Bindings.Search.Trace rest →
      Search S (RuleSyntax.Bindings.Search.Trace (.bind op x rest)) := fun v t => pure ⟨v,t⟩
  let observe := fun t => pure (World := S) (RuleSyntax.Bindings.Search.Last (.bind op x rest) t)
  change ((H op (x.get g)).bind (fun v => (tr v).bind (cons v))).bind observe = _
  rw [PeTTaWorldSemantics.Search.bind_assoc]
  congr 1
  funext v
  rw [PeTTaWorldSemantics.Search.bind_assoc]
  change _ = (tr v).bind _
  congr 1

/-- Apply the selected consumer to the saved answer, then use the
original consumer on all later producer answers. -/
def resume (g : Γ) (first : V) (later : Search S V)
    (selected original : Body Op (Γ × V) R) (world : S) : Trace S R :=
  (invoke H selected (g,first) world).append
    (later.bind fun v => invoke H original (g,v))

/-- Opening a cut and resuming it immediately recovers the whole search,
including its residual as a function of subsequent worlds. -/
theorem first_cut (op : Op U V) (x : Expr Γ U) (rest : Body Op (Γ × V) R) (g : Γ)
    {w here : S} {v : V} {later : Search S V}
    (seen : H op (x.get g) w = .answer v here later) :
    invoke H (.bind op x rest) g w = resume H g v later rest rest here := by
  rw [bind]
  change (H op (x.get g) w).bind _ = _
  rw [seen]
  rfl

theorem first_effect (g : Γ) (v : V) (later : Search S V)
    (selected original : Body Op (Γ × V) R) (world : S) :
    (resume H g v later selected original world).drain =
      let head := (invoke H selected (g,v) world).drain
      let tail := (later.bind fun a => invoke H original (g,a)) head.2
      (head.1 ++ tail.drain.1,tail.drain.2) := Trace.drain_append ..

namespace Edit

open Mettapedia.GSLT.Dynamics.EditableContinuation (replace view)
variable {C : Type} (decode : C → Body Op (Γ × V) R)
  (atCut : Cut (Γ × V) C S R) (later : Search S V) (original : C)

/-- The residual producer stays live. The list-based queue of the
editable continuation is used separately for already prepared packets. -/
def pending :=
  resume H atCut.current.packet.1 atCut.current.packet.2 later
    (decode atCut.current.code) (decode original) atCut.world

theorem replacement (allow : S → Γ × V → C → Bool) (c : C)
    (ok : allow atCut.world atCut.current.packet c = true) :
    pending H decode (replace atCut allow (view atCut).1 c) later original =
      resume H atCut.current.packet.1 atCut.current.packet.2 later
        (decode c) (decode original) atCut.world := by
  simp [pending,replace,ok]

theorem stale (allow : S → Γ × V → C → Bool) (c : C) (t : Ticket)
    (wrong : t ≠ (view atCut).1) :
    pending H decode (replace atCut allow t c) later original =
      pending H decode atCut later original := by
  rw [Mettapedia.GSLT.Dynamics.EditableContinuation.stale_unchanged _ _ _ _ wrong]

end Edit
end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaPremiseCuts
