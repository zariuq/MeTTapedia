module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FiringClosure

/-!
# Derivations of contextual firings

The witness of a rule application is the selected firing, its common contextual
assignment and the admitted observations. The ordered premise positions and
call traces are those of the general ordered inference system.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.FiringClosure

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax

universe uO uT uH uE uOcc u

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}
  {P : RuleSyntax.Program.{uO, uT, u} Tm} {Request Value : Type u}

variable (X : Frames Tm Hom) (world : Request → RuleSyntax.State Tm O) {b : Obj}
  (label : Request → Value → Tm b)

abbrev derivationSignature := (orderedRules (E := E) (P := P) X world label).signature

abbrev Derivation (q : Request) (v : Value) :=
  (orderedRules (E := E) (P := P) X world label).Derivation q v

/-- Read the call trace while the derivation keeps the selected occurrences. -/
noncomputable def Derivation.trace {q : Request} {v : Value}
    (proof : Derivation (E := E) (P := P) X world label q v) : OrderedRuleSystem.Trace Request Value P.Site :=
  OrderedRuleSystem.Derivation.trace (orderedRules (E := E) (P := P) X world label) proof

variable [DecidableEq Value]

theorem Derivation.evaluation {q : Request} {v : Value}
    (proof : Derivation (E := E) (P := P) X world label q v) :
    Evaluation (calls (E := E) (P := P) X world label) (.call q) v
      (Derivation.trace X world label proof) :=
  OrderedRuleSystem.Derivation.evaluation (orderedRules (E := E) (P := P) X world label) proof

/-- Completed walks preserve the selected rule sites and the order of the
premise proofs. -/
theorem walk_iff_derivation_trace (q : Request) (v : Value) (path : OrderedRuleSystem.Trace Request Value P.Site) :
    Walk (calls (E := E) (P := P) X world label) ⟨.call q, []⟩ path ⟨.returned v, []⟩ ↔
      ∃ proof : Derivation (E := E) (P := P) X world label q v,
        Derivation.trace X world label proof = path :=
  (orderedRules (E := E) (P := P) X world label).walk_iff_derivation_trace q v path

/-- Having a derivation is membership in the least firing closure. -/
theorem nonempty_derivation_iff_firing_closure (q : Request) (v : Value) :
    Nonempty (Derivation (E := E) (P := P) X world label q v) ↔
      (consequence (E := E) (P := P) X world label).lfp q v := by
  rw [← consequence_eq]
  exact (orderedRules (E := E) (P := P) X world label).nonempty_derivation_iff_leastModel q v

#print axioms walk_iff_derivation_trace
#print axioms nonempty_derivation_iff_firing_closure

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.FiringClosure
