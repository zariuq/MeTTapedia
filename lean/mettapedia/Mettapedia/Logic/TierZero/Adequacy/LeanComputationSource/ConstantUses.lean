module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberLevelCount
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicTests

/-!
# An arity obstruction at any constant occurrence

Constant uses in the submitted text are checked before reduction.
In particular a discarded argument and an annotation on a let both
remain visible to the test. The universes are those of the occurrence,
not those of the surrounding declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open ReadbackTerms (Entered)
open IndependentWitnesses (Entry)
open HeadDirectory (Target)
open TypeGeneration (Generation)

namespace ConstantArity

/-- Only written constant occurrences, including repetitions. The
owner of a projection and a literal's implicit operations have their
own formation conditions. -/
def references : Expr → List (Name × List VLevel)
  | .const c ls => [(c,ls)]
  | .app a b | .lam a b | .forallE a b => references a ++ references b
  | .letE A v b => references v ++ (references A ++ references b)
  | .proj _ _ x => references x
  | .sort _ | .lit _ | .bvar _ => []

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} {P : Name → Prop} {c : Name} {ls : List VLevel}
    {ci : ConstInfo} {m : Target} {n : Nat}

theorem occurrence (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (typed : Revision.Derives t U s Γ x x T) (atUse : (c,ls) ∈ references x) :
    ∃ info, Entry t U s c ls ls info := by
  induction x generalizing Γ T with
  | bvar | lit | sort => cases atUse
  | const =>
    obtain ⟨_,shape,_⟩ := (ok.recover ctx typed).1
    cases shape with
    | constant hit safe wf _ legal count same =>
      cases List.mem_singleton.mp atUse
      exact ⟨_,hit,safe,wf,legal,legal,same.length_eq.symm.trans count,forall₂_equiv_refl _⟩
  | app _ _ fn arg =>
    obtain ⟨_,_,a,b,_⟩ := ok.application ctx typed
    exact (List.mem_append.mp atUse).elim (fn ctx a) (arg ctx b)
  | lam _ _ dom body | forallE _ _ dom body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    clear path
    cases shape
    rename_i a b
    exact (List.mem_append.mp atUse).elim (dom ctx a) (body (.formed ctx a) b)
  | letE _ _ _ dom value body =>
    obtain ⟨_,shape,_⟩ := (ok.recover ctx typed).1
    cases shape with
    | define a v b =>
      rcases List.mem_append.mp atUse with first | rest
      · exact value ctx v first
      · exact (List.mem_append.mp rest).elim (dom ctx a) (body (.defined ctx v) b)
  | proj _ _ _ receiver =>
    obtain ⟨_,_,pick,_⟩ := ok.projection ctx typed
    exact receiver ctx pick.subject atUse

theorem absent (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (atUse : (c,ls) ∈ references x) (missing : t.visible.lookup c = none) :
    ¬ Revision.Derives t U s Γ x y T := by
  intro typed
  obtain ⟨_,seen⟩ := occurrence ok ctx (typed.trans typed.symm) atUse
  cases missing.symm.trans seen.seen

theorem wrong_count (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (atUse : (c,ls) ∈ references x) (hit : t.visible.lookup c = some ci)
    (placed : m.placed n) (layout : ci.uvars = n + m.extra)
    (different : m.inspect n ls ≠ .eq) : ¬ Revision.Derives t U s Γ x y T := by
  intro typed
  obtain ⟨_,info⟩ := occurrence ok ctx (typed.trans typed.symm) atUse
  obtain rfl := Option.some.inj (info.seen.symm.trans hit)
  exact different ((Target.exact_count placed).mpr (info.arity.trans layout))

open RawArticle (CheckTerm)

def uses : CheckTerm → List (Name × List VLevel)
  | .formation _ A => references A
  | .typing _ v A => references v ++ references A

/-- Both the expression and its requested type have the arity
property, even when the typing rule does not check the latter
directly. The type follows from validity of reference judgments. -/
theorem inspection {q : CheckTerm} (ok : Generation t .safe)
    (atUse : (c,ls) ∈ uses q) (hit : t.visible.lookup c = some ci)
    (placed : m.placed n) (layout : ci.uvars = n + m.extra)
    (different : m.inspect n ls ≠ .eq) :
    ¬ (PublicArticle.Test.term q).holds t := by
  let names : Name → Prop := fun _ => False
  have contradiction {U : Nat} {a A : Expr} (mem : (c,ls) ∈ references a)
      (proof : Revision.Derives t U .safe [] a a A) : False :=
    wrong_count ok (P := names) .initial mem hit placed layout different proof
  cases q with
  | formation U A =>
    rintro ⟨_,typed⟩
    exact contradiction atUse typed
  | typing U v A =>
    intro typed
    rcases List.mem_append.mp atUse with left | right
    · exact contradiction left typed
    · obtain ⟨_,formed⟩ := TypeFormation.validity ok.closed ok.types typed .empty
      exact contradiction right formed

end ConstantArity

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
