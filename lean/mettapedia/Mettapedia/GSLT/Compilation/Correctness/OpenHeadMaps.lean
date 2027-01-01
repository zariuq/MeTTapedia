module

public import Mettapedia.GSLT.Compilation.Correctness.OpenHeadRules
public import Mettapedia.GSLT.Control.TemplateFrames
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearch

/-!
# Checking a root image once at its parameters

A proposed interpretation specifies a target rule number for each
source declaration. At the formal arguments, run the source rule and
transport the two terms. Run the chosen target rule on the transported
input and compare its output with the transported result.
Substitution shows that success at this single generic instance suffices
for every open application. The target need not contain the source
operator or an alias for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ContextSubstitution (substitute)
open Control.OperatorTemplates (Action term substitution)

variable {r t : RewriteRule} {l k : Syntax.LanguageDef.Source} {f : Action}

/-- Once the right sides have been checked for substitution stability
we can test an image entirely on formal arguments. -/
def passes (f : Action) (r t : RewriteRule) : Bool :=
  match read r, read t with
  | some a,some _ =>
    (run r a.subject).any fun y => decide (run t (term f a.subject) = some (term f y))
  | _,_ => false

theorem passes_iff :
    passes f r t ↔ (∃ h, read r = some h) ∧ (∃ h, read t = some h) ∧
      ∀ x y, run r x = some y → run t (term f x) = some (term f y) := by
  unfold passes
  cases a : read r with
  | none => simp
  | some h =>
    cases b : read t with
    | none => simp
    | some g =>
      obtain ⟨v,generic⟩ := h.generic
      simp only [generic,Option.any_some,decide_eq_true_eq,Option.some.injEq,exists_eq',
        true_and]
      constructor
      · intro mapped x y source
        obtain ⟨σ,z,hit,rfl,rfl⟩ := h.factor source
        obtain rfl := Option.some.inj (hit.symm.trans generic)
        rw [substitution,substitution]
        exact natural g mapped _
      · intro all
        exact all _ _ generic

/-- Each position is checked separately, including repeated rule
declarations. Extra rules in the receiver do not affect the test. -/
def reads (f : Action) (order : List Nat) (l k : Syntax.LanguageDef.Source) : Bool :=
  decide (order.length = l.rewrites.length) &&
  (List.finRange l.rewrites.length).all fun i =>
    (order[i.val]?.bind fun j => k.rewrites[j]?).any (passes f (l.rewrites.get i))

variable {order : List Nat}

theorem checked (ok : reads f order l k) {i : Nat} (atSource : l.rewrites[i]? = some r) :
    ∃ j t, order[i]? = some j ∧ k.rewrites[j]? = some t ∧ passes f r t := by
  obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp atSource
  obtain rfl := same
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ⟨i,inside⟩ (List.mem_finRange _)
  simp only [List.get_eq_getElem] at good
  cases hit : order[i]?.bind (fun j => k.rewrites[j]?) with
  | none => rw [hit] at good; contradiction
  | some t =>
    rw [hit] at good
    obtain ⟨j,eq,out⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨j,t,eq,out,good⟩

/-- Recover the target match to construct the target proof. Its
binding order can be entirely different from the source order. -/
def replay (target : Syntax.LanguageDef.Source) (j : Nat) (input : Pattern) : Option Witness := do
  let chosen ← target.rewrites[j]?
  let [bs] := Inputs.schematic.matchLeft chosen input | none
  return .rule j bs []

variable {env next : Engine.RelationEnv} {first last : InternalBoundaryPolicy}
  {x y : Pattern} {d : Witness} {j : Nat}

theorem replay_ok (h : Shape t) (whereAt : k.rewrites[j]? = some t) (hit : run t x = some y) :
    ∃ w, replay k j x = some w ∧ Inputs.StepValid .schematic next k x w y last := by
  unfold run at hit
  split at hit
  next bs found =>
    have mem : bs ∈ Inputs.schematic.matchLeft t x := by rw [found];exact List.mem_singleton_self _
    refine ⟨.rule j bs [],by simp [replay,whereAt,found],?_⟩
    cases last with
    | presentation =>
      exact .rule whereAt mem (by rw [h.premises];exact .nil _) hit
    | equational =>
      exact .equationalRule whereAt mem (by rw [h.premises];exact .equationalNil _) hit
    | presented =>
      exact .presentedRule whereAt mem (by rw [h.premises];exact .presentedNil _) hit
  next => contradiction

theorem occurrence (ok : reads f order l k)
    (w : Inputs.StepValid .schematic env l x d y first) :
    ∃ i bs j w', d = .rule i bs [] ∧ order[i]? = some j ∧
      replay k j (term f x) = some w' ∧
      Inputs.StepValid .schematic next k (term f x) w' (term f y) last := by
  cases w with
  | rule decl captured guarded output
  | equationalRule decl captured guarded output
  | presentedRule decl captured guarded output =>
    obtain ⟨j,t,source,target,accepted⟩ := checked ok decl
    obtain ⟨⟨h,_⟩,⟨g,_⟩,all⟩ := passes_iff.mp accepted
    rw [h.premises] at guarded
    cases guarded
    have result := all _ _ ((run_iff h _ _).mpr ⟨_,captured,output⟩)
    obtain ⟨w,yes,valid⟩ := replay_ok (next := next) (last := last) g target result
    exact ⟨_,_,j,w,rfl,source,yes,valid⟩

theorem contracts (ok : reads f order l k) (p : StepWith first env l x y) :
    StepWith last next k (term f x) (term f y) := by
  obtain ⟨w,valid⟩ := p
  obtain ⟨_,_,_,out,_,_,_,proof⟩ := occurrence (next := next) (last := last) ok valid
  exact ⟨out,proof⟩

#print axioms passes_iff
#print axioms occurrence
#print axioms contracts

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
