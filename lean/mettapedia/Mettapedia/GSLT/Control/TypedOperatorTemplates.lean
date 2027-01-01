module

public import Mettapedia.GSLT.Control.OperatorTemplates
public import Mettapedia.GSLT.LanguageDef.TypedBoundSubstitution
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-!
# Sort checking of operation templates

Typing at the formal arguments suffices for arbitrary open inputs.
The argument sort alone does not determine the representation of a
binding port. A template can forward a source binder intact to a
target binder field. A source field allowing all terms of an arrow
sort cannot in general be used that way.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates.Typing

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute substituteList_eq_map)
open LanguageDef.WellSorted

variable {l k : Syntax.LanguageDef.Source} {free : FreeTypeContext}
  {Γ Δ : List TypeExpr} {ps qs : List TermParam} {xs : List Pattern}

def permits : TermParam → TermParam → Bool
  | _,.simple .. => true
  | .abstractionNamed ..,.abstractionNamed .. => true
  | .multiAbstractionNamed ..,.multiAbstractionNamed .. => true
  | _,_ => false

theorem permits_iff (p q : TermParam) :
    permits p q ↔ ∀ x, MatchesParameterRepresentation p x → MatchesParameterRepresentation q x := by
  constructor
  · intro ok x yes
    cases p <;> cases q <;> try contradiction
    all_goals cases x <;> simp_all [MatchesParameterRepresentation]
  · intro all
    cases p with
    | simple =>
      have test := all (.bvar 0) trivial
      cases q <;> first | rfl | contradiction
    | abstractionNamed =>
      have test := all (.lambda none (.bvar 0)) trivial
      cases q <;> first | rfl | contradiction
    | multiAbstractionNamed =>
      have test := all (.multiLambda 1 [] (.bvar 0)) trivial
      cases q <;> first | rfl | contradiction

def accepts (ps : List TermParam) (p : TermParam) : Pattern → Bool
  | .bvar i => ps[i]?.any fun q => permits q p
  | x => matchesParameterRepresentation? p x

theorem argument {i : Nat} {p : TermParam} (h : ArgumentsHaveTypes k free Γ xs ps)
    (atArg : ps[i]? = some p) :
    MatchesParameterRepresentation p (slots xs i) ∧
      ∃ s, parameterType? p = some s ∧ HasType k free Γ (slots xs i) s := by
  induction ps generalizing xs i with
  | nil => simp at atArg
  | cons a ps ih =>
    cases h with
    | @cons _ x rest _ _ _ shape ty head tail =>
      cases i with
      | zero => cases atArg;exact ⟨shape,_,ty,head⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at atArg
        have inside : i < rest.length := by
          rw [tail.length_eq]
          exact (List.getElem?_eq_some_iff.mp atArg).1
        have same : slots (x :: rest) (i+1) = slots rest i := by
          simp [slots,List.getElem?_eq_getElem inside]
        rw [same]
        exact ih tail atArg

theorem accepted {p : TermParam} {x : Pattern} (h : ArgumentsHaveTypes k free Γ xs ps)
    (ok : accepts ps p x) : MatchesParameterRepresentation p (substitute (slots xs) x) := by
  cases x with
  | bvar i =>
    cases read : ps[i]? with
    | none => simp [accepts,read] at ok
    | some q =>
      rw [accepts,read,Option.any_some] at ok
      exact (permits_iff q p).mp ok _ (argument h read).1
  | _ =>
    apply matchesParameterRepresentation_substituteBound
    exact (matchesParameterRepresentation?_eq_true_iff ..).mp ok

def assignment (h : ArgumentsHaveTypes k free Γ xs ps)
    (types : ps.mapM parameterType? = some Δ) : TypedBoundAssignment k free Δ Γ where
  assignment := slots xs
  typed := by
    intro j s read
    have pairs := List.mapM_eq_some_iff_forall₂.mp types
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp read
    have atSource : j < ps.length := by rwa [pairs.length_eq]
    have ty := pairs.get atSource inside
    obtain ⟨u,stored,typed⟩ := (argument h (List.getElem?_eq_getElem atSource)).2
    have same : u = Δ[j] := Option.some.inj (stored.symm.trans ty)
    exact same ▸ typed

theorem atInputs {x : Pattern} {s : TypeExpr}
    (h : ArgumentsHaveTypes k free Γ xs ps) (types : ps.mapM parameterType? = some Δ)
    (valid : checkHasType k .empty Δ x s) : HasType k free Γ (substitute (slots xs) x) s := by
  let id : TypedAssignment k .empty free Δ :=
    ⟨LanguageDef.ContextSubstitution.identity,fun e => by contradiction⟩
  have broad : HasType k free Δ x s := by
    simpa only [id,LanguageDef.ContextSubstitution.substituteAt_identity,List.nil_append] using
      HasType.substituteAt (inner := []) id (checkHasType_sound valid)
  exact HasType.substituteBound (assignment h types) broad

/- At each target application consult the target grammar. At other
nodes use the ordinary checker, whose binder and collection rules
already account for local variables. -/
mutual
def check (k : Syntax.LanguageDef.Source) (ps : List TermParam) (Δ : List TypeExpr) :
    Pattern → TypeExpr → Bool
  | .apply op args,s => k.terms.any fun r =>
    op == r.label && s == .base r.category && !usesBareCollection? r &&
      fields k ps Δ args r.params
  | x,s => checkHasType k .empty Δ x s
termination_by structural x _ => x

def fields (k : Syntax.LanguageDef.Source) (ps : List TermParam) (Δ : List TypeExpr) :
    List Pattern → List TermParam → Bool
  | [],[] => true
  | x :: more,p :: rest =>
    accepts ps p x && (parameterType? p).any (check k ps Δ x) && fields k ps Δ more rest
  | _,_ => false
termination_by structural xs _ => xs
end

theorem field_types {ys : List Pattern}
    (h : ArgumentsHaveTypes k free Γ xs ps) (ok : fields k ps Δ ys qs)
    (typed : ∀ x ∈ ys, ∀ s, check k ps Δ x s → HasType k free Γ (substitute (slots xs) x) s) :
    ArgumentsHaveTypes k free Γ (ys.map (substitute (slots xs))) qs := by
  induction ys generalizing qs with
  | nil => cases qs <;> first | exact .nil | contradiction
  | cons y ys ih =>
    cases qs with
    | nil => contradiction
    | cons p tail =>
      rw [fields] at ok
      obtain ⟨⟨shape,inferred⟩,remaining⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
      cases t : parameterType? p with
      | none => rw [t] at inferred; contradiction
      | some a =>
        rw [t,Option.any_some] at inferred
        exact .cons (accepted h shape) t (typed _ List.mem_cons_self _ inferred)
          (ih remaining (fun x mem => typed x (List.mem_cons_of_mem _ mem)))

theorem sound (h : ArgumentsHaveTypes k free Γ xs ps) (types : ps.mapM parameterType? = some Δ)
    {x : Pattern} {s : TypeExpr} (ok : check k ps Δ x s) :
    HasType k free Γ (substitute (slots xs) x) s := by
  induction x using Pattern.inductionOn generalizing s with
  | happly op ys ih =>
    rw [check] at ok
    obtain ⟨r,inK,valid⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at valid
    obtain ⟨⟨⟨rfl,rfl⟩,ordinary⟩,all⟩ := valid
    rw [substitute,substituteList_eq_map]
    exact .constructor inK (fun bare => Bool.false_ne_true
      (ordinary.symm.trans ((usesBareCollection?_eq_true_iff _).mpr bare)))
      (field_types h all ih)
  | _ => exact atInputs h types ok

#print axioms permits_iff
#print axioms sound

end Mettapedia.GSLT.Control.OperatorTemplates.Typing
