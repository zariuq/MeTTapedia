module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AuthoredPaths
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InferredPaths

/-!
# Resolving the action on each declared rule

An explicit interpretation fixes a receiving rule or gives a path.
Only an omitted entry leaves the choice of derivation to the search.
This module checks open goals, before there is any question from a
client. The resulting rule images therefore apply at every substitution.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Goal RuleTree RulePath)
open LbnfDecode (Decode)
open WrittenPath (Positions connects)
open Motion.OpenSearch (choices)

variable {m : Nat} {A B : Program} {Δ : Context m}

def rewriteName (s : MovementTelescopes.Site) : Option String := do
  let .movement r := s.statement | none
  guard (!r.producesEquation)
  return r.label

def rewritePairs (A : Program) (h : Hop) : Decode (List (String × Atom)) := do
  match h.actions with
  | [] => return []
  | [sectionData] =>
    let rows ← fields "rewrites" sectionData
    unique (← rows.mapM fun row => do
      let .expression [.grounded (.string key),body] := row
        | throw "expected a rule name and its image"
      unless key ∈ A.source.sites.filterMap rewriteName do throw s!"unknown rewrite {key}"
      return (key,body))
  | _ => throw "expected one rewrite section"

def positions (a : ActionOf A B) (ps : List (Goal A.root.judgments m)) : Positions B m :=
  ps.map fun q => if plain q then some (a.val.goal q) else none

theorem parents (a : ActionOf A B) (ps : List (Goal A.root.judgments m)) :
    (positions a ps).filterMap id = sourceGoals a ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold positions sourceGoals at ih ⊢
    simp only [List.filterMap_map] at ih ⊢
    cases kind : plain p <;> simp [kind] <;> exact ih

/-- At the root, a name fixes the choice of declaration. Intermediate
goals of this declaration may use any of the available hypotheses. -/
def byName (B : Program) (Δ : Context m) (ps : Positions B m) (rank : Nat)
    (label : String) (q : Goal B.root.judgments m) : Bool :=
  (choices B m rank).any fun u =>
    decide ((B.root.original u.1).statement.name = label) &&
    Motion.OpenSearch.fits B Δ rank (Motion.OpenSearch.search B Δ (ps.filterMap id) rank) q u

theorem byName_tree {ps : Positions B m} {k : Nat} {label : String}
    {q : Goal B.root.judgments m} (ok : byName B Δ ps k label q) :
    RuleTree B Δ (ps.filterMap id) q := by
  obtain ⟨_,_,accepted⟩ := List.any_eq_true.mp ok
  exact Motion.OpenSearch.fits_tree (Bool.and_eq_true_iff.mp accepted).2
    (fun _ known => Motion.OpenSearch.tree (Motion.OpenSearch.sound known))

def resolve (B : Program) (Δ : Context m) (names : List String) (ps : Positions B m)
    (rank : Nat) (q : Goal B.root.judgments m) : Option Atom → Bool
  | none => Motion.OpenSearch.inferred B Δ (ps.filterMap id) rank q
  | some (.grounded (.string name)) => byName B Δ ps rank name q
  | some body =>
    match q with
    | .step x y => (WrittenPath.fromDeclaration B Δ names x y body).toOption.any fun path =>
      decide (x = path.1) && connects B Δ ps rank y x path.2
    | _ => false

theorem resolved {ps : Positions B m} {k : Nat} {names : List String}
    {q : Goal B.root.judgments m} {body : Option Atom}
    (ok : resolve B Δ names ps k q body) : Derivation B Δ (ps.filterMap id) q := by
  unfold resolve at ok
  split at ok
  · rcases Motion.OpenSearch.inferred_sound ok with tree | ⟨_,_,rfl,steps⟩
    · exact .tree tree
    · exact .chain (steps.append (.refl _))
  · exact .tree (byName_tree ok)
  · split at ok
    · obtain ⟨_,_,passed⟩ := (Option.any_eq_true _ _).mp ok
      exact .chain (WrittenPath.chain (.refl _) (Bool.and_eq_true_iff.mp passed).2)
    · contradiction

/-- Formal parameters enter the context in declaration order. The
most recently declared one has de Bruijn index zero. -/
def checkAt (a : ActionOf A B) (rows : List (String × Atom)) (rank : Nat)
    (i : A.root.Index) : Bool :=
  let site := A.root.original i
  let r := A.root.atIndex i
  (Motion.rootRequests A.root i).any fun ps =>
    (Motion.clause site.statement).any fun c =>
      resolve B (ConstantExpansion.expandCtx a.val.symbols r.telescope)
        (c.arguments.map (·.name)).reverse (positions a ps) rank (a.val.goal r.conclusion)
        ((rewriteName site).bind fun name => rows.lookup name)

theorem at_site {a : ActionOf A B} {rows : List (String × Atom)} {k : Nat}
    {i : A.root.Index} (ok : checkAt a rows k i) : RootImage a i := by
  obtain ⟨ps,formed,checked⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨_,_,done⟩ := (Option.any_eq_true _ _).mp checked
  refine ⟨ps,Motion.rootRequests_sound formed,?_⟩
  rw [← parents]
  exact resolved done

def checkedRoots (a : ActionOf A B) (h : Hop) (rank : Nat) : Bool :=
  (rewritePairs A h).toOption.any fun rows =>
    (List.finRange A.root.source.sites.length).all (checkAt a rows rank)

theorem all_sites {a : ActionOf A B} {h : Hop} {k : Nat} (ok : checkedRoots a h k) :
    ∀ i, RootImage a i := by
  obtain ⟨_,_,every⟩ := (Option.any_eq_true _ _).mp ok
  exact fun i => at_site (List.all_eq_true.mp every i (List.mem_finRange _))

#print axioms resolved
#print axioms all_sites

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
