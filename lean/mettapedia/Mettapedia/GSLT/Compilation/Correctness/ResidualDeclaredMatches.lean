module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.GSLT.LanguageDef.EquationPremiseStability

/-!
# Residual tests preserve declared matches

The rule argument of the scoped matcher is queried at occurrence paths.
A lowered premise keeps the same subject at the same path. This suffices
for both orientations, including nonempty dependency spines, collection
suffixes and repeated occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding OrderedQueries

open ScopedRuleMatching ScopedEquationExecution
open ContextualStep Match
open Mettapedia.GSLT.LanguageDef.EquationSemantics

section Occurrences

variable (k : Nat) (r : RewriteRule) (b : RuleBindingSpec) (m : Nat) (s : RulePatternSite)
  (eq : String → Pattern → Pattern → Bool) (op : Pattern → Pattern → Pattern)

mutual

theorem matching (p t : Pattern) (path : List Nat) (depth : Nat) (bs : Assignment) :
    matchAtWith eq (rule k r) b m s path depth bs p t =
      matchAtWith eq r b m s path depth bs p t := by
  cases p with
  | collection kind contents suffix =>
    cases t <;> cases suffix <;>
      simp only [matchAtWith] <;>
      simp only [captureRestWith?,captureWith?,arguments,rows,chooseBag]
  | _ =>
    cases t <;> simp only [matchAtWith] <;> simp only [captureWith?,arguments,matching,rows]
termination_by structural p

theorem rows (ps ts : List Pattern) (path : List Nat) (depth : Nat) (bs : Assignment) (i : Nat) :
    matchArgsAtWith eq (rule k r) b m s path depth bs i ps ts =
      matchArgsAtWith eq r b m s path depth bs i ps ts := by
  cases ps <;> cases ts <;> simp only [matchArgsAtWith]
  simp only [matching, rows]
termination_by structural ps

theorem chooseBag (ps ts : List Pattern) (path : List Nat) (depth : Nat) (bs : Assignment) (i : Nat)
    (x : Option String) (kind : CollType) :
    matchBagAtWith eq (rule k r) b m s path depth bs i ps x kind ts =
      matchBagAtWith eq r b m s path depth bs i ps x kind ts := by
  cases ps <;> cases x <;>
    simp only [matchBagAtWith] <;>
    simp only [captureRestWith?,captureWith?,arguments,matching,chooseBag]
termination_by structural ps

end

mutual

theorem instantiation (p : Pattern) (path : List Nat) (depth : Nat) (bs : Assignment) :
    instantiateWith? op (rule k r) b m s path depth bs p =
      instantiateWith? op r b m s path depth bs p := by
  cases p <;> simp only [instantiateWith?,arguments,instantiation,instantiateRow]
termination_by structural p

theorem instantiateRow (ps : List Pattern) (path : List Nat) (depth : Nat) (bs : Assignment) (i : Nat) :
    instantiateArgsWith? op (rule k r) b m s path depth bs i ps =
      instantiateArgsWith? op r b m s path depth bs i ps := by
  cases ps <;> simp only [instantiateArgsWith?,instantiation,instantiateRow]
termination_by structural ps

end

theorem match_rule (p : Pattern) :
    matchRuleAt (rule k r) b m p = matchRuleAt r b m p :=
  matching k r b m .left _ r.left p [] 0 []

theorem reduct (bs : Assignment) :
    reduct? (rule k r) b m bs = reduct? r b m bs :=
  instantiation k r b m .right _ r.right [] 0 bs

end Occurrences

theorem oriented (k : Nat) (e : Equation) (dir : Orientation) :
    orientedRule (law k e) dir = rule k (orientedRule e dir) := by
  cases dir <;> rfl

variable (env : Engine.RelationEnv) (l : LanguageDef.Source) (fuel : Nat)

theorem premiseAt {p : Premise} (safe : avoids (width l) p) (bs out : Bindings) :
    PremiseAt (base (width l) env) (language (width l) l) fuel bs (lower (width l) p) out ↔
      PremiseAt (engineBasePremises env) l fuel bs p out := by
  induction p generalizing bs out with
  | freshness c =>
    have same := premise (l := l) (env := env) (fun _ => []) bs safe
    simp only [lower, premiseStepUsing] at same
    simp only [lower]
    constructor
    · intro h
      cases h with
      | relationQuery h => exact .freshness (same ▸ h)
    · intro h
      cases h with
      | freshness h => exact .relationQuery (same.symm ▸ h)
  | relationQuery label args =>
    have same := premise (l := l) (env := env) (fun _ => []) bs safe
    simp only [lower, premiseStepUsing] at same
    simp only [lower]
    constructor
    · intro h
      cases h with
      | relationQuery h => exact .relationQuery (same ▸ h)
    · intro h
      cases h with
      | relationQuery h => exact .relationQuery (same.symm ▸ h)
  | congruence s t =>
    simp only [lower]
    constructor <;> intro h <;> cases h with
    | congruence child matched merged =>
      first
      | exact .congruence ((stepAt_iff env l fuel _ _).mp child) matched merged
      | exact .congruence ((stepAt_iff env l fuel _ _).mpr child) matched merged
  | scopedStep step =>
    simp only [lower]
    constructor <;> intro h <;> cases h with
    | scopedRoot empty child matched merged =>
      first
      | exact .scopedRoot empty ((stepAt_iff env l fuel _ _).mp child) matched merged
      | exact .scopedRoot empty ((stepAt_iff env l fuel _ _).mpr child) matched merged
  | forAll xs x body ih =>
    simp only [lower]
    constructor <;> intro h <;> cases h with
    | forAll found bodies =>
      apply PremiseAt.forAll found
      apply forAllAt_iff.mpr
      intro t ht
      obtain ⟨mid, ok⟩ := forAllAt_iff.mp bodies t ht
      first
      | exact ⟨mid,(ih safe _ _).mp ok⟩
      | exact ⟨mid,(ih safe _ _).mpr ok⟩

theorem premisesAt {ps : List Premise} (safe : ∀ p ∈ ps, avoids (width l) p) (bs out : Bindings) :
    PremisesAt (base (width l) env) (language (width l) l) fuel bs (ps.map (lower (width l))) out ↔
      PremisesAt (engineBasePremises env) l fuel bs ps out := by
  induction ps generalizing bs with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil _
  | cons p ps ih =>
    have ok := safe _ List.mem_cons_self
    have later := ih (fun q h => safe q (List.mem_cons_of_mem _ h))
    rw [List.map_cons]
    constructor
    · intro h
      cases h with
      | cons h t => exact .cons ((premiseAt env l fuel ok _ _).mp h) ((later _).mp t)
    · intro h
      cases h with
      | cons h t => exact .cons ((premiseAt env l fuel ok _ _).mpr h) ((later _).mpr t)

theorem declared {e : Equation} (member : e ∈ l.equations) (dir : Orientation) (m : Nat)
    (s t : Pattern) :
    DeclaredInstanceAt (base (width l) env) (language (width l) l) fuel m (law (width l) e) dir s t ↔
    DeclaredInstanceAt (engineBasePremises env) l fuel m e dir s t := by
  have safe : ∀ p ∈ e.premises, avoids (width l) p := fun p hp =>
    separated (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,member,hp⟩))
  have tests : (law (width l) e).premises = e.premises.map (lower (width l)) := rfl
  simp only [DeclaredInstanceAt,oriented,declaration,match_rule,reduct,tests,premisesAt env l fuel safe]
  rfl

#print axioms match_rule
#print axioms reduct
#print axioms premisesAt
#print axioms declared

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
