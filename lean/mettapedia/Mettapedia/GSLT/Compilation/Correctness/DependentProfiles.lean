module

public import Mettapedia.GSLT.Compilation.Correctness.DependentFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-!
# Resolving and replaying dependent declaration sites

Resolve one simultaneous group with its real declaration names and
telescope order. Imported declarations remain in the base signature.
An extension cannot redefine any of them. The type of a new constant
is the dependent product closed over its fields.

Formation can be requested directly from the call presentation or by
finite typing and conversion evidence. The two readings agree in both
directions, independently of any proposed elaboration strategy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation

open Mettapedia.GSLT.LanguageDef
open DependentSignatures (Profile Declaration Scope Projections)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitiveRuleSignature (judgment)
open FormationSensitiveElaboration (Submission ConversionCode replay)

variable {H : Type} {n : Nat}

abbrev Table (H : Type) := List (DeclName × Profile H)

/-- The type of a constant comes from its own declaration, or from the
original signature when it is external to this group. -/
def extend (R : Rules H) (ps : Table H) : Rules H :=
  {R with constantType := fun name =>
    match ps.lookup name with
    | none => R.constantType name
    | some p => some p.type}

private theorem lookup_exact {ps : Table H} (unique : (ps.map Prod.fst).Nodup)
    {entry} (inside : entry ∈ ps) : ps.lookup entry.1 = some entry.2 := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨avoid,distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp inside with rfl | found
    · simp [List.lookup]
    · have diff : entry.1 ≠ p.1 := fun same =>
        avoid (same ▸ List.mem_map_of_mem (f := Prod.fst) found)
      have ne : (entry.1 == p.1) = false := by simpa using diff
      simp only [List.lookup,ne,ih distinct found]

structure Registration (R : Rules H) where
  profiles : Table H
  unique : (profiles.map Prod.fst).Nodup
  fresh : ∀ entry ∈ profiles, R.constantType entry.1 = none

variable {R : Rules H}

def Registration.program (a : Registration R) : Program H where
  rules := extend R a.profiles
  profiles := a.profiles
  registered i := by
    have mem := List.get_mem a.profiles i
    simp only [extend,lookup_exact a.unique mem]

theorem Registration.external (a : Registration R) {name type}
    (known : R.constantType name = some type) :
    a.program.rules.constantType name = some type := by
  change (extend R a.profiles).constantType name = _
  unfold extend
  dsimp only
  cases h : a.profiles.lookup name with
  | none => exact known
  | some p =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have m : (name,p) ∈ a.profiles := by rw [eq]; simp
    exact nomatch (a.fresh _ m).symm.trans known

def register (R : Rules H) (ps : Table H) : Option (Registration R) :=
  if unique : (ps.map Prod.fst).Nodup then
    if fresh : ps.all fun p => (R.constantType p.1).isNone then
      some ⟨ps, unique, fun p h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp fresh p h)⟩
    else none
  else none

theorem register_iff (ps : Table H) (a : Registration R) :
    register R ps = some a ↔ a.profiles = ps := by
  constructor
  · intro ok
    unfold register at ok
    split at ok
    · split at ok
      · cases ok; rfl
      · contradiction
    · contradiction
  · rintro rfl
    have fresh : a.profiles.all (fun p => (R.constantType p.1).isNone) :=
      List.all_eq_true.mpr (fun p h => Option.isNone_iff_eq_none.mpr (a.fresh p h))
    simp [register,a.unique,fresh]

structure Environment (H : Type) where
  theory : Rules H
  globals : Scope H 0
  projections : Projections H
  qualify : String → DeclName := Lean.Name.mkSimple

variable (E : Environment H)

def names (ds : List Declaration) := ds.map Declaration.name

def resolve (ds : List Declaration) :=
  DependentSignatures.elaborate E.globals E.projections [] ds E.qualify

def qualified (pairs : List (String × Profile H)) : Table H :=
  pairs.map fun (name,p) => (E.qualify name,p)

def install (ds : List Declaration) : Option (Registration E.theory) := do
  let pairs ← resolve E ds
  register E.theory (qualified E pairs)

def scope (ds : List Declaration) :=
  DependentSignatures.familyScope E.globals (names ds) E.qualify

def read (ds : List Declaration) (t : ModuleSource.InductiveSyntax.Term) :=
  DependentSignatures.read E.projections (scope E ds) t

/-- A position points to the exact closed telescope read from the
declared arguments and result, with all other names in scope. -/
def Resolves (ds : List Declaration) (d : Declaration) (p : DeclName × Profile H) : Prop :=
  p.1 = E.qualify d.name ∧
  DependentSignatures.telescope E.projections (scope E ds) .nil d.arguments d.result = some p.2

private theorem resolve_list (ds : List Declaration)
    {xs : List Declaration} {ys : List (String × Profile H)}
    (ok : List.Forall₂ (fun d y =>
        (DependentSignatures.telescope E.projections (scope E ds) .nil d.arguments d.result).bind
          (fun p => some (d.name,p)) = some y) xs ys) :
    List.Forall₂ (Resolves E ds) xs (qualified E ys) := by
  induction ok with
  | nil => exact .nil
  | cons found _ ih =>
    obtain ⟨profile,formation,e⟩ := Option.bind_eq_some_iff.mp found
    obtain rfl := Option.some.inj e
    exact .cons ⟨rfl,formation⟩ ih

private theorem resolved_pairs {ds : List Declaration} {pairs : List (String × Profile H)}
    (ok : resolve E ds = some pairs) :
    List.Forall₂ (Resolves E ds) ds (qualified E pairs) := by
  unfold resolve DependentSignatures.elaborate at ok
  simp only [List.flatMap_nil,List.nil_append] at ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact resolve_list E ds (List.mapM_eq_some_iff_forall₂.mp h)

theorem installed {ds : List Declaration} {a : Registration E.theory}
    (ok : install E ds = some a) :
    List.Forall₂ (Resolves E ds) ds a.profiles := by
  obtain ⟨pairs,read,registered⟩ := Option.bind_eq_some_iff.mp ok
  rw [(register_iff _ _).mp registered]
  exact resolved_pairs E read

theorem installed_names {ds : List Declaration} {a : Registration E.theory}
    (ok : install E ds = some a) :
    a.profiles.map Prod.fst = ds.map (fun d => E.qualify d.name) := by
  have all : ∀ {xs ys}, List.Forall₂ (Resolves E ds) xs ys →
      ys.map Prod.fst = xs.map (fun d => E.qualify d.name) := by
    intro xs ys relation
    induction relation with
    | nil => rfl
    | cons h _ ih => exact congrArg₂ List.cons h.1 ih
  exact all (installed E ok)

section Replay

variable (P : Program H) [DecidableEq H] [DecidableRel P.rules.headTyping]
  [DecidablePred P.rules.isUniverse] [∀ u v w, Decidable (P.rules.join u v w)]
  [DecidableRel P.rules.cumulative] [DecidableRel P.rules.headEq]
  (D : StructuralConversionCode.RootDecoder P.rules.computation)

/-- All and only the checked dependent judgments admit a finite
certificate, including every ambient assumption and conversion. -/
theorem replay_iff (Γ : Ctx H n) (subject type : Tm H n) :
    Answers P (.check (judgment Γ subject type)) ↔
      ∃ cert : Submission H D.Code n, replay P.rules D Γ subject type cert := by
  rw [formation,StructuralTypingReplay.judgment_iff_checked P.rules
    (ConversionCode := ConversionCode H D.Code)
    (fun code x y => code.check P.rules.headEq D.decode x y)
    (fun h => (StructuralConversionCode.Code.conversion_iff_checked D).mp h)
    (fun h => StructuralConversionCode.Code.check_sound D h)]
  exact ⟨fun ⟨Γ',t,h⟩ => ⟨⟨Γ',t⟩,h⟩,fun ⟨s,h⟩ => ⟨s.context,s.term,h⟩⟩

end Replay

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.installed
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.replay_iff
