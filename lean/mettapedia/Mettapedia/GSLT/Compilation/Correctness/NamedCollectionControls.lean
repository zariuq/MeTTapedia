module

public import Mettapedia.GSLT.Compilation.Correctness.NamedFirings

/-!
# A pair of identity functions in a set and in a bag

The same source literal receives its collection kind from its
declaration. Set idempotence applies even if the two representatives
have different binder labels. Bag cardinality is invariant here under
every finite derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Mettapedia.Order.SetoidFixedPoints
open Engine (RelationEnv)
open PathsModulo (Library)
open EquationClosure (Theory)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule)
open Mettapedia.GSLT.LanguageDef (NamedPresentation)
open CoreReduction (unwrap bareLabels)
open DerivedContexts (OneHoleContext)

namespace Collections

def fn : TypeExpr := .arrow (.base "Term") (.base "Term")

def family (k : CollType) : GrammarRule where
  label := "Group"
  category := "Term"
  params := [.simple "items" (.collection k fn)]
  syntaxPattern := [.nonTerminal "items"]
  collectionRepresentation := .bare

def signature (k : CollType) := LanguageDef.ofCore "Functions" [.plain "Term"] [family k] [] []

def identity (x : String) : Pattern := .lambda (some x) (.bvar 0)

def two (k : CollType) : Pattern := .collection k [identity "x",identity "y"] none
def one (k : CollType) (x : String) : Pattern := .collection k [identity x] none
def written : Pattern := .apply "Group" [two .hashBag]

theorem reads_kind (k : CollType) :
    unwrap (bareLabels (signature k)) written = two k := by
  cases k <;> decide +kernel

def applied (k : CollType) : LanguageDef :=
  {signature k with «rewrites» := [⟨"Choose", [], [], written, one k "z", none⟩]}

def chosen : Witness := .rule 0 [] []

def reading (k : CollType) : NamedPresentation :=
  (NamedPresentation.read (applied k)).toOption.get (by cases k <;> decide +kernel)

/-- An applied spelling on a left side describes a bare collection.
The displayed rule retains the new label in its output. -/
theorem applied_left (k : CollType) :
    checkStep RelationEnv.empty (reading k).language (two k) chosen = some (one k "z") ∧
    checkStep RelationEnv.empty (reading k).toCore.language (two k) chosen =
      some (one k "z").eraseBinderMetadata ∧
    checkStep RelationEnv.empty (reading k).language written chosen = none ∧
    checkStep RelationEnv.empty (applied k) (two k) chosen = none := by
  cases k <;> decide +kernel

theorem compiled_left (k : CollType) (select : Nat → Bool) :
    fires .presentation select (ScopedContexts.compile RelationEnv.empty (reading k).toCore.language)
      (two k) chosen (one k "z").eraseBinderMetadata :=
  (fires_iff ..).mpr ((checkStep_eq_some_iff ..).mp (applied_left k).2.1)

private theorem algebra {kind r k a} (law : AlgebraRule (signature kind) r k a) : False := by
  obtain rfl := List.mem_singleton.mp law.authored
  have declared : none = some a := law.declared
  contradiction

/-- Literal structural comparison alone cannot discard this copy. -/
theorem literal_pair :
    ¬ DerivedInstance (signature .hashSet) (two .hashSet) (one .hashSet "x") := by
  intro derived
  generalize hs : two .hashSet = s at derived
  generalize ht : one .hashSet "x" = t at derived
  cases derived with
  | bagPerm => cases hs
  | setPerm _ _ p =>
    have he := (Pattern.collection.inj hs).2.1
    have he' := (Pattern.collection.inj ht).2.1
    rw [← he, ← he'] at p
    exact (by decide : (2 : Nat) ≠ 1) p.length_eq
  | setDedup =>
    have eq := List.cons.inj (Pattern.collection.inj hs).2.1
    have same := eq.1.trans (List.cons.inj eq.2).1.symm
    exact (by decide : identity "x" ≠ identity "y") same
  | flatten h | singleton h | unitElim h | emptyUnit h => exact (algebra h).elim

theorem set (x : String) :
    (congruence RelationEnv.empty (signature .hashSet)).r (two .hashSet) (one .hashSet x) := by
  let pair := Pattern.collection .hashSet [identity x,identity x] none
  have law : DerivedInstance (signature .hashSet) pair (one .hashSet x) :=
    .setDedup (rule := family .hashSet) List.mem_cons_self
      ⟨_,List.mem_cons_self,fn,.here,fun _ => none,[],
        .collection (.cons (.lambda (.bvar rfl)) (.cons (.lambda (.bvar rfl)) (.nil _ _)))⟩
  have coincide : (two .hashSet).AlphaEquiv pair := by rfl
  exact (congruence _ _).iseqv.trans (alpha _ _ coincide)
    ((least_congruence _ _).1.2 _ _ (.apply .hole (.inl law)))

theorem compiled_set (x : String) :
    converts (ScopedContexts.compile RelationEnv.empty (signature .hashSet))
      (two .hashSet) (one .hashSet x) := (conversion_iff ..).mpr (set x)

private def size : Pattern → Nat
  | .collection .hashBag xs _ => xs.length
  | _ => 0

private theorem cardinality {x y : Pattern} (law : DerivedInstance (signature .hashBag) x y) :
    size x = size y := by
  cases law with
  | bagPerm _ _ h => exact h.length_eq
  | setPerm | setDedup => rfl
  | flatten h | singleton h | unitElim h | emptyUnit h => exact (algebra h).elim

private theorem size_erase (x : Pattern) : size x.eraseBinderMetadata = size x := by
  cases x with
  | collection k => cases k <;> simp [size,eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map]
  | _ => rfl

theorem bag :
    ¬ converts (ScopedContexts.compile RelationEnv.empty (signature .hashBag))
      (two .hashBag) (one .hashBag "x") := by
  rw [conversion_iff]
  suffices keep : congruence RelationEnv.empty (signature .hashBag) ≤ Setoid.ker size from
    fun h => absurd (keep h) (by decide : (2 : Nat) ≠ 1)
  apply (least_congruence _ _).2
  constructor
  · intro x y h
    change x.AlphaEquiv y at h
    exact (size_erase x).symm.trans ((congrArg size h).trans (size_erase y))
  · intro x y edge
    cases edge with
    | apply c arg =>
      obtain law | ⟨e,impossible,_⟩ := arg
      · cases c with
        | hole => exact cardinality law
        | collection k => cases k <;> simp [Setoid.ker_def,OneHoleContext.fill,size]
        | _ => rfl
      · cases impossible

theorem free_name :
    ¬ (congruence RelationEnv.empty (LanguageDef.empty "NoLaws")).r
      (identity "x") (.lambda (some "x") (.fvar "x")) := by
  have sub : congruence RelationEnv.empty (LanguageDef.empty "NoLaws") ≤ Pattern.alphaSetoid := by
    apply (least_congruence _ _).2
    refine ⟨le_rfl,?_⟩
    intro x y edge
    cases edge with
    | apply c arg =>
      obtain law | ⟨e,impossible,_⟩ := arg
      · cases law with
        | bagPerm h | setPerm h | setDedup h => cases h
        | flatten h | singleton h | unitElim h | emptyUnit h => cases h.authored
      · cases impossible
  intro eq
  have h := sub eq
  change (identity "x").AlphaEquiv _ at h
  simp [Pattern.AlphaEquiv,identity,eraseBinderMetadata] at h

#print axioms compiled_left
#print axioms compiled_set
#print axioms bag
#print axioms free_name

end Collections


end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
