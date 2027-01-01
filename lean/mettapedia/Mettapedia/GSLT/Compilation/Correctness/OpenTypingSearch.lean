module

public import Mettapedia.GSLT.Compilation.Correctness.EquationSearch
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-!
# Finite witnesses for open collection typing

The structural laws ask whether there exists a sorting of the concrete
collection. An open term can contain explicit substitutions with hidden
domain types. We therefore search for witnesses at increasing bounds,
using the grammar to decide every constructor and argument form.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-- A positive answer is conclusive at any level. Every finite witness
gives positive answers at all sufficiently large levels. -/
structure Test (P : Prop) where
  run : Nat → Bool
  sound : ∀ n, run n = true → P
  complete : P → ∃ n, ∀ b ≥ n, run b = true

namespace Test
variable {P Q : Prop} {α : Type}

def via (a : Test P) (h : P ↔ Q) : Test Q :=
  ⟨a.run,fun n e => h.mp (a.sound n e),fun q => a.complete (h.mpr q)⟩

def exactTest (P : Prop) [Decidable P] : Test P :=
  ⟨fun _ => decide P,fun _ => of_decide_eq_true,fun h => ⟨0,fun _ _ => decide_eq_true h⟩⟩

def impossible (no : ¬ P) : Test P := (exactTest False).via ⟨False.elim,no⟩

def known (p : P) : Test P := ⟨fun _ => true,fun _ _ => p,fun _ => ⟨0,fun _ _ => rfl⟩⟩

def both (a : Test P) (b : Test Q) : Test (P ∧ Q) where
  run n := a.run n && b.run n
  sound n h := (Bool.and_eq_true _ _).mp h |>.imp (a.sound n) (b.sound n)
  complete h := by
    obtain ⟨i,u⟩ := a.complete h.1
    obtain ⟨j,v⟩ := b.complete h.2
    exact ⟨max i j,fun k le => Bool.and_eq_true_iff.mpr ⟨u k (by omega),v k (by omega)⟩⟩

def either (a : Test P) (b : Test Q) : Test (P ∨ Q) where
  run n := a.run n || b.run n
  sound n h := (Bool.or_eq_true _ _).mp h |>.imp (a.sound n) (b.sound n)
  complete h := by
    rcases h with l | r
    · obtain ⟨i,u⟩ := a.complete l
      exact ⟨i,fun k le => Bool.or_eq_true_iff.mpr (.inl (u k le))⟩
    · obtain ⟨i,u⟩ := b.complete r
      exact ⟨i,fun k le => Bool.or_eq_true_iff.mpr (.inr (u k le))⟩

def among (xs : List α) {R : α → Prop} (f : ∀ x, Test (R x)) : Test (∃ x ∈ xs, R x) where
  run n := xs.any fun x => (f x).run n
  sound n h := by
    obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp h
    exact ⟨x,mem,(f x).sound n hit⟩
  complete := by
    rintro ⟨x,mem,ok⟩
    obtain ⟨i,h⟩ := (f x).complete ok
    exact ⟨i,fun k le => List.any_eq_true.mpr ⟨x,mem,h k le⟩⟩

def guess [Encodable α] {R : α → Prop} (f : ∀ x, Test (R x)) : Test (∃ x, R x) where
  run n := (among (initial α n) f).run n
  sound n h := by
    obtain ⟨x,_,p⟩ := (among (initial α n) f).sound n h
    exact ⟨x,p⟩
  complete := by
    rintro ⟨x,ok⟩
    obtain ⟨i,h⟩ := (f x).complete ok
    exact ⟨max i (Encodable.encode x),fun k le =>
      List.any_eq_true.mpr ⟨x,covered x (by omega),h k (by omega)⟩⟩

end Test

open Test

variable (lang : LanguageDef.Source) (free : FreeTypeContext)

def direct (k : CollType) (expected : TypeExpr) (E : TypeExpr → Prop)
    (test : ∀ t, Test (E t)) : Test (∃ t, expected = .collection k t ∧ E t) := by
  cases expected with
  | collection l t =>
    exact ((exactTest (l = k)).both (test t)).via (by simp)
  | _ => exact impossible (by simp)

def declared (rule : GrammarRule) (k : CollType) (expected : TypeExpr) (E : TypeExpr → Prop)
    (test : ∀ t, Test (E t)) :
    Test (∃ t, bareCollectionElementType? rule k expected = some t ∧ E t) := by
  cases h : bareCollectionElementType? rule k expected with
  | some t => exact (test t).via (by simp)
  | none => exact impossible (by simp)

def parameter (p : TermParam) (x : Pattern) (E : TypeExpr → Prop)
    (test : ∀ t, Test (E t)) :
    Test (∃ t, MatchesParameterRepresentation p x ∧ parameterType? p = some t ∧ E t) := by
  cases h : parameterType? p with
  | none => exact impossible (by simp)
  | some t =>
    exact ((exactTest (matchesParameterRepresentation? p x = true)).both (test t)).via (by simp)

mutual
def typed (b : List TypeExpr) (x : Pattern) (t : TypeExpr) :
    Test (HasType lang free b x t) :=
  match x with
  | .bvar i => (exactTest (b[i]? = some t)).via
      ⟨HasType.bvar,by intro h; cases h; assumption⟩
  | .fvar v => (exactTest (free v = some t)).via
      ⟨HasType.fvar,by intro h; cases h; assumption⟩
  | .lambda _ body =>
    match t with
    | .arrow a c => (typed (a :: b) body c).via ⟨HasType.lambda,by intro h; cases h; assumption⟩
    | .base _ | .collection _ _ | .multiBinder _ => impossible (by intro h; cases h)
  | .multiLambda arity _ body =>
    match t with
    | .arrow (.multiBinder a) c =>
      (typed (List.replicate arity a ++ b) body c).via ⟨HasType.multiLambda,by intro h; cases h; assumption⟩
    | .base _ | .collection _ _ | .multiBinder _ | .arrow (.base _) _
    | .arrow (.arrow _ _) _ | .arrow (.collection _ _) _ => impossible (by intro h; cases h)
  | .subst body value =>
    (guess fun a : TypeExpr => (typed (a :: b) body t).both (typed b value a)).via (by
      constructor
      · rintro ⟨_,u,v⟩; exact .subst u v
      · intro h; cases h with | subst u v => exact ⟨_,u,v⟩)
  | .apply op args =>
    (among lang.terms fun r =>
      (exactTest (r.label = op ∧ t = .base r.category ∧ usesBareCollection? r ≠ true)).both
        (arguments b args r.params)).via (by
      constructor
      · rintro ⟨r,m,⟨rfl,rfl,n⟩,ok⟩
        exact .constructor m (fun bare => n ((usesBareCollection?_eq_true_iff _).mpr bare)) ok
      · intro h
        cases h with
        | @constructor _ r _ m n ok =>
          exact ⟨r,m,⟨rfl,rfl,fun hit => n ((usesBareCollection?_eq_true_iff _).mp hit)⟩,ok⟩)
  | .collection k xs _ =>
    let E := ElementsHaveType lang free b xs
    ((direct k t E (elements b xs)).either
      (among lang.terms fun r => declared r k t E (elements b xs))).via (by
        constructor
        · rintro (⟨_,rfl,u⟩ | ⟨r,m,a,h,u⟩)
          · exact .collection u
          · obtain ⟨rfl,_,form⟩ := (bareCollectionElementType?_eq_some_iff _ _ _ _).mp h
            exact .collectionConstructor m form u
        · intro h
          cases h with
          | collection u => exact .inl ⟨_,rfl,u⟩
          | collectionConstructor m form u =>
            exact .inr ⟨_,m,_,(bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl,_,form⟩,u⟩)
termination_by structural x

def elements (b : List TypeExpr) (xs : List Pattern) (a : TypeExpr) :
    Test (ElementsHaveType lang free b xs a) :=
  match xs with
  | [] => known (.nil _ _)
  | x :: rest => ((typed b x a).both (elements b rest a)).via
      ⟨fun h => .cons h.1 h.2,by intro h; cases h with | cons u v => exact ⟨u,v⟩⟩
termination_by structural xs

def arguments (b : List TypeExpr) (xs : List Pattern) (ps : List TermParam) :
    Test (ArgumentsHaveTypes lang free b xs ps) :=
  match xs, ps with
  | [], [] => known .nil
  | [], _ :: _ | _ :: _, [] => impossible (by intro h; cases h)
  | x :: rest, p :: tail =>
    ((parameter p x (HasType lang free b x) (typed b x)).both (arguments b rest tail)).via (by
      constructor
      · rintro ⟨⟨_,repr,ty,u⟩,v⟩; exact .cons repr ty u v
      · intro h; cases h with | cons repr ty u v => exact ⟨⟨_,repr,ty,u⟩,v⟩)
termination_by structural xs
end

#print axioms typed

abbrev Context := List (String × Option TypeExpr)

def lookup : Context → FreeTypeContext
  | [], _ => none
  | (x,t) :: rest, y => if y = x then t else lookup rest y

theorem lookup_on (names : List String) (x : String) (m : x ∈ names) :
    lookup (names.map (fun v => (v,free v))) x = free x := by
  induction names with
  | nil => cases m
  | cons y ys ih =>
    rw [List.map_cons,lookup]
    split
    · subst y; rfl
    · exact ih ((List.mem_cons.mp m).resolve_left (by assumption))

/-- The used names of a finite term suffice even if a given typing was
established in an infinite context. -/
def someTyping (x : Pattern) (t : TypeExpr) :
    Test (∃ f b, HasType lang f b x t) :=
  (guess fun Γ : Context => guess fun b : List TypeExpr => typed lang (lookup Γ) b x t).via (by
    constructor
    · rintro ⟨Γ,b,h⟩; exact ⟨_,b,h⟩
    · rintro ⟨f,b,h⟩
      refine ⟨x.freeFvarNames.map (fun v => (v,f v)),b,h.recontextualizeFree ?_⟩
      intro v a m found
      exact (lookup_on f _ v m).trans found)

def elementTypes (k : CollType) : TypeExpr → List TypeExpr
  | .base _ => []
  | .arrow a b => elementTypes k a ++ elementTypes k b
  | .multiBinder a => elementTypes k a
  | .collection l a => (if k = l then [a] else []) ++ elementTypes k a

theorem occurs_iff (k : CollType) (e t : TypeExpr) :
    e ∈ elementTypes k t ↔ CollectionTypeOccurs k e t := by
  constructor
  · induction t with
    | base => simp [elementTypes]
    | arrow a b ih jh =>
      intro h
      exact (List.mem_append.mp h).elim (fun ha => .domain (ih ha)) (fun hb => .codomain (jh hb))
    | multiBinder a ih => exact fun h => .binder (ih h)
    | collection l a ih =>
      rw [elementTypes,List.mem_append]
      rintro (h | h)
      · split at h
        · subst l; obtain rfl := List.mem_singleton.mp h; exact .here
        · cases h
      · exact .element (ih h)
  · intro h
    induction h with
    | here => simp [elementTypes]
    | binder _ ih => exact ih
    | domain _ ih => exact List.mem_append.mpr (.inl ih)
    | codomain _ ih | element _ ih => exact List.mem_append.mpr (.inr ih)

def collection (r : GrammarRule) (k : CollType) (xs : List Pattern) :
    Test (CollectionTypedAt lang r k xs) :=
  (among r.params fun param => among (elementTypes k param.typeExpr) fun t =>
    someTyping lang (.collection k xs none) (.collection k t)).via (by
      simp only [CollectionTypedAt,occurs_iff])

#print axioms someTyping
#print axioms collection

end Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch
