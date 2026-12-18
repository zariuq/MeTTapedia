module

public import Mettapedia.GSLT.Compilation.Correctness.ParametricSource
public import Mettapedia.OSLF.Syntax.ContextualFamilySupport

/-!
# Interpreting names and collections at a typed firing

Freshness of a bound variable is measured by occurrences of that very
projection, including under further binders. A free name is a nullary
parameter of the ambient frame. Compound terms cannot act as names.

The collection observed by a premise is the result of substitution.
A spread reads the prefix and then the recursively exposed remainder.
Vectors and bags retain their occurrences. A set presents one member of
each class of the supplied equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PremiseValues

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (support)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms)
open CollectionSplices (extend)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}
  {F : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

abbrev Item (F : Frame (Constructor.signature cs V)) (Γ : List (Ty H V)) (a : Ty H V) :=
  Term (ParameterTerms cs F) Γ a

abbrev Any (F : Frame (Constructor.signature cs V)) (Γ : List (Ty H V)) := Σ a, Item F Γ a

def Fresh (name term : Any F Γ) : Prop :=
  match name.2 with
  | .var v => countVar v term.2 = 0
  | .op (.inr op) _ => (F.arity op.key).1 = [] ∧ op.key ∉ support term.2
  | .op (.inl _) _ => False

def fresh [DecidableEq F.Names] (name term : Any F Γ) : Bool :=
  match name.2 with
  | .var v => countVar v term.2 == 0
  | .op (.inr op) _ => (F.arity op.key).1.isEmpty && ! (support term.2).contains op.key
  | .op (.inl _) _ => false

theorem fresh_iff [DecidableEq F.Names] (name term : Any F Γ) :
    fresh name term ↔ Fresh name term := by
  unfold fresh Fresh
  split <;> simp

theorem fresh_bound (c : Ty H V) (t : Any F Γ) :
    Fresh ⟨c,.var .zero⟩ (⟨t.1,weaken t.2⟩ : Any F (c :: Γ)) := by
  unfold Fresh
  change countVar .zero (weaken t.2 : Item F (c :: Γ) t.1) = 0
  exact countVar_rename_of_miss (fun _ v => .succ v) Var.zero (by intros; rfl) _

theorem not_fresh_bound (c : Ty H V) :
    ¬ Fresh (⟨c,.var .zero⟩ : Any F (c :: Γ)) ⟨c,.var .zero⟩ := by
  simp [Fresh,countVar]
  rfl

theorem free_name (i : F.Names) (t : Any F Γ) (nil : (F.arity i).1 = []) :
    Fresh ⟨(F.arity i).2, .op (.inr (.mk i)) (by simp [nil]; exact .nil)⟩ t ↔
      i ∉ support t.2 := by
  change ((F.arity i).1 = [] ∧ i ∉ support t.2) ↔ _
  simp [nil]

/-- A written name can denote only an atom in the ambient signature.
An atom outside the signature cannot occur in a term over it. -/
abbrev Atom (F : Frame (Constructor.signature cs V)) := {i : F.Names // (F.arity i).1 = []}

def Absent (x : Option (Atom F)) (t : Any F Γ) : Prop :=
  ∀ i, x = some i → i.val ∉ support t.2

def absent [DecidableEq F.Names] (x : Option (Atom F)) (t : Any F Γ) : Bool :=
  x.all fun i => !(support t.2).contains i.val

theorem absent_iff [DecidableEq F.Names] (x : Option (Atom F)) (t : Any F Γ) :
    absent x t ↔ Absent x t := by
  cases x <;> simp [absent,Absent]

/-- Using the spelling of an ambient name gives exactly the same
freshness judgment as supplying that name in an assignment. -/
theorem named_iff (i : Atom F) (t : Any F Γ) :
    Absent (some i) t ↔
      Fresh ⟨(F.arity i.val).2, .op (.inr (.mk i.val)) (by simp [i.property]; exact .nil)⟩ t := by
  rw [free_name i.val t i.property]
  simp [Absent]

theorem absent_rename {Δ : List (Ty H V)} (x : Option (Atom F)) (t : Any F Γ)
    (ρ : Ren (Constructor.signature cs V) Γ Δ) :
    Absent x (⟨t.1,rename ρ t.2⟩ : Any F Δ) ↔ Absent x t := by
  simp only [Absent,ContextualFamily.support_rename]

section Members

variable {B : Frame (Constructor.signature (extend cs) V)} (k : CollType) (a : Ty H V)

/- Read the members in syntactic order. The sort check concerns the
element rather than the type of the whole operator. A hole without a
value supplies no list, even if a proof for zero members would succeed. -/
mutual
def entries [DecidableEq V] :
    {s : Ty H V} → Item B Γ s → Option (List (Item B Γ a))
  | _, .op (.inl ⟨.collection l _ _,_⟩) args =>
    if l == k then fields false args else none
  | _, .op (.inl ⟨.declared ⟨.inr p,_⟩,_⟩) args =>
    if p.kind == k then fields true args else none
  | _, _ => none

def fields [DecidableEq V] :
    {ps : List (MetaArity (ParameterTerms (extend cs) B))} → Bool →
      Args (ParameterTerms (extend cs) B) ps Γ → Option (List (Item B Γ a))
  | _, splice, .nil => if splice then none else some []
  | _, splice, .cons (bs := []) (s := t) (as := rest) x tail => do
    if splice && rest.isEmpty then entries x
    else
      if same : t = a then return (same ▸ x) :: (← fields splice tail)
      else none
  | _, _, .cons (bs := _ :: _) _ _ => none
end

abbrev Col (B : Frame (Constructor.signature (extend cs) V)) (Γ : List (Ty H V))
    (k : CollType) (a : Ty H V) := Item B Γ (Ty.collection k a)

def pack : (xs : List (Item B Γ a)) →
    Args (ParameterTerms (extend cs) B) (List.replicate xs.length ([],a)) Γ
  | [] => .nil
  | x :: xs => .cons x (pack xs)

def literal (xs : List (Item B Γ a)) : Col B Γ k a :=
  .op (.inl ⟨.collection k a xs.length,rfl⟩) (pack a xs)

theorem read_pack [DecidableEq V] (xs : List (Item B Γ a)) :
    fields k a false (pack a xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [pack,fields,ih]

theorem read_literal [DecidableEq V] (xs : List (Item B Γ a)) :
    entries k a (literal k a xs) = some xs := by
  simp [entries,literal]
  exact read_pack k a xs

def packTail (tail : Col B Γ k a) : (xs : List (Item B Γ a)) →
    Args (ParameterTerms (extend cs) B) (List.replicate xs.length ([],a) ++ [([],Ty.collection k a)]) Γ
  | [] => .cons tail .nil
  | x :: xs => .cons x (packTail tail xs)

def splice (xs : List (Item B Γ a)) (tail : Col B Γ k a) : Col B Γ k a :=
  let p : CollectionSplices.Splice := ⟨k,xs.length⟩
  .op (.inl ⟨.declared (CollectionSplices.spread cs p a),CollectionSplices.spread_result cs p a⟩)
    (castArgsArity (T := ParameterTerms (extend cs) B) (CollectionSplices.spread_arity cs p a).symm
      (packTail k a tail xs))

theorem fields_cast [DecidableEq V] {ps qs : List (MetaArity (ParameterTerms (extend cs) B))}
    (h : ps = qs) (args : Args (ParameterTerms (extend cs) B) ps Γ) :
    fields k a true (castArgsArity h args) = fields k a true args := by
  cases h
  rfl

theorem read_tail [DecidableEq V] (tail : Col B Γ k a) (xs : List (Item B Γ a)) :
    fields k a true (packTail k a tail xs) = (entries k a tail).map (xs ++ ·) := by
  induction xs with
  | nil => simp [packTail,fields]
  | cons x xs ih =>
    have more : (List.replicate xs.length (([] : List (Ty H V)),a) ++ [([],Ty.collection k a)]).isEmpty = false := by
      simp
    simp [packTail,fields,more,ih]
    cases entries k a tail <;> rfl

theorem read_splice [DecidableEq V] (xs : List (Item B Γ a)) (tail : Col B Γ k a) :
    entries k a (splice k a xs tail) = (entries k a tail).map (xs ++ ·) := by
  simp only [splice,entries,CollectionSplices.spread,beq_self_eq_true,ite_true]
  exact (fields_cast k a (CollectionSplices.spread_arity cs ⟨k,xs.length⟩ a).symm
    (packTail k a tail xs)).trans (read_tail k a tail xs)

theorem unknown [DecidableEq V] (i : Var Γ (Ty.collection k a)) :
    entries k a (B := B) (.var i) = none := rfl

/-! ### Exact tail-preserving collection decomposition

Separates the syntactically exposed prefix elements from an optional unresolved remainder
of sort `Col B Γ k a`. Closed literals and fully resolved nested splices yield remainder
`none`; open variables and unresolved splice tails preserve their exact tail term; terms of
a different collection kind or non-collection sort return `none`. -/
def asCol {s : Ty H V} (h : s = Ty.collection k a) (t : Item B Γ s) : Col B Γ k a :=
  Eq.rec (motive := fun x _ => Item B Γ x) t h

mutual
def entriesWithTail [DecidableEq V] :
    {s : Ty H V} → Item B Γ s → Option (List (Item B Γ a) × Option (Col B Γ k a))
  | _, .op (.inl ⟨.collection l _ _,_⟩) args =>
    if l == k then fieldsWithTail false args else none
  | _, .op (.inl ⟨.declared ⟨.inr p,_⟩,_⟩) args =>
    if p.kind == k then fieldsWithTail true args else none
  | s, .var i =>
    if same : s = Ty.collection k a then some ([], some (asCol k a same (.var i))) else none
  | s, .op (.inl ⟨.declared ⟨.inl c, argFn⟩, hEq⟩) args =>
    if same : s = Ty.collection k a then
      some ([], some (asCol k a same (.op (.inl ⟨.declared ⟨.inl c, argFn⟩, hEq⟩) args)))
    else none
  | s, .op (.inl ⟨.lambda u v, hEq⟩) args =>
    if same : s = Ty.collection k a then
      some ([], some (asCol k a same (.op (.inl ⟨.lambda u v, hEq⟩) args)))
    else none
  | s, .op (.inl ⟨.multiLambda u v m, hEq⟩) args =>
    if same : s = Ty.collection k a then
      some ([], some (asCol k a same (.op (.inl ⟨.multiLambda u v m, hEq⟩) args)))
    else none
  | s, .op (.inl ⟨.substitute u v, hEq⟩) args =>
    if same : s = Ty.collection k a then
      some ([], some (asCol k a same (.op (.inl ⟨.substitute u v, hEq⟩) args)))
    else none
  | s, .op (.inr op) args =>
    if same : s = Ty.collection k a then some ([], some (asCol k a same (.op (.inr op) args))) else none

def fieldsWithTail [DecidableEq V] :
    {ps : List (MetaArity (ParameterTerms (extend cs) B))} → Bool →
      Args (ParameterTerms (extend cs) B) ps Γ →
      Option (List (Item B Γ a) × Option (Col B Γ k a))
  | _, splice, .nil => if splice then none else some ([], none)
  | _, splice, .cons (bs := []) (s := t) (as := rest) x tail => do
    if splice && rest.isEmpty then entriesWithTail x
    else
      if same : t = a then
        let (ys, rem) ← fieldsWithTail splice tail
        return ((same ▸ x) :: ys, rem)
      else none
  | _, _, .cons (bs := _ :: _) _ _ => none
end

theorem read_pack_withTail [DecidableEq V] (xs : List (Item B Γ a)) :
    fieldsWithTail k a false (pack a xs) = some (xs, none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [pack, fieldsWithTail, ih]

theorem read_literal_withTail [DecidableEq V] (xs : List (Item B Γ a)) :
    entriesWithTail k a (literal k a xs) = some (xs, none) := by
  simp [entriesWithTail, literal]
  exact read_pack_withTail k a xs

theorem fieldsWithTail_cast [DecidableEq V] {ps qs : List (MetaArity (ParameterTerms (extend cs) B))}
    (h : ps = qs) (args : Args (ParameterTerms (extend cs) B) ps Γ) :
    fieldsWithTail k a true (castArgsArity h args) = fieldsWithTail k a true args := by
  cases h
  rfl

theorem read_tail_withTail [DecidableEq V] (tail : Col B Γ k a) (xs : List (Item B Γ a)) :
    fieldsWithTail k a true (packTail k a tail xs) =
      (entriesWithTail k a tail).map fun p => (xs ++ p.1, p.2) := by
  induction xs with
  | nil =>
    simp only [packTail, fieldsWithTail, List.isEmpty_nil, Bool.and_self, ite_true, List.nil_append]
    cases entriesWithTail k a tail <;> rfl
  | cons x xs ih =>
    have more : (List.replicate xs.length (([] : List (Ty H V)),a) ++ [([],Ty.collection k a)]).isEmpty = false := by
      simp
    simp [packTail, fieldsWithTail, more, ih]
    cases entriesWithTail k a tail <;> rfl

theorem read_splice_withTail [DecidableEq V] (xs : List (Item B Γ a)) (tail : Col B Γ k a) :
    entriesWithTail k a (splice k a xs tail) =
      (entriesWithTail k a tail).map fun p => (xs ++ p.1, p.2) := by
  simp only [splice, entriesWithTail, CollectionSplices.spread, beq_self_eq_true, ite_true]
  exact (fieldsWithTail_cast k a (CollectionSplices.spread_arity cs ⟨k,xs.length⟩ a).symm
    (packTail k a tail xs)).trans (read_tail_withTail k a tail xs)

theorem unknown_withTail [DecidableEq V] (i : Var Γ (Ty.collection k a)) :
    entriesWithTail k a (B := B) (.var i) = some ([], some (.var i)) := by
  simp [entriesWithTail, asCol]

mutual
theorem entries_eq_entriesWithTail [DecidableEq V] :
    {s : Ty H V} → (t : Item B Γ s) →
    entries k a t = (entriesWithTail k a t).bind fun p =>
      match p.2 with | none => some p.1 | some _ => none
  | _, .op (.inl ⟨.collection l _ _, _⟩) args => by
    simp only [entries, entriesWithTail]
    split
    · exact fields_eq_fieldsWithTail false args
    · rfl
  | _, .op (.inl ⟨.declared ⟨.inr p, _⟩, _⟩) args => by
    simp only [entries, entriesWithTail]
    split
    · exact fields_eq_fieldsWithTail true args
    · rfl
  | _, .var _ => by simp only [entries, entriesWithTail]; split <;> rfl
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) _ => by simp only [entries, entriesWithTail]; split <;> rfl
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => by simp only [entries, entriesWithTail]; split <;> rfl
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => by simp only [entries, entriesWithTail]; split <;> rfl
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => by simp only [entries, entriesWithTail]; split <;> rfl
  | _, .op (.inr _) _ => by simp only [entries, entriesWithTail]; split <;> rfl

theorem fields_eq_fieldsWithTail [DecidableEq V] :
    {ps : List (MetaArity (ParameterTerms (extend cs) B))} → (isSplice : Bool) →
    (args : Args (ParameterTerms (extend cs) B) ps Γ) →
    fields k a isSplice args = (fieldsWithTail k a isSplice args).bind fun p =>
      match p.2 with | none => some p.1 | some _ => none
  | _, isSplice, .nil => by cases isSplice <;> rfl
  | _, isSplice, .cons (bs := []) (s := t) (as := rest) x tail => by
    simp only [fields, fieldsWithTail]
    by_cases hLast : isSplice && rest.isEmpty
    · simp only [hLast, ite_true]
      exact entries_eq_entriesWithTail x
    · simp only [hLast, Bool.false_eq_true, ite_false]
      split
      · rename_i hSame
        rw [fields_eq_fieldsWithTail isSplice tail]
        cases fieldsWithTail k a isSplice tail with
        | none => rfl
        | some p =>
          rcases p with ⟨ys, rem⟩
          cases rem <;> rfl
      · rfl
  | _, _, .cons (bs := _ :: _) _ _ => rfl
end

end Members

#print axioms entries_eq_entriesWithTail

end Mettapedia.GSLT.Compilation.Correctness.PremiseValues
