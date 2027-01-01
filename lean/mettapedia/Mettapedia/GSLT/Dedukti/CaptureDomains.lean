module

public import Mettapedia.GSLT.Dedukti.RepeatedCaptures

/-!
# Comparing domains and bodies of repeated patterns

The entries of a telescope are read under the preceding entries,
in argument order. Applying a closure to fresh arguments observes
the body and loses the domains. Comparing complete abstractions can
also require the domain at each position. The fact tree determines
which positions have a type available outside all local binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures

open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.Logic.Relation (Confluent)
open PatternConflict (Assigned)

variable {θ ρ : Theory} {fixed : String → Prop} {L : RuleTypingLaws ρ θ fixed}
  {F G : PatternFact} {Γ : Ctx} {σ : Nat → Term}
  {ds es : List Term} {f g x A B D : Term} {n : Nat}

def close (ds : List Term) (f : Term) := ds.foldr Term.lam f
def product (ds : List Term) (A : Term) := ds.foldr Term.pi A

theorem applied (closed : θ.ClosedBodies) (ds : List Term) (f : Term) :
    Conv θ (openMany ds.length (close ds f)) f := by
  induction ds with
  | nil => exact .refl _
  | cons d ds ih =>
    have step := at_arity closed (PatternFact.conv_applied θ d (close ds f)) ds.length
    have start := (exposed ds.length _ _).mp step
    exact .trans _ _ _ start ih

theorem bodies (closed : θ.ClosedBodies) (size : ds.length = es.length) :
    ConvApplied θ ds.length (close ds f) (close es g) ↔ Conv θ f g := by
  have left := applied closed ds f
  have right := applied closed es g
  rw [← size] at right
  rw [exposed]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ left) (.trans _ _ _ h right),
    fun h => .trans _ _ _ left (.trans _ _ _ h (.symm _ _ right))⟩

theorem functions (domains : List.Forall₂ (Conv θ) ds es) (same : Conv θ f g) :
    Conv θ (close ds f) (close es g) := by
  induction domains with
  | nil => exact same
  | cons link _ ih => exact Conv.lam link ih

theorem whole (conf : Confluent (Step θ)) (head : θ.Headed) (size : ds.length = es.length) :
    Conv θ (close ds f) (close es g) ↔ List.Forall₂ (Conv θ) ds es ∧ Conv θ f g := by
  refine ⟨?_,fun h => functions h.1 h.2⟩
  induction ds generalizing es with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp size.symm
    exact fun h => ⟨.nil,h⟩
  | cons d ds ih =>
    cases es with
    | nil => simp at size
    | cons e es =>
      intro h
      have ⟨first,last⟩ := Conv.lam_injective conf head
        (show Conv θ (.lam d (close ds f)) (.lam e (close es g)) from h)
      have ⟨more,result⟩ := ih (Nat.succ.inj size) last
      exact ⟨.cons first more,result⟩

theorem products (inj : θ.InjectiveProducts) (size : ds.length = es.length)
    (same : Conv θ (product ds A) (product es B)) :
    List.Forall₂ (Conv θ) ds es ∧ Conv θ A B := by
  induction ds generalizing es with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp size.symm
    exact ⟨.nil,same⟩
  | cons d ds ih =>
    cases es with
    | nil => simp at size
    | cons e es =>
      have ⟨first,last⟩ := inj
        (show Conv θ (.pi d (product ds A)) (.pi e (product es B)) from same)
      have ⟨more,result⟩ := ih (Nat.succ.inj size) last
      exact ⟨.cons first more,result⟩

structure Occurrence where
  depth : Nat
  subject : Term
  type : Term

/-- Count a local occurrence even though it cannot export its type.
Otherwise it would consume the flag for a later occurrence in the
ordered traversal of the left-hand side. -/
def occurrences (n : Nat) : PatternFact → List Occurrence
  | .both l r => occurrences n l ++ occurrences n r
  | .each _ facts => occurrences (n+1) facts
  | .has t A => [⟨n,t,A⟩]
  | _ => []

theorem at_root :
    (⟨0,x,A⟩ : Occurrence) ∈ occurrences n F ↔ n = 0 ∧ Assigned F x A := by
  induction F generalizing n with
  | both l r left right =>
    rw [occurrences,List.mem_append,left,right]
    constructor
    · rintro (⟨eq,a⟩ | ⟨eq,b⟩)
      · exact ⟨eq,.left a⟩
      · exact ⟨eq,.right b⟩
    · rintro ⟨eq,proof⟩
      cases proof with
      | left a => exact .inl ⟨eq,a⟩
      | right b => exact .inr ⟨eq,b⟩
  | each _ _ ih =>
    rw [occurrences,ih]
    constructor
    · rintro ⟨no,_⟩; contradiction
    · rintro ⟨_,no⟩; cases no
  | has t B =>
    rw [occurrences,List.mem_singleton]
    constructor
    · rintro h
      cases h
      exact ⟨rfl,.has⟩
    · rintro ⟨rfl,proof⟩
      cases proof
      rfl
  | nothing | gives | are =>
    constructor
    · simp [occurrences]
    · rintro ⟨_,no⟩; cases no

theorem domains (holds : (F.inst σ).Holds L Γ)
    (left : (⟨0,x,A⟩ : Occurrence) ∈ occurrences 0 F)
    (right : (⟨0,x,B⟩ : Occurrence) ∈ occurrences 0 F)
    (a : inst σ A = product ds f) (b : inst σ B = product es g) (size : ds.length = es.length) :
    List.Forall₂ (Conv θ) ds es ∧ Conv θ f g := by
  have same := (at_root.mp left).2.agree (at_root.mp right).2 holds
  rw [a,b] at same
  exact products L.products size same

/-- Reading the same bodies under their own domains is necessary at
two independent occurrences. The domains agree by uniqueness of the
type assigned to the same function in the fact tree. -/
theorem matched (holds : (F.inst σ).Holds L Γ)
    (left : (⟨0,x,A⟩ : Occurrence) ∈ occurrences 0 F)
    (right : (⟨0,x,B⟩ : Occurrence) ∈ occurrences 0 F)
    (a : inst σ A = product ds f) (b : inst σ B = product es g)
    (size : ds.length = es.length) {u v : Term}
    (compared : ConvApplied θ ds.length (close ds u) (close es v)) :
    Conv θ (close ds u) (close es v) :=
  functions (domains holds left right a b size).1 ((bodies L.closed size).mp compared)

end Mettapedia.GSLT.Dedukti.Captures
