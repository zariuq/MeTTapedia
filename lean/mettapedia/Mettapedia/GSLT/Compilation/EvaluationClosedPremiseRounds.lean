module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
public import Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
import all Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # Closed raw-step tables under synchronous positive joins

A constructor can become ready once the tables of its children have closed.
Each enabled guest clause writes a result and a hit marker in the same round
that closes the ready question. Only a later round tests absence. Requests
may arrive throughout the computation and may share proper subterms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ConstructorEquality (Object Objects)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight sourceListHeight)

inductive Fact where
  | ask (subject : Pattern)
  | need (subject : Pattern)
  | ready (subject : Pattern)
  | closed (subject : Pattern)
  | answer (subject value : Pattern)
  | hit (subject : Pattern)
  | miss (subject : Pattern)
  deriving DecidableEq, Repr

abbrev Store := Fact → Prop
def answers (w : Store) (t v : Pattern) := w (.answer t v)

def Constructor (l : LanguageDef.Source) (h : String) (arity : Nat) :=
  ∃ s fs, (h,s,fs) ∈ ConstructorEquality.Wire.declarations l ∧ fs.length = arity

inductive Produces {l : LanguageDef.Source} (p : Program l) (w : Store) : Fact → Prop where
  | request {t} (asked : w (.ask t)) : Produces p w (.need t)
  | expand {h xs x} (known : Constructor l h xs.length) (needed : w (.need (.apply h xs))) (child : x ∈ xs) :
      Produces p w (.need x)
  | prepare {h xs} (known : Constructor l h xs.length) (needed : w (.need (.apply h xs)))
      (children : ∀ x ∈ xs, w (.closed x)) : Produces p w (.ready (.apply h xs))
  | close {t} (ready : w (.ready t)) : Produces p w (.closed t)
  | answer {t v} (ready : w (.ready t)) (derived : p.derives (answers w) t v) : Produces p w (.answer t v)
  | hit {t v} (ready : w (.ready t)) (derived : p.derives (answers w) t v) : Produces p w (.hit t)
  | miss {t} (asked : w (.ask t)) (closed : w (.closed t)) (absent : ¬w (.hit t)) : Produces p w (.miss t)

def issued (arrivals : Nat → Pattern → Prop) (n : Nat) : Store
  | .ask t => arrivals n t
  | _ => False

def round {l} (p : Program l) (w : Store) (arrivals : Nat → Pattern → Prop) (n : Nat) (f : Fact) :=
  w f ∨ issued arrivals n f ∨ Produces p w f

def run {l} (p : Program l) (arrivals : Nat → Pattern → Prop) : Nat → Store
  | 0 => issued arrivals 0
  | n+1 => round p (run p arrivals n) arrivals (n+1)

structure Invariant (l : LanguageDef.Source) (rel : Engine.RelationEnv) (w : Store) : Prop where
  canonical : ∀ t, w (.ready t) → t.hasCanonicalBinderMetadata
  sound : ∀ t v, answers w t v → Step rel l t v
  marked : ∀ t, w (.hit t) ↔ ∃ v, answers w t v
  below : ∀ t, w (.ready t) → ∀ x, Below x t → w (.closed x)
  prepared : ∀ t, w (.closed t) → w (.ready t)
  complete : ∀ t, w (.closed t) → ∀ v, Step rel l t v → answers w t v
  negative : ∀ t, w (.miss t) → ¬∃ v, Step rel l t v

private theorem ready_children {l rel w} (inv : Invariant l rel w) {h xs}
    (sealed : ∀ x ∈ xs, w (.closed x)) {x : Pattern} (desc : Below x (.apply h xs)) : w (.closed x) := by
  cases desc with
  | single one =>
    obtain ⟨_,ys,eq,m⟩ := one
    cases eq; exact sealed _ m
  | tail deep one =>
    obtain ⟨_,ys,eq,m⟩ := one
    cases eq; exact inv.below _ (inv.prepared _ (sealed _ m)) x deep

theorem Invariant.advance {l rel w} (p : Program l) (inv : Invariant l rel w) (arrivals n) :
    Invariant l rel (round p w arrivals n) := by
  have good (t v) (ready : w (.ready t)) (der : p.derives (answers w) t v) : Step rel l t v :=
    (p.derives_step rel t v (inv.canonical _ ready)).mp (p.local (fun x _ y hit => inv.sound x y hit) der)
  have joined (t v) (ready : w (.ready t)) (step_ : Step rel l t v) : p.derives (answers w) t v :=
    p.local (fun x below y ok => inv.complete x (inv.below t ready x below) y ok) ((p.derives_step rel t v (inv.canonical _ ready)).mpr step_)
  constructor
  · rintro t (prev | impossible | made)
    · exact inv.canonical t prev
    · contradiction
    · cases made with
      | prepare _ _ children =>
        exact LanguageDef.BagNormalForm.hasCanonicalBinderMetadataList_iff.mpr fun x m =>
          inv.canonical _ (inv.prepared _ (children x m))
  · intro t v proof
    rcases proof with prev | impossible | produced
    · exact inv.sound t v prev
    · contradiction
    · cases produced with | answer ready der => exact good t v ready der
  · intro t
    constructor
    · rintro (prev | impossible | made)
      · obtain ⟨v,h⟩ := (inv.marked t).mp prev; exact ⟨v,.inl h⟩
      · contradiction
      · cases made with | hit ready der => exact ⟨_,.inr (.inr (.answer ready der))⟩
    · rintro ⟨v,prev | impossible | made⟩
      · exact .inl ((inv.marked t).mpr ⟨v,prev⟩)
      · contradiction
      · cases made with | answer ready der => exact .inr (.inr (.hit ready der))
  · rintro t (prev | impossible | made) x desc
    · exact .inl (inv.below t prev x desc)
    · contradiction
    · cases made with | prepare _ _ children => exact .inl (ready_children inv children desc)
  · rintro t (prev | impossible | made)
    · exact .inl (inv.prepared t prev)
    · contradiction
    · cases made with | close ready => exact .inl ready
  · rintro t (prev | impossible | made) v step_
    · exact .inl (inv.complete t prev v step_)
    · contradiction
    · cases made with | close ready => exact .inr (.inr (.answer ready (joined _ _ ready step_)))
  · rintro t (prev | impossible | made)
    · exact inv.negative t prev
    · contradiction
    · cases made with
      | miss _ closed absent =>
        rintro ⟨v,fired⟩
        exact absent ((inv.marked t).mpr ⟨v,inv.complete t closed v fired⟩)

theorem invariant {l} (p : Program l) (arrivals : Nat → Pattern → Prop) (n : Nat) (rel : Engine.RelationEnv) :
    Invariant l rel (run p arrivals n) := by
  induction n with
  | zero => constructor <;> simp [run,issued,answers]
  | succ n ih => exact ih.advance p arrivals (n+1)

theorem retained {l} (p : Program l) (a : Nat → Pattern → Prop) {n m f} (at_ : run p a n f) (later : n ≤ m) :
    run p a m f := by
  induction later with
  | refl => exact at_
  | step _ ih => exact .inl ih

private theorem later {l} {p : Program l} {a : Nat → Pattern → Prop} {n f} (made : Produces p (run p a n) f) :
    run p a (n+1) f := .inr (.inr made)

private theorem child_typed {sig ss xs} (kids : Objects sig ss xs) {x} (inside : x ∈ xs) :
    ∃ s, Object sig s x := by
  induction xs generalizing ss with
  | nil => cases inside
  | cons y ys ih =>
    cases kids with
    | cons hd tl =>
      rcases List.mem_cons.mp inside with rfl | m
      · exact ⟨_,hd⟩
      · exact ih tl m

open private child_height from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
open Mettapedia.GSLT.Compilation.ConstructorEquality.Wire (known)

/-- After a question enters the need set, three synchronous rounds per
constructor level suffice for its full answer table, under arbitrary later
arrivals. This counts rounds, independently of join size. -/
theorem closes {l} (p : Program l) (arrivals : Nat → Pattern → Prop) (t : Pattern) {sort}
    (typed : Object (ConstructorEquality.Wire.signature l) sort t) (n : Nat) (needed : run p arrivals n (.need t)) :
    run p arrivals (n + 3 * sourceHeight t) (.closed t) := by
  induction t using Pattern.inductionOn generalizing n sort with
  | happly h xs ih =>
    cases typed with
    | app decl kids =>
      have constructor : Constructor l h xs.length := ⟨_,_,(List.mem_filter.mp (known decl)).1,kids.length.symm⟩
      let readyAt := n + 1 + 3 * sourceListHeight xs
      have allKids (x) (m : x ∈ xs) : run p arrivals readyAt (.closed x) := by
        obtain ⟨s,typedChild⟩ := child_typed kids m
        have arrive := later (Produces.expand constructor needed m)
        have done_ := ih x m typedChild (n+1) arrive
        exact retained p arrivals done_ (by dsimp [readyAt]; have := child_height m; omega)
      have ready := later (Produces.prepare constructor (retained p arrivals needed (show n ≤ readyAt by dsimp [readyAt]; omega)) allKids)
      have closed := later (Produces.close ready)
      convert closed using 1; simp [readyAt,sourceHeight]; omega
  | hbvar | hfvar | hlambda | hmultiLambda | hsubst | hcollection => cases typed

theorem closed_iff {l} (p : Program l) (arrivals n) (rel : Engine.RelationEnv) {s}
    (closed : run p arrivals n (.closed s)) (v : Pattern) : answers (run p arrivals n) s v ↔ Step rel l s v :=
  ⟨(invariant p arrivals n rel).sound s v,(invariant p arrivals n rel).complete s closed v⟩

/-- A negative permission is sound at every budget, and it is present at
a computable finite budget exactly when the source has no successor. -/
theorem miss_iff {l} (p : Program l) (arrivals : Nat → Pattern → Prop) (rel : Engine.RelationEnv) (t : Pattern) {sort}
    (typed : Object (ConstructorEquality.Wire.signature l) sort t) (n : Nat) (ask : run p arrivals n (.ask t)) :
    run p arrivals (n + 3 * sourceHeight t + 2) (.miss t) ↔ ¬∃ u, Step rel l t u := by
  let k := n+1 + 3 * sourceHeight t
  have closed := closes p arrivals t typed (n+1) (later (.request ask))
  have eq : n + 3 * sourceHeight t + 2 = k+1 := by dsimp [k]; omega
  rw [eq]
  constructor
  · exact (invariant p arrivals (k+1) rel).negative t
  · intro no
    apply later
    refine .miss (retained p arrivals ask (by dsimp [k]; omega)) closed ?_
    intro hit
    obtain ⟨v,seen⟩ := ((invariant p arrivals k rel).marked t).mp hit
    exact no ⟨v,(invariant p arrivals k rel).sound t v seen⟩

end Mettapedia.GSLT.Compilation.ClosedPremises
