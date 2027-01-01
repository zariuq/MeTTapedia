module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionCongruence
public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversionGraph
public import Mettapedia.GSLT.Compilation.Correctness.HeadSeparation

/-!
# Collection calls as addressed frames

An in-place contraction consumes one indicated occurrence. The
ordinary rule with a remainder puts its answer first. The two
presentations agree at position zero. Elsewhere the conversion needs
a permutation law at the actual collection kind.

A non-root event preserves its outer constructor. This also separates
events through boundary conversions when the declarations support a
head predicate distinguishing the two operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections.Congruence

open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness equivalent_fixed)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open AuthoredCompilation.Family
open Conversion (EqAt)
open ContextualReduction (Judgment)
open Control (FrameRelation SortedSelection)
open TypedOccurrences.WithTyping (Assigned)
open TypedFirings (typing)

variable {l : LanguageDef.Source} {free : FreeTypeContext} {Γ : List TypeExpr}
  {f : Option String} {k : CollType} {xs ys : List Pattern} {a b : TypeExpr} {i : Nat}

theorem order (y : Pattern) (h : i < xs.length) :
    (y :: xs.eraseIdx i).Perm (xs.set i y) := by
  have inside : i < (xs.set i y).length := by simpa using h
  simpa only [List.getElem_set_self,List.eraseIdx_set_eq] using List.getElem_cons_eraseIdx_perm inside

private theorem elements (p : xs.Perm ys) (ok : ElementsHaveType l free Γ xs a) :
    ElementsHaveType l free Γ ys a := by
  induction p with
  | nil => exact ok
  | cons _ _ ih => cases ok with | cons v rest => exact .cons v (ih rest)
  | swap =>
    cases ok with
    | cons x tail =>
      cases tail with
      | cons y rest => exact .cons y (.cons x rest)
  | trans _ _ left right => exact right (left ok)

private theorem data (p : xs.Perm ys) (ok : HasType l free Γ (.collection k xs none) a) :
    HasType l free Γ (.collection k ys none) a := by
  cases ok with
  | collection es => exact .collection (elements p es)
  | collectionConstructor mem form es => exact .collectionConstructor mem form (elements p es)

theorem reordered (p : xs.Perm ys) (ok : HasType l free Γ (value f k xs) a) :
    HasType l free Γ (value f k ys) a := by
  cases f with
  | none => exact data p ok
  | some name =>
    change HasType l free Γ (.apply name [.collection k xs none]) a at ok
    cases ok with
    | @constructor _ r _ mem named args =>
      refine .constructor mem named ?_
      generalize r.params = ps at args ⊢
      cases args with
      | @cons _ _ _ param _ _ shape sort arg rest =>
        refine .cons ?_ sort (data p arg) rest
        cases param <;> exact shape

/-- A wrapped collection is already a typed argument of a declaration.
A structural collection by itself need have no such declaration. -/
theorem wrapped {name : String} (ok : HasType l free Γ (value (some name) k xs) a) :
    ∃ r ∈ l.terms, CollectionTypedAt l r k xs := by
  change HasType l free Γ (.apply name [.collection k xs none]) a at ok
  cases ok with
  | @constructor _ r _ mem named args =>
    generalize eq : r.params = ps at args
    cases args with
    | @cons _ _ _ param _ _ shape sort arg rest =>
      cases param with
      | simple x t =>
        obtain rfl : t = _ := Option.some.inj sort
        cases arg with
        | collection es =>
          exact ⟨r,mem,.simple x _,by rw [eq]; exact List.mem_cons_self,_,.here,
            free,Γ,.collection es⟩
        | collectionConstructor h decl es =>
          have params := (GrammarRule.bareParams_cons_iff _ _ _).mp decl
          exact ⟨_,h,.simple _ _,by rw [params.2]; exact List.mem_cons_self,_,.here,
            free,Γ,.collection es⟩
      | abstractionNamed | multiAbstractionNamed => cases shape

def path (head : Option String) (i : Nat) : Address :=
  match head with
  | none => [.consume i]
  | some _ => [.argument 0,.consume i]

variable {A : Stage} {j : Judgment} {y : Pattern} {d : Label A}

def permits (F : FrameRelation Judgment) (outer inner : Judgment) (head : Option String)
    (k : CollType) (xs : List Pattern) (i : Nat) (y : Pattern) :=
  match head with
  | none => F.element outer k xs (xs.set i y) none i inner
  | some op => ∃ field,
    F.argument outer op [.collection k xs none] [.collection k (xs.set i y) none] 0 field ∧
      F.element field k xs (xs.set i y) none i inner

theorem at_member (h : i < xs.length) :
    SortedSelection A.frames (Label.holds .program) j (value f k xs) (path f i)
      (value f k (xs.set i y)) ⟨[],xs[i],d,y⟩ ↔
      permits A.frames j d.ask f k xs i y ∧
        A.family.Issued A.provider d.ask xs[i] d.proof y d.uses := by
  cases f with
  | none =>
    constructor
    · intro framed
      generalize value none k (xs.set i y) = out at framed
      cases framed with
      | consume port _ atRoot =>
        cases atRoot with
        | root hit =>
          obtain ⟨rfl,used⟩ := hit
          exact ⟨port,used⟩
    · rintro ⟨port,used⟩
      exact .consume port (List.getElem?_eq_getElem h) (.root ⟨rfl,used⟩)
  | some op =>
    constructor
    · intro framed
      generalize value (some op) k (xs.set i y) = out at framed
      cases framed with
      | argument port selected inner =>
        cases selected
        cases inner with
        | consume here _ atRoot =>
          cases atRoot with
          | root hit =>
            obtain ⟨rfl,used⟩ := hit
            exact ⟨⟨_,port,here⟩,used⟩
    · rintro ⟨⟨_,port,here⟩,used⟩
      exact .argument (k := 0) port rfl
        (.consume here (List.getElem?_eq_getElem h) (.root ⟨rfl,used⟩))

/-- The extra premise for a structural literal is only needed away
from the first position. A bare vector has no such position. -/
theorem converted (h : i < xs.length) (first : k = .vec → i = 0)
    (formed : HasType A.family.signature free Γ (value f k (y :: xs.eraseIdx i)) a)
    (structural : f = none → i ≠ 0 → ∃ r ∈ A.family.signature.terms,
      CollectionTypedAt A.family.signature r k (y :: xs.eraseIdx i)) :
    (EqAt A).r (value f k (xs.set i y)) (value f k (y :: xs.eraseIdx i)) := by
  by_cases zero : i = 0
  · subst i
    cases xs with
    | nil => contradiction
    | cons => exact (EqAt A).iseqv.refl _
  have lic : ∃ r ∈ A.family.signature.terms,
      CollectionTypedAt A.family.signature r k (y :: xs.eraseIdx i) := by
    cases f with
    | none => exact structural rfl zero
    | some => exact wrapped formed
  obtain ⟨r,mem,typed⟩ := lic
  let D : Conversion.Table A := ⟨[],[]⟩
  have law : DerivedInstance D.language (.collection k (y :: xs.eraseIdx i) none)
      (.collection k (xs.set i y) none) := by
    have given : CollectionTypedAt D.language r k (y :: xs.eraseIdx i) :=
      typed.of_terms_subset (source := A.family.signature) (fun _ m => m)
    cases k with
    | vec => exact (zero (first rfl)).elim
    | hashBag => exact .bagPerm mem given (order y h)
    | hashSet => exact .setPerm mem given (order y h)
  have eq : (EqAt A).r (.collection k (y :: xs.eraseIdx i) none)
      (.collection k (xs.set i y) none) := by
    refine ⟨D,?_⟩
    rw [← equivalent_fixed]
    exact .rel _ _ (.apply .hole (.inl law))
  apply (EqAt A).iseqv.symm
  cases f with
  | none => exact eq
  | some op => exact Conversion.filled eq (.apply op [] .hole [])

def ask (free : FreeTypeContext) (Γ : List TypeExpr) (a : TypeExpr) : Judgment :=
  ⟨free,Γ,a,a⟩

/-- Availability is about the addresses offered on well-sorted data.
It does not require the child to prove any particular transition. -/
def Covers (A : Stage) (free : FreeTypeContext) (Γ : List TypeExpr) (b a : TypeExpr)
    (f : Option String) (k : CollType) (xs : List Pattern) :=
  ∀ (i : Nat) (h : i < xs.length) (y : Pattern), (k = .vec → i = 0) →
    HasType A.family.signature free Γ (value f k xs) b →
    HasType A.family.signature free Γ (value f k (xs.set i y)) b →
    HasType A.family.signature free Γ xs[i] a → HasType A.family.signature free Γ y a →
      permits A.frames (ask free Γ b) (ask free Γ a) f k xs i y

def member (j : Judgment) (f : Option String) (k : CollType) (xs : List Pattern)
    (i : Nat) (h : i < xs.length) (d : Label A) (y : Pattern) : Event A :=
  ⟨j,value f k xs,path f i,⟨[],xs[i],d,y⟩,value f k (xs.set i y)⟩

variable (c : Clause) {name : String} {ctx : List (String × TypeExpr)} {v : A.family.Use}
  {left right : CollectionViews.Choice A.family.source.literals}
  {w : Witness} {t : Pattern} {vs : List A.family.Use}

/-- Replace the parent call by an addressed child firing, retaining
the exact witness and visit tail. The output equation specifies the
literal order before any conversion. -/
theorem frame_iff
    (source : A.family.signature.rewrites.get v.offer.position = c.rule name ctx none none)
    (simple : v.result.source.bindings = none)
    (goal : v.result.formation.premises = [.call [] a a])
    (input : v.result.formation.input = b) (output : v.result.formation.output = b)
    (choices : v.offer.annotations.collections = [left,right])
    (fixed : Clause.label right = Clause.label left)
    (ports : Covers A free Γ b a (Clause.label left) c.kind xs) :
    A.family.Issued A.provider (ask free Γ b) (value (Clause.label left) c.kind xs) w t (v :: vs) ↔
      ∃ (i : Nat) (h : i < xs.length) (y : Pattern) (child : Witness),
        (c.kind = .vec → i = 0) ∧
        (member (ask free Γ b) (Clause.label left) c.kind xs i h
          (⟨ask free Γ a,child,vs⟩ : Label A) y).valid .program ∧
        w = c.proof v.offer.position.val xs[i] y (xs.eraseIdx i) child ∧
        t = value (Clause.label left) c.kind (y :: xs.eraseIdx i) ∧
        Assigned (typing A.family.signature free) Γ v.result.formation.locals
          (c.initial xs[i] (xs.eraseIdx i)) ∧
        Assigned (typing A.family.signature free) Γ v.result.formation.locals
          (c.final xs[i] y (xs.eraseIdx i)) ∧
        TypedOccurrences.Residual (typing A.family.signature free) Γ v.result.formation.locals
          (c.final xs[i] y (xs.eraseIdx i)) := by
  have row := c.at_offer name ctx v source simple goal choices
  rw [fixed] at row
  have exactRow := c.fires_iff (S := A.family.sites) (s := v) (Γ := Γ) (xs := xs)
    (env := A.provider) (T := typing A.family.signature free)
    (A := b) (B := b) (w := w) (t := t) (vs := vs) _ _ _ _ row goal
  rw [A.family.firing_iff]
  apply exactRow.trans
  constructor
  · rintro ⟨_,_,given,result,i,h,z,child,pos,fired,proof,rfl,initial,final⟩
    have after := reordered (order z h) result
    obtain ⟨tr,_⟩ := TypedFirings.exact_trace.mp fired
    have typed := TypedOccurrences.Step.typed (step := ⟨tr⟩)
    refine ⟨i,h,z,child,pos,⟨given,after,(at_member h).mpr ?_⟩,proof,rfl,initial,final⟩
    exact ⟨ports i h z pos given after typed.1 typed.2,(A.family.firing_iff ..).mpr fired⟩
  · rintro ⟨i,h,z,child,pos,⟨given,after,seen⟩,proof,rfl,initial,final⟩
    have issued := ((at_member h).mp seen).2
    exact ⟨input.symm,output.symm,given,reordered (order z h).symm after,i,h,z,child,pos,
      (A.family.firing_iff ..).mp issued,proof,rfl,initial,final⟩

/-- A typed literal gives the original target in the graph allowing
boundary conversions. A structural literal away from the head needs
a declaration licensing permutations of those very elements. -/
theorem replug (h : i < xs.length) (first : k = .vec → i = 0)
    (event : (member j f k xs i h d y).valid .program)
    (structural : f = none → i ≠ 0 → ∃ r ∈ A.family.signature.terms,
      CollectionTypedAt A.family.signature r k (y :: xs.eraseIdx i)) :
    ∃ p q : Point A, p.val = ⟨j.free,j.ambient,j.input,value f k xs⟩ ∧
      q.val = ⟨j.free,j.ambient,j.output,value f k (y :: xs.eraseIdx i)⟩ ∧
      (Conversion.theory (· ≠ []) .program A).Step p q := by
  let e : (events .program).obj A := ⟨_,event⟩
  have final : HasType A.family.signature j.free j.ambient (value f k (y :: xs.eraseIdx i)) j.output :=
    reordered (order y h).symm event.2.1
  let q : Point A := ⟨⟨j.free,j.ambient,j.output,_⟩,final⟩
  refine ⟨(ends .program e).1,q,rfl,rfl,e,?_,Conversion.same_refl _,⟨rfl,rfl⟩,rfl,?_⟩
  · change path f i ≠ []
    cases f <;> simp [path]
  · exact converted h first final structural

/-- All addressed steps strictly below the root preserve its observable
head, including steps through binders, cuts and set retention. -/
theorem below {p q : Point A} (mark : String → Bool)
    (ok : HeadSeparation.check mark A.family.source.literals A.family.signature)
    (step : (Conversion.theory (· ≠ []) .program A).Step p q) :
    HeadSeparation.observes mark p.val.term = HeadSeparation.observes mark q.val.term := by
  obtain ⟨e,inside,start,last⟩ := step
  refine (HeadSeparation.invariant mark ok start.2.2).trans
    (Eq.trans ?_ (HeadSeparation.invariant mark ok last.2.2))
  change HeadSeparation.observes mark e.val.start = HeadSeparation.observes mark e.val.finish
  obtain ⟨⟨ask,s,atSite,focus,t⟩,_,_,selection⟩ := e
  change atSite ≠ [] at inside
  change SortedSelection A.frames (Label.holds .program) ask s atSite t focus at selection
  cases selection <;> first | rfl | contradiction

/-- Even at one result sort, an issued cross-operation call is a
genuine root step. No other choice of a proper frame can replace it
in any pair of representatives distinguished by the head test. -/
theorem changes
    (source : A.family.signature.rewrites.get v.offer.position = c.rule name ctx none none)
    (simple : v.result.source.bindings = none)
    (goal : v.result.formation.premises = [.call [] a a])
    (choices : v.offer.annotations.collections = [left,right])
    (mark : String → Bool)
    (ok : HeadSeparation.check mark A.family.source.literals A.family.signature)
    (distinct : (Clause.label left).any mark ≠ (Clause.label right).any mark)
    (issued : A.family.Issued A.provider j (value (Clause.label left) c.kind xs) w t (v :: vs)) :
    ∃ p q : Point A, p.val = ⟨j.free,j.ambient,j.input,value (Clause.label left) c.kind xs⟩ ∧
      q.val = ⟨j.free,j.ambient,j.output,t⟩ ∧
      (Conversion.theory Conversion.root .program A).Step p q ∧
      ¬ (Conversion.theory (· ≠ []) .program A).Step p q := by
  have row := c.at_offer name ctx v source simple goal choices
  obtain ⟨_,_,before,after,i,_,y,_,_,_,_,made,_⟩ :=
    (c.fires_iff (S := A.family.sites) (s := v) _ _ _ _ row goal).mp
      ((A.family.firing_iff ..).mp issued)
  let s := value (Clause.label left) c.kind xs
  let lab : Label A := ⟨j,w,v :: vs⟩
  let e : (events .program).obj A :=
    ⟨⟨j,s,[],⟨[],s,lab,t⟩,t⟩,before,after,.root ⟨rfl,issued⟩⟩
  refine ⟨(ends .program e).1,(ends .program e).2,rfl,rfl,
    ⟨e,rfl,Conversion.same_refl _,Conversion.same_refl _⟩,fun step => distinct ?_⟩
  have same := below mark ok step
  change HeadSeparation.observes mark (value (Clause.label left) c.kind xs) =
    HeadSeparation.observes mark t at same
  have read (head : Option String) (zs : List Pattern) :
      HeadSeparation.observes mark (value head c.kind zs) = head.any mark := by cases head <;> rfl
  rwa [made,read,read] at same

/-- Classification at the very same typed endpoints. Equal heads
require coverage of the member ports. Unequal heads require a checked
distinction stable under conversion. No such distinction is presumed
for operations with additional equations. -/
theorem proper_iff
    (source : A.family.signature.rewrites.get v.offer.position = c.rule name ctx none none)
    (simple : v.result.source.bindings = none)
    (goal : v.result.formation.premises = [.call [] a a])
    (input : v.result.formation.input = b) (output : v.result.formation.output = b)
    (choices : v.offer.annotations.collections = [left,right])
    (issued : A.family.Issued A.provider (ask free Γ b)
      (value (Clause.label left) c.kind xs) w t (v :: vs))
    (ports : Clause.label right = Clause.label left →
      Covers A free Γ b a (Clause.label left) c.kind xs)
    (structural : Clause.label left = none → c.kind ≠ .vec →
      ∀ zs, t = value none c.kind zs → ∃ r ∈ A.family.signature.terms,
        CollectionTypedAt A.family.signature r c.kind zs)
    (opaqueHeads : Clause.label right ≠ Clause.label left → ∃ mark,
      HeadSeparation.check mark A.family.source.literals A.family.signature ∧
        (Clause.label left).any mark ≠ (Clause.label right).any mark) :
    (∃ p q : Point A, p.val = ⟨free,Γ,b,value (Clause.label left) c.kind xs⟩ ∧
      q.val = ⟨free,Γ,b,t⟩ ∧ (Conversion.theory (· ≠ []) .program A).Step p q) ↔
    Clause.label right = Clause.label left := by
  constructor
  · rintro ⟨p,q,start,last,step⟩
    by_contra changed
    obtain ⟨mark,ok,distinct⟩ := opaqueHeads changed
    obtain ⟨p',q',start',last',_,bad⟩ :=
      changes c source simple goal choices mark ok distinct issued
    have a : p = p' := Subtype.ext (start.trans start'.symm)
    have b : q = q' := Subtype.ext (last.trans last'.symm)
    exact bad (a ▸ b ▸ step)
  · intro same
    obtain ⟨n,h,z,child,first,event,_,rfl,_⟩ :=
      (frame_iff c source simple goal input output choices same (ports same)).mp issued
    refine replug h first event ?_
    intro bare nonzero
    exact structural bare (fun vec => nonzero (first vec)) _ (by rw [bare])

#print axioms wrapped
#print axioms at_member
#print axioms converted
#print axioms frame_iff
#print axioms replug
#print axioms changes
#print axioms proper_iff

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections.Congruence
