module

public import Mettapedia.GSLT.Compilation.Correctness.Families.ReceivedPrograms
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveDiagrams
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionStages
public import Mettapedia.GSLT.Compilation.Correctness.Families.CombinedQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.CallerSlots
public import Mettapedia.GSLT.Compilation.Correctness.Families.Declarations

/-!
# Routes from a finite support into one receiving language

A route is typed at both ends and carries the local obligations at
each intermediate stage. A cone compares the actions on the entire
language of every generating arrow, including unused declarations.
For a finite support this does not assert anything about arrows
outside the support.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (ActionOf positive)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Route followedBy followed_claim agree_iff_claims)

variable {r : ModuleGrammar.Reader} {L : Vertex → Decode Submission}

/-- A leg retains the declared labels and the intermediate sites. A
later change of family can refer to one of these sites, or omit it. -/
inductive Leg : Place L → Place L → Type
  | identity (p : Place L) : Leg p p
  | move {p q : Place L} {reader : ModuleGrammar.Reader} {label : Atom}
      (a : Interpreted reader p.input q.input label) : Leg p q
  | thenGo {p q z : Place L} (first : Leg p q) (last : Leg q z) : Leg p z

namespace Leg

variable {p q z : Place L}

def action : {p q : Place L} → Leg p q → ActionOf p.input.program q.input.program
  | p,_,.identity _ => ⟨_,TypedDiagram.identity_typed p.input⟩
  | _,_,.move a => a.action
  | _,_,.thenGo f g => followedBy f.action g.action

theorem justified (f : Leg p q) : Route f.action := by
  induction f with
  | identity => exact .stay _ rfl
  | move a => exact .one a.images
  | thenGo _ _ first last => exact .join first last _ rfl

/-- A suffix retains the destinations and source labels. Reading it
from a different point must type each move again at its new source. -/
def steps : {p q : Place L} → Leg p q → List (Place L × Atom)
  | _,_,.identity _ => []
  | _,q,@Leg.move _ _ _ _ label _ => [(q,label)]
  | _,_,.thenGo f g => f.steps ++ g.steps

theorem then_claim (f : Leg p q) (g : Leg q z) (x : p.input.Claim) :
    (f.thenGo g).action.claim x = g.action.claim (f.action.claim x) :=
  followed_claim _ _ _

def agree (f g : Leg p q) : Bool :=
  DependentJudgments.OpenAction.agree p.input.program.root.entry f.action.val g.action.val

theorem agree_iff (f g : Leg p q) :
    f.agree g ↔ ∀ x, f.action.claim x = g.action.claim x :=
  agree_iff_claims f.action g.action

theorem send (f : Leg p q) {x : p.input.Claim}
    (known : Positive.Family.answers p.input.program x) :
    Positive.Family.answers q.input.program (f.action.claim x) :=
  f.justified.send x known

end Leg

def legOf (e : Step r L) : Leg e.source e.target := .move e.map

def through (e : Step r L) : {p q : Place L} → e.source = p → e.target = q → Leg p q
  | _,_,rfl,rfl => legOf e

theorem through_action (e : Step r L) {p q : Place L} (a : e.source = p) (b : e.target = q) :
    (through e a b).action = e.between a b := by
  subst p q
  rfl

/-- Keeping the position with the arrow distinguishes equal occurrences.
A part may have fewer arrows and vertices than the full presentation. -/
structure Part (r : ModuleGrammar.Reader) (L : Vertex → Decode Submission) where
  sites : List (Place L)
  distinct : sites.Nodup
  arrows : List (Nat × Step r L)
  inside : ∀ a ∈ arrows, a.2.source ∈ sites ∧ a.2.target ∈ sites

namespace Part

variable (b : Part r L) {tip : Place L}

def origins : Positive.Family.Origins where
  size := b.sites.length
  name i := (b.sites.get i).address
  stage i := (b.sites.get i).input

abbrev Legs (z : Place L) := ∀ p ∈ b.sites, Leg p z

/-- A row of checked operators and ports decides commutativity on
every open sequent over the domain of the generator. -/
def squares (f : b.Legs tip) : Bool :=
  b.arrows.attach.all fun a =>
    let e := a.val.2
    let ends := b.inside a.val a.property
    ((legOf e).thenGo (f e.target ends.2)).agree (f e.source ends.1)

theorem squares_iff (f : b.Legs tip) :
    b.squares f ↔ ∀ a (h : a ∈ b.arrows) (q : a.2.source.input.Claim),
      (f a.2.target (b.inside a h).2).action.claim (a.2.map.action.claim q) =
      (f a.2.source (b.inside a h).1).action.claim q := by
  simp only [squares,List.all_eq_true,List.mem_attach,true_implies,Subtype.forall,
    Leg.agree_iff,legOf,Leg.action,followed_claim]

/-- Every visible square must hold at this tip. -/
structure Cone (z : Place L) where
  leg : b.Legs z
  coherent : b.squares leg

def checked (f : b.Legs tip) : Decode (b.Cone tip) :=
  if ok : b.squares f then .ok ⟨f,ok⟩ else .error "a generator has different images at the tip"

namespace Cone

variable {b} (c : b.Cone tip)

/-- Once a square commutes, composing all its legs with one checked
interpretation preserves it even if that interpretation identifies terms. -/
def follow {z : Place L} (h : Leg tip z) : b.Cone z where
  leg p member := (c.leg p member).thenGo h
  coherent := by
    refine (b.squares_iff _).mpr ?_
    intro a ha q
    simp only [Leg.then_claim,(b.squares_iff _).mp c.coherent a ha q]

def agree (d : b.Cone tip) : Bool :=
  b.sites.attach.all fun p => (c.leg p.val p.property).agree (d.leg p.val p.property)

theorem agree_iff (d : b.Cone tip) :
    c.agree d ↔ ∀ p (h : p ∈ b.sites) (q : p.input.Claim),
      (c.leg p h).action.claim q = (d.leg p h).action.claim q := by
  simp only [agree,List.all_eq_true,List.mem_attach,true_implies,Subtype.forall,Leg.agree_iff]

end Cone

#print axioms squares_iff
#print axioms Cone.follow
#print axioms Cone.agree_iff

end Part


/-- The arrow at a position has just one interpretation. The rank at
which the formation checks succeeded is immaterial. -/
theorem determined {s t : Step r L} (a : s.source = t.source)
    (b : s.target = t.target) (l : s.label = t.label) : s = t := by
  obtain ⟨⟨x,y,c⟩,f⟩ := s
  obtain ⟨⟨x',y',c'⟩,g⟩ := t
  change x = x' at a
  change y = y' at b
  change c = c' at l
  subst x' y' c'
  cases f.same g
  rfl

local instance : DecidableEq (Step r L) := fun s t =>
  if h : s.source = t.source ∧ s.target = t.target ∧ s.label = t.label then
    .isTrue (determined h.1 h.2.1 h.2.2)
  else .isFalse fun eq => h (by cases eq; exact ⟨rfl,rfl,rfl⟩)

/-- An interpretation from a finite part of one family to another.
The source routes and the receiving continuations end at one stage. -/
structure Transfer (r : ModuleGrammar.Reader) (L : Vertex → Decode Submission) where
  domain : Part r L
  target : Part r L
  tip : Place L
  images : domain.Cone tip
  onward : target.Cone tip

namespace Transfer

variable (f g : Transfer r L)

/-- A fragment can grow. Every stage and each numbered arrow of the
old fragment has to be present in the new one. -/
def Includes := f.target.sites ⊆ g.domain.sites ∧ f.target.arrows ⊆ g.domain.arrows

instance : Decidable (f.Includes g) := by unfold Includes; infer_instance

/-- Use one continuation for the entire intermediate diagram. If its
tip is represented directly then the continuation has to agree with
that representative on every declaration. -/
def checks (h : Leg f.tip g.tip) : Bool :=
  if kept : f.Includes g then
    (if here : f.tip ∈ g.domain.sites then h.agree (g.images.leg _ here) else true) &&
    f.target.sites.attach.all fun p =>
      ((f.onward.leg p.val p.property).thenGo h).agree (g.images.leg _ (kept.1 p.property))
  else false

theorem checks_iff (h : Leg f.tip g.tip) :
    f.checks g h ↔ ∃ kept : f.Includes g,
      (∀ m : f.tip ∈ g.domain.sites, ∀ q,
        h.action.claim q = (g.images.leg _ m).action.claim q) ∧
      ∀ p (m : p ∈ f.target.sites) q,
        h.action.claim ((f.onward.leg p m).action.claim q) =
          (g.images.leg p (kept.1 m)).action.claim q := by
  unfold checks
  split
  · rename_i kept
    have exposed : (if here : f.tip ∈ g.domain.sites then h.agree (g.images.leg _ here) else true) ↔
        ∀ m : f.tip ∈ g.domain.sites, ∀ q,
          h.action.claim q = (g.images.leg _ m).action.claim q := by
      split
      · rename_i here
        exact (h.agree_iff _).trans ⟨fun ok _ => ok,fun ok => ok here⟩
      · rename_i other
        exact ⟨fun _ m => (other m).elim,fun _ => rfl⟩
    simp only [Bool.and_eq_true,exposed,List.all_eq_true,List.mem_attach,true_implies,
      Subtype.forall,Leg.agree_iff,Leg.then_claim]
    exact ⟨fun ok => ⟨kept,ok⟩,fun ⟨_,ok⟩ => ok⟩
  · rename_i missing
    exact ⟨fun no => (by contradiction),fun ⟨kept,_⟩ => (missing kept).elim⟩


/-- Between two represented stages keep the action from the last
represented stage. Testing only prefixes from the first stage could
miss operations introduced half way along a word. -/
structure Segment (p : Place L) where
  start : Place L
  visible : start ∈ g.domain.sites
  path : Leg start p

def Segment.advance {g : Transfer r L} {p q : Place L}
    (s : g.Segment p) (e : Leg p q) : Option (g.Segment q) :=
  if atStop : q ∈ g.domain.sites then
    if ((s.path.thenGo e).thenGo (g.images.leg _ atStop)).agree (g.images.leg _ s.visible)
    then some ⟨q,atStop,.identity q⟩ else none
  else some ⟨s.start,s.visible,s.path.thenGo e⟩

theorem Segment.checked {g : Transfer r L} {p q : Place L}
    (s : g.Segment p) (e : Leg p q) (stop : q ∈ g.domain.sites) :
    (s.advance e).isSome ↔ ∀ x : s.start.input.Claim,
      (g.images.leg _ stop).action.claim (e.action.claim (s.path.action.claim x)) =
        (g.images.leg _ s.visible).action.claim x := by
  simp only [advance,dite_eq_left stop]
  generalize eq : Leg.agree _ _ = yes
  have check := ((s.path.thenGo e).thenGo (g.images.leg _ stop)).agree_iff (g.images.leg _ s.visible)
  rw [eq] at check
  simp only [Leg.then_claim] at check
  rw [← check]
  cases yes <;> simp

def visit : {p q : Place L} → Leg p q → g.Segment p → Option (g.Segment q)
  | _,_,.identity _,s => some s
  | _,_,.move a,s => s.advance (.move a)
  | _,_,.thenGo before after,s => (visit before s).bind (visit after)

def segments : Bool :=
  f.target.sites.attach.all fun p =>
    if h : p.val ∈ g.domain.sites then
      (g.visit (f.onward.leg p.val p.property) ⟨p.val,h,.identity p.val⟩).isSome
    else false

/-- When the first leg lands at a represented intermediate vertex,
going through the common extension agrees with acting there directly. -/
theorem through_vertex {h : Leg f.tip g.tip} (ok : f.checks g h)
    {p x : Place L} (p₁ : p ∈ f.domain.sites) (x₁ : x ∈ f.target.sites)
    (x₂ : x ∈ g.domain.sites) (leg : Leg p x)
    (before : (leg.thenGo (f.onward.leg _ x₁)).agree (f.images.leg _ p₁))
    (q : p.input.Claim) :
    ((f.images.follow h).leg _ p₁).action.claim q =
      (g.images.leg _ x₂).action.claim (leg.action.claim q) := by
  obtain ⟨_,_,all⟩ := (f.checks_iff g h).mp ok
  have first := (Leg.agree_iff _ _).mp before q
  rw [Leg.then_claim] at first
  change ((f.images.leg p p₁).thenGo h).action.claim q = _
  rw [Leg.then_claim,← first,all]

def compose (h : Leg f.tip g.tip) : Decode (Transfer r L) :=
  if f.segments g && f.checks g h then .ok ⟨f.domain,g.target,g.tip,f.images.follow h,g.onward⟩
  else .error "the intermediate diagram has no such common continuation"

/-- The first comparison cannot disappear when a later map identifies
two actions. All three cones have already passed their own checks. -/
theorem composed {h : Leg f.tip g.tip} {j : Transfer r L}
    (ok : f.compose g h = .ok j) :
    f.segments g ∧ f.checks g h ∧ j = ⟨f.domain,g.target,g.tip,f.images.follow h,g.onward⟩ := by
  unfold compose at ok
  split at ok
  · rename_i yes
    obtain ⟨stops,all⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨stops,all,(Except.ok.inj ok).symm⟩
  · contradiction

#print axioms Segment.checked
#print axioms through_vertex
#print axioms checks_iff
#print axioms composed

end Transfer

end Mettapedia.GSLT.FamilyInterpretation.Cospan
