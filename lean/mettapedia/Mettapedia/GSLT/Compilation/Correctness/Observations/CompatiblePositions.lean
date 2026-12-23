module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.FramePrograms

/-!
# Compatible positions of a typed operational presentation

To change an argument, recover the assignment before the declaration's
field permutation. The two instantiations give the two types at the
hole. These types need not coincide. Opening a group of binders still
requires equality of the domains, in order.

Changing one occurrence in a vector keeps its position, changing a bag
member keeps all other occurrences, and changing a set member can merge
it with another. An algebraic carrier can expose a whole subcollection
as one member by its declared laws. Changing a display still needs
the step at that display.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Frames

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual DependentJudgments
open Motion (Theory Query)

variable {n : Nat} {T : Theory}

/-- Keep the entire argument tuple except at the selected field. -/
def argument (T : Theory) (atHead atField : Nat) (q : Query T) : Option (Query T) := do
  let .step x y := q.goal | none
  let i ← T.entry.view[atHead]?
  guard i.source.available
  let left ← unpack i x.value
  let right ← unpack i y.value
  let j ← (List.finRange i.before.arity).find? fun pos => (i.change.slots pos).rev.val == atField
  let active ← T.entry.symbols.find? fun s => s.label == i.source.label && s.kind == i.source.kind
  let field ← active.active.operation.arguments[j.rev.val]?
  guard ((forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val)
  let t := i.before.arguments.lookup j
  under field.locals.length q.context q.assumptions
    ⟨subst left t,left j⟩ ⟨subst right t,right j⟩

/-- Both indices are choices. In particular a permutation never
selects a privileged first copy of a bag member. -/
def membersAt (T : Theory) (i j : Nat) (x y : Term n) :
    Option (Term n × Term n × Term n) := do
  let (f,k,a,xs) ← collectionFields T x
  let (g,l,b,ys) ← collectionFields T y
  guard (f = g ∧ k = l ∧ a = b)
  let u ← xs[i]?
  let v ← ys[j]?
  guard (collectionReplacement k i j xs ys v ||
    (k == .hashSet && decide ((v :: xs).eraseDups.Perm ys.eraseDups)))
  return (a,u,v)

def member (T : Theory) (i j : Nat) (q : Query T) : Option (Query T) := do
  let .step x y := q.goal | none
  let (a,u,v) ← membersAt T i j x.value y.value
  return {q with goal := .step ⟨a,u⟩ ⟨a,v⟩}

def body (q : Query T) : Option (Query T) := do
  let .step x y := q.goal | none
  under 1 q.context q.assumptions x y

theorem body_scope {q inner : Query T} (seen : body q = some inner) :
    inner.depth = q.depth + 1 ∧ inner.assumptions.length = q.assumptions.length := by
  unfold body at seen
  split at seen <;> try contradiction
  exact under_depth 1 _ _ _ _ seen

theorem member_scope {q inner : Query T} {i j : Nat} (seen : member T i j q = some inner) :
    inner.depth = q.depth ∧ HEq inner.context q.context ∧ HEq inner.assumptions q.assumptions := by
  unfold member at seen
  split at seen <;> try contradiction
  obtain ⟨⟨a,u,v⟩,_,seen⟩ := Option.bind_eq_some_iff.mp seen
  cases Option.some.inj seen
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

/-- Distinguish the four kinds of position before numbering them. -/
inductive Place where
  | underBinder
  | operand (head field : Nat)
  | element (before after : Nat)
  | display (rank : Nat)

def Place.read (T : Theory) (q p : Query T) : Place → Bool
  | .underBinder => decide (body q = some p)
  | .operand i j => decide (argument T i j q = some p)
  | .element i j => decide (member T i j q = some p)
  | .display k => Motion.Display.agrees T k p q

def Place.atRank : Nat → Place
  | 0 => .underBinder
  | n+1 => match Nat.unpair n with
    | (0,k) => .operand k.unpair.1 k.unpair.2
    | (1,k) => .element k.unpair.1 k.unpair.2
    | (_,k) => .display k

theorem Place.reaches (p : Place) : ∃ n, atRank n = p := by
  cases p with
  | underBinder => exact ⟨0,rfl⟩
  | operand i j => exact ⟨Nat.pair 0 (Nat.pair i j) + 1,by simp [atRank]⟩
  | element i j => exact ⟨Nat.pair 1 (Nat.pair i j) + 1,by simp [atRank]⟩
  | display k => exact ⟨Nat.pair 2 k + 1,by simp [atRank]⟩

variable (P : Program)

def displays (x y : P.State) (q : P.Claim) : Bool :=
  decide (PathPremises.step P.view q = some (x,y))

/-- The contexts and the inner and outer claims are searched
independently. Both claims are typed in the presentation. -/
def compatible : Positions P := fun x y u v n =>
  let (i,k) := n.unpair
  let (j,l) := k.unpair
  (P.code.claims.atRank i).any fun outer =>
    (P.code.claims.atRank j).any fun inner =>
      displays P x y outer && displays P u v inner &&
        (Place.atRank l).read P.root outer.val inner.val

theorem positioned (x y u v : P.State) :
    (∃ n, compatible P x y u v n) ↔
      ∃ (outer inner : P.Claim) (p : Place),
        Motion.observe outer.val = .step x.val y.val ∧
        Motion.observe inner.val = .step u.val v.val ∧ p.read P.root outer.val inner.val := by
  constructor
  · rintro ⟨n,h⟩
    simp only [compatible,Option.any_eq_true,displays,Bool.and_eq_true,decide_eq_true_eq,
      Program.view_step] at h
    obtain ⟨a,_,b,_,⟨one,two⟩,ok⟩ := h
    exact ⟨a,b,_,one,two,ok⟩
  · rintro ⟨a,b,p,one,two,ok⟩
    obtain ⟨i,left⟩ := P.code.claims.reaches a
    obtain ⟨j,right⟩ := P.code.claims.reaches b
    obtain ⟨l,atPos⟩ := p.reaches
    exact ⟨Nat.pair i (Nat.pair j l),by
      simp only [compatible,Nat.unpair_pair,left,right,Option.any_some,displays,decide_eq_true_eq,
        Bool.and_eq_true,Program.view_step,one,two,atPos,ok,and_self]⟩

/-- Exactly the closure condition on a relation that already contains
the declared steps. Only a typed interpretation of the *same* hole
can move from the inner pair to the outer pair. -/
def ClosedUnder (R : P.State → P.State → Prop) : Prop :=
  ∀ (outer inner : P.Claim) (p : Place) {x y a b u v : P.State},
    P.sourceGraph.Equiv x a → Motion.observe outer.val = .step a.val b.val →
    Motion.observe inner.val = .step u.val v.val → p.read P.root outer.val inner.val →
    R u v → P.sourceGraph.Equiv b y → R x y

theorem compatible_closed : ClosedUnder P (graph (compatible P)).Step := by
  intro outer inner p x y a b u v left whole seen atPlace go right
  obtain ⟨n,hole⟩ := (positioned P a b u v).mpr ⟨outer,inner,p,whole,seen,atPlace⟩
  exact Move.inside left hole go right

theorem compatible_least {R : P.State → P.State → Prop}
    (root : ∀ a b, P.sourceGraph.Step a b → R a b) (closed : ClosedUnder P R)
    {x y : P.State} (go : (graph (compatible P)).Step x y) : R x y := by
  change Move (compatible P) x y at go
  induction go with
  | declared h => exact root _ _ h
  | @inside x y a b u v n left hole _ right ih =>
    obtain ⟨q,r,p,outer,inner,atPlace⟩ := (positioned P a b u v).mp ⟨n,hole⟩
    exact closed q r p left outer inner atPlace ih right

/-- A proper step as observed through all compatible positions. This
characterization does not mention addresses, ranks or search. -/
theorem compatible_search (x y : P.State) :
    (∃ n, (program (compatible P)).search (.contraction,x,y) n) ↔
      ∀ R : P.State → P.State → Prop,
        (∀ a b, P.sourceGraph.Step a b → R a b) → ClosedUnder P R → R x y := by
  rw [search]
  exact ⟨fun go _ root closed => compatible_least P root closed go,
    fun valid => valid _ (fun _ _ => Move.declared) (compatible_closed P)⟩

#print axioms compatible_search

/-- A change of display or frame can never create a step in an
operational theory without contractions. -/
theorem quiet (none : ∀ x y, ¬ P.sourceGraph.Step x y) (F : Positions P)
    (x y : P.State) : ¬ (graph F).Step x y := by
  intro step
  change Move F x y at step
  induction step with
  | declared h => exact none _ _ h
  | inside _ _ _ _ ih => exact ih

example : collectionReplacement .hashBag 0 1 [2,1,1] [1,0,1] 0 := by decide
example : ¬ collectionReplacement .hashBag 0 1 [2,1,1] [1,0] 0 := by decide
example : collectionReplacement .hashSet 0 1 [2,1,1] [1,0] 0 := by decide
example : ¬ collectionReplacement .vec 0 1 [2,1,1] [1,0,1] 0 := by decide

#print axioms positioned
#print axioms body_scope
#print axioms member_scope
#print axioms quiet

end Mettapedia.GSLT.FamilyInterpretation.Frames
