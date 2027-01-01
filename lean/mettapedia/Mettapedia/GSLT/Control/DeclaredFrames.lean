module

public import Mettapedia.GSLT.Control.EvaluationStrategyNeed
public import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.OSLF.MeTTaIL.Substitution
public import Mettapedia.OSLF.MeTTaIL.CollectionLaws
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions

/-!
# Declared frames: where a step contracts below the root

A language contracts its root rewrites at the root and inside the frames it declares. A frame is
an argument of a constructor, the body of a binder (a port), an element of a collection, or a cut
of a flattening carrier. A **frame set** (`FrameSet`) declares them, each with a guard that may read
the frame's other parts. The **framed step** (`Framed`) contracts at the root or inside a declared
frame.

* **Frames at a sort** (`SortedFrameSet`, `SortedFramed`): at an occurrence of a sort, a frame's
  guard names the sort of its hole, so a hole's sort may read the other parts and two collections
  of one kind may hold elements of different sorts. One sort is the case `FrameSet`, `Framed`.
* **Binder ports open natively.** A port's body is entered by opening its bound variables at
  distinct names, one for each (one for `λ`, `n` for a binder of `n` variables), and closed back
  over them: the body steps at every such list of names outside a finite set, so the step under the
  binder never meets a dangling index (`SortedFramed.port`).
* **Elements are occurrences.** An element frame replaces a selected occurrence in place by its
  contractum; in a set, a selected member may instead be kept beside it.
* **Cuts.** The sub-collections of a flattening carrier are places: a bag gives any of its
  occurrences to a part, a set may also keep a member it gives, and a vector gives a segment
  (`SortedFramed.group`, `SortedFramed.segment`). The part is read under the carrier's laws
  (`packPart`: its unit when empty, its member when single) and contracted at its root; its
  contractum is merged back (`CollectionLaws.splice`), beside the members that stay, or in the
  segment's place. One member stays, and a single consumed member is an element, not a cut.
* **The unrestricted step is one frame set**: every argument, and nothing else
  (`framed_arguments_iff_compatible`, against `Declaration.Compatible`).
* **More frames, more steps** (`framed_mono`).
* **An evaluation declaration is a guarded frame set** (`lowered_iff_framed`): its strict
  positions, each guarded by values at the positions before it (`FrameSet.ofDeclaration`), so a
  declaration whose frames a frame set contains is a strategy of its framed step
  (`lowered_isStrategy_framed`).
* **A language declares its frames** by its congruence rules (`FrameSet.declared`): a rule
  `if x ~> y then c(.., x, ..) ~> c(.., y, ..)` declares an argument, a rule whose hole sits under
  a binder, as `Lam(^.x) ~> Lam(^.y)` or `Two(^(a, b).x) ~> Two(^(a, b).y)`, declares a port, and a rule
  `if S ~> T then {S, ...rest} ~> {T, ...rest}` declares the elements of that collection, and its
  cuts when the collection flattens (`CollectionLaws.declared`). The other parts of such a rule are
  distinct metavariables, so these frames are unguarded.

Not covered yet: `declared` reads no congruence rule with a further premise, which would declare a
guarded frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (Laws splice)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take partOf restOf Cut Segment)

universe u

/-! ## Binders and parts -/

/-- **The bound variables and body of a binder**: a `λ` binds one variable, a binder of `n`
variables binds `n`. -/
def binderOf : Pattern → Option (Nat × Pattern)
  | .lambda _ body => some (1, body)
  | .multiLambda n _ body => some (n, body)
  | _ => none

/-- A binder with its body replaced. -/
def withBody : Pattern → Pattern → Pattern
  | .lambda h _, body => .lambda h body
  | .multiLambda n names _, body => .multiLambda n names body
  | other, _ => other

@[simp] theorem binderOf_lambda (h : Option String) (body : Pattern) :
    binderOf (.lambda h body) = some (1, body) := rfl

@[simp] theorem binderOf_multiLambda (n : Nat) (names : List String) (body : Pattern) :
    binderOf (.multiLambda n names body) = some (n, body) := rfl

@[simp] theorem withBody_lambda (h : Option String) (body body' : Pattern) :
    withBody (.lambda h body) body' = .lambda h body' := rfl

@[simp] theorem withBody_multiLambda (n : Nat) (names : List String) (body body' : Pattern) :
    withBody (.multiLambda n names body) body' = .multiLambda n names body' := rfl

/-- A binder is a `λ` or a binder of several variables. -/
theorem binderOf_eq_some {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) :
    (∃ h, b = .lambda h body ∧ n = 1) ∨ ∃ names, b = .multiLambda n names body := by
  cases b with
  | lambda h body₀ =>
      simp only [binderOf_lambda, Option.some.injEq, Prod.mk.injEq] at binder
      exact .inl ⟨h, by rw [binder.2], binder.1.symm⟩
  | multiLambda k names body₀ =>
      simp only [binderOf_multiLambda, Option.some.injEq, Prod.mk.injEq] at binder
      obtain ⟨rfl, rfl⟩ := binder
      exact .inr ⟨names, rfl⟩
  | _ => simp [binderOf] at binder

/-- **The part a cut reads**, under a flattening carrier's laws: the unit when empty, the member
when single, a sub-collection otherwise. -/
def packPart (ct : CollType) (unit : Option String) : List Pattern → Pattern
  | [] =>
      match unit with
      | some label => .apply label []
      | none => .collection ct [] none
  | [x] => x
  | x :: y :: more => .collection ct (x :: y :: more) none

/-! ## Frames at a sort -/

/-- **Frames at a sort.** At an occurrence of sort `s`, each guard reads the frame's other parts
and names the sort of its hole, or answers that the position is no frame there. -/
structure SortedFrameSet (I : Type u) where
  /-- At sort `s`, argument `i` of `c(args)` is a frame whose hole has the returned sort. -/
  argument : I → String → List Pattern → Nat → Option I
  /-- At sort `s`, the binder at argument `i` of `c(args)` is a port. Its body, opened at names,
  one for each bound variable, has the returned sort at those names. -/
  port : I → String → List Pattern → Nat → Option (List String → I)
  /-- At sort `s`, element `i` of a collection is a frame whose hole has the returned sort. -/
  element : I → CollType → List Pattern → Option String → Nat → Option I
  /-- At sort `s`, a collection is a flattening carrier whose cuts are places: it answers with its
  unit and the sort of a part. -/
  group : I → CollType → List Pattern → Option String → Option (Option String × I)

variable {I : Type u}

/-- **The framed step at a sort**: a root contraction, at the root or inside a frame, at the
frame's hole sort.

* A port's body steps at every list of distinct names outside a finite set, one name for each
  bound variable, opened there, so the result is closed over the same binder.
* An element is selected as an occurrence: consumed and replaced in place by its contractum, or,
  in a set, kept beside it.
* A cut of a flattening carrier contracts its part at the root and merges the contractum back:
  beside the members that stay in a bag or a set, in the segment's place in a vector. -/
inductive SortedFramed (F : SortedFrameSet I) (root : I → Pattern → Pattern → Prop) :
    I → Pattern → Pattern → Prop
  | root {s : I} {r r' : Pattern} : root s r r' → SortedFramed F root s r r'
  | argument {s s' : I} {c : String} {args : List Pattern} {i : Nat} {x y : Pattern} :
      F.argument s c args i = some s' → args[i]? = some x → SortedFramed F root s' x y →
      SortedFramed F root s (.apply c args) (.apply c (args.set i y))
  | port {s : I} {opened : List String → I} {c : String} {args : List Pattern} {i : Nat}
      {b : Pattern} {n : Nat} {body body' : Pattern} (avoid : List String) :
      F.port s c args i = some opened → args[i]? = some b → binderOf b = some (n, body) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ avoid) →
        SortedFramed F root (opened xs) (openNames 0 xs body) (openNames 0 xs body')) →
      SortedFramed F root s (.apply c args) (.apply c (args.set i (withBody b body')))
  | element {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String} {i : Nat}
      {x y : Pattern} :
      F.element s ct elems rest i = some s' → elems[i]? = some x → SortedFramed F root s' x y →
      SortedFramed F root s (.collection ct elems rest) (.collection ct (elems.set i y) rest)
  | keep {s s' : I} {elems : List Pattern} {rest : Option String} {i : Nat} {x y : Pattern} :
      F.element s .hashSet elems rest i = some s' → elems[i]? = some x → SortedFramed F root s' x y →
      SortedFramed F root s (.collection .hashSet elems rest) (.collection .hashSet (y :: elems) rest)
  | group {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
      {unit : Option String} {codes : List Take} {y : Pattern} :
      F.group s ct elems rest = some (unit, s') → ct ≠ .vec → Cut (ct == .hashSet) codes elems.length →
      root s' (packPart ct unit (partOf codes elems)) y →
      SortedFramed F root s (.collection ct elems rest)
        (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest)
  | segment {s s' : I} {elems : List Pattern} {rest : Option String} {unit : Option String}
      {start len : Nat} {y : Pattern} :
      F.group s .vec elems rest = some (unit, s') → Segment start len elems.length →
      root s' (packPart .vec unit ((elems.drop start).take len)) y →
      SortedFramed F root s (.collection .vec elems rest)
        (.collection .vec (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) rest)

/-- Every frame of `F` is a frame of `G`, at the same hole sort. -/
structure SortedFrameSet.Sub (F G : SortedFrameSet I) : Prop where
  argument : ∀ s c args i s', F.argument s c args i = some s' → G.argument s c args i = some s'
  port : ∀ s c args i opened, F.port s c args i = some opened → G.port s c args i = some opened
  element : ∀ s ct elems rest i s',
    F.element s ct elems rest i = some s' → G.element s ct elems rest i = some s'
  group : ∀ s ct elems rest a, F.group s ct elems rest = some a → G.group s ct elems rest = some a

/-- **More frames and more root contractions give more steps.** -/
theorem sortedFramed_mono {F G : SortedFrameSet I} {root root' : I → Pattern → Pattern → Prop}
    (sub : F.Sub G) (roots : ∀ s a b, root s a b → root' s a b) {s : I} {a b : Pattern}
    (step : SortedFramed F root s a b) : SortedFramed G root' s a b := by
  induction step with
  | root contracts => exact .root (roots _ _ _ contracts)
  | argument frame at' _ ih => exact .argument (sub.argument _ _ _ _ _ frame) at' ih
  | port avoid frame at' binder _ ih => exact .port avoid (sub.port _ _ _ _ _ frame) at' binder ih
  | element frame at' _ ih => exact .element (sub.element _ _ _ _ _ _ frame) at' ih
  | keep frame at' _ ih => exact .keep (sub.element _ _ _ _ _ _ frame) at' ih
  | group frame unordered cut contracts =>
      exact .group (sub.group _ _ _ _ _ frame) unordered cut (roots _ _ _ contracts)
  | segment frame segment contracts =>
      exact .segment (sub.group _ _ _ _ _ frame) segment (roots _ _ _ contracts)

/-! ## One sort -/

/-- **A declared frame set**: frames at one sort. A frame answers `some ()`; a position that is no
frame answers `none`. -/
abbrev FrameSet : Type := SortedFrameSet Unit

/-- **The framed step**: the framed step at the one sort. -/
abbrev Framed (F : FrameSet) (root : Pattern → Pattern → Prop) : Pattern → Pattern → Prop :=
  SortedFramed F (fun _ => root) ()

/-- A frame exactly when the test holds. -/
def frameIf (b : Bool) : Option Unit := if b then some () else none

@[simp] theorem frameIf_eq_some {b : Bool} {u : Unit} : frameIf b = some u ↔ b = true := by
  cases b <;> simp [frameIf]

@[simp] theorem frameIf_eq_none {b : Bool} : frameIf b = none ↔ b = false := by
  cases b <;> simp [frameIf]

theorem eq_some_of_isSome {o : Option Unit} (some : o.isSome = true) : o = .some () := by
  cases o <;> simp_all

namespace FrameSet

/-- Every argument, and nothing else: the frames of the unrestricted step. -/
def arguments : FrameSet :=
  ⟨fun _ _ _ _ => some (), fun _ _ _ _ => none, fun _ _ _ _ _ => none, fun _ _ _ _ => none⟩

/-- The argument frames of a frame set, without its ports, elements and cuts. -/
def argumentsOf (F : FrameSet) : FrameSet :=
  ⟨F.argument, fun _ _ _ _ => none, fun _ _ _ _ _ => none, fun _ _ _ _ => none⟩

theorem argumentsOf_sub (F : FrameSet) : F.argumentsOf.Sub F :=
  ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ _ h => (by cases h)⟩

end FrameSet

/-- **More frames and more root contractions give more steps.** -/
theorem framed_mono {F G : FrameSet} {root root' : Pattern → Pattern → Prop} (sub : F.Sub G)
    (roots : ∀ a b, root a b → root' a b) {s t : Pattern} (step : Framed F root s t) :
    Framed G root' s t :=
  sortedFramed_mono sub (fun _ a b contracts => roots a b contracts) step

theorem framed_of_compatible {root : Pattern → Pattern → Prop} {s t : TermView.ofPattern.Term}
    (step : Declaration.Compatible (V := TermView.ofPattern) root s t) :
    Framed FrameSet.arguments root s t := by
  induction step with
  | root contracts => exact .root contracts
  | argument at' _ ih => exact .argument rfl at' ih

theorem compatible_of_framed {root : Pattern → Pattern → Prop} {u : Unit} {s t : Pattern}
    (step : SortedFramed FrameSet.arguments (fun _ => root) u s t) :
    Declaration.Compatible (V := TermView.ofPattern) root s t := by
  induction step with
  | root contracts => exact .root contracts
  | argument _ at' _ ih => exact .argument at' ih
  | port _ frame => cases frame
  | element frame => cases frame
  | keep frame => cases frame
  | group frame => cases frame
  | segment frame => cases frame

/-- **The unrestricted step is the framed step of every argument.** -/
theorem framed_arguments_iff_compatible {root : Pattern → Pattern → Prop} {s t : Pattern} :
    Framed FrameSet.arguments root s t ↔ Declaration.Compatible (V := TermView.ofPattern) root s t :=
  ⟨compatible_of_framed, framed_of_compatible⟩

/-- **A step from an application** contracts it at the root, inside an argument frame, or inside a
port's body opened at every list of fresh names outside a finite set. -/
theorem framed_apply_cases {F : FrameSet} {root : Pattern → Pattern → Prop} {c : String}
    {args : List Pattern} {t : Pattern} (step : Framed F root (.apply c args) t) :
    root (.apply c args) t ∨
      (∃ i x y, F.argument () c args i = some () ∧ args[i]? = some x ∧ Framed F root x y ∧
        t = .apply c (args.set i y)) ∨
      (∃ (i : Nat) (b : Pattern) (n : Nat) (body body' : Pattern) (avoid : List String)
        (opened : List String → Unit), F.port () c args i = some opened ∧ args[i]? = some b ∧
        binderOf b = some (n, body) ∧
        (∀ xs : List String, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ avoid) →
          Framed F root (openNames 0 xs body) (openNames 0 xs body')) ∧
        t = .apply c (args.set i (withBody b body'))) := by
  cases step with
  | root contracts => exact .inl contracts
  | argument frame at' inner => exact .inr (.inl ⟨_, _, _, frame, at', inner, rfl⟩)
  | port avoid frame at' binder inner =>
      exact .inr (.inr ⟨_, _, _, _, _, avoid, _, frame, at', binder, inner, rfl⟩)

/-- **A constant moves only at the root**: it has no argument to enter. -/
theorem framed_constant {F : FrameSet} {root : Pattern → Pattern → Prop} {c : String} {u : Pattern} :
    Framed F root (.apply c []) u ↔ root (.apply c []) u := by
  constructor
  · intro step
    rcases framed_apply_cases step with rooted | ⟨_, _, _, _, at', _⟩ | ⟨_, _, _, _, _, _, _, _, at', _⟩
    · exact rooted
    · simp at at'
    · simp at at'
  · exact fun rooted => .root rooted

/-- A step from an application none of whose arguments is a frame or a port is a root
contraction. -/
theorem framed_apply_root {F : FrameSet} {root : Pattern → Pattern → Prop} {c : String}
    {args : List Pattern} (noArgument : ∀ i, F.argument () c args i = none)
    (noPort : ∀ i, F.port () c args i = none) {t : Pattern} (step : Framed F root (.apply c args) t) :
    root (.apply c args) t := by
  cases step with
  | root contracts => exact contracts
  | argument frame => rw [noArgument] at frame; cases frame
  | port _ frame => rw [noPort] at frame; cases frame

/-! ## The frames a language declares -/

namespace FrameSet

/-- The other parts of a congruence rule's two sides are the same distinct metavariables, apart
from the hole's `x` and `y`. -/
def unguarded (xs ys : List Pattern) (i : Nat) (x y : String) : Bool :=
  let others := xs.eraseIdx i
  others == ys.eraseIdx i && x != y &&
    others.all (fun p => match p with
      | .fvar o => o != x && o != y
      | _ => false) &&
    (others.filterMap (fun p => match p with
      | .fvar o => some o
      | _ => none)).Nodup

/-- A rule `if x ~> y then c(.., x, ..) ~> c(.., y, ..)`, of arity `n`, with the hole at `i`. -/
def argumentRule (r : RewriteRule) (c : String) (n i : Nat) : Bool :=
  match r.premises, r.left, r.right with
  | [.congruence (.fvar x) (.fvar y)], .apply c₁ xs, .apply c₂ ys =>
      c₁ == c && c₂ == c && xs.length == n && ys.length == n &&
        xs[i]? == some (.fvar x) && ys[i]? == some (.fvar y) && unguarded xs ys i x y
  | _, _, _ => false

/-- A rule `if x ~> y then c(.., ^.x, ..) ~> c(.., ^.y, ..)`, of arity `n`, with the binder at `i`:
the two sides hold the same binder, a `λ` or a binder of the same number of variables, whatever
their display names. -/
def portRule (r : RewriteRule) (c : String) (n i : Nat) : Bool :=
  match r.premises, r.left, r.right with
  | [.congruence (.fvar x) (.fvar y)], .apply c₁ xs, .apply c₂ ys =>
      c₁ == c && c₂ == c && xs.length == n && ys.length == n &&
        (match xs[i]?, ys[i]? with
          | some (.lambda _ (.fvar x')), some (.lambda _ (.fvar y')) => x' == x && y' == y
          | some (.multiLambda k _ (.fvar x')), some (.multiLambda k' _ (.fvar y')) =>
              k == k' && x' == x && y' == y
          | _, _ => false) &&
        unguarded xs ys i x y
  | _, _, _ => false

/-- A rule `if S ~> T then {S, ...rest} ~> {T, ...rest}` over collections of type `ct`. -/
def elementRule (r : RewriteRule) (ct : CollType) : Bool :=
  match r.premises, r.left, r.right with
  | [.congruence (.fvar x) (.fvar y)], .collection ct₁ [.fvar x'] (some rest₁),
      .collection ct₂ [.fvar y'] (some rest₂) =>
      ct₁ == ct && ct₂ == ct && x' == x && y' == y && rest₁ == rest₂ && x != y && rest₁ != x &&
        rest₁ != y
  | _, _, _ => false

/-- The cuts of a collection type whose elements are frames, when it flattens: its unit. -/
def cutUnit (lang : LanguageDef.Source) (ct : CollType) : Option (Option String) :=
  if lang.rewrites.any (elementRule · ct) then
    ((Mettapedia.OSLF.MeTTaIL.CollectionLaws.declared lang).find? (·.kind = ct)).map (·.unit)
  else none

/-- **The frames a language declares** by its congruence rules, and the cuts of its flattening
collections. -/
def declared (lang : LanguageDef.Source) : FrameSet where
  argument _ c args i := frameIf (lang.rewrites.any (argumentRule · c args.length i))
  port _ c args i := (frameIf (lang.rewrites.any (portRule · c args.length i))).map fun _ _ => ()
  element _ ct _ _ _ := frameIf (lang.rewrites.any (elementRule · ct))
  group _ ct _ _ := (cutUnit lang ct).map fun unit => (unit, ())

end FrameSet

/-! ## An evaluation declaration is a guarded frame set -/

namespace FrameSet

variable (d : Declaration TermView.ofPattern)

/-- Whether position `q` is reached along an evaluation order: it is a position of the order, and
every earlier position of the order holds a value. -/
def reached (args : List Pattern) (q : Nat) : List Nat → Bool
  | [] => false
  | first :: later => first == q || ((args[first]?).any d.isValue && reached args q later)

theorem reached_iff (args : List Pattern) (q : Nat) : ∀ order : List Nat,
    reached d args q order = true ↔ ∃ i : Nat, order[i]? = some q ∧
      ∀ j < i, ∀ q', order[j]? = some q' → ∃ v, args[q']? = some v ∧ d.isValue v = true
  | [] => by simp [reached]
  | first :: later => by
      simp only [reached, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Option.any_eq_true]
      rw [reached_iff args q later]
      constructor
      · rintro (rfl | ⟨⟨v, hv, value⟩, i, at', before⟩)
        · exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        · refine ⟨i + 1, by simpa using at', fun j hj q' hq' => ?_⟩
          rcases j with _ | j
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hq'
            subst hq'
            exact ⟨v, hv, value⟩
          · exact before j (by omega) q' (by simpa using hq')
      · rintro ⟨i, at', before⟩
        rcases i with _ | i
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
          exact .inl at'
        · obtain ⟨v, hv, value⟩ := before 0 (by omega) first rfl
          exact .inr ⟨⟨v, hv, value⟩, i, by simpa using at',
            fun j hj q' hq' => before (j + 1) (by omega) q' (by simpa using hq')⟩

/-- **The frames of an evaluation declaration**: each strict position of a constructor, guarded by
values at the positions before it in the evaluation order. -/
def ofDeclaration : FrameSet :=
  ⟨fun _ c args q => frameIf (reached d args q (d.strict c)), fun _ _ _ _ => none,
    fun _ _ _ _ _ => none, fun _ _ _ _ => none⟩

end FrameSet

theorem framed_of_lowered (d : Declaration TermView.ofPattern) {contract : Pattern → Pattern → Prop}
    {s t : TermView.ofPattern.Term} (step : d.Lowered contract s t) :
    Framed (FrameSet.ofDeclaration d) (fun r r' => d.Ready r ∧ contract r r') s t := by
  induction step with
  | rule ready contracts => exact .root ⟨ready, contracts⟩
  | congruence at' before get _ ih =>
      exact .argument (frameIf_eq_some.mpr ((FrameSet.reached_iff d _ _ _).mpr ⟨_, at', before⟩)) get ih

theorem lowered_of_framed (d : Declaration TermView.ofPattern) {contract : Pattern → Pattern → Prop}
    {u : Unit} {s t : Pattern}
    (step : SortedFramed (FrameSet.ofDeclaration d) (fun _ r r' => d.Ready r ∧ contract r r') u s t) :
    d.Lowered contract s t := by
  induction step with
  | root contracts => exact .rule contracts.1 contracts.2
  | argument frame get _ ih =>
      obtain ⟨_, at', before⟩ := (FrameSet.reached_iff d _ _ _).mp (frameIf_eq_some.mp frame)
      exact .congruence at' before get ih
  | port _ frame => cases frame
  | element frame => cases frame
  | keep frame => cases frame
  | group frame => cases frame
  | segment frame => cases frame

/-- **An evaluation declaration is a guarded frame set**: its elaborated step is the framed step of
its strict positions, each guarded by values at the positions before it, over its root
contractions at ready terms. -/
theorem lowered_iff_framed (d : Declaration TermView.ofPattern) {contract : Pattern → Pattern → Prop}
    {s t : Pattern} :
    d.Lowered contract s t ↔ Framed (FrameSet.ofDeclaration d) (fun r r' => d.Ready r ∧ contract r r') s t :=
  ⟨framed_of_lowered d, lowered_of_framed d⟩

/-- **A declaration whose frames are among a frame set's is a strategy of its framed step.** -/
theorem lowered_isStrategy_framed (d : Declaration TermView.ofPattern) {F : FrameSet}
    (sub : (FrameSet.ofDeclaration d).Sub F) (contract : Pattern → Pattern → Prop) :
    Mettapedia.Logic.Relation.StrategyNeed.IsStrategy (d.Lowered contract) (Framed F contract) :=
  fun step => framed_mono sub (fun _ _ ready => ready.2) ((lowered_iff_framed d).mp step)

/-! ## Axiom audit -/

#print axioms sortedFramed_mono
#print axioms framed_mono
#print axioms framed_arguments_iff_compatible
#print axioms framed_apply_root
#print axioms framed_apply_cases
#print axioms framed_constant
#print axioms FrameSet.reached_iff
#print axioms lowered_iff_framed
#print axioms lowered_isStrategy_framed

end Mettapedia.GSLT.Control
