module

public import Mettapedia.OSLF.Syntax.ContextualSupportSubstitution
public import Mettapedia.OSLF.Syntax.ContextualFamilyABTInstantiation
public import Mettapedia.Logic.Relation.StoreDependencies

/-!
# Bounded stabilization of contextual substitution

A partial assignment over one declaration family assigns some identities an
image over the same family in the declared parameter context, as metavariables
of contextual modal type theory. Unassigned identities keep their generators
(`PartialAssignment.extend`), and a round is simultaneous contextual
instantiation by that extension. Terms are intrinsically scoped, so every term
and image is well scoped.

The assignment is a store (`Logic.Relation.StoreDependencies`) whose support
function is contextual support. Object variables bound by the signature are
not identities and form no dependencies; an unassigned identity is a leaf.
An out-closed set holding the support of a term holds the support of every
round (`PartialAssignment.bounded_iterate`), so an identity outside it appears
in no round. On MeTTa's binding store such sets characterize the negative
occurs check exactly. Here an identity may appear in no round although every
out-closed set holding the support contains it, because an image may ignore an
argument: `StabilizationControls.discarded_argument_has_no_certificate`.
Under the weak rank invariant the identities ranked below `x` are
out-closed, so `x` appears in no round of a term whose support is ranked
below `x` (`not_mem_support_iterate_of_weaklyRanked`). The weak invariant
excludes but does not stabilize: a constant rank weakly ranks a cycle
(`StabilizationControls.weakly_ranked_cycle_never_settles`).

With the assigned identities in levels `1` through `d` (`Levels`), `d` rounds
leave no assigned identity in the support of any term
(`support_iterate_unassigned`). The result is stable under one more round,
and the `d`-round operation is idempotent. The `d`-th power of the assignment
is an idempotent solved form of the assignment read as a triangular
substitution: it solves the assignment's equations (`power_solves`), every
solution factors through it (`power_factors`), it is the only solution that
leaves each unassigned identity at its generator (`power_unique`), and it is idempotent
(`power_idempotent`). A strict rank with the assigned identities in `1`
through `d` gives levels (`StoreDependencies.Ranked.levels`). For a fixed
rank levels are weaker, since they leave the ranks of unassigned identities
free; ranking the unassigned identities `0` gives a strict rank, so some rank
gives levels exactly when some strict rank does
(`StoreDependencies.exists_levels_iff_exists_ranked`). Without levels, a
two-hole cycle alternates with period two (`StabilizationControls.cycle_parity`)
and never settles (`StabilizationControls.cycle_never_settles`).

The readback agrees with scoped grafting of abstract binding trees: one graft
by the `n`-th power of the assignment lowers the `n`-th round
(`CommonABT.instantiate_power`), and with levels `1` through `d` grafting the
`d`-th round by the assignment gives its own lowering
(`CommonABT.instantiate_readback`).

## References

* A. Nanevski, F. Pfenning and B. Pientka, "Contextual modal type theory",
  ACM Transactions on Computational Logic 9(3), 2008: metavariables with
  declared parameter contexts, and contextual substitution.
* B. Pientka, "A type-theoretic foundation for programming with higher-order
  abstract syntax and first-class substitutions", POPL 2008: simultaneous
  contextual substitution (§3.3), of which a round is one.
* D. Miller, "A logic programming language with lambda-abstraction, function
  variables, and simple unification", Journal of Logic and Computation 1(4),
  1991: higher-order patterns. The images in the chain apply holes to
  distinct parameters, as patterns do; the chain term passes a constant, and
  the results hold for general application.
* M. Fiore, G. Plotkin and D. Turi, "Abstract syntax and variable binding",
  LICS 1999: intrinsically scoped syntax with binding.
* R. Harper, *Practical Foundations for Programming Languages*: abstract
  binding trees.
* F. Baader and W. Snyder, "Unification theory", *Handbook of Automated
  Reasoning*, 2001: solved forms, whose substitutions are idempotent most
  general unifiers, reached from triangular (dag-solved) forms.
* R. Kumar and M. Norrish, "(Nominal) unification by recursive descent with
  triangular substitutions", ITP 2010: triangular substitutions.
* G. Dowek, "Higher-order unification and matching", *Handbook of Automated
  Reasoning*, 2001: images that ignore their arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily

variable {S : Signature} {V : Type}

/-- A **partial contextual assignment** over one declaration family: each identity is unassigned
or assigned an image over the same family, in its declared parameter context. -/
abbrev PartialAssignment (declaration : V → MetaArity S) : Type :=
  (identity : V) → Option (Term (signature S declaration) (declaration identity).1 (declaration identity).2)

namespace PartialAssignment

/-- The type of the image of an identity. -/
abbrev Image (declaration : V → MetaArity S) (identity : V) : Type :=
  Term (signature S declaration) (declaration identity).1 (declaration identity).2

variable {declaration : V → MetaArity S}

/-- Assigned identities take their images; unassigned ones keep their generators. -/
def extend (σ : PartialAssignment declaration) : Assignment declaration declaration :=
  fun identity => (σ identity).getD (generator declaration identity)

theorem extend_some {σ : PartialAssignment declaration} {identity : V}
    {image : Image declaration identity} (bound : σ identity = some image) :
    σ.extend identity = image := by
  simp only [extend, bound, Option.getD_some]

theorem extend_none {σ : PartialAssignment declaration} {identity : V}
    (unbound : σ identity = none) : σ.extend identity = generator declaration identity := by
  simp only [extend, unbound, Option.getD_none]

/-- Out-closure in the store of a partial assignment. -/
abbrev OutClosed (σ : PartialAssignment declaration) (L : V → Prop) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.OutClosed (Image := Image declaration) support σ L

/-- The weak rank invariant in the store of a partial assignment. -/
abbrev WeaklyRanked {α : Type*} [Preorder α] (rank : V → α)
    (σ : PartialAssignment declaration) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.WeaklyRanked (Image := Image declaration) support
    rank σ

/-- The strict rank invariant in the store of a partial assignment. -/
abbrev Ranked {α : Type*} [Preorder α] (rank : V → α) (σ : PartialAssignment declaration) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.Ranked (Image := Image declaration) support rank σ

/-- Levels `1` through `d` in the store of a partial assignment. -/
abbrev Levels (rank : V → Nat) (d : Nat) (σ : PartialAssignment declaration) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.Levels (Image := Image declaration) support rank d σ

/-- The image of an identity under the extension is bounded by `L` when the identity is
unassigned and in `L`, or assigned an image bounded by `L`. -/
theorem bounded_extend {σ : PartialAssignment declaration} {L : V → Prop} {identity : V}
    (assigned : ∀ image, σ identity = some image → Bounded L image)
    (unassigned : σ identity = none → L identity) : Bounded L (σ.extend identity) := by
  cases bound : σ identity with
  | none =>
      intro y member
      rw [extend_none bound, support_generator, List.mem_singleton] at member
      subst member
      exact unassigned bound
  | some image =>
      rw [extend_some bound]
      exact assigned image bound

/-- **Closure under contextual instantiation.**  An out-closed set holding the support of a term
holds the support of the term after one round. -/
theorem bounded_instantiate_extend {σ : PartialAssignment declaration} {L : V → Prop}
    (closed : σ.OutClosed L) {Γ : Ctx S} {sort : S.Srt}
    {term : Term (signature S declaration) Γ sort} (bounded : Bounded L term) :
    Bounded L (instantiate σ.extend term) :=
  bounded_instantiate L σ.extend term fun identity member =>
    bounded_extend (fun image bound => closed identity image bound (bounded identity member))
      fun _ => bounded identity member

/-- An out-closed set holding the support of a term holds the support of every round. -/
theorem bounded_iterate {σ : PartialAssignment declaration} {L : V → Prop}
    (closed : σ.OutClosed L) {Γ : Ctx S} {sort : S.Srt}
    {term : Term (signature S declaration) Γ sort} (bounded : Bounded L term) :
    ∀ n : Nat, Bounded L ((instantiate σ.extend)^[n] term)
  | 0 => bounded
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact bounded_instantiate_extend closed (bounded_iterate closed bounded n)

/-- **An out-closed certificate keeps an identity out of every round.**  This is the direction
of `FreshFrameOccursCheck.not_reaches_iff_outClosed` that survives contextual instantiation;
the converse fails (`StabilizationControls.discarded_argument_has_no_certificate`). -/
theorem not_mem_support_iterate {σ : PartialAssignment declaration} {L : V → Prop}
    (closed : σ.OutClosed L) {Γ : Ctx S} {sort : S.Srt}
    {term : Term (signature S declaration) Γ sort} (bounded : Bounded L term) {x : V}
    (outside : ¬ L x) (n : Nat) : x ∉ support ((instantiate σ.extend)^[n] term) :=
  fun member => outside (bounded_iterate closed bounded n x member)

/-- **Exclusion under the weak rank invariant.**  The identities ranked below `x` are out-closed,
so `x` appears in no round of a term whose support is ranked below `x`. -/
theorem not_mem_support_iterate_of_weaklyRanked {α : Type*} [Preorder α] {rank : V → α}
    {σ : PartialAssignment declaration} (weak : σ.WeaklyRanked rank) {Γ : Ctx S}
    {sort : S.Srt} {term : Term (signature S declaration) Γ sort} {x : V}
    (below : Bounded (fun y => rank y < rank x) term) (n : Nat) :
    x ∉ support ((instantiate σ.extend)^[n] term) :=
  not_mem_support_iterate (weak.belowClosed x) below (lt_irrefl _) n

/-- **One round lowers the rank bound.**  If every assigned identity in the support of a term has
rank at most `k + 1`, then after one round every assigned identity has rank at most `k`. -/
theorem bounded_instantiate_descends {σ : PartialAssignment declaration} {rank : V → Nat}
    {d : Nat} (levels : σ.Levels rank d) (k : Nat) {Γ : Ctx S} {sort : S.Srt}
    {term : Term (signature S declaration) Γ sort}
    (bounded : Bounded (fun y => σ y = none ∨ rank y ≤ k + 1) term) :
    Bounded (fun y => σ y = none ∨ rank y ≤ k) (instantiate σ.extend term) :=
  bounded_instantiate _ σ.extend term fun identity member =>
    bounded_extend
      (fun image bound y inside => by
        by_cases unbound : σ y = none
        · exact .inl unbound
        · have below := levels.descends identity image bound y inside unbound
          have top := (bounded identity member).resolve_left (by simp [bound])
          exact .inr (by omega))
      fun unbound => .inl unbound

/-- `n` rounds lower the rank bound by `n`. -/
theorem bounded_iterate_descends {σ : PartialAssignment declaration} {rank : V → Nat}
    {d : Nat} (levels : σ.Levels rank d) :
    ∀ (n k : Nat) {Γ : Ctx S} {sort : S.Srt} {term : Term (signature S declaration) Γ sort},
      Bounded (fun y => σ y = none ∨ rank y ≤ k + n) term →
      Bounded (fun y => σ y = none ∨ rank y ≤ k) ((instantiate σ.extend)^[n] term)
  | 0, _, _, _, _, bounded => bounded
  | n + 1, k, _, _, _, bounded => by
      rw [Function.iterate_succ_apply]
      exact bounded_iterate_descends levels n k (bounded_instantiate_descends levels (k + n) bounded)

/-- **Bounded stabilization.**  With levels `1` through `d`, `d` rounds leave no assigned
identity in the support of any term. -/
theorem support_iterate_unassigned {σ : PartialAssignment declaration} {rank : V → Nat}
    {d : Nat} (levels : σ.Levels rank d) {Γ : Ctx S} {sort : S.Srt}
    (term : Term (signature S declaration) Γ sort) :
    Bounded (fun y => σ y = none) ((instantiate σ.extend)^[d] term) := by
  have start : Bounded (fun y => σ y = none ∨ rank y ≤ 0 + d) term := by
    intro x _
    cases bound : σ x with
    | none => exact .inl rfl
    | some image => exact .inr (by have := (levels.ranges x image bound).2; omega)
  intro y member
  cases bounded_iterate_descends levels d 0 start y member with
  | inl unbound => exact unbound
  | inr low =>
      cases bound : σ y with
      | none => rfl
      | some image => exact absurd (levels.ranges y image bound).1 (by omega)

/-- A round fixes every term whose support is unassigned. -/
theorem instantiate_extend_of_unassigned {σ : PartialAssignment declaration} {Γ : Ctx S}
    {sort : S.Srt} {term : Term (signature S declaration) Γ sort}
    (unassigned : Bounded (fun y => σ y = none) term) : instantiate σ.extend term = term :=
  (instantiate_congr σ.extend (generator declaration) term fun y member =>
    extend_none (unassigned y member)).trans (instantiate_identity term)

/-- **Stable under one more round.** -/
theorem instantiate_iterate_stable {σ : PartialAssignment declaration} {rank : V → Nat}
    {d : Nat} (levels : σ.Levels rank d) {Γ : Ctx S} {sort : S.Srt}
    (term : Term (signature S declaration) Γ sort) :
    instantiate σ.extend ((instantiate σ.extend)^[d] term) = (instantiate σ.extend)^[d] term :=
  instantiate_extend_of_unassigned (support_iterate_unassigned levels term)

/-- **The `d`-round operation is idempotent.** -/
theorem iterate_idempotent {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) {Γ : Ctx S} {sort : S.Srt}
    (term : Term (signature S declaration) Γ sort) :
    (instantiate σ.extend)^[d] ((instantiate σ.extend)^[d] term) =
      (instantiate σ.extend)^[d] term :=
  Function.iterate_fixed (instantiate_iterate_stable levels term) d

/-- The `n`-th power of the extension: each identity's generator after `n` rounds. -/
def power (σ : PartialAssignment declaration) (n : Nat) : Assignment declaration declaration :=
  fun identity => (instantiate σ.extend)^[n] (generator declaration identity)

/-- `n` rounds are one simultaneous instantiation, by the `n`-th power. -/
theorem instantiate_power (σ : PartialAssignment declaration) :
    ∀ (n : Nat) {Γ : Ctx S} {sort : S.Srt} (term : Term (signature S declaration) Γ sort),
      instantiate (σ.power n) term = (instantiate σ.extend)^[n] term
  | 0, _, _, term => instantiate_identity term
  | n + 1, _, _, term => by
      rw [Function.iterate_succ_apply', ← instantiate_power σ n term, instantiate_comp]
      congr 1
      funext identity
      exact Function.iterate_succ_apply' _ n _

/-- **The `d`-th power is solved**: its images mention no assigned identity. -/
theorem support_power_unassigned {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) (identity : V) :
    Bounded (fun y => σ y = none) (σ.power d identity) :=
  support_iterate_unassigned levels (generator declaration identity)

/-- **The `d`-th power is idempotent**: composed with itself it is unchanged. -/
theorem power_idempotent {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) :
    (fun identity => instantiate (σ.power d) (σ.power d identity)) = σ.power d := by
  funext identity
  rw [instantiate_power]
  exact iterate_idempotent levels (generator declaration identity)

/-- Every power keeps an unassigned identity at its generator. -/
theorem power_of_unassigned (σ : PartialAssignment declaration) (n : Nat) {identity : V}
    (unassigned : σ identity = none) : σ.power n identity = generator declaration identity :=
  Function.iterate_fixed (instantiate_extend_of_unassigned fun y member => by
    rw [support_generator, List.mem_singleton] at member
    subst member
    exact unassigned) n

/-- **The `d`-th power solves the assignment's equations**: instantiating an identity's image by
the `d`-th power gives the identity's own entry. -/
theorem power_solves {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) (identity : V) :
    instantiate (σ.power d) (σ.extend identity) = σ.power d identity := by
  rw [instantiate_power, ← instantiate_generator σ.extend identity,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    instantiate_iterate_stable levels]
  rfl

/-- **Every solution factors through the `d`-th power**: an assignment that solves the equations
of the assigned identities is unchanged by first taking the `d`-th power.  With `power_solves`
this makes the `d`-th power a most general solution. -/
theorem power_factors {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) (θ : Assignment declaration declaration)
    (solves : ∀ z image, σ z = some image → θ z = instantiate θ image) (z : V) :
    instantiate θ (σ.power d z) = θ z := by
  induction hr : rank z using Nat.strong_induction_on generalizing z with
  | _ r ih =>
    cases bound : σ z with
    | none => rw [power_of_unassigned σ d bound, instantiate_generator]
    | some image =>
        rw [← power_solves levels z, extend_some bound, instantiate_comp, solves z image bound]
        apply instantiate_congr
        intro y member
        show instantiate θ (σ.power d y) = θ y
        by_cases free : σ y = none
        · rw [power_of_unassigned σ d free, instantiate_generator]
        · exact ih (rank y) (hr ▸ levels.descends z image bound y member free) y rfl

/-- **The `d`-th power is the only solution that leaves each unassigned identity at its
generator.** -/
theorem power_unique {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) (θ : Assignment declaration declaration)
    (unassigned : ∀ h, σ h = none → θ h = generator declaration h)
    (solves : ∀ z image, σ z = some image → θ z = instantiate θ image) (z : V) :
    θ z = σ.power d z := by
  induction hr : rank z using Nat.strong_induction_on generalizing z with
  | _ r ih =>
    cases bound : σ z with
    | none => rw [unassigned z bound, power_of_unassigned σ d bound]
    | some image =>
        rw [solves z image bound, ← power_solves levels z, extend_some bound]
        apply instantiate_congr
        intro y member
        by_cases free : σ y = none
        · rw [unassigned y free, power_of_unassigned σ d free]
        · exact ih (rank y) (hr ▸ levels.descends z image bound y member free) y rfl

end PartialAssignment

namespace CommonABT

section Readback

variable {declaration : V → MetaArity S}

/-- **`n` rounds graft in one pass.**  Scoped grafting by the `n`-th power of a partial assignment
lowers the `n`-th round of contextual instantiation. -/
theorem instantiate_power (σ : PartialAssignment declaration) (n : Nat) {Γ : Ctx S}
    {sort : S.Srt} (term : Term (signature S declaration) Γ sort) :
    instantiate (σ.power n) term =
      some (Binding.CommonABT.lower ((ContextualFamily.instantiate σ.extend)^[n] term)) := by
  rw [instantiate_exact, PartialAssignment.instantiate_power]

/-- **Grafting the readback gives its own lowering.**  With levels `1` through `d`, grafting the
`d`-th round by the assignment gives the lowering of that round. -/
theorem instantiate_readback {σ : PartialAssignment declaration} {rank : V → Nat} {d : Nat}
    (levels : σ.Levels rank d) {Γ : Ctx S} {sort : S.Srt}
    (term : Term (signature S declaration) Γ sort) :
    instantiate σ.extend ((ContextualFamily.instantiate σ.extend)^[d] term) =
      some (Binding.CommonABT.lower ((ContextualFamily.instantiate σ.extend)^[d] term)) := by
  rw [instantiate_exact, PartialAssignment.instantiate_iterate_stable levels]

end Readback

end CommonABT

/-! ### Controls -/

namespace StabilizationControls

open PartialAssignment

/-- Object constructors of the control signature. -/
inductive Symbol where
  | lam
  | pair
  | leaf
  deriving DecidableEq

/-- One sort; `lam` binds one object variable. -/
def base : Signature where
  Srt := Unit
  Op _ := Symbol
  arity symbol := match symbol with
    | .lam => [([()], ())]
    | .pair => [([], ()), ([], ())]
    | .leaf => []

/-- Metavariable identities. -/
inductive Hole where
  | a | b | c | h | k | p | q
  deriving DecidableEq

/-- Every hole takes two object parameters. -/
def declaration (_ : Hole) : MetaArity base := ([(), ()], ())

abbrev Tm (Γ : Ctx base) : Type := Term (signature base declaration) Γ ()

def leaf {Γ : Ctx base} : Tm Γ := .op (.inl .leaf) .nil

def pair {Γ : Ctx base} (left right : Tm Γ) : Tm Γ := .op (.inl .pair) (.cons left (.cons right .nil))

def lam {Γ : Ctx base} (body : Tm (() :: Γ)) : Tm Γ := .op (.inl .lam) (.cons body .nil)

def call {Γ : Ctx base} (hole : Hole) (first second : Tm Γ) : Tm Γ :=
  .op (.inr (.mk hole)) (.cons first (.cons second .nil))

/-- `a` calls `b` and `b` calls `c`, each swapping its parameters; `c` passes them to the
unassigned hole `h`; the constant image of `k` ignores its arguments. -/
def chain : PartialAssignment declaration
  | .a => some (call .b (.var (.succ .zero)) (.var .zero))
  | .b => some (call .c (.var (.succ .zero)) (.var .zero))
  | .c => some (pair (.var .zero) (call .h (.var (.succ .zero)) (.var .zero)))
  | .k => some leaf
  | _ => none

/-- Ranks `3`, `2`, `1` for `a`, `b`, `c` and `1` for `k`; `0` for the unassigned holes. -/
def chainRank : Hole → Nat
  | .a => 3
  | .b => 2
  | .c => 1
  | .k => 1
  | _ => 0

/-- `chainRank` with the unassigned hole `h` raised above `c`. -/
def raisedLeafRank : Hole → Nat
  | .h => 7
  | hole => chainRank hole

/-- **A chain beneath a binder**: the bound variable is the first argument of `a`. -/
def chainTerm : Tm [] := lam (call .a (.var .zero) leaf)

/-- `k` ignores its arguments, among them an occurrence of the assigned hole `a`. -/
def discardTerm : Tm [] := call .k (call .a leaf leaf) leaf

/-- Two holes whose images call each other. -/
def cycle : PartialAssignment declaration
  | .p => some (call .q (.var .zero) (.var (.succ .zero)))
  | .q => some (call .p (.var .zero) (.var (.succ .zero)))
  | _ => none

def cycleTerm : Tm [] := call .p leaf leaf

/-- The permuted arguments travel down the chain beneath the binder. -/
theorem chain_rounds :
    instantiate chain.extend chainTerm = lam (call .b leaf (.var .zero)) ∧
      (instantiate chain.extend)^[2] chainTerm = lam (call .c (.var .zero) leaf) ∧
      (instantiate chain.extend)^[3] chainTerm =
        lam (pair (.var .zero) (call .h leaf (.var .zero))) :=
  ⟨rfl, rfl, rfl⟩

theorem chain_ranked : chain.Ranked chainRank := by
  intro z u bound
  cases z <;> cases bound <;> decide

theorem chain_levels : chain.Levels chainRank 3 :=
  chain_ranked.levels fun z u bound => by cases z <;> cases bound <;> decide

/-- **Levels leave unassigned ranks free.**  Raising the unassigned hole `h` above `c` keeps the
levels and breaks the strict rank. -/
theorem levels_leave_unassigned_ranks_free :
    chain.Levels raisedLeafRank 3 ∧ ¬ chain.Ranked raisedLeafRank := by
  refine ⟨⟨fun z u bound => ?_, fun z u bound => ?_⟩, fun ranked => ?_⟩
  · cases z <;> cases bound <;> decide
  · cases z <;> cases bound <;> decide
  · exact absurd (ranked .c _ rfl .h (by decide)) (by decide)

/-- **Re-ranking the unassigned holes `0`.**  The raised levels are no strict rank, but with the
unassigned holes ranked `0` they become `chainRank`, which is one. -/
theorem raised_levels_rerank :
    chain.Ranked (fun y => (chain y).elim 0 fun _ => raisedLeafRank y) ∧
      (fun y => (chain y).elim 0 fun _ => raisedLeafRank y) = chainRank :=
  ⟨levels_leave_unassigned_ranks_free.1.ranked, funext fun y => by cases y <;> rfl⟩

/-- `chainRank` with the unassigned hole `h` at the rank of `c`. -/
def flatRank : Hole → Nat
  | .h => 1
  | hole => chainRank hole

/-- **Only bound identities of one rank are independent.**  Levels hold with the unassigned hole
`h` at the rank of `c`, whose image mentions `h`. -/
theorem same_rank_dependency :
    chain.Levels flatRank 3 ∧ flatRank .h = flatRank .c ∧
      ∃ u, chain .c = some u ∧ Hole.h ∈ support u :=
  ⟨⟨fun z u bound => by cases z <;> cases bound <;> decide,
    fun z u bound => by cases z <;> cases bound <;> decide⟩, rfl, ⟨_, rfl, by decide⟩⟩

/-- **Readback of the chain.**  Three rounds leave only the unassigned hole `h`, which survives as
a leaf; after two rounds the assigned hole `c` remains, so three are needed. -/
theorem chain_readback :
    Bounded (fun y => chain y = none) ((instantiate chain.extend)^[3] chainTerm) ∧
      Hole.h ∈ support ((instantiate chain.extend)^[3] chainTerm) ∧ chain .h = none ∧
      Hole.c ∈ support ((instantiate chain.extend)^[2] chainTerm) ∧ chain .c ≠ none :=
  ⟨support_iterate_unassigned chain_levels chainTerm, by decide, rfl, by decide, nofun⟩

/-- After three rounds the chain term is stable and the operation idempotent; after two rounds it
is neither. -/
theorem chain_stability :
    instantiate chain.extend ((instantiate chain.extend)^[3] chainTerm) =
        (instantiate chain.extend)^[3] chainTerm ∧
      (instantiate chain.extend)^[3] ((instantiate chain.extend)^[3] chainTerm) =
        (instantiate chain.extend)^[3] chainTerm ∧
      instantiate chain.extend ((instantiate chain.extend)^[2] chainTerm) ≠
        (instantiate chain.extend)^[2] chainTerm ∧
      (instantiate chain.extend)^[2] ((instantiate chain.extend)^[2] chainTerm) ≠
        (instantiate chain.extend)^[2] chainTerm :=
  ⟨instantiate_iterate_stable chain_levels chainTerm, iterate_idempotent chain_levels chainTerm,
    fun same => absurd (congrArg support same) (by decide),
    fun same => absurd (congrArg support same) (by decide)⟩

/-- The solved form of `a` composes the two swaps away, and one instantiation by the third power
is the third round.  The second power is not solved: its image of `a` still calls `c`. -/
theorem chain_power :
    chain.power 3 .a = pair (.var .zero) (call .h (.var (.succ .zero)) (.var .zero)) ∧
      instantiate (chain.power 3) chainTerm = lam (pair (.var .zero) (call .h leaf (.var .zero))) ∧
      Hole.c ∈ support (chain.power 2 .a) :=
  ⟨rfl, rfl, by decide⟩

/-- **Solved, positive and negative.**  The third power solves the equation of `a`; the second
does not, since its image of `a` still calls `c`. -/
theorem chain_power_solves :
    instantiate (chain.power 3) (chain.extend .a) = chain.power 3 .a ∧
      instantiate (chain.power 2) (chain.extend .a) ≠ chain.power 2 .a :=
  ⟨power_solves chain_levels .a, fun same => absurd (congrArg support same) (by decide)⟩

/-- A solution of the chain's equations that also sends the unassigned hole `h` to `leaf`. -/
def chainLeafSolution : Assignment declaration declaration
  | .a => pair (.var .zero) leaf
  | .b => pair (.var (.succ .zero)) leaf
  | .c => pair (.var .zero) leaf
  | .k | .h => leaf
  | hole => generator declaration hole

/-- **Most general, positive and negative.**  A solution that also sends `h` to `leaf` differs
from the third power and factors through it.  The generators break the equation of `a` and do
not factor through it. -/
theorem chain_power_most_general :
    (∀ z, instantiate chainLeafSolution (chain.power 3 z) = chainLeafSolution z) ∧
      chainLeafSolution .h ≠ chain.power 3 .h ∧
      generator declaration .a ≠ instantiate (generator declaration) (chain.extend .a) ∧
      instantiate (generator declaration) (chain.power 3 .a) ≠ generator declaration .a :=
  ⟨power_factors chain_levels chainLeafSolution fun z image bound => by
      cases z <;> cases bound <;> rfl,
    fun same => absurd (congrArg support same) (by decide),
    fun same => absurd (congrArg support same) (by decide),
    fun same => absurd (congrArg support same) (by decide)⟩

/-- The solved form of the chain, written out. -/
def chainSolved : Assignment declaration declaration
  | .a => pair (.var .zero) (call .h (.var (.succ .zero)) (.var .zero))
  | .b => pair (.var (.succ .zero)) (call .h (.var .zero) (.var (.succ .zero)))
  | .c => pair (.var .zero) (call .h (.var (.succ .zero)) (.var .zero))
  | .k => leaf
  | hole => generator declaration hole

/-- **The only solution, positive.**  The solved form written out solves the chain's equations
and leaves the unassigned holes at their generators, so it is the third power. -/
theorem chain_solved_unique (z : Hole) : chainSolved z = chain.power 3 z :=
  power_unique chain_levels chainSolved
    (fun hole free => by cases hole <;> first | rfl | cases free)
    (fun z image bound => by cases z <;> cases bound <;> rfl) z

/-- **Closure, positive.**  `a`, `b`, `c`, `h` are out-closed and hold the chain term's support,
so no round mentions `k`. -/
theorem certificate_excludes_k (n : Nat) :
    Hole.k ∉ support ((instantiate chain.extend)^[n] chainTerm) :=
  not_mem_support_iterate (L := (· ∈ [Hole.a, .b, .c, .h]))
    (by intro z u bound _; cases z <;> cases bound <;> decide) (by unfold Bounded; decide)
    (by decide) n

/-- **Closure, negative.**  `{a}` holds the chain term's support and is not out-closed; one
round leaves it. -/
theorem bound_needs_out_closure :
    Bounded (· = Hole.a) chainTerm ∧ ¬ Bounded (· = Hole.a) (instantiate chain.extend chainTerm) ∧
      ¬ chain.OutClosed (· = Hole.a) :=
  ⟨by unfold Bounded; decide, by unfold Bounded; decide,
    fun closed => absurd (closed .a _ rfl rfl .b (by decide)) (by decide)⟩

/-- **An argument ignored by a constant image.**  `b` appears in no round of the discarding term,
yet every out-closed set holding its support holds `b`: out-closed certificates are sound for
contextual instantiation but not complete. -/
theorem discarded_argument_has_no_certificate :
    (∀ n, Hole.b ∉ support ((instantiate chain.extend)^[n] discardTerm)) ∧
      ∀ L : Hole → Prop, chain.OutClosed L → Bounded L discardTerm → L .b := by
  refine ⟨fun n => ?_, fun L closed bounded => closed .a _ rfl (bounded .a (by decide)) .b (by decide)⟩
  cases n with
  | zero => decide
  | succ n =>
      rw [Function.iterate_succ_apply, show instantiate chain.extend discardTerm = leaf from rfl,
        Function.iterate_fixed (show instantiate chain.extend (leaf : Tm []) = leaf from rfl)]
      decide

/-- `chainRank` with `c` raised to the rank of `b`. -/
def weakRank : Hole → Nat
  | .c => 2
  | hole => chainRank hole

/-- **Exclusion under the weak invariant, positive.**  With `c` at the rank of `b` the chain is
weakly but not strictly ranked, and still no round of a call of `b` brings `a` in. -/
theorem weakly_ranked_excludes_a :
    chain.WeaklyRanked weakRank ∧ ¬ chain.Ranked weakRank ∧
      ∀ n, Hole.a ∉ support ((instantiate chain.extend)^[n] (call .b leaf leaf : Tm [])) := by
  have weak : chain.WeaklyRanked weakRank := fun z u bound => by
    cases z <;> cases bound <;> decide
  exact ⟨weak, fun ranked => absurd (ranked .b _ rfl .c (by decide)) (by decide),
    not_mem_support_iterate_of_weaklyRanked weak (by unfold Bounded; decide)⟩

/-- **The cycle has no levels.** -/
theorem cycle_has_no_levels (rank : Hole → Nat) (d : Nat) : ¬ cycle.Levels rank d := by
  intro levels
  have down := levels.descends .p _ rfl .q (by decide) nofun
  have up := levels.descends .q _ rfl .p (by decide) nofun
  omega

/-- Without levels the rounds alternate between the two holes forever. -/
theorem cycle_alternates : ∀ n : Nat,
    (instantiate cycle.extend)^[n] cycleTerm = cycleTerm ∨
      (instantiate cycle.extend)^[n] cycleTerm = call .q leaf leaf
  | 0 => .inl rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      rcases cycle_alternates n with same | same <;> rw [same]
      · exact .inr rfl
      · exact .inl rfl

/-- The cycle alternates with period two. -/
theorem cycle_parity (n : Nat) :
    (instantiate cycle.extend)^[2 * n] cycleTerm = cycleTerm ∧
      (instantiate cycle.extend)^[2 * n + 1] cycleTerm = call .q leaf leaf := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have even : (instantiate cycle.extend)^[2 * (n + 1)] cycleTerm = cycleTerm := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply', ih.2]
        rfl
      refine ⟨even, ?_⟩
      rw [Function.iterate_succ_apply', even]
      rfl

/-- **No round settles the cycle**: each still mentions an assigned hole and changes the term. -/
theorem cycle_never_settles (n : Nat) :
    (∃ y ∈ support ((instantiate cycle.extend)^[n] cycleTerm), cycle y ≠ none) ∧
      instantiate cycle.extend ((instantiate cycle.extend)^[n] cycleTerm) ≠
        (instantiate cycle.extend)^[n] cycleTerm := by
  rcases cycle_alternates n with same | same <;> rw [same]
  · exact ⟨⟨.p, by decide, nofun⟩, fun loop => absurd (congrArg support loop) (by decide)⟩
  · exact ⟨⟨.q, by decide, nofun⟩, fun loop => absurd (congrArg support loop) (by decide)⟩

/-- **The weak invariant does not stabilize.**  A constant rank weakly ranks the cycle, which
never settles. -/
theorem weakly_ranked_cycle_never_settles :
    cycle.WeaklyRanked (fun _ => (0 : Nat)) ∧
      ∀ n, instantiate cycle.extend ((instantiate cycle.extend)^[n] cycleTerm) ≠
        (instantiate cycle.extend)^[n] cycleTerm :=
  ⟨fun _ _ _ _ _ => le_refl 0, fun n => (cycle_never_settles n).2⟩

/-- Both holes of the cycle sent to one term over their parameters. -/
def cycleSolution (both : Tm [(), ()]) : Assignment declaration declaration
  | .p | .q => both
  | hole => generator declaration hole

/-- **Uniqueness needs levels.**  Sending both holes of the cycle to any one term over their
parameters solves the cycle's equations and leaves its unassigned holes at their generators;
`leaf` and a call of `h` give two different solutions. -/
theorem cycle_solutions_not_unique :
    (∀ both : Tm [(), ()],
      (∀ hole, cycle hole = none → cycleSolution both hole = generator declaration hole) ∧
        ∀ z image, cycle z = some image →
          cycleSolution both z = instantiate (cycleSolution both) image) ∧
      cycleSolution leaf .p ≠ cycleSolution (call .h (.var .zero) (.var (.succ .zero))) .p := by
  refine ⟨fun both => ⟨fun hole free => ?_, fun z image bound => ?_⟩,
    fun same => absurd (congrArg support same) (by decide)⟩
  · cases hole <;> first | rfl | cases free
  · cases z <;> cases bound
    · exact (instantiate_generator (cycleSolution both) .q).symm
    · exact (instantiate_generator (cycleSolution both) .p).symm

/-- One graft by the third power of the chain gives the lowered readback; one graft by the
assignment itself does not. -/
theorem chain_readback_grafts :
    ContextualFamily.CommonABT.instantiate (chain.power 3) chainTerm =
        some (Binding.CommonABT.lower ((instantiate chain.extend)^[3] chainTerm)) ∧
      ContextualFamily.CommonABT.instantiate chain.extend chainTerm ≠
        some (Binding.CommonABT.lower ((instantiate chain.extend)^[3] chainTerm)) := by
  refine ⟨ContextualFamily.CommonABT.instantiate_power chain 3 chainTerm, fun grafted => ?_⟩
  have same := Binding.CommonABT.lower_injective _ _ (Option.some.inj
    ((ContextualFamily.CommonABT.instantiate_exact chain.extend chainTerm).symm.trans grafted))
  exact absurd (congrArg support same) (by decide)

/-- **Without levels grafting changes every round**: no round of the cycle grafts to its own
lowering. -/
theorem cycle_graft_changes_every_round (n : Nat) :
    ContextualFamily.CommonABT.instantiate cycle.extend
        ((instantiate cycle.extend)^[n] cycleTerm) ≠
      some (Binding.CommonABT.lower ((instantiate cycle.extend)^[n] cycleTerm)) := fun grafted =>
  (cycle_never_settles n).2 (Binding.CommonABT.lower_injective _ _ (Option.some.inj
    ((ContextualFamily.CommonABT.instantiate_exact cycle.extend _).symm.trans grafted)))

end StabilizationControls

#print axioms Mettapedia.Logic.Relation.StoreDependencies.Levels.ranked
#print axioms Mettapedia.Logic.Relation.StoreDependencies.exists_levels_iff_exists_ranked
#print axioms PartialAssignment.bounded_instantiate_extend
#print axioms PartialAssignment.not_mem_support_iterate
#print axioms PartialAssignment.not_mem_support_iterate_of_weaklyRanked
#print axioms PartialAssignment.support_iterate_unassigned
#print axioms PartialAssignment.instantiate_iterate_stable
#print axioms PartialAssignment.iterate_idempotent
#print axioms PartialAssignment.support_power_unassigned
#print axioms PartialAssignment.power_idempotent
#print axioms PartialAssignment.power_of_unassigned
#print axioms PartialAssignment.power_solves
#print axioms PartialAssignment.power_factors
#print axioms PartialAssignment.power_unique
#print axioms CommonABT.instantiate_power
#print axioms CommonABT.instantiate_readback
#print axioms StabilizationControls.chain_rounds
#print axioms StabilizationControls.chain_levels
#print axioms StabilizationControls.levels_leave_unassigned_ranks_free
#print axioms StabilizationControls.raised_levels_rerank
#print axioms StabilizationControls.same_rank_dependency
#print axioms StabilizationControls.chain_readback
#print axioms StabilizationControls.chain_stability
#print axioms StabilizationControls.chain_power
#print axioms StabilizationControls.chain_power_solves
#print axioms StabilizationControls.chain_power_most_general
#print axioms StabilizationControls.chain_solved_unique
#print axioms StabilizationControls.certificate_excludes_k
#print axioms StabilizationControls.bound_needs_out_closure
#print axioms StabilizationControls.discarded_argument_has_no_certificate
#print axioms StabilizationControls.weakly_ranked_excludes_a
#print axioms StabilizationControls.cycle_has_no_levels
#print axioms StabilizationControls.cycle_parity
#print axioms StabilizationControls.cycle_never_settles
#print axioms StabilizationControls.weakly_ranked_cycle_never_settles
#print axioms StabilizationControls.cycle_solutions_not_unique
#print axioms StabilizationControls.chain_readback_grafts
#print axioms StabilizationControls.cycle_graft_changes_every_round

end Mettapedia.OSLF.Binding.ContextualFamily
