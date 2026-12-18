module

public import Mettapedia.GSLT.Core.NominalInference
public import Mettapedia.GSLT.Compilation.Correctness.IndCompilation
public import Mettapedia.OSLF.Syntax.NominalQuotient

/-!
# Presentations on representatives of contextual judgments

At a fixed frame a reading can preserve the head, scope and arguments while
forgetting the particular names chosen for binders. Exactness requires a
simultaneous lift of each instantiated rule, with the very same assignment
for the conclusion and every premise. Surjectivity on individual terms alone
does not supply such lifts in the presence of constraints on names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Presentation

open Mettapedia.OSLF.Binding (Signature MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open IndCompilation
open _root_.CategoryTheory

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
  {B : Frame S} (G : Presentation arity)

/-- One inference at the specified frame, including ordered occurrences. -/
def Instantiated (j : Judgment arity B) (js : List (Judgment arity B)) : Prop :=
  ∃ (i : G.Site) (σ : Assignment (G.rule i).frame.arity B.arity),
    (G.rule i).conclusion.instantiate σ = j ∧
    (G.rule i).premises.map (fun p => p.instantiate σ) = js

/-- Agreement with the source of the existing compiler at the identity label. -/
theorem instantiated_iff (j : Judgment arity B) (js : List (Judgment arity B)) :
    G.Instantiated j js ↔
      (Stage.ofPresentation G B).source.rule (j, ()) (js.map (·, ())) := by
  constructor
  · rintro ⟨i, σ, hc, hp⟩
    refine ⟨⟨i, σ, js.map (·, ()), hc, ?_⟩, rfl⟩
    apply List.forall₂_map_right_iff.mpr
    rw [← List.forall₂_eq_eq_eq] at hp
    exact List.forall₂_map_left_iff.mp hp
  · rintro ⟨⟨i, σ, ps, hc, hp⟩, he⟩
    change ps = js.map (·, ()) at he
    subst ps
    refine ⟨i, σ, hc, ?_⟩
    rw [← List.forall₂_eq_eq_eq]
    have hp' := List.forall₂_map_right_iff.mp hp
    exact List.forall₂_map_left_iff.mpr hp'

/-- The reading projects each permitted named instance to one native instance
and lifts each native instance as a whole. Multiple lifts are allowed. -/
def IsQuotient (R : InferenceTheory) (q : R.Judgment → Judgment arity B) : Prop :=
  ∀ j js, (R.pushforward q).rule j js ↔ G.Instantiated j js

/-- A reading through an intermediate syntax may be verified in two stages.
The first stage need not be injective for this rule-image statement. -/
theorem isQuotient_comp {R : InferenceTheory} {Y : Type} (q : R.Judgment → Y)
    (r : Y → Judgment arity B) :
    G.IsQuotient (R.pushforward q) r ↔ G.IsQuotient R (r ∘ q) := by
  unfold IsQuotient
  exact forall_congr' fun j => forall_congr' fun js =>
    iff_congr (R.pushforward_comp q r j js) Iff.rfl

/-- When names are only annotations, any choice of representatives works. -/
abbrev representatives {X : Type} (q : X → Judgment arity B) : InferenceTheory where
  Judgment := X
  rule x ps := G.Instantiated (q x) (ps.map q)

theorem representatives_quotient {X : Type} {q : X → Judgment arity B}
    (onto : Function.Surjective q) : G.IsQuotient (G.representatives q) q := by
  intro j js
  constructor
  · rintro ⟨x, ps, h, rfl, rfl⟩
    exact h
  · intro h
    obtain ⟨x, rfl⟩ := onto j
    obtain ⟨ps, rfl⟩ := onto.list_map js
    exact ⟨x, ps, h, rfl, rfl⟩

namespace IsQuotient

variable {G} {R : InferenceTheory} {q : R.Judgment → Judgment arity B}

/-- The extra unit on the compiler side is the answer type of calls
asking for a judgment. Both maps preserve the entire list of premises. -/
theorem rule_iff (h : G.IsQuotient R q) (j : Judgment arity B) (ps : List (Judgment arity B)) :
    (R.pushforward q).rule j ps ↔
      (Stage.ofPresentation G B).source.rule (j, ()) (ps.map (·, ())) :=
  (h j ps).trans (G.instantiated_iff j ps)

def sourceIso (h : G.IsQuotient R q) :
    R.pushforward q ≅ (Stage.ofPresentation G B).source where
  hom :=
    { map := (·, ())
      realize := by
        intro j ps r Γ d
        refine .infer ((h.rule_iff j ps).mp r) ?_
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact d x hx }
  inv :=
    { map := Prod.fst
      realize := by
        intro j ps r Γ d
        refine .infer ((h.rule_iff j.1 (ps.map Prod.fst)).mpr ?_) ?_
        · have e (xs : List (Judgment arity B × Unit)) : (xs.map Prod.fst).map (·, ()) = xs := by
            simp [List.map_map, Function.comp_def]
          exact Eq.mpr (congrArg ((Stage.ofPresentation G B).source.rule j) (e ps)) r
        · intro p hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          exact d x hx }
  hom_inv_id := InferenceTheory.Translation.ext rfl
  inv_hom_id := InferenceTheory.Translation.ext rfl

variable (h : G.IsQuotient R q)
include h

theorem under_iff {Γ : R.Judgment → Prop} {Δ : Judgment arity B × Unit → Prop}
    (hyps : ∀ a, Δ (q a, ()) ↔ ∃ b, Γ b ∧ q b = q a) (a : R.Judgment) :
    Under G Δ (q a) ↔ (R.saturate q).Derives Γ a := by
  refine Iff.trans ?_ (R.pushforward_iff q (Γ := Γ) (Δ := fun j => Δ (j, ())) hyps a)
  exact ⟨fun d => h.sourceIso.inv.derives (Γ := Δ) (Δ := fun j => Δ (j, ()))
      (fun _ p => .hyp p) d,
    fun d => h.sourceIso.hom.derives (Δ := Δ) (fun _ p => .hyp p) d⟩

theorem holds_iff (a : R.Judgment) : G.Holds (q a) ↔ (R.saturate q).Holds a :=
  ((Stage.ofPresentation G B).source_iff (q a, ())).symm.trans
    (h.under_iff (Γ := fun _ => False) (Δ := fun _ => False) (by simp) a)

theorem transform_iff (a : R.Judgment) :
    (G.firings (fun j (_ : Unit) => j)).calls.leastModel (q a) () ↔
      (R.saturate q).Holds a :=
  (G.transform_iff_holds _ (fun j => ⟨j, (), rfl⟩) (q a) ()).trans (h.holds_iff a)

/-- Reflection of closed theorems requires precisely local stability.
Global equivariance of the rules is a separate condition. -/
theorem reflects_iff :
    (∀ a, G.Holds (q a) → R.Holds a) ↔
      (∀ a b, q a = q b → R.Holds a → R.Holds b) := by
  refine Iff.trans ?_ (R.reflects_iff q (Γ := fun _ => False) (Δ := fun _ => False) (by simp))
  exact forall_congr' fun a => imp_congr
    ((h.holds_iff a).trans (R.pushforward_holds q a).symm) Iff.rfl

end IsQuotient

/-- On presentations where the choice of names is unrestricted, no conversion
rule is needed, provided assumptions also allow every representative. -/
theorem representatives_under_iff {X : Type} {q : X → Judgment arity B}
    (onto : Function.Surjective q) (Δ : Judgment arity B × Unit → Prop) (x : X) :
    Under G Δ (q x) ↔ (G.representatives q).Derives (fun y => Δ (q y, ())) x := by
  have hyps (a : X) : Δ (q a, ()) ↔ ∃ b, Δ (q b, ()) ∧ q b = q a := by
    refine ⟨fun h => ⟨a, h, rfl⟩, ?_⟩
    rintro ⟨b, hb, e⟩
    rwa [← e]
  refine ((G.representatives_quotient onto).under_iff hyps x).trans
    ((G.representatives q).saturation_iff q ?_ x)
  intro a b eq d
  cases d with
  | hyp h => exact .hyp (by rw [← eq]; exact h)
  | @infer _ ps r ds =>
      change G.Instantiated (q a) (ps.map q) at r
      rw [eq] at r
      exact .infer r ds

theorem representatives_holds_iff {X : Type} {q : X → Judgment arity B}
    (onto : Function.Surjective q) (x : X) :
    G.Holds (q x) ↔ (G.representatives q).Holds x :=
  ((Stage.ofPresentation G B).source_iff (q x, ())).symm.trans
    (G.representatives_under_iff onto (fun _ => False) x)

open Mettapedia.OSLF.Binding (Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.OSLF.Binding.Nominal (Atom Names RawArgs Perm FinitelySupported)

/-- A judgment of the original signature and frame, with a choice of
context names and unquotiented argument syntax. Context variables may
be shadowed. Local names are part of the representative. -/
structure NamedJudgment {S : Signature} [DecidableEq S.Srt] {Head : Type}
    (arity : Head → List (MetaArity S)) (B : Frame S) where
  head : Head
  context : Ctx S
  names : Names context
  arguments : RawArgs (signature S B.arity) (arity head)
  inScope : ∀ a ∈ arguments.free, a ∈ names.atoms

namespace NamedJudgment

variable [DecidableEq S.Srt]

/-- A uniform change of names moves the context and the argument scopes
together. The signature, frame, head and context sorts stay fixed. -/
def permute (π : Perm S.Srt) (j : NamedJudgment arity B) : NamedJudgment arity B where
  head := j.head
  context := j.context
  names := π • j.names
  arguments := RawArgs.rename (S := signature S B.arity) (fun s => π s) j.arguments
  inScope := by
    intro a ha
    rw [← RawArgs.smul_def (S := signature S B.arity) π, RawArgs.free_smul] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    rw [Names.atoms_smul]
    exact List.mem_map_of_mem (j.inScope b hb)

instance : MulAction (Perm S.Srt) (NamedJudgment arity B) where
  smul := permute
  one_smul j := by
    change permute 1 j = j
    cases j
    simp [permute]
    exact RawArgs.rename_id _
  mul_smul π ρ j := by
    change permute (π * ρ) j = permute π (permute ρ j)
    cases j
    simp [permute, mul_smul, RawArgs.rename_rename]
    exact ⟨rfl, rfl⟩

theorem finite_support (j : NamedJudgment arity B) :
    FinitelySupported (σ := S.Srt) j := by
  rcases j with ⟨hd, Γ, ν, xs, h⟩
  refine ⟨ν.atoms.toFinset ∪ xs.occurs, ?_⟩
  intro s m n hm hn
  simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset, not_or] at hm hn
  have ctx : Perm.swap s m n • ν = ν := by
    rw [Names.smul_def]
    refine Eq.trans ?_ (Names.rename_id ν)
    apply Names.rename_congr
    intro a ha
    exact Perm.swap_smul_of_ne (fun e => hm.1 (e ▸ ha)) (fun e => hn.1 (e ▸ ha))
  have args := xs.swap_smul_eq_self hm.2 hn.2
  rw [RawArgs.smul_def] at args
  change permute (Perm.swap s m n) _ = _
  simp [permute, ctx, args]

def toNative (j : NamedJudgment arity B) : Judgment arity B :=
  ⟨j.head, j.context, RawArgs.toNative (S := signature S B.arity) j.names j.arguments j.inScope⟩

/-- Scope checking uses the same lookup as the raw term reader. -/
def ofArgs? (arity : Head → List (MetaArity S)) (B : Frame S) (head : Head)
    {Γ : Ctx S} (ν : Names Γ) (xs : RawArgs (signature S B.arity) (arity head)) :
    Option (NamedJudgment arity B) :=
  if h : (RawArgs.read (S := signature S B.arity) ν xs).isSome then
    some ⟨head, Γ, ν, xs, (RawArgs.read_isSome_iff (S := signature S B.arity) ν xs).mp h⟩
  else none

theorem map_ofArgs? (head : Head) {Γ : Ctx S} (ν : Names Γ)
    (xs : RawArgs (signature S B.arity) (arity head)) :
    (ofArgs? arity B head ν xs).map toNative =
      (RawArgs.read (S := signature S B.arity) ν xs).map (fun as => Judgment.mk head Γ as) := by
  unfold ofArgs?
  split
  · rename_i h
    have sc := (RawArgs.read_isSome_iff (S := signature S B.arity) ν xs).mp h
    exact (congrArg (Option.map (fun as => Judgment.mk head Γ as : _ → Judgment arity B))
      (RawArgs.read_eq_some_toNative (S := signature S B.arity) ν xs sc)).symm
  · rename_i h
    rw [Option.not_isSome_iff_eq_none.mp h]
    rfl

open Mettapedia.OSLF.Binding.Nominal (AlphaArgsIn)

/-- Alpha-equivalence of judgments abstracts the context names as well as
each argument's binders. Heads and ordered context sorts must match. -/
inductive Alpha : NamedJudgment arity B → NamedJudgment arity B → Prop
  | intro {hd : Head} {Γ : Ctx S} {ν μ : Names Γ}
      {xs ys : RawArgs (signature S B.arity) (arity hd)}
      {hx : ∀ a ∈ xs.free, a ∈ ν.atoms} {hy : ∀ a ∈ ys.free, a ∈ μ.atoms} :
      AlphaArgsIn (S := signature S B.arity) ν xs μ ys →
      Alpha ⟨hd, Γ, ν, xs, hx⟩ ⟨hd, Γ, μ, ys, hy⟩

private theorem same_args {Γ : Ctx S} {ν μ : Names Γ}
    {as : List (MetaArity S)} {xs ys : RawArgs (signature S B.arity) as}
    (hx : ∀ a ∈ xs.free, a ∈ ν.atoms) (hy : ∀ a ∈ ys.free, a ∈ μ.atoms) :
    RawArgs.toNative (S := signature S B.arity) ν xs hx =
      RawArgs.toNative (S := signature S B.arity) μ ys hy ↔
      AlphaArgsIn (S := signature S B.arity) ν xs μ ys := by
  have eq := RawArgs.read_eq_iff_alphaIn (S := signature S B.arity) ν μ
    (args := xs) (args' := ys)
    ((RawArgs.read_isSome_iff (S := signature S B.arity) ν xs).mpr hx)
  rw [RawArgs.read_eq_some_toNative (S := signature S B.arity) ν xs hx,
    RawArgs.read_eq_some_toNative (S := signature S B.arity) μ ys hy, Option.some.injEq] at eq
  exact eq

theorem toNative_eq_iff {a b : NamedJudgment arity B} :
    a.toNative = b.toNative ↔ Alpha a b := by
  constructor
  · rcases a with ⟨h, Γ, ν, xs, hx⟩
    rcases b with ⟨k, Δ, μ, ys, hy⟩
    intro he
    obtain ⟨rfl, rfl, eq⟩ := Judgment.mk.inj he
    exact .intro ((same_args hx hy).mp (eq_of_heq eq))
  · intro h
    cases h with
    | @intro hd Γ ν μ xs ys hx hy he =>
        exact congrArg (Judgment.mk (arity := arity) (F := B) hd Γ) ((same_args hx hy).mpr he)

/-- Choose distinct names for the context and start local binder names
above the entire context. The same choice works for every frame. -/
def ofNative (j : Judgment arity B) : NamedJudgment arity B where
  head := j.head
  context := j.context
  names := Names.above j.context 0
  arguments := RawArgs.ofArgs (S := signature S B.arity) j.context.length
    (Names.above j.context 0) j.arguments
  inScope := by
    apply (RawArgs.read_isSome_iff (S := signature S B.arity) _ _).mp
    rw [RawArgs.read_ofArgs (S := signature S B.arity) _ _ (Names.nodup_atoms_above _ _)
      (fun a ha => by simpa using (Names.name_mem_atoms_above _ _ ha).2)]
    rfl

@[simp] theorem toNative_ofNative (j : Judgment arity B) : (ofNative j).toNative = j := by
  have read := RawArgs.read_eq_some_toNative (S := signature S B.arity)
    (ofNative j).names (ofNative j).arguments (ofNative j).inScope
  have canonical := RawArgs.read_ofArgs (S := signature S B.arity) j.context.length
    (Names.above j.context 0) (Names.nodup_atoms_above _ _)
    (fun a ha => by simpa using (Names.name_mem_atoms_above _ _ ha).2) j.arguments
  exact congrArg (Judgment.mk (arity := arity) (F := B) j.head j.context)
    (Option.some.inj (read.symm.trans canonical))

theorem onto : Function.Surjective (toNative (arity := arity) (B := B)) :=
  fun j => ⟨ofNative j, toNative_ofNative j⟩

/-- The quotient of contextual judgments comes with an explicit inverse. -/
def quotientEquiv : Quot (Alpha (arity := arity) (B := B)) ≃ Judgment arity B where
  toFun := Quot.lift toNative (fun _ _ h => toNative_eq_iff.mpr h)
  invFun j := Quot.mk _ (ofNative j)
  left_inv := Quot.ind fun j => Quot.sound (toNative_eq_iff.mp (toNative_ofNative j.toNative))
  right_inv := toNative_ofNative

@[simp] theorem toNative_smul (π : Perm S.Srt) (j : NamedJudgment arity B) :
    (π • j).toNative = j.toNative := by
  have read (a : NamedJudgment arity B) :=
    RawArgs.read_eq_some_toNative (S := signature S B.arity) a.names a.arguments a.inScope
  have eq := RawArgs.read_smul_smul (S := signature S B.arity) π j.names j.arguments
  exact congrArg (Judgment.mk (arity := arity) (F := B) j.head j.context)
    (Option.some.inj ((read (π • j)).symm.trans (eq.trans (read j))))

/-- When all choices of names are legal, the lifted presentation is
equivariant and local conversion is eliminable. -/
theorem representatives_equivariant :
    InferenceTheory.EquivariantRules (σ := S.Srt)
      (G.representatives (toNative (arity := arity) (B := B))) := by
  intro π _ x ps r
  change G.Instantiated (toNative (π • x)) ((ps.map (π • ·)).map toNative)
  simpa [List.map_map, Function.comp_def] using
    (show G.Instantiated (toNative x) (ps.map toNative) from r)

/-- Keep the named judgment as the request of the call machine. Its
label interprets the request at the original frame. -/
theorem call_iff (j : NamedJudgment arity B) :
    (G.firings (fun a (_ : Unit) => toNative a)).calls.leastModel j () ↔
      G.Holds j.toNative :=
  G.transform_iff_holds _ (fun a => ⟨ofNative a, (), toNative_ofNative a⟩) j ()

theorem representatives_transform_iff (j : NamedJudgment arity B) :
    (G.firings (fun a (_ : Unit) => toNative a)).calls.leastModel j () ↔
      (G.representatives toNative).Holds j :=
  (call_iff G j).trans (G.representatives_holds_iff onto j)

/-- The new unary rules in the named system are exactly changes of
representative by context abstraction and alpha-equivalence. -/
theorem conversion_iff (r : NamedJudgment arity B → List (NamedJudgment arity B) → Prop)
    (x : NamedJudgment arity B) (ps : List (NamedJudgment arity B)) :
    ((InferenceTheory.mk (NamedJudgment arity B) r).saturate toNative).rule x ps ↔
      r x ps ∨ ∃ y, ps = [y] ∧ Alpha y x :=
  or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl toNative_eq_iff)

/-- The compiler answers precisely the named derivations closed under
change of representative, assuming simultaneous lifting of the rules. -/
theorem transform_iff (r : NamedJudgment arity B → List (NamedJudgment arity B) → Prop)
    (exactInstances : G.IsQuotient ⟨NamedJudgment arity B, r⟩ toNative)
    (j : NamedJudgment arity B) :
    (G.firings (fun a (_ : Unit) => toNative a)).calls.leastModel j () ↔
      ((InferenceTheory.mk (NamedJudgment arity B) r).saturate toNative).Holds j :=
  (call_iff G j).trans (exactInstances.holds_iff j)

end NamedJudgment

end Mettapedia.GSLT.Compilation.Correctness.Presentation
