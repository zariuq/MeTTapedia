module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings
public import Mettapedia.OSLF.Syntax.SchemeSkeletons

/-!
# What an inference must record

A checker goes through the premises of an inference in their order. Each premise is asked in a context and
under hypotheses, and it answers with a judgment. The checker therefore needs the binders and the
hypotheses of a premise before it asks, and it learns from the answer whatever the judgment determines.

`record` computes from the inference which sort parameters and unknowns are left: what is needed at some
point and is not known by then. `visits_same` states that this is enough. Two instances with the same
record, whose premises have equal answers whenever they are asked alike, agree on everything known at the
end, and that includes all that the conclusion mentions.
-/

@[expose] public section

set_option autoImplicit false

/-! ## The parameters of a sort -/

namespace Mettapedia.GSLT.LanguageDef.Parametric

variable {H : Sorts} {U V W : Type}

namespace SortExpr

mutual
/-- The parameters that occur in a sort. -/
def parameters : SortExpr V → List V
  | .param x => [x]
  | .con _ args => parametersArgs args
  | .arrow a b => parameters a ++ parameters b
  | .multiBinder a => parameters a
  | .collection _ a => parameters a
termination_by structural s => s

def parametersArgs : List (SortExpr V) → List V
  | [] => []
  | t :: ts => parameters t ++ parametersArgs ts
termination_by structural ts => ts
end

theorem parametersArgs_eq (ts : List (SortExpr V)) : parametersArgs ts = ts.flatMap parameters := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [parametersArgs, ih, List.flatMap_cons]

/-- A sort depends on its parameters and on nothing else. -/
theorem subst_eq_iff (σ τ : V → SortExpr W) (s : SortExpr V) :
    s.subst σ = s.subst τ ↔ ∀ x ∈ s.parameters, σ x = τ x := by
  induction s using structuralCases with
  | variableCase x => simp [subst, parameters]
  | constructorCase c xs ih =>
      simp only [subst, substArgs_map, con.injEq, true_and, parameters, parametersArgs_eq,
        List.mem_flatMap, List.map_inj_left]
      constructor
      · rintro same x ⟨t, mem, inside⟩
        exact (ih t mem).mp (same t mem) x inside
      · exact fun same t mem => (ih t mem).mpr fun x inside => same x ⟨t, mem, inside⟩
  | arrowCase a b ha hb =>
      simp only [subst, arrow.injEq, ha, hb, parameters, List.mem_append]
      exact ⟨fun h x mem => mem.elim (h.1 x) (h.2 x),
        fun h => ⟨fun x mem => h x (.inl mem), fun x mem => h x (.inr mem)⟩⟩
  | binderCase a ha => simp only [subst, multiBinder.injEq, ha, parameters]
  | collectionCase k a ha => simp only [subst, collection.injEq, true_and, ha, parameters]

end SortExpr

/-- The parameters that occur in a well-formed sort. -/
def Ty.parameters (s : Ty H V) : List V := s.expr.parameters

theorem Ty.subst_eq_iff (σ τ : V → Ty H W) (s : Ty H V) :
    s.subst σ = s.subst τ ↔ ∀ x ∈ s.parameters, σ x = τ x := by
  have exprs : s.subst σ = s.subst τ ↔
      s.expr.subst (fun x => (σ x).expr) = s.expr.subst (fun x => (τ x).expr) :=
    ⟨congrArg Ty.expr, fun same => Ty.ext same⟩
  rw [exprs, SortExpr.subst_eq_iff]
  exact ⟨fun h x mem => Ty.ext (h x mem), fun h x mem => congrArg Ty.expr (h x mem)⟩

/-- The parameters in the sort arguments of an occurrence. -/
def Occurrence.parameters {F : Type → Type} {ds : Schemes H F} (o : Occurrence ds V) : List V :=
  (ds.entry o.index).names.attach.flatMap fun x => (o.arguments x).parameters

theorem Occurrence.subst_eq_iff {F : Type → Type} {ds : Schemes H F} (σ τ : V → Ty H W)
    (o : Occurrence ds V) : o.subst σ = o.subst τ ↔ ∀ x ∈ o.parameters, σ x = τ x := by
  simp only [Occurrence.subst, Occurrence.mk.injEq, heq_eq_eq, true_and, Occurrence.parameters,
    List.mem_flatMap, List.mem_attach, true_and]
  constructor
  · rintro same x ⟨a, inside⟩
    exact (Ty.subst_eq_iff σ τ _).mp (congrFun same a) x inside
  · exact fun same => funext fun a => (Ty.subst_eq_iff σ τ _).mpr fun x inside => same x ⟨a, inside⟩

/-- The parameters in the sorts written at an operation. -/
def Constructor.Operator.parameters {cs : Schemes H Constructor} : Constructor.Operator cs V → List V
  | .declared o => o.parameters
  | .lambda a b | .multiLambda a b _ | .substitute a b => a.parameters ++ b.parameters
  | .collection _ a _ => a.parameters

theorem Constructor.Operator.change_eq_iff {cs : Schemes H Constructor} (σ τ : V → Ty H W)
    (o : Constructor.Operator cs V) : o.change σ = o.change τ ↔ ∀ x ∈ o.parameters, σ x = τ x := by
  have both (a b : Ty H V) : (a.subst σ = a.subst τ ∧ b.subst σ = b.subst τ) ↔
      ∀ x ∈ a.parameters ++ b.parameters, σ x = τ x := by
    simp only [Ty.subst_eq_iff, List.mem_append]
    exact ⟨fun h x mem => mem.elim (h.1 x) (h.2 x),
      fun h => ⟨fun x mem => h x (.inl mem), fun x mem => h x (.inr mem)⟩⟩
  cases o with
  | declared o =>
      simp only [change, declared.injEq, parameters]
      exact Occurrence.subst_eq_iff σ τ o
  | lambda a b => simpa only [change, lambda.injEq, parameters] using both a b
  | multiLambda a b n => simpa only [change, multiLambda.injEq, and_true, parameters] using both a b
  | substitute a b => simpa only [change, substitute.injEq, parameters] using both a b
  | collection k a n =>
      simpa only [change, collection.injEq, true_and, and_true, parameters] using Ty.subst_eq_iff σ τ a

end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.RecordedProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding (Args Term Var Sub castArgsArity)
open Mettapedia.OSLF.Binding.CommonABT (Head lower lowerArgs index changeHead lower_weakenSub lower_liftSub
  lowerArgs_injective sort_of_lower)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (operation skeletonArgs lowerArgs_instance)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change under atContext strictAt strictUnder atContext_strict under_strict)
open GuardedPremises (Facts Query Local request supply unit empty liftCaller)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-! ## Judgments as trees -/

/-- A judgment with its sorts forgotten, except those at its operations. -/
abbrev Tree (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  Occurrence rs V × Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Fields (Head (ParameterTerms cs B))

def tree {B : Frame (Constructor.signature cs V)} {Δ : List (Ty H V)}
    (j : JudgmentAt (arities cs rs V) B Δ) : Tree rs B :=
  (j.head, lowerArgs (S := ParameterTerms cs B) j.arguments)

/-- In one context a judgment is given by its tree. -/
theorem tree_injective {B : Frame (Constructor.signature cs V)} {Δ : List (Ty H V)} :
    Function.Injective (tree (rs := rs) (B := B) (Δ := Δ)) := by
  rintro ⟨h, xs⟩ ⟨k, ys⟩ same
  simp only [tree, Prod.mk.injEq] at same
  obtain ⟨rfl, args⟩ := same
  rw [lowerArgs_injective (S := ParameterTerms cs B) xs ys args]

/-- What a request asks with: a context and hypotheses in it. -/
abbrev Input (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  Σ Δ : List (Ty H V), Facts rs B Δ

def input {B : Frame (Constructor.signature cs V)} (q : Query rs B) : Input rs B := ⟨q.context, q.hypotheses⟩

theorem input_ext {B : Frame (Constructor.signature cs V)} {Δ Δ' : List (Ty H V)} (same : Δ = Δ')
    (hs : Facts rs B Δ) (hs' : Facts rs B Δ') (trees : hs.map tree = hs'.map tree) :
    (⟨Δ, hs⟩ : Input rs B) = ⟨Δ', hs'⟩ := by
  subst same
  rw [List.map_injective_iff.mpr tree_injective trees]

/-! ## Knowledge of an instance -/

/-- Some sort parameters and some unknowns of an inference. -/
structure Known (U N : Type) where
  sorts : List U
  terms : List N
  deriving DecidableEq

namespace Known
variable {N : Type}

def add (K L : Known U N) : Known U N := ⟨K.sorts ++ L.sorts, K.terms ++ L.terms⟩

/-- Everything in one collection is in the other. -/
structure Within (K L : Known U N) : Prop where
  sorts : ∀ u ∈ K.sorts, u ∈ L.sorts
  terms : ∀ n ∈ K.terms, n ∈ L.terms

theorem Within.refl (K : Known U N) : K.Within K := ⟨fun _ h => h, fun _ h => h⟩

theorem Within.trans {K L M : Known U N} (first : K.Within L) (second : L.Within M) : K.Within M :=
  ⟨fun u h => second.sorts u (first.sorts u h), fun n h => second.terms n (first.terms n h)⟩

theorem within_add (K L : Known U N) : K.Within (K.add L) :=
  ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩

end Known

/-- The parameters and unknowns in the heads of a scheme. -/
def ofHeads {N : Type} (hs : List (Head (Constructor.signature cs U) ⊕ N)) : Known U N where
  sorts := hs.flatMap (Sum.elim (fun p => p.2.val.parameters) fun _ => [])
  terms := hs.filterMap (Sum.elim (fun _ => none) some)

section Instances
variable {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}

/-- The unknowns of an inference, supplied at chosen sorts. -/
abbrev Values (rs : Schemes H Relation) (A : Frame (Constructor.signature cs U))
    (B : Frame (Constructor.signature cs V)) (Ω : List (Ty H V)) (σ : U → Ty H V) :=
  OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω

/-- An instance of an inference: its sorts and its values. -/
abbrev Instance (rs : Schemes H Relation) (A : Frame (Constructor.signature cs U))
    (B : Frame (Constructor.signature cs V)) (Ω : List (Ty H V)) :=
  Σ σ : U → Ty H V, Values rs A B Ω σ

/-- The value of an unknown, as a tree. -/
def value (I : Instance rs A B Ω) (n : A.Names) :
    Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term (Head (ParameterTerms cs B)) :=
  lower (S := ParameterTerms cs B) (I.2 n)

/-- What an operation becomes at chosen sorts. -/
def chosen (B : Frame (Constructor.signature cs V)) (σ : U → Ty H V) :
    Head (Constructor.signature cs U) → Head (ParameterTerms cs B) :=
  operation ∘ changeHead (Constructor.change cs σ)

/-- Two instances agree on the parameters and unknowns in a collection. -/
structure SameOn (K : Known U A.Names) (I I' : Instance rs A B Ω) : Prop where
  sorts : ∀ u ∈ K.sorts, I.1 u = I'.1 u
  terms : ∀ n ∈ K.terms, value I n = value I' n

namespace SameOn
variable {K L : Known U A.Names} {I I' : Instance rs A B Ω}

theorem mono (same : SameOn L I I') (within : K.Within L) : SameOn K I I' :=
  ⟨fun u h => same.sorts u (within.sorts u h), fun n h => same.terms n (within.terms n h)⟩

theorem add (first : SameOn K I I') (second : SameOn L I I') : SameOn (K.add L) I I' :=
  ⟨fun u h => (List.mem_append.mp h).elim (first.sorts u) (second.sorts u),
    fun n h => (List.mem_append.mp h).elim (first.terms n) (second.terms n)⟩

theorem nothing : SameOn ⟨[], []⟩ I I' :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

end SameOn

/-- An operation at chosen sorts depends on its sort parameters and on nothing else. -/
theorem chosen_eq_iff (σ τ : U → Ty H V) (p : Head (Constructor.signature cs U)) :
    chosen B σ p = chosen B τ p ↔ ∀ x ∈ p.2.val.parameters, σ x = τ x := by
  obtain ⟨_, o, rfl⟩ := p
  rw [← Constructor.Operator.change_eq_iff]
  let operator : Head (ParameterTerms cs B) → Option (Constructor.Operator cs V) := fun h =>
    match h with
    | ⟨_, .inl o⟩ => some o.val
    | ⟨_, .inr _⟩ => none
  constructor
  · intro same
    exact Option.some.inj (congrArg operator same)
  · intro same
    have packed : ∀ (o' : Constructor.Operator cs V) (t : Ty H V) (h : o'.result = t),
        (⟨t, .inl ⟨o', h⟩⟩ : Head (ParameterTerms cs B)) = ⟨o'.result, .inl ⟨o', rfl⟩⟩ := by
      rintro o' _ rfl
      rfl
    refine (packed (o.change σ) _ _).trans (Eq.trans ?_ (packed (o.change τ) _ _).symm)
    rw [same]

/-- Agreement on the heads of a scheme is agreement on the parameters and unknowns in them. -/
theorem agree_iff (I I' : Instance rs A B Ω) (hs : List (Head (Constructor.signature cs U) ⊕ A.Names)) :
    Agree (chosen B I.1) (chosen B I'.1) (value I) (value I') hs ↔ SameOn (ofHeads hs) I I' := by
  constructor
  · intro agree
    refine ⟨fun u mem => ?_, fun n mem => ?_⟩
    · simp only [ofHeads, List.mem_flatMap] at mem
      obtain ⟨h, inside, mem⟩ := mem
      cases h with
      | inl p => exact (chosen_eq_iff I.1 I'.1 p).mp (agree.operations p inside) u mem
      | inr n => simp at mem
    · simp only [ofHeads, List.mem_filterMap] at mem
      obtain ⟨h, inside, mem⟩ := mem
      cases h with
      | inl p => simp at mem
      | inr m =>
          simp only [Sum.elim_inr, Option.some.injEq] at mem
          subst mem
          exact agree.values _ inside
  · intro same
    refine ⟨fun p mem => (chosen_eq_iff I.1 I'.1 p).mpr fun x inside => same.sorts x ?_, fun n mem =>
      same.terms n ?_⟩
    · exact List.mem_flatMap.mpr ⟨_, mem, inside⟩
    · exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩

/-! ## Judgments of an inference -/

variable {Ξ : List (Ty H U)}

/-- The parameters and unknowns that a judgment mentions. -/
def mentioned (j : JudgmentAt (arities cs rs U) A Ξ) : Known U A.Names :=
  Known.add ⟨j.head.parameters, []⟩ (ofHeads (headsFields (skeletonArgs j.arguments)))

/-- Those that its instances determine, below `depth` binders. -/
def determined (depth : Nat) (j : JudgmentAt (arities cs rs U) A Ξ) : Known U A.Names :=
  Known.add ⟨j.head.parameters, []⟩ (ofHeads (rigidFields depth (skeletonArgs j.arguments)))

/-- The tree of an instance of a judgment. -/
def treeAt (I : Instance rs A B Ω) (depth : Nat) (j : JudgmentAt (arities cs rs U) A Ξ) : Tree rs B :=
  (j.head.subst I.1, fillFields (chosen B I.1) (value I) depth (skeletonArgs j.arguments))

theorem treeAt_same {I I' : Instance rs A B Ω} (depth : Nat) {j : JudgmentAt (arities cs rs U) A Ξ}
    (same : SameOn (mentioned j) I I') : treeAt I depth j = treeAt I' depth j := by
  have head : j.head.subst I.1 = j.head.subst I'.1 :=
    (Occurrence.subst_eq_iff _ _ _).mpr fun x mem => same.sorts x (List.mem_append_left _ mem)
  have args := fillFields_congr depth (skeletonArgs j.arguments)
    ((agree_iff I I' _).mpr (same.mono ⟨fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h⟩))
  simp only [treeAt, head, args]

theorem same_of_treeAt {I I' : Instance rs A B Ω} {depth : Nat} {j : JudgmentAt (arities cs rs U) A Ξ}
    (same : treeAt I depth j = treeAt I' depth j) : SameOn (determined depth j) I I' := by
  simp only [treeAt, Prod.mk.injEq] at same
  exact SameOn.add ⟨(Occurrence.subst_eq_iff _ _ _).mp same.1, fun _ h => (List.not_mem_nil h).elim⟩
    ((agree_iff I I' _).mp (fillFields_determines depth _ same.2))

private theorem lowerArgs_actArgs_cast {S : Mettapedia.OSLF.Binding.Signature} {N M : Type}
    {d : N → Mettapedia.OSLF.Binding.MetaArity S} {e : M → Mettapedia.OSLF.Binding.MetaArity S}
    {Γ Ξ Δ : Mettapedia.OSLF.Binding.Ctx S} (a : OpenAssignment d e Γ)
    (ρ : Sub (Mettapedia.OSLF.Binding.ContextualFamily.signature S e) Γ Δ)
    (κ : Sub (Mettapedia.OSLF.Binding.ContextualFamily.signature S e) Ξ Δ)
    {as bs : List (Mettapedia.OSLF.Binding.MetaArity S)} (same : as = bs)
    (xs : Args (Mettapedia.OSLF.Binding.ContextualFamily.signature S d) as Ξ) :
    lowerArgs (OpenAssignment.actArgs a ρ κ
      (castArgsArity (T := Mettapedia.OSLF.Binding.ContextualFamily.signature S d) same xs)) =
      lowerArgs (OpenAssignment.actArgs a ρ κ xs) := by
  subst same
  rfl

/-- An instance of a judgment has the tree that its scheme gives. -/
theorem tree_supply (I : Instance rs A B Ω) (j : JudgmentAt (arities cs rs U) A Ξ) {Ξ' Δ : List (Ty H V)}
    (scope : Ξ.map (Ty.subst I.1) = Ξ') (depth : Nat) (ρ : Local B Ω Δ) (κ : Local B Ξ' Δ)
    (shifted : ∀ s (x : Var Ω s), lower (ρ s x) = .idx (index (S := ParameterTerms cs B) x + depth))
    (fixed : ∀ s (x : Var Ξ' s), lower (κ s x) = .idx (index (S := ParameterTerms cs B) x)) :
    tree (supply (rs := rs) (F := (change cs rs I.1).frame A) I.2 ρ κ (scope ▸ strictAt I.1 j)) =
      treeAt I depth j := by
  subst scope
  refine Prod.ext rfl ?_
  exact (lowerArgs_actArgs_cast (d := ((change cs rs I.1).frame A).arity) (e := B.arity) I.2 ρ κ _ _).trans
    (lowerArgs_instance (Constructor.change cs I.1) (d := A.arity) (e := B.arity) I.2 depth ρ κ shifted fixed
      j.arguments)

/-- What a premise asks at an instance of its inference. -/
abbrev asked (I : Instance rs A B Ω) (hs : Facts rs B Ω) (p : HypotheticalPremise (arities cs rs U) A []) :
    Query rs B :=
  request (rs := rs) (F := (change cs rs I.1).frame A) I.2 (unit B) (empty B) hs (under I.1 p)

/-- What the inference concludes at an instance. -/
abbrev concluded (I : Instance rs A B Ω) (c : JudgmentAt (arities cs rs U) A []) :
    JudgmentAt (arities cs rs V) B Ω :=
  supply (rs := rs) (F := (change cs rs I.1).frame A) I.2 (unit B) (empty B) (atContext I.1 c)

theorem tree_concluded (I : Instance rs A B Ω) (c : JudgmentAt (arities cs rs U) A []) :
    tree (concluded I c) = treeAt I 0 c := by
  rw [concluded, atContext_strict]
  exact tree_supply I c rfl 0 _ _ (fun _ _ => rfl) (fun _ x => nomatch x)

private theorem tree_below (I : Instance rs A B Ω) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    tree (supply (rs := rs) (F := (change cs rs I.1).frame A) I.2
      (liftCaller (bs.map (Ty.subst I.1)) (unit B))
      (Mettapedia.OSLF.Binding.liftSub (empty B) (bs.map (Ty.subst I.1)))
      ((List.map_append (f := Ty.subst I.1) (l₁ := bs) (l₂ := [])) ▸ strictAt I.1 j)) =
      treeAt I bs.length j := by
  refine tree_supply I j List.map_append bs.length _ _ (fun s x => ?_) (fun s x => ?_)
  · have := lower_weakenSub (S := ParameterTerms cs B) (unit B (Δ := Ω)) 0 (fun _ _ => rfl)
      (bs.map (Ty.subst I.1)) s x
    simpa only [Nat.zero_add, List.length_map, liftCaller] using this
  · exact lower_liftSub (S := ParameterTerms cs B) (empty B (Δ := Ω)) (fun _ x => nomatch x)
      (bs.map (Ty.subst I.1)) s x

/-- The judgment asked by a premise, as a tree. -/
theorem tree_asked (I : Instance rs A B Ω) (hs : Facts rs B Ω)
    (p : HypotheticalPremise (arities cs rs U) A []) :
    tree (asked I hs p).conclusion = treeAt I p.binders.length p.judgment := by
  rw [asked, under_strict]
  exact tree_below I p.binders p.judgment

/-- The hypotheses under which a premise is asked, as trees: its own, then those of the caller. -/
theorem trees_asked (I : Instance rs A B Ω) (hs : Facts rs B Ω)
    (p : HypotheticalPremise (arities cs rs U) A []) :
    (asked I hs p).hypotheses.map tree = p.hypotheses.map (treeAt I p.binders.length) ++
      hs.map fun h => tree (h.weaken (p.binders.map (Ty.subst I.1))) := by
  rw [asked, under_strict]
  refine List.map_append.trans (congrArg₂ (· ++ ·) ?_ List.map_map)
  refine (List.map_map.trans List.map_map).trans (List.map_congr_left fun h _ => ?_)
  exact tree_below I p.binders h

/-- What a premise needs before it can be asked: the sorts of its binders, and its hypotheses. -/
def inputs (p : HypotheticalPremise (arities cs rs U) A []) : Known U A.Names :=
  p.hypotheses.foldr (fun h K => (mentioned h).add K) ⟨p.binders.flatMap Ty.parameters, []⟩

theorem same_binders {I I' : Instance rs A B Ω} {p : HypotheticalPremise (arities cs rs U) A []}
    (same : SameOn (inputs p) I I') : p.binders.map (Ty.subst I.1) = p.binders.map (Ty.subst I'.1) := by
  have base : ∀ (ps : List (JudgmentAt (arities cs rs U) A (p.binders ++ []))),
      SameOn (ps.foldr (fun h K => (mentioned h).add K) ⟨p.binders.flatMap Ty.parameters, []⟩) I I' →
        SameOn ⟨p.binders.flatMap Ty.parameters, []⟩ I I' := by
    intro ps
    induction ps with
    | nil => exact id
    | cons h ps ih =>
        exact fun same => ih (same.mono ⟨fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h⟩)
  have known := base p.hypotheses same
  exact List.map_congr_left fun b mem => (Ty.subst_eq_iff _ _ _).mpr fun x inside =>
    known.sorts x (List.mem_flatMap.mpr ⟨b, mem, inside⟩)

theorem same_hypothesis {I I' : Instance rs A B Ω} {p : HypotheticalPremise (arities cs rs U) A []}
    (same : SameOn (inputs p) I I') : ∀ h ∈ p.hypotheses, SameOn (mentioned h) I I' := by
  have each : ∀ (ps : List (JudgmentAt (arities cs rs U) A (p.binders ++ []))),
      SameOn (ps.foldr (fun h K => (mentioned h).add K) ⟨p.binders.flatMap Ty.parameters, []⟩) I I' →
        ∀ h ∈ ps, SameOn (mentioned h) I I' := by
    intro ps
    induction ps with
    | nil => exact fun _ h mem => (List.not_mem_nil mem).elim
    | cons h ps ih =>
        intro same k mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact same.mono (Known.within_add _ _)
        · exact ih (same.mono ⟨fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h⟩) k mem
  exact each p.hypotheses same

/-- **Two instances that agree on what a premise needs ask it alike.** -/
theorem input_asked {I I' : Instance rs A B Ω} (hs : Facts rs B Ω)
    {p : HypotheticalPremise (arities cs rs U) A []} (same : SameOn (inputs p) I I') :
    input (asked I hs p) = input (asked I' hs p) := by
  have scopes := same_binders same
  refine input_ext (congrArg (· ++ Ω) scopes) _ _ ?_
  have weakened : ∀ {bs bs' : List (Ty H V)}, bs = bs' →
      hs.map (fun h => tree (h.weaken bs)) = hs.map fun h => tree (h.weaken bs') := by
    rintro _ _ rfl
    rfl
  exact (trees_asked I hs p).trans ((congrArg₂ (· ++ ·)
    (List.map_congr_left fun h mem => treeAt_same p.binders.length (same_hypothesis same h mem))
    (weakened scopes)).trans (trees_asked I' hs p).symm)

/-- **Equal answers of a premise determine what its judgment determines.** -/
theorem same_of_asked {I I' : Instance rs A B Ω} (hs : Facts rs B Ω)
    {p : HypotheticalPremise (arities cs rs U) A []} (same : asked I hs p = asked I' hs p) :
    SameOn (determined p.binders.length p.judgment) I I' := by
  apply same_of_treeAt
  rw [← tree_asked I hs p, ← tree_asked I' hs p]
  have forget : ∀ {q q' : Query rs B}, q = q' → tree q.conclusion = tree q'.conclusion := by
    rintro _ _ rfl
    rfl
  exact forget same

/-- Two instances that agree on what the conclusion mentions conclude the same. -/
theorem same_concluded {I I' : Instance rs A B Ω} {c : JudgmentAt (arities cs rs U) A []}
    (same : SameOn (mentioned c) I I') : concluded I c = concluded I' c :=
  tree_injective (by rw [tree_concluded, tree_concluded, treeAt_same 0 same])

/-! ## What must be recorded -/

variable [DecidableEq U] [DecidableEq A.Names]

/-- The value of an unknown has one sort in its context: where the context is known, the value gives the sort. -/
def sortsOfTerms (K : Known U A.Names) : Known U A.Names :=
  K.add ⟨(K.terms.filter fun n => (A.arity n).1.all fun b => b.parameters.all (· ∈ K.sorts)).flatMap
    fun n => (A.arity n).2.parameters, []⟩

omit [DecidableEq A.Names] in
theorem SameOn.sortsOfTerms {K : Known U A.Names} {I I' : Instance rs A B Ω} (same : SameOn K I I') :
    SameOn (sortsOfTerms K) I I' := by
  refine same.add ⟨fun u mem => ?_, fun _ h => (List.not_mem_nil h).elim⟩
  simp only [List.mem_flatMap, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at mem
  obtain ⟨n, ⟨known, scope⟩, inside⟩ := mem
  have contexts : (A.arity n).1.map (Ty.subst I.1) = (A.arity n).1.map (Ty.subst I'.1) :=
    List.map_congr_left fun b mem => (Ty.subst_eq_iff _ _ _).mpr fun x h => same.sorts x (scope b mem x h)
  have sorts : ∀ {Γ Γ' : List (Ty H V)} {s s' : Ty H V} (t : Term (ParameterTerms cs B) Γ s)
      (t' : Term (ParameterTerms cs B) Γ' s'), Γ = Γ' → lower t = lower t' → s = s' := by
    rintro Γ _ s s' t t' rfl trees
    exact sort_of_lower t t' trees
  exact (Ty.subst_eq_iff I.1 I'.1 (A.arity n).2).mp
    (sorts (I.2 n) (I'.2 n) (congrArg (· ++ Ω) contexts) (same.terms n known)) u inside

/-- All sorts that follow from known values. -/
def close (K : Known U A.Names) : Known U A.Names := sortsOfTerms^[K.terms.length] K

omit [DecidableEq A.Names] in
theorem SameOn.close {K : Known U A.Names} {I I' : Instance rs A B Ω} (same : SameOn K I I') :
    SameOn (close K) I I' := by
  have steps : ∀ n (K : Known U A.Names), SameOn K I I' → SameOn (RecordedProofs.sortsOfTerms^[n] K) I I' := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun K h => ih _ h.sortsOfTerms
  exact steps _ K same

/-- A stage of the visit to the premises: what the proof has recorded, and what is known. -/
structure Stage (U N : Type) where
  recorded : Known U N
  known : Known U N

namespace Stage

/-- Record what is needed and not known. A value is recorded before a sort, which may follow from it. -/
def require (need : Known U A.Names) (stage : Stage U A.Names) : Stage U A.Names :=
  let terms := (need.terms.filter (· ∉ stage.known.terms)).dedup
  let known := close (stage.known.add ⟨[], terms⟩)
  let sorts := (need.sorts.filter (· ∉ known.sorts)).dedup
  Stage.mk (stage.recorded.add (.mk sorts terms)) (close (known.add (.mk sorts [])))

/-- Learn from an answer. -/
def learn (found : Known U A.Names) (stage : Stage U A.Names) : Stage U A.Names :=
  ⟨stage.recorded, close (stage.known.add found)⟩

/-- Ask one premise: first what it needs, then what its answer determines. -/
def visit (stage : Stage U A.Names) (p : HypotheticalPremise (arities cs rs U) A []) : Stage U A.Names :=
  (stage.require (inputs p)).learn (determined p.binders.length p.judgment)

theorem require_within (need : Known U A.Names) (stage : Stage U A.Names) :
    stage.recorded.Within (stage.require need).recorded := Known.within_add _ _

theorem visits_within (ps : List (HypotheticalPremise (arities cs rs U) A [])) (stage : Stage U A.Names) :
    stage.recorded.Within (ps.foldl visit stage).recorded := by
  induction ps generalizing stage with
  | nil => exact .refl _
  | cons p ps ih => exact (require_within (inputs p) stage).trans (ih (stage.visit p))

/-- After a requirement everything needed is known, given the record. -/
theorem require_same {need : Known U A.Names} {stage : Stage U A.Names} {I I' : Instance rs A B Ω}
    (recorded : SameOn (stage.require need).recorded I I') (known : SameOn stage.known I I') :
    SameOn (stage.require need).known I I' ∧ SameOn need I I' := by
  have terms : SameOn ⟨[], (need.terms.filter (· ∉ stage.known.terms)).dedup⟩ I I' :=
    ⟨fun _ h => (List.not_mem_nil h).elim, fun n h => recorded.terms n (List.mem_append_right _ h)⟩
  have more := (known.add terms).close
  have sorts : SameOn ⟨(need.sorts.filter
      (· ∉ (close (stage.known.add ⟨[], (need.terms.filter (· ∉ stage.known.terms)).dedup⟩)).sorts)).dedup, []⟩
      I I' := ⟨fun u h => recorded.sorts u (List.mem_append_right _ h), fun _ h => (List.not_mem_nil h).elim⟩
  refine ⟨(more.add sorts).close, fun u mem => ?_, fun n mem => ?_⟩
  · by_cases h : u ∈ (close (stage.known.add ⟨[], (need.terms.filter (· ∉ stage.known.terms)).dedup⟩)).sorts
    · exact more.sorts u h
    · exact sorts.sorts u (List.mem_dedup.mpr (List.mem_filter.mpr ⟨mem, by simpa using h⟩))
  · by_cases h : n ∈ stage.known.terms
    · exact known.terms n h
    · exact terms.terms n (List.mem_dedup.mpr (List.mem_filter.mpr ⟨mem, by simpa using h⟩))

/-- **The record suffices along the premises.** Two instances with the same record, whose premises answer
alike whenever they are asked alike, agree on everything known after the visit. -/
theorem visits_same {I I' : Instance rs A B Ω} (hs : Facts rs B Ω) :
    ∀ (ps : List (HypotheticalPremise (arities cs rs U) A [])) (stage : Stage U A.Names),
      SameOn (ps.foldl visit stage).recorded I I' → SameOn stage.known I I' →
      (∀ p ∈ ps, input (asked I hs p) = input (asked I' hs p) → asked I hs p = asked I' hs p) →
        SameOn (ps.foldl visit stage).known I I'
  | [], _, _, known, _ => known
  | p :: ps, stage, recorded, known, answers => by
      have here := require_same (recorded.mono (visits_within ps (stage.visit p))) known
      have answer := answers p (List.mem_cons_self ..) (input_asked hs here.2)
      exact visits_same hs ps (stage.visit p) recorded (here.1.add (same_of_asked hs answer)).close
        fun q mem => answers q (List.mem_cons_of_mem _ mem)

end Stage

/-- **What an inference must record**: along its premises, whatever a premise needs and is not known by
then; at the end, whatever the conclusion mentions and is still not known, and what remains of `rest`. -/
def record (ps : List (HypotheticalPremise (arities cs rs U) A [])) (c : JudgmentAt (arities cs rs U) A [])
    (rest : Known U A.Names) : Known U A.Names :=
  (((ps.foldl Stage.visit ⟨⟨[], []⟩, ⟨[], []⟩⟩).require (mentioned c)).require rest).recorded

variable {I I' : Instance rs A B Ω} (hs : Facts rs B Ω)
  (ps : List (HypotheticalPremise (arities cs rs U) A [])) (c : JudgmentAt (arities cs rs U) A [])
  {rest : Known U A.Names}

/-- Two instances with one record, whose premises answer alike whenever they are asked alike, agree on what
the conclusion mentions and on the rest. -/
theorem same_of_record (recorded : SameOn (record ps c rest) I I')
    (answers : ∀ p ∈ ps, input (asked I hs p) = input (asked I' hs p) → asked I hs p = asked I' hs p) :
    SameOn (mentioned c) I I' ∧ SameOn rest I I' := by
  have first := Stage.require_same (recorded.mono (Stage.require_within _ _)) (Stage.visits_same hs ps _
    ((recorded.mono (Stage.require_within _ _)).mono (Stage.require_within _ _)) .nothing answers)
  exact ⟨first.2, (Stage.require_same recorded first.1).2⟩

/-- **The record determines the conclusion**, once equal requests have equal answers. -/
theorem concluded_unique (recorded : SameOn (record ps c rest) I I')
    (answers : ∀ p ∈ ps, input (asked I hs p) = input (asked I' hs p) → asked I hs p = asked I' hs p) :
    concluded I c = concluded I' c :=
  same_concluded (same_of_record hs ps c recorded answers).1

omit [DecidableEq U] [DecidableEq A.Names] in
/-- Instances that agree everywhere are equal. -/
theorem Instance.ext {I I' : Instance rs A B Ω} (sorts : ∀ u, I.1 u = I'.1 u)
    (values : ∀ n, value I n = value I' n) : I = I' := by
  obtain ⟨σ, θ⟩ := I
  obtain ⟨σ', θ'⟩ := I'
  obtain rfl : σ = σ' := funext sorts
  exact congrArg _ (funext fun n =>
    Mettapedia.OSLF.Binding.CommonABT.lower_injective (S := ParameterTerms cs B) _ _ (values n))

end Instances

end Mettapedia.GSLT.Compilation.Correctness.RecordedProofs

#print axioms Mettapedia.GSLT.Compilation.Correctness.RecordedProofs.concluded_unique
