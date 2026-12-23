module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Developments
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualityAsLaws
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofVariables

/-!
# Reading names as terms

The constants of a library are names of the frame over which its judgments are written. A name can be read as a term
over another frame, and a name with arguments as a term with places for them. Such a reading is an `Assignment`, and it
reads whole sequents (`Sequent.instantiate`).

`Page.derivesWith_read`: let the reading of every line of a library `A` be derivable from the lines `A'`. Then the
reading of everything that is derivable from `A` is derivable from `A'`.

The inferences of a page do not mention the names of a frame, so an instance of an inference is read as an instance
(`Page.closed_read`). The inferences of equality mention them, because every name respects equality. If a name with
arguments is read as a term, this holds because equal terms can be substituted in it (`bind_same`, `equality_readBy`).

`Page.derivesWith_substitutive` and `Page.derivesWith_lines_cut` say for derivations with the lines of a library what is
known for derivations without them: they are preserved by substitution, and a hypothesis that is derivable need not be
assumed.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Terms that are supplied to a schema -/

namespace Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment
open ContextualAssignment (joinSub)

section
variable {S : Signature} {V W X : Type} {d : V → MetaArity S} {e : W → MetaArity S} {f : X → MetaArity S}
  {Γ : Ctx S} (a : Assignment e f) (θ : OpenAssignment d e Γ)

mutual
/-- Names are read in what is supplied for the unknowns and for the variables of a schema, and nowhere else. -/
theorem instantiate_act : ∀ {Ξ Δ : Ctx S} {s : S.Srt} (ρ : Sub (signature S e) Γ Δ) (κ : Sub (signature S e) Ξ Δ)
    (t : Term (signature S d) Ξ s),
    instantiate a (act θ ρ κ t) =
      act (fun i => instantiate a (θ i)) (fun s v => instantiate a (ρ s v)) (fun s v => instantiate a (κ s v)) t
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, ρ, κ, .op (.inl o) xs =>
      congrArg (Term.op (S := signature S f) (Sum.inl o)) (instantiateArgs_actArgs ρ κ xs)
  | _, _, _, ρ, κ, .op (.inr (.mk i)) xs => by
      refine (instantiate_bind a _ (θ i)).trans (congrArg (fun η => bind η (instantiate a (θ i))) ?_)
      refine (DerivedSigMor.instantiate_joinSub a _ _ ρ).trans (congrArg (fun η => joinSub η _) ?_)
      funext s v
      refine (argsToSub_instantiateArgs a _ _ s v).symm.trans ?_
      exact congrArg (fun ys => argsToSub (S := signature S f) ys s v) (instantiateArgs_actArgs ρ κ xs)

theorem instantiateArgs_actArgs : ∀ {ps : List (MetaArity S)} {Ξ Δ : Ctx S} (ρ : Sub (signature S e) Γ Δ)
    (κ : Sub (signature S e) Ξ Δ) (xs : Args (signature S d) ps Ξ),
    instantiateArgs a (actArgs θ ρ κ xs) =
      actArgs (fun i => instantiate a (θ i)) (fun s v => instantiate a (ρ s v)) (fun s v => instantiate a (κ s v)) xs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ρ, κ, .cons (bs := bs) x xs => by
      refine congrArg₂ Args.cons ((instantiate_act _ _ x).trans ?_) (instantiateArgs_actArgs ρ κ xs)
      exact congrArg₂ (fun ρ' κ' => act (fun i => instantiate a (θ i)) ρ' κ' x)
        (DerivedSigMor.instantiate_weakenSub a bs ρ) (DerivedSigMor.instantiate_liftSub_fun a κ bs)
end
end

end Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment OpenAssignment instantiate instantiateArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change atContext)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith Instances derivesWith_closed)

variable {H : Sorts} {U V : Type}

/-! ## The judgments of an inference -/

section Judgments
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {A : Frame (Constructor.signature cs U)}
  {F G : Frame (Constructor.signature cs V)} {Ω Δ Γ : List (Ty H V)} (a : Assignment F.arity G.arity)

/-- The values of the unknowns of an inference, with their names read along `a`. -/
abbrev valuesRead {d : A.Names → MetaArity (Constructor.signature cs V)} (θ : OpenAssignment d F.arity Ω) :
    OpenAssignment d G.arity Ω := fun i => instantiate a (θ i)

variable (σ : U → Ty H V) (θ : OpenAssignment ((change cs rs σ).frame A).arity F.arity Ω)

theorem instantiate_read (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    (read σ θ bs j).instantiate a = read σ (valuesRead (A := A) a θ) bs j := by
  refine congrArg (JudgmentAt.mk (j.head.subst σ)) ?_
  refine (OpenAssignment.instantiateArgs_actArgs a θ _ _ _).trans ?_
  exact congrArg (fun ρ =>
      OpenAssignment.actArgs (valuesRead (A := A) a θ) ρ (unit G) (mapped σ (image σ bs) j).arguments)
    (DerivedSigMor.instantiate_weakenSub a (bs.map (Ty.subst σ)) (unit F))

theorem instantiate_answer (j : JudgmentAt (arities cs rs U) A []) :
    (answer σ θ j).instantiate a = answer σ (valuesRead (A := A) a θ) j := by
  refine congrArg (JudgmentAt.mk (atContext σ j).head) ?_
  refine (OpenAssignment.instantiateArgs_actArgs a θ _ _ _).trans ?_
  exact congrArg (fun κ => OpenAssignment.actArgs (valuesRead (A := A) a θ) (unit G) κ (atContext σ j).arguments)
    (funext fun _ => funext fun v => nomatch v)

theorem instantiate_weakened (bs : List (Ty H V)) (hs : Facts rs F Ω) :
    (hs.map (·.weaken bs)).map (·.instantiate a) = (hs.map (·.instantiate a)).map (·.weaken bs) := by
  refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
  exact List.map_congr_left fun h _ => JudgmentAt.instantiate_weaken a bs h

theorem instantiate_premise {bs : List (Ty H U)} (hyps : List (JudgmentAt (arities cs rs U) A (bs ++ [])))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) (hs : Facts rs F Ω) :
    (premise σ hyps j θ hs).instantiate a =
      premise σ hyps j (valuesRead (A := A) a θ) (hs.map (·.instantiate a)) := by
  refine congrArg₂ (fun hs' j' => (⟨bs.map (Ty.subst σ) ++ Ω, hs', j'⟩ : Query rs G)) ?_ (instantiate_read a σ θ bs j)
  refine List.map_append.trans (congrArg₂ List.append ?_ (instantiate_weakened a (bs.map (Ty.subst σ)) hs))
  exact List.map_map.trans (List.map_congr_left fun h _ => instantiate_read a σ θ bs h)

theorem instantiate_renamed (r : Ren (ParameterTerms cs F) Γ Δ) (j : JudgmentAt (arities cs rs V) F Γ) :
    (renamed r j).instantiate a = renamed (cs := cs) (B := G) r (j.instantiate a) :=
  congrArg (JudgmentAt.mk j.head)
    (ContextualFamily.instantiateArgs_renameArgs (S := Constructor.signature cs V) a r j.arguments)

/-- Reading the names of a closed judgment does not depend on the context. -/
theorem instantiate_everywhere (Γ : List (Ty H V)) (j : ClosedJudgment rs F) :
    (everywhere Γ j).instantiate a = everywhere Γ (j.instantiate a) :=
  (instantiate_renamed a _ j).trans
    (congrArg (fun r => renamed r (j.instantiate a)) (funext fun _ => funext fun v => nomatch v))

theorem weaken_eq_moved (bs : List (Ty H V)) (j : JudgmentAt (arities cs rs V) G Γ) :
    j.weaken bs = moved (cs := cs) (B := G) (fun _ v => .var (weakenVar (S := ParameterTerms cs G) bs v)) j :=
  (weaken_eq bs j).trans (renamed_eq_moved _ j)
end Judgments

/-! ## The inferences of a page -/

variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {F G : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **An instance of an inference stays one when its names are read as terms.** So the sequents whose readings lie in a
closed set are a closed set. -/
theorem Page.closed_read (L : Page cs decl tests) (a : Assignment F.arity G.arity)
    {D : Query (table decl tests) G → Prop} (closed : L.Closed G D) : L.Closed F fun q => D (q.instantiate a) where
  hypothesis mem := closed.hypothesis (List.mem_map_of_mem mem)
  rule s Ω σ θ hs asks checks := by
    have made := closed.rule s σ (valuesRead (A := L.frame s) a θ) (hs.map (·.instantiate a))
      (fun p mem => cast (congrArg D (instantiate_premise a σ θ _ _ hs)) (asks p mem))
      (fun p mem => cast (congrArg D (instantiate_premise a σ θ _ _ hs)) (checks p mem))
    exact cast (congrArg (fun j => D ⟨Ω, hs.map (·.instantiate a), j⟩) (instantiate_answer a σ θ _).symm) made

/-! ## Sets of sequents that are closed under substitution -/

/-- A set of sequents that is closed under substitution and under further hypotheses. -/
def Substitutive (D : Query (table decl tests) G → Prop) : Prop :=
  ∀ {Γ Δ : List (Ty H V)} (δ : Local G Γ Δ) {hs : Facts (table decl tests) G Γ} {hs' : Facts (table decl tests) G Δ}
    {j}, D ⟨Γ, hs, j⟩ → (∀ h ∈ hs, moved δ h ∈ hs') → D ⟨Δ, hs', moved δ j⟩

/-- In particular it is closed under further variables. -/
theorem Substitutive.weaken {D : Query (table decl tests) G → Prop} (substitutive : Substitutive D)
    {Γ : List (Ty H V)} {hs : Facts (table decl tests) G Γ} {j} (bs : List (Ty H V)) (h : D ⟨Γ, hs, j⟩) :
    D ⟨bs ++ Γ, hs.map (·.weaken bs), j.weaken bs⟩ :=
  cast (congrArg (fun j => D ⟨bs ++ Γ, _, j⟩) (weaken_eq_moved bs j).symm)
    (substitutive _ h fun k mem => List.mem_map.mpr ⟨k, mem, weaken_eq_moved bs k⟩)

/-- And it is closed under further hypotheses. -/
theorem Substitutive.more {D : Query (table decl tests) G → Prop} (substitutive : Substitutive D)
    {Γ : List (Ty H V)} {hs hs' : Facts (table decl tests) G Γ} {j} (h : D ⟨Γ, hs, j⟩) (more : ∀ k ∈ hs, k ∈ hs') :
    D ⟨Γ, hs', j⟩ :=
  cast (congrArg (fun j => D ⟨Γ, hs', j⟩) (moved_unit j))
    (substitutive (unit G) h fun k mem => (moved_unit k).symm ▸ more k mem)

section Derivations
variable [DecidableEq V] (L : Page cs decl tests) (C : GuardedPremises.Interpretation G) {E : Laws tests G}
  (stable : E.Stable) (A : ClosedJudgment (table decl tests) G → Prop)
include stable

/-- **Derivations with lines are preserved by substitution**, and by further hypotheses. -/
theorem Page.derivesWith_substitutive : Substitutive (DerivesWith L.logic G C (E.instances decl ⊔ Lines A)) := by
  intro Γ Δ δ hs hs' j derived given
  obtain ⟨used, allowed, holds⟩ := L.lines_assumed C E A derived
  refine L.lines_discharged C E A (L.derivesWith_moved C E stable (holds used fun _ mem => mem) Δ δ
    (hs' ++ used.map (everywhere Δ)) fun h mem => ?_) hs' fun h mem => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (given h mem)
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
      exact List.mem_append_right _ (List.mem_map.mpr ⟨a, inside, (moved_everywhere δ a).symm⟩)
  · rcases List.mem_append.mp mem with mem | mem
    · exact .inl mem
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨a, allowed a inside, rfl⟩

/-- **Cut, where the lines of a library can be used**: hypotheses that are derivable from others can be replaced by
them. -/
theorem Page.derivesWith_lines_cut {Γ : List (Ty H V)} {hs hs' : Facts (table decl tests) G Γ} {j}
    (known : ∀ h ∈ hs, DerivesWith L.logic G C (E.instances decl ⊔ Lines A) ⟨Γ, hs', h⟩)
    (derived : DerivesWith L.logic G C (E.instances decl ⊔ Lines A) ⟨Γ, hs, j⟩) :
    DerivesWith L.logic G C (E.instances decl ⊔ Lines A) ⟨Γ, hs', j⟩ := by
  obtain ⟨first, allowed, holds⟩ := L.lines_assumed C E A derived
  obtain ⟨second, allowed', asked⟩ := exists_joined
    (P := fun h (more : List (ClosedJudgment (table decl tests) G)) =>
      DerivesWith L.logic G C (E.instances decl) ⟨Γ, hs' ++ more.map (everywhere Γ), h⟩) hs
    fun h mem => L.lines_assumed C E A (known h mem)
  refine (L.derivesWith_lines_iff C E A).mpr ⟨first ++ second, fun a mem => (List.mem_append.mp mem).elim (allowed a)
    (allowed' a), ?_⟩
  have rules := (L.closed_logic G C _).mp (derivesWith_closed L.logic G C (E.instances decl)).1
  have result := L.derivesWith_cut C E stable (holds first fun _ mem => mem) Γ (GuardedPremises.unit G)
    (hs' ++ (first ++ second).map (everywhere Γ)) fun h mem => by
      rw [moved_unit]
      rcases List.mem_append.mp mem with there | line
      · exact asked _ (fun a mem => List.mem_append_right _ mem) h there
      · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp line
        exact rules.hypothesis (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ inside)))
  rwa [moved_unit] at result
end Derivations

/-! ## Equal values give equal terms -/

/-- An instance of an inference for tests, in a set that has these inferences. -/
theorem Laws.instances.apply {E : Laws tests G} {D : Query (table decl tests) G → Prop}
    (laws : (E.instances decl).Holds D) {Γ : List (Ty H V)} {ps j} (law : E Γ ps j)
    (hs : Facts (table decl tests) G Γ) (all : ∀ p ∈ ps, D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩) :
    D ⟨Γ, hs, tested j⟩ :=
  laws _ _ (.mk hs law) (List.forall_mem_map.mpr all)

/-- Below new variables, a substitution gives one of these variables, or an old value. -/
theorem liftSub_cases {Γ Δ : List (Ty H V)} (κ κ' : Local G Γ Δ) : ∀ (bs : List (Ty H V)) (s : Ty H V)
    (v : Var (bs ++ Γ) s), (∃ w, liftSub κ bs s v = .var w ∧ liftSub κ' bs s v = .var w) ∨
      ∃ v₀ : Var Γ s, liftSub κ bs s v = rename (fun _ w => weakenVar bs w) (κ s v₀) ∧
        liftSub κ' bs s v = rename (fun _ w => weakenVar bs w) (κ' s v₀)
  | [], s, v => .inr ⟨v, (rename_id (κ s v)).symm, (rename_id (κ' s v)).symm⟩
  | _ :: _, _, .zero => .inl ⟨.zero, rfl, rfl⟩
  | b :: bs, s, .succ v => by
      have below {x y : Term (ParameterTerms (CollectionSplices.extend cs) G) (bs ++ Δ) s} (same : x = y) :
          weaken (S := ParameterTerms (CollectionSplices.extend cs) G) (t := b) x = weaken y := congrArg _ same
      rcases liftSub_cases κ κ' bs s v with ⟨w, first, second⟩ | ⟨v₀, first, second⟩
      · exact .inl ⟨.succ w, below first, below second⟩
      · exact .inr ⟨v₀, (below first).trans (rename_comp _ _ _), (below second).trans (rename_comp _ _ _)⟩

/-- `D` has the inferences of equality, and is closed under substitution and further hypotheses. -/
structure Congruent (D : Query (table decl (claims H)) G → Prop) : Prop where
  laws : ((equality (cs := cs) (B := G)).instances decl).Holds D
  substitutive : Substitutive D

namespace Congruent
variable {D : Query (table decl (claims H)) G → Prop} (equal_terms : Congruent D) {Γ Δ : List (Ty H V)}
include equal_terms

theorem refl (hs : Facts (table decl (claims H)) G Γ) {s : Ty H V}
    (t : Term (ParameterTerms (CollectionSplices.extend cs) G) Γ s) : D ⟨Γ, hs, tested (equal t t)⟩ :=
  Laws.instances.apply equal_terms.laws (.refl t) hs fun _ none => (List.not_mem_nil none).elim

theorem symm {hs : Facts (table decl (claims H)) G Γ} {s : Ty H V}
    {l r : Term (ParameterTerms (CollectionSplices.extend cs) G) Γ s} (h : D ⟨Γ, hs, tested (equal l r)⟩) :
    D ⟨Γ, hs, tested (equal r l)⟩ :=
  Laws.instances.apply equal_terms.laws (.symm l r) hs (List.forall_mem_singleton.mpr
    (cast (congrArg (fun hs => D ⟨Γ, hs, tested (equal l r)⟩) (JudgmentAt.map_weaken_nil hs).symm) h))

theorem trans {hs : Facts (table decl (claims H)) G Γ} {s : Ty H V}
    {l m r : Term (ParameterTerms (CollectionSplices.extend cs) G) Γ s} (h : D ⟨Γ, hs, tested (equal l m)⟩)
    (k : D ⟨Γ, hs, tested (equal m r)⟩) : D ⟨Γ, hs, tested (equal l r)⟩ :=
  Laws.instances.apply equal_terms.laws (.trans l m r) hs (List.forall_mem_cons.mpr
    ⟨cast (congrArg (fun hs => D ⟨Γ, hs, tested (equal l m)⟩) (JudgmentAt.map_weaken_nil hs).symm) h,
      List.forall_mem_singleton.mpr
        (cast (congrArg (fun hs => D ⟨Γ, hs, tested (equal m r)⟩) (JudgmentAt.map_weaken_nil hs).symm) k)⟩)

/-- Equal arguments of an operation, or of a name, give equal terms. -/
theorem congr {hs : Facts (table decl (claims H)) G Γ} {s : Ty H V}
    (o : (ParameterTerms (CollectionSplices.extend cs) G).Op s)
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) G)
      ((ParameterTerms (CollectionSplices.extend cs) G).arity o) Γ)
    (same : ∀ p ∈ places xs ys, D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩) :
    D ⟨Γ, hs, tested (equal (.op o xs) (.op o ys))⟩ :=
  Laws.instances.apply equal_terms.laws (.congr o xs ys) hs same

/-- Below new variables, too, a substitution by equal values has equal values. -/
theorem below {κ κ' : Local G Γ Δ} {hs : Facts (table decl (claims H)) G Δ}
    (same : ∀ s v, D ⟨Δ, hs, tested (equal (κ s v) (κ' s v))⟩) (bs : List (Ty H V)) (s : Ty H V)
    (v : Var (bs ++ Γ) s) :
    D ⟨bs ++ Δ, hs.map (·.weaken bs), tested (equal (liftSub κ bs s v) (liftSub κ' bs s v))⟩ := by
  rcases liftSub_cases κ κ' bs s v with ⟨w, first, second⟩ | ⟨v₀, first, second⟩
  · rw [first, second]
    exact equal_terms.refl _ _
  · rw [first, second]
    exact cast (congrArg (fun j => D ⟨bs ++ Δ, _, j⟩)
      (weaken_eq (cs := CollectionSplices.extend cs) bs (tested (equal (κ s v₀) (κ' s v₀)))))
        (Substitutive.weaken equal_terms.substitutive bs (same s v₀))
end Congruent

mutual
/-- **Substituting equal values gives equal terms.** -/
theorem bind_same {D : Query (table decl (claims H)) G → Prop} (equal_terms : Congruent D) :
    ∀ {Γ Δ : List (Ty H V)} {s : Ty H V} {κ κ' : Local G Γ Δ} {hs : Facts (table decl (claims H)) G Δ},
      (∀ s v, D ⟨Δ, hs, tested (equal (κ s v) (κ' s v))⟩) →
        ∀ t : Term (ParameterTerms (CollectionSplices.extend cs) G) Γ s,
          D ⟨Δ, hs, tested (equal (bind κ t) (bind κ' t))⟩
  | _, _, _, _, _, _, same, .var v => same _ v
  | _, _, _, _, _, _, same, .op o xs => equal_terms.congr o _ _ (bindArgs_same equal_terms same xs)

theorem bindArgs_same {D : Query (table decl (claims H)) G → Prop} (equal_terms : Congruent D) :
    ∀ {Γ Δ : List (Ty H V)} {ps : List (List (Ty H V) × Ty H V)} {κ κ' : Local G Γ Δ}
      {hs : Facts (table decl (claims H)) G Δ}, (∀ s v, D ⟨Δ, hs, tested (equal (κ s v) (κ' s v))⟩) →
        ∀ xs : Args (ParameterTerms (CollectionSplices.extend cs) G) ps Γ,
          ∀ p ∈ places (bindArgs κ xs) (bindArgs κ' xs), D ⟨p.1 ++ Δ, hs.map (·.weaken p.1), tested p.2⟩
  | _, _, _, _, _, _, _, .nil => fun _ none => (List.not_mem_nil none).elim
  | _, _, _, _, _, _, same, .cons (bs := bs) x xs => List.forall_mem_cons.mpr
      ⟨bind_same equal_terms (equal_terms.below same bs) x, bindArgs_same equal_terms same xs⟩
end

/-- Equal arguments of a name are equal values for its parameters. -/
theorem argsToSub_same {D : Query (table decl (claims H)) G → Prop} {Γ : List (Ty H V)}
    {hs : Facts (table decl (claims H)) G Γ} : ∀ {parameters : List (Ty H V)}
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) G) (parameters.map fun s => ([], s)) Γ),
    (∀ p ∈ places xs ys, D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩) →
      ∀ s v, D ⟨Γ, hs, tested (equal (argsToSub xs s v) (argsToSub ys s v))⟩
  | [], _, _, _ => fun _ v => nomatch v
  | _ :: _, .cons x xs, .cons y ys, all => fun s v => by
      obtain ⟨first, others⟩ := List.forall_mem_cons.mp all
      cases v with
      | zero =>
        exact cast (congrArg (fun hs' => D ⟨Γ, hs', tested (equal x y)⟩) (JudgmentAt.map_weaken_nil hs)) first
      | succ v => exact argsToSub_same xs ys others s v

/-! ## Reading the names in derivations -/

section Reading
variable (a : Assignment F.arity G.arity)

/-- **The inferences `E`, with the names read along `a`, follow from the inferences `E'`**: every set of sequents that
has the inferences `E'` and is closed under substitution and further hypotheses has the readings of the inferences
`E`. -/
def Laws.ReadBy (E : Laws tests F) (E' : Laws tests G) (decl : Schemes H Relation) : Prop :=
  ∀ D : Query (table decl tests) G → Prop, (E'.instances decl).Holds D → Substitutive D →
    ∀ {Γ : List (Ty H V)} {ps j}, E Γ ps j → ∀ hs : Facts (table decl tests) G Γ,
      (∀ p ∈ ps, D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested (p.2.instantiate a)⟩) →
        D ⟨Γ, hs, tested (j.instantiate a)⟩

theorem noLaws_readBy : (noLaws tests).ReadBy a (noLaws tests) decl := fun _ _ _ _ _ _ law => law.elim

theorem places_instantiate {Γ : List (Ty H V)} : ∀ {ps : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) F) ps Γ),
    places (cs := cs) (B := G) (instantiateArgs a xs) (instantiateArgs a ys) =
      (places xs ys).map fun p => ⟨p.1, p.2.instantiate a⟩
  | _, .nil, .nil => rfl
  | _, .cons _ xs, .cons _ ys => congrArg (List.cons _) (places_instantiate xs ys)

/-- **The inferences of equality are read as consequences of the inferences of equality.** For a name with arguments,
equal arguments are substituted in the term that it is read as. -/
theorem equality_readBy : (equality (cs := cs) (B := F)).ReadBy a (equality (B := G)) decl := by
  intro D laws substitutive Γ ps j law hs all
  have equal_terms : Congruent D := ⟨laws, substitutive⟩
  cases law with
  | refl t => exact equal_terms.refl hs _
  | symm l r =>
    exact Laws.instances.apply laws (.symm (instantiate a l) (instantiate a r)) hs
      (List.forall_mem_singleton.mpr (all _ List.mem_cons_self))
  | trans l m r =>
    obtain ⟨first, second⟩ := List.forall_mem_cons.mp all
    exact Laws.instances.apply laws (.trans (instantiate a l) (instantiate a m) (instantiate a r)) hs
      (List.forall_mem_cons.mpr ⟨first, List.forall_mem_singleton.mpr (second _ List.mem_cons_self)⟩)
  | congr o xs ys =>
    have asked : ∀ p ∈ places (cs := cs) (B := G) (instantiateArgs a xs) (instantiateArgs a ys),
        D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩ := by
      rw [places_instantiate a xs ys]
      exact List.forall_mem_map.mpr all
    match o, xs, ys, asked with
    | .inl o, _, _, asked => exact equal_terms.congr (.inl o) _ _ asked
    | .inr (.mk n), _, _, asked => exact bind_same equal_terms (argsToSub_same _ _ asked) (a n)

variable [DecidableEq V] (L : Page cs decl tests) (C : GuardedPremises.Interpretation F)
  (C' : GuardedPremises.Interpretation G) {E : Laws tests F} {E' : Laws tests G} (stable : E'.Stable)
  (laws : E.ReadBy a E' decl) {A : ClosedJudgment (table decl tests) F → Prop}
  {A' : ClosedJudgment (table decl tests) G → Prop}

include stable laws in
/-- **The names of a library can be read as terms.** Let the reading of every line of `A` be derivable from the lines
`A'`. Then the reading of everything that is derivable from `A` is derivable from `A'`. -/
theorem Page.derivesWith_read
    (lines : ∀ j, A j → DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    {q : Query (table decl tests) F} (derived : DerivesWith L.logic F C (E.instances decl ⊔ Lines A) q) :
    DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') (q.instantiate a) := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic G C' (E'.instances decl ⊔ Lines A')
  have moves : Substitutive (DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A')) :=
    L.derivesWith_substitutive C' stable A'
  refine derived (fun q => DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') (q.instantiate a))
    ((L.closed_logic F C _).mpr (L.closed_read a ((L.closed_logic G C' _).mp closed)))
    ((Instances.holds_sup _ _ _).mpr ⟨?_, ?_⟩)
  · rintro _ _ ⟨hs, law⟩ all
    refine laws _ ((Instances.holds_sup _ _ _).mp further).1 moves law (hs.map (·.instantiate a)) fun p mem => ?_
    exact cast (congrArg (fun hs' => DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A')
      ⟨_, hs', tested (p.2.instantiate a)⟩) (instantiate_weakened a p.1 hs)) (all _ (List.mem_map_of_mem mem))
  · rintro _ _ ⟨hs, line⟩ -
    rename_i Γ j
    exact cast (congrArg (fun j' => DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A')
      ⟨Γ, hs.map (·.instantiate a), j'⟩) (instantiate_everywhere a Γ j).symm)
        (L.derivesWith_everywhere C' E' A' stable (lines j line) _)
end Reading

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
