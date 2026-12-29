module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ContextualTarskiPresheaf
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithFamilies
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedContextualUniverse
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
public import Mettapedia.TypeTheory.HofmannStreicherUniverse

/-!
# Universe codes over the typed tower with inductive declarations

Use the contextual grammar, but require template bodies, arguments
and identity endpoints to be admitted in the current rule package.
Codes retain their syntax. The comparison with represented presheaf
sections forgets exactly typed conversion of their decodings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedTarskiTower

open CategoryTheory TypedEquality TypedEquality.Normalization TypedContextual
open NumbersWithIdentity (Levels)
open NumbersWithFamilies (Library rules setting)
open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)
open RussellTarski.Contextual

variable {l : Levels} (s : Library l)

def stage (i : LevelExpr ℕ) : Universe.Stage (setting s) where
  lower := .sort i
  upper := .sort (.succ i)
  low := .sort _
  high := .sort _
  step := .sort _

theorem conversion : Universe.Conversion (setting s) :=
  ⟨NumbersWithFamilies.facts s,NumbersWithFamilies.roots s,NumbersWithFamilies.heads s,
   NumbersWithFamilies.algebra s,NumbersWithFamilies.complete s⟩

noncomputable abbrev hierarchy := Universe.Hierarchy.family (stage s)
theorem stable : (hierarchy s).SubstitutionStable := Universe.Hierarchy.stable (stage s)

noncomputable def cumulative : (hierarchy s).StrictlyCumulative
    (fun i j => Tower.Cumulative (.sort i) (.sort j)) :=
  Universe.Hierarchy.cumulative (stage s)

noncomputable def products : (hierarchy s).PiClosed (Products.qualified (setting s).levels) :=
  Universe.Hierarchy.products (stage s) (fun i => stage s (.max i i))
    (fun i => .sorts i i) (fun _ _ => le_of_eq (max_self _))

noncomputable def sums : (hierarchy s).SigmaClosed (Sums.qualified (setting s).levels) :=
  Universe.Hierarchy.sums (stage s) (fun i => stage s (.max i i))
    (fun i => .sorts i i) (fun _ _ => le_of_eq (max_self _))

noncomputable def identities :
    (hierarchy s).IdClosed (Universe.identityFormation (setting s)) :=
  Universe.Hierarchy.identities (stage s)

theorem successor (i : LevelExpr ℕ) (Γ : quotientContext (rules s)) :
    ∃ c : (stage s (.succ i)).Code Γ,
      (stage s (.succ i)).decode c = (stage s i).carrier Γ :=
  ⟨(stage s i).next (stage s (.succ i)) (.sort i) Γ,
    (stage s i).next_decode (stage s (.succ i)) (.sort i) Γ⟩

theorem no_self_code (i : LevelExpr ℕ) (Γ : quotientContext (rules s)) :
    ¬ ∃ c : (stage s i).Code Γ, (stage s i).decode c = (stage s i).carrier Γ := by
  rintro ⟨c,eq⟩
  exact (stage s i).no_self_code (conversion s) c eq

/-- All typed substitutions in the library act on this isomorphism,
including ones involving induction and based path elimination. -/
noncomputable def comparison (i : LevelExpr ℕ) :
    (stage s i).codes ≅ (stage s i).smallTypes :=
  (stage s i).comparison (conversion s)

inductive Admitted (s : Library l) {count : ℕ} {S : TemplateSignature count} :
    {n : ℕ} → Tower.Ctx n → Code S n → LevelExpr ℕ → Prop where
  | template {n : ℕ} {Γ : Tower.Ctx n} {key : Fin count}
      {σ : Sub Tower.Head (S key).arity n} :
      CtxFormed (rules s) (S key).context →
      Typed (rules s) (S key).context (S key).body (sortTm (S key).level) →
      SubstMor (rules s) (S key).context Γ σ →
      Admitted s Γ (.template key σ) (S key).level
  | ground {n : ℕ} {Γ : Tower.Ctx n} : Admitted s Γ .ground Tower.zero
  | univ {n : ℕ} {Γ : Tower.Ctx n} (i : LevelExpr ℕ) : Admitted s Γ (.univ i) (.succ i)
  | pi {n : ℕ} {Γ : Tower.Ctx n} {a : Code S n} {b : Code S (n+1)} {i j : LevelExpr ℕ} :
      Admitted s Γ a i → Admitted s (.snoc Γ (decode a)) b j →
      Admitted s Γ (.pi a b) (.max i j)
  | sigma {n : ℕ} {Γ : Tower.Ctx n} {a : Code S n} {b : Code S (n+1)} {i j : LevelExpr ℕ} :
      Admitted s Γ a i → Admitted s (.snoc Γ (decode a)) b j →
      Admitted s Γ (.sigma a b) (.max i j)
  | id {n : ℕ} {Γ : Tower.Ctx n} {a : Code S n} {x y : Tower.Tm n} {i : LevelExpr ℕ} :
      Admitted s Γ a i → Typed (rules s) Γ x (decode a) → Typed (rules s) Γ y (decode a) →
      Admitted s Γ (.id a x y) i
  | lift {n : ℕ} {Γ : Tower.Ctx n} {a : Code S n} {i j : LevelExpr ℕ} :
      Admitted s Γ a i → Tower.Cumulative (.sort i) (.sort j) →
      Admitted s Γ (.lift i j a) j

variable {s} {count : ℕ} {S : TemplateSignature count}
    {i j : LevelExpr ℕ} {n m : ℕ} {Γ : Tower.Ctx n} {a : Code S n}

theorem Admitted.typed (h : Admitted s Γ a i) :
    Typed (rules s) Γ (decode a) (sortTm i) := by
  induction h with
  | template _ body args => exact body.substitute args
  | ground => exact .headType .legacyGround
  | univ i => exact .headType (.sort i)
  | pi _ _ dom body => exact .piForm dom (.sort _) body (.sort _) (.sorts _ _)
  | sigma _ _ dom body => exact .sigmaForm dom (.sort _) body (.sort _) (.sorts _ _)
  | id _ x y carrier => exact .idForm carrier (.sort _) x y
  | lift _ le lower => exact .cumul lower le

theorem Admitted.substitute (h : Admitted s Γ a i) {Δ : Tower.Ctx m}
    {σ : Sub Tower.Head n m} (typed : SubstMor (rules s) Γ Δ σ) :
    Admitted s Δ (a.subst σ) i := by
  induction h generalizing m with
  | template wf body args => exact .template wf body (SubstMor.compose typed args)
  | ground => exact .ground
  | univ i => exact .univ i
  | pi _ _ dom body =>
    apply Admitted.pi (dom typed)
    simpa only [Code.subst,decode_subst] using body (typed.lift (decode _))
  | sigma _ _ dom body =>
    apply Admitted.sigma (dom typed)
    simpa only [Code.subst,decode_subst] using body (typed.lift (decode _))
  | id _ x y ih =>
    exact .id (ih typed) (by rw [decode_subst]; exact x.substitute typed)
      (by rw [decode_subst]; exact y.substitute typed)
  | lift _ le ih => exact .lift (ih typed) le

variable {γ δ : Context (rules s)} {c d : Code S γ.arity}

def term (h : Admitted s γ.raw c i) : Term γ ((stage s i).sort γ) :=
  ⟨decode c,h.typed⟩

noncomputable def interpret (h : Admitted s γ.raw c i) :=
  NativePresheaf.nativeSection (setting s).levels (term h)

theorem section_iff (left : Admitted s γ.raw c i) (right : Admitted s γ.raw d i) :
    interpret left = interpret right ↔ TypeEq (rules s) γ.raw (decode c) (decode d) := by
  refine (NativePresheaf.section_eq_iff (setting s).levels (term left) (term right)).trans ?_
  constructor
  · intro eq
    exact ⟨_,(stage s i).low,eq⟩
  · intro eq
    have test := TypeEq.algorithm (S := setting s) (NumbersWithFamilies.complete s) eq γ.formed
    exact Algorithm.sound (S := setting s) (NumbersWithFamilies.facts s)
      (NumbersWithFamilies.roots s) (NumbersWithFamilies.heads s)
      (NumbersWithFamilies.algebra s) test γ.formed (stage s i).low left.typed right.typed

theorem interpret_substitution (h : Admitted s γ.raw c i) (f : δ ⟶ γ) :
    interpret (h.substitute f.typed) =
      CwfYoneda.substituteSection (QuotientCwf.cwf (setting s).levels) (QuotientCwf.project f)
        (interpret h) := by
  have e : term (h.substitute f.typed) = (term h).reindex f := Term.ext (decode_subst _ _)
  exact (congrArg (NativePresheaf.nativeSection (setting s).levels) e).trans
    (NativePresheaf.section_reindex (setting s).levels (term h) f)

/-- A semantic section gives a term at this universe. Its type is
checked again by the substitution into the one-variable template. -/
def quoteType (x : Term γ ((stage s i).sort γ)) :
    Code (Presheaf.parameter i) γ.arity :=
  .template 0 (fun _ => x.code)

theorem quoteType_admitted (x : Term γ ((stage s i).sort γ)) :
    Admitted s γ.raw (quoteType x) i := by
  refine Admitted.template (S := Presheaf.parameter i) (key := 0)
    (σ := fun _ => x.code) ?_ ?_ ?_
  · exact .snoc .nil ⟨_,.sort (.succ i),.headType (.sort i)⟩
  · exact .var (0 : Fin 1)
  · intro j
    change Fin 1 at j
    have eq : j = 0 := Subsingleton.elim ..
    subst j
    exact x.typed

/-- This covers arbitrary sections of the represented universe, not
just those initially supplied by a code. -/
theorem all_sections (i : LevelExpr ℕ)
    (z : (NativePresheaf.family (setting s).levels
      (QType.mk (setting s).levels ((stage s i).sort γ))).sections) :
    ∃ c : Code (Presheaf.parameter i) γ.arity,
      ∃ h : Admitted s γ.raw c i, interpret h = z := by
  obtain ⟨x,hx⟩ := NativePresheaf.section_has_typed_representative
    (setting s).levels ((stage s i).sort γ) z
  exact ⟨quoteType x,quoteType_admitted x,hx⟩

/-- Contraction in the current library preserves all future readouts
of a type. Equality of the raw codes is a separate question. -/
theorem computation (left : Admitted s γ.raw c i) (right : Admitted s γ.raw d i)
    (steps : Reduces (rules s) (decode c) (decode d)) :
    interpret left = interpret right :=
  (section_iff left right).mpr ⟨_,.sort i,
    (Reduces.preserve (S := setting s) (NumbersWithFamilies.facts s)
      (NumbersWithFamilies.roots s) (NumbersWithFamilies.heads s)
      γ.formed steps left.typed).2⟩

/-- Distinct lift syntax can name the same section at the same
universe, and this distinction persists at every substitution. -/
theorem lift_control (S : TemplateSignature count) (γ : Context (rules s)) :
    ∃ c d : Code S γ.arity, ∃ hc : Admitted s γ.raw c Tower.zero,
      ∃ hd : Admitted s γ.raw d Tower.zero, interpret hc = interpret hd ∧
        ∀ {δ : Context (rules s)} (f : δ ⟶ γ), c.subst f.substitution ≠ d.subst f.substitution := by
  refine ⟨.ground,.lift Tower.zero Tower.zero .ground,.ground,.lift .ground (fun _ => le_rfl),
    ?_,?_⟩
  · apply (section_iff _ _).mpr
    exact ⟨_,.sort Tower.zero,.refl (.headType .legacyGround)⟩
  · intro δ f eq
    contradiction

/-- Equalizing the outer universe does not equate different sorts. -/
theorem different_sorts (γ : Context (rules s)) (S : TemplateSignature count) (i : ℕ) :
    ∃ c d : Code S γ.arity, ∃ hc : Admitted s γ.raw c (.const (i+2)),
      ∃ hd : Admitted s γ.raw d (.const (i+2)), interpret hc ≠ interpret hd := by
  let c : Code S γ.arity := .lift (.succ (.const i)) (.const (i+2)) (.univ (.const i))
  let d : Code S γ.arity := .lift (.succ (.const (i+1))) (.const (i+2)) (.univ (.const (i+1)))
  have hc : Admitted s γ.raw c (.const (i+2)) :=
    .lift (.univ _) (fun _ => Nat.le_succ (i+1))
  have hd : Admitted s γ.raw d (.const (i+2)) :=
    .lift (.univ _) (fun _ => le_rfl)
  refine ⟨c,d,hc,hd,fun eq => ?_⟩
  have same := (section_iff hc hd).mp eq
  have clash := TypeEq.head_injective (NumbersWithFamilies.facts s)
    (h := .sort (.const i)) (h' := .sort (.const (i+1))) same γ.formed
  have impossible : i = i+1 := (HeadSame.level (setting s).levels clash).2
  exact Nat.ne_of_lt (Nat.lt_succ_self i) impossible

theorem equivalent_substitutions (h : Admitted s Γ a i)
    {σ τ : Sub Tower.Head n γ.arity}
    (first : SubstMor (rules s) Γ γ.raw σ)
    (second : SubstMor (rules s) Γ γ.raw τ)
    (same : SubstEq (rules s) Γ γ.raw σ τ) :
    interpret (h.substitute first) = interpret (h.substitute second) := by
  apply (section_iff _ _).mpr
  rw [decode_subst,decode_subst]
  exact ⟨_,.sort i,h.typed.functional same⟩

/-- Substitution by an ascribed argument preserves the represented
family even under further dependent binders. The annotation still has
to check. This applies equally to terms that cannot synthesize a type
on their own. -/
theorem ascribed_argument {A x : ATm Tower.Head γ.arity} {u : Tower.Head}
    {body : Code S (γ.arity + 1)}
    (family : Admitted s (.snoc γ.raw A.erase) body i)
    (hu : (rules s).isUniverse u) (domain : ATyped (rules s) γ.raw A (.head u))
    (arg : ATyped (rules s) γ.raw x A.erase) :
    interpret (family.substitute
      (SubstMor.single (ATm.ascribe_typed (setting s) hu domain arg).erase)) =
      interpret (family.substitute (SubstMor.single arg.erase)) := by
  have ascribed := (ATm.ascribe_typed (setting s) hu domain arg).erase
  have eq : Equal (rules s) γ.raw (A.ascribe x).erase x.erase A.erase :=
    (Reduces.preserve (S := setting s) (NumbersWithFamilies.facts s)
      (NumbersWithFamilies.roots s) (NumbersWithFamilies.heads s) γ.formed
      (.single (.betaPi (.var 0) x.erase)) ascribed).2
  exact equivalent_substitutions (γ := γ) family (SubstMor.single ascribed)
    (SubstMor.single arg.erase)
    (SubstEq.cons (SubstEq.reflexive (SubstMor.identity γ.raw)) A.erase
      (by rw [subst_ids]; exact ascribed) (by rw [subst_ids]; exact eq))

/-- A question about equality of presheaf sections can be answered
at the original universe, using the conversion algorithm. -/
theorem compare_iff (left : Admitted s γ.raw c i) (right : Admitted s γ.raw d i) :
    Algorithm (rules s) (.types γ.raw (decode c) (decode d)) ↔
      interpret left = interpret right := by
  refine (algorithm_iff_typeEq (S := setting s) (NumbersWithFamilies.facts s)
    (NumbersWithFamilies.roots s) (NumbersWithFamilies.heads s) (NumbersWithFamilies.algebra s)
    (NumbersWithFamilies.complete s) γ.formed (.sort i) left.typed right.typed).trans ?_
  exact (NativePresheaf.section_eq_iff (setting s).levels (term left) (term right)).symm

namespace Classification

open Opposite Mettapedia.TypeTheory.HofmannStreicherUniverse

section Literal

variable {X Y : Presheaf.World}

/-- The two independently classified literal presentations give
isomorphic Hofmann–Streicher codes on the whole slice. -/
noncomputable def decoded (x : Presheaf.CodeAt S i X) :
    codeAt (Presheaf.codeOf S i) (X := op X) x ≅
      codeAt (Presheaf.typeOf i) (X := op X) (Presheaf.read x) :=
  classifiedIso (Presheaf.comparison S i) (X := op X) x

noncomputable def lifted (x : Presheaf.CodeAt S i X)
    (le : Tower.Cumulative (.sort i) (.sort j)) :
    codeAt (Presheaf.codeOf S i) (X := op X) x ≅
      codeAt (Presheaf.codeOf S j) (X := op X) ((Presheaf.raiseCode S le).app (op X) x) :=
  classifiedIso (Presheaf.cumulative S le) (X := op X) x

theorem literal_reindex (x : Presheaf.CodeAt S i X) (f : Y ⟶ X) :
    restrict f.op (codeAt (Presheaf.codeOf S i) (X := op X) x) =
      codeAt (Presheaf.codeOf S i) (X := op Y) (Presheaf.restrictCode f x) :=
  code_restrict (Presheaf.codeOf S i) x f.op

end Literal

variable {X Y : quotientContext (rules s)}

/-- In the typed reading, classify the projection of all admitted
term classes onto their actual type classes. -/
noncomputable def semantic (x : (stage s i).Code X) :
    HofmannStreicherUniverse.Code (op X) :=
  codeAt (typeProjection (setting s).levels) (X := op X) ((stage s i).decode x)

theorem semantic_reindex (x : (stage s i).Code X) (σ : Y ⟶ X) :
    restrict σ.op (semantic x) = semantic ((stage s i).restrict σ x) := by
  have eq := ((stage s i).decode_restrict σ x).trans
    (QuotientCwf.tySub_presheaf ((stage s i).decode x) σ)
  exact (code_restrict (typeProjection (setting s).levels) ((stage s i).decode x) σ.op).trans
    (congrArg (fun A => codeAt (typeProjection (setting s).levels) (X := op Y) A) eq.symm)

theorem semantic_raise (x : (stage s i).Code X)
    (le : Tower.Cumulative (.sort i) (.sort j)) :
    semantic ((stage s i).raise (stage s j) le x) = semantic x :=
  congrArg (fun A => codeAt (typeProjection (setting s).levels) (X := op X) A)
    ((stage s i).raise_decode (stage s j) le x)

/-- Every generalized element of the classified code is exactly
a typed term at the substituted type, including over a nonidentity
arrow between quotient contexts. -/
noncomputable def typedFibre (x : (stage s i).Code X) (σ : Y ⟶ X) :
    (semantic x).obj ((change σ.op).obj (here (op Y))) ≃
      QuotientCwf.Tm (setting s).levels Y (QuotientCwf.tySub ((stage s i).decode x) σ) :=
  (fibre (typeProjection (setting s).levels) ((stage s i).decode x) σ.op).trans
    (Equiv.cast (congrArg (QuotientCwf.Tm (setting s).levels Y)
      (QuotientCwf.tySub_presheaf ((stage s i).decode x) σ).symm))

/-- The same element can be recovered as an arrow of the independent
Yoneda display. Both directions retain the whole evidential fibre. -/
noncomputable def yonedaFibre (x : (stage s i).Code X) (σ : Y ⟶ X) :
    let C := QuotientCwf.cwf (setting s).levels
    (semantic x).obj ((change σ.op).obj (here (op Y))) ≃
      (CwfYoneda.family C (Γ := X) ((stage s i).decode x)).obj
        ((CwfYoneda.contextFace C X).elementsMk (op (CwfYoneda.context C Y)) σ) :=
  (typedFibre x σ).trans (CwfYoneda.termFibreEquiv (QuotientCwf.cwf (setting s).levels)
    ((stage s i).decode x) σ)

/-- Use the very term whose Yoneda section interprets the code to
obtain its name in the classified universe. -/
def internal (h : Admitted s γ.raw c i) :
    (stage s i).Code (NativePresheaf.context γ) :=
  (stage s i).pack (term h)

theorem internal_decode (h : Admitted s γ.raw c i) :
    (stage s i).decode (internal h) =
      QType.mk (setting s).levels ((stage s i).underlying (term h)) :=
  (stage s i).decode_pack (term h)

theorem internal_reindex (h : Admitted s γ.raw c i) (f : δ ⟶ γ) :
    internal (h.substitute f.typed) = (stage s i).restrict (QuotientCwf.project f) (internal h) := by
  apply Subtype.ext
  exact congrArg (QTerm.mk (setting s).levels)
    (show term (h.substitute f.typed) = (term h).reindex f from Term.ext (decode_subst _ _))

theorem internal_lift (h : Admitted s γ.raw c i)
    (le : Tower.Cumulative (.sort i) (.sort j)) :
    internal (Admitted.lift h le) = (stage s i).raise (stage s j) le (internal h) := by
  apply (stage s j).one_to_one (conversion s)
  refine (internal_decode (Admitted.lift h le)).trans (Eq.trans ?_
    (((stage s i).raise_decode (stage s j) le (internal h)).trans (internal_decode h)).symm)
  exact (QType.mk_eq_iff (setting s).levels _ _).mpr ⟨_,.sort i,.refl h.typed⟩

noncomputable def meaning (h : Admitted s γ.raw c i) := semantic (internal h)

theorem meaning_reindex (h : Admitted s γ.raw c i) (f : δ ⟶ γ) :
    restrict (QuotientCwf.project f).op (meaning h) = meaning (h.substitute f.typed) :=
  (semantic_reindex (internal h) (QuotientCwf.project f)).trans
    (congrArg semantic (internal_reindex h f).symm)

theorem meaning_lift (h : Admitted s γ.raw c i)
    (le : Tower.Cumulative (.sort i) (.sort j)) :
    meaning (Admitted.lift h le) = meaning h :=
  (congrArg semantic (internal_lift h le)).trans (semantic_raise (internal h) le)

theorem same_meaning (left : Admitted s γ.raw c i) (right : Admitted s γ.raw d i)
    (same : interpret left = interpret right) : meaning left = meaning right := by
  have eq := (section_iff left right).mp same
  apply congrArg semantic
  apply (stage s i).one_to_one (conversion s)
  rw [internal_decode,internal_decode]
  exact (QType.mk_eq_iff (setting s).levels _ _).mpr eq

end Classification

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedTarskiTower
