module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.PageTerms

/-!
# What HOL Light proves, the page derives

By induction on a proof in HOL Light. The page has no inference for INST and INST_TYPE. The induction
covers them because it speaks about all sorts for the type variables and all page terms for the free
variables at once. The proof may use axioms, if the page derives their images.

A proof in HOL Light may mention variables that its conclusion does not. The page writes such variables in
the context of the sequent, and its inference NONEMPTY removes them (`image_without`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open GuardedPremises (Query Facts)
open FamilyFormation (below)

variable {E : Extension} [Names E] {B : Frame (Constructor.signature (Terms E) AtomicTy)} {Γ : List (Srt E)}
  (α : AtomicTy → Srt E)

/-! ## Equations -/

theorem term_equality {ν : Valuation B Γ} {ty : Kind} {a : Srt E} (sort : srt α ty = a) {l r : DBTerm}
    {l' r' : T B Γ a} (hl : term α ν l = ⟨a, l'⟩) (hr : term α ν r = ⟨a, r'⟩) :
    term α ν (equalityDB ty l r) = ⟨bool, Comb (Comb (Equal a) l') r'⟩ := by
  subst sort
  have head : ν.const .equality (srt α (.equality ty)) = ⟨_, Equal (srt α ty)⟩ := by
    rw [srt_equality]
    exact ν.equality _
  rw [equalityDB, term, term, term, hl, hr, head, Any.app_mk, Any.app_mk]

theorem fitted {ν : Valuation B Γ} {t : DBTerm} {ty : Kind} (typed : t.inferType [] = some ty)
    (fits : ∀ x ∈ atoms t, ν.Fits α x) {a : Srt E} (sort : srt α ty = a) :
    ∃ t' : T B Γ a, term α ν t = ⟨a, t'⟩ := by
  have given := (term_sort α typed fits (fun _ _ look => by simp at look)).trans sort
  generalize term α ν t = u at given ⊢
  obtain ⟨_, u⟩ := u
  obtain rfl : _ = a := given
  exact ⟨u, rfl⟩

omit [Names E] in
theorem same_proposition {p q : T B Γ bool} (h : (⟨bool, p⟩ : Any B Γ) = ⟨bool, q⟩) : p = q :=
  eq_of_heq (Sigma.mk.inj h).2

/-! ## Below a binder -/

/-- The valuation under an abstraction, where the free variable `v` has become the bound one. -/
noncomputable def Valuation.binding (ν : Valuation B Γ) (v : SourceVar) : Valuation B (srt α v.ty :: Γ) :=
  (ν.under (srt α v.ty)).setFree v ⟨_, .var .zero⟩

theorem binding_other (ν : Valuation B Γ) (v : SourceVar) {x : Atom} (h : x ≠ .inr v) :
    (ν.binding α v).atom α x = (ν.atom α x).weaken _ := by
  cases x with
  | inl x => rfl
  | inr w =>
      have h : v ≠ w := fun e => h (congrArg Sum.inr e.symm)
      simp [Valuation.binding, Valuation.setFree, Valuation.atom, Valuation.under, h]

theorem binding_fits {ν : Valuation B Γ} (v : SourceVar) {x : Atom} (fits : ν.Fits α x) :
    (ν.binding α v).Fits α x := by
  by_cases h : x = .inr v
  · subst h
    simp [Valuation.Fits, Valuation.binding, Valuation.setFree, Valuation.atom, Atom.ty]
  · rw [Valuation.Fits, binding_other α ν v h]
    exact fits

theorem term_binding (ν : Valuation B Γ) {v : SourceVar} {t : DBTerm} (closed : t.LooseBelow 0)
    (absent : ¬ DBTerm.FreeOccurrence v t) : term α (ν.binding α v) t = (term α ν t).weaken _ := by
  rw [← term_under α ν _ closed]
  refine term_congr α closed (fun x mem => ?_) fun n lt => absurd lt (Nat.not_lt_zero n)
  have h : x ≠ .inr v := by
    rintro rfl
    exact absent (free_mem_atoms mem)
  rw [binding_other α ν v h]
  cases x <;> rfl

omit [Names E] in
theorem theorem_below {a : Srt E} {hs : Facts (Judged E) B Γ} {p : T B Γ bool} (mem : «theorem» p ∈ hs) :
    «theorem» (weaken (S := ParametricSource.ParameterTerms (Terms E) B) (t := a) p) ∈ below a hs := by
  refine List.mem_map.mpr ⟨_, mem, ?_⟩
  kernel_rfl

/-! ## Each inference of HOL Light -/

variable [DecidableEq AtomicTy] (C : GuardedPremises.Interpretation B)

/-- The page derives the image of a theorem of HOL Light, for all sorts of the type variables and under
every valuation with terms of the right sorts for finitely many names. -/
def Derivable (out : Theorem) : Prop :=
  ∃ F : List Atom, ∀ (α : AtomicTy → Srt E) {Γ : List (Srt E)} (ν : Valuation B Γ) (hs : Facts (Judged E) B Γ),
    Own α → (∀ x ∈ F, ν.Fits α x) →
    (∀ h ∈ out.sequent.hyp, ∃ p, term α ν h.term = ⟨bool, p⟩ ∧ «theorem» p ∈ hs) →
      ∃ p, term α ν out.sequent.concl.term = ⟨bool, p⟩ ∧
        FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» p⟩

variable {C} {further : List (FamilyFormation.Reading (signature E))} (reads : E.Reads further)
include reads

/-- An equation of HOL Light whose image the page derives is an equation of the page. -/
theorem equation {ν : Valuation B Γ} {ty : Kind} {a : Srt E} (sort : srt α ty = a) {l r : DBTerm}
    {l' r' : T B Γ a} (hl : term α ν l = ⟨a, l'⟩) (hr : term α ν r = ⟨a, r'⟩) {hs : Facts (Judged E) B Γ}
    (h : ∃ p, term α ν (equalityDB ty l r) = ⟨bool, p⟩ ∧
      FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» p⟩) :
    FamilyFormation.Derives (signature E) B C ⟨Γ, hs, equal l' r'⟩ := by
  obtain ⟨p, image, derived⟩ := h
  rw [term_equality α sort hl hr] at image
  obtain rfl := same_proposition image
  exact (derives_closed reads).destEq hs _ _ derived

theorem proposition {ν : Valuation B Γ} {ty : Kind} {a : Srt E} (sort : srt α ty = a) {l r : DBTerm}
    {l' r' : T B Γ a} (hl : term α ν l = ⟨a, l'⟩) (hr : term α ν r = ⟨a, r'⟩) {hs : Facts (Judged E) B Γ}
    (h : FamilyFormation.Derives (signature E) B C ⟨Γ, hs, equal l' r'⟩) :
    ∃ p, term α ν (equalityDB ty l r) = ⟨bool, p⟩ ∧
      FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» p⟩ :=
  ⟨_, term_equality α sort hl hr, (derives_closed reads).mkEq hs _ _ h⟩

section
variable {out : Theorem} {axioms : Finset Sequent}

theorem derivable_assume {t : CanonicalTerm} (parts : HasParts out axioms {t} t) : Derivable C out := by
  refine ⟨[], fun α Γ ν hs _ _ given => ?_⟩
  rw [parts.2.1] at given
  rw [parts.2.2]
  obtain ⟨p, image, mem⟩ := given t (Finset.mem_singleton_self t)
  exact ⟨p, image, (derives_closed reads).hypothesis mem⟩

theorem derivable_refl {t equality : CanonicalTerm}
    (construction : CanonicalTerm.EqualityConstructionSemantics t t equality)
    (parts : HasParts out axioms ∅ equality) : Derivable C out := by
  refine ⟨atoms t.term, fun α Γ ν hs _ fits _ => ?_⟩
  rw [parts.2.2, construction.2]
  obtain ⟨t', ht⟩ := fitted α t.checked fits rfl
  exact proposition α reads rfl ht ht ((derives_closed reads).refl hs t')

omit [DecidableEq AtomicTy] [Names E] reads in
theorem typed_application {f x y : CanonicalTerm} (h : CanonicalTerm.ApplicationSemantics f x y) :
    f.ty = .function x.ty y.ty ∧ y.term = .app f.term x.term := by
  obtain ⟨_, c, dest, rfl, same⟩ := h
  have tyF : f.ty = .function x.ty c := Mettapedia.Languages.OpenTheory.Ty.eq_function_of_destFunction? dest
  have checked := y.checked
  rw [same] at checked
  have tyY : y.ty = c :=
    DBTerm.inferType_unique checked (DBTerm.inferType_app_of (tyF ▸ f.checked) x.checked)
  exact ⟨tyF.trans (by rw [tyY]), same⟩

theorem derivable_app {f x : Theorem} {fl fr al ar appl appr equality : CanonicalTerm}
    (hf : Derivable C f) (hx : Derivable C x)
    (viewF : CanonicalTerm.EqualityViewSemantics f.sequent.concl fl fr)
    (viewX : CanonicalTerm.EqualityViewSemantics x.sequent.concl al ar)
    (left : CanonicalTerm.ApplicationSemantics fl al appl)
    (right : CanonicalTerm.ApplicationSemantics fr ar appr)
    (construction : CanonicalTerm.EqualityConstructionSemantics appl appr equality)
    (parts : HasParts out axioms (f.sequent.hyp ∪ x.sequent.hyp) equality) : Derivable C out := by
  obtain ⟨F, hf⟩ := hf
  obtain ⟨G, hx⟩ := hx
  refine ⟨F ++ G ++ atoms fl.term ++ atoms fr.term ++ atoms al.term ++ atoms ar.term,
    fun α Γ ν hs own fits given => ?_⟩
  simp only [List.mem_append] at fits
  rw [parts.2.1] at given
  obtain ⟨tyL, termL⟩ := typed_application left
  obtain ⟨_, termR⟩ := typed_application right
  have sortF : srt α fl.ty = fn (srt α al.ty) (srt α appl.ty) := by rw [tyL, srt_function]
  obtain ⟨fl', hfl⟩ := fitted α fl.checked (fun x mem => fits x (by simp [mem])) sortF
  obtain ⟨fr', hfr⟩ := fitted α fr.checked (fun x mem => fits x (by simp [mem])) (viewF.1 ▸ sortF)
  obtain ⟨al', hal⟩ := fitted α al.checked (fun x mem => fits x (by simp [mem])) rfl
  obtain ⟨ar', har⟩ := fitted α ar.checked (fun x mem => fits x (by simp [mem]))
    (congrArg (srt α) viewX.1).symm
  have derivedF := hf α ν hs own (fun x mem => fits x (by simp [mem]))
    fun h mem => given h (Finset.mem_union_left _ mem)
  have derivedX := hx α ν hs own (fun x mem => fits x (by simp [mem]))
    fun h mem => given h (Finset.mem_union_right _ mem)
  rw [viewF.2] at derivedF
  rw [viewX.2] at derivedX
  rw [parts.2.2, construction.2, termL, termR]
  refine proposition α reads rfl (l' := Comb fl' al') (r' := Comb fr' ar') ?_ ?_
    ((derives_closed reads).mkComb hs _ _ _ _ (equation α reads sortF hfl hfr derivedF) (equation α reads rfl hal har derivedX))
  · rw [term, hfl, hal, Any.app_mk]
  · rw [term, hfr, har, Any.app_mk]

theorem derivable_deductAntisym {l r : Theorem} {equality : CanonicalTerm}
    (hl : Derivable C l) (hr : Derivable C r) (bool : l.sequent.concl.ty = .bool)
    (construction : CanonicalTerm.EqualityConstructionSemantics l.sequent.concl r.sequent.concl equality)
    (parts : HasParts out axioms
      ((l.sequent.hyp.erase r.sequent.concl) ∪ (r.sequent.hyp.erase l.sequent.concl)) equality) :
    Derivable C out := by
  obtain ⟨F, hl⟩ := hl
  obtain ⟨G, hr⟩ := hr
  refine ⟨F ++ G ++ atoms l.sequent.concl.term ++ atoms r.sequent.concl.term, fun α Γ ν hs own fits given => ?_⟩
  simp only [List.mem_append] at fits
  rw [parts.2.1] at given
  rw [parts.2.2, construction.2, bool]
  have boolR : r.sequent.concl.ty = .bool := construction.1.symm.trans bool
  obtain ⟨p, hp⟩ := fitted α l.sequent.concl.checked (fun x mem => fits x (by simp [mem]))
    (by rw [bool, srt_bool])
  obtain ⟨q, hq⟩ := fitted α r.sequent.concl.checked (fun x mem => fits x (by simp [mem]))
    (by rw [boolR, srt_bool])
  have left := hl α ν («theorem» q :: hs) own (fun x mem => fits x (by simp [mem])) fun h mem => by
    by_cases same : h = r.sequent.concl
    · exact ⟨q, same ▸ hq, List.mem_cons_self⟩
    · obtain ⟨u, image, mem⟩ := given h (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same, mem⟩))
      exact ⟨u, image, List.mem_cons_of_mem _ mem⟩
  have right := hr α ν («theorem» p :: hs) own (fun x mem => fits x (by simp [mem])) fun h mem => by
    by_cases same : h = l.sequent.concl
    · exact ⟨p, same ▸ hp, List.mem_cons_self⟩
    · obtain ⟨u, image, mem⟩ := given h (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨same, mem⟩))
      exact ⟨u, image, List.mem_cons_of_mem _ mem⟩
  obtain ⟨p', image, left⟩ := left
  obtain rfl := same_proposition (hp.symm.trans image)
  obtain ⟨q', image, right⟩ := right
  obtain rfl := same_proposition (hq.symm.trans image)
  exact proposition α reads (srt_bool α) hp hq ((derives_closed reads).deductAntisym hs p q left right)

theorem derivable_eqMp {e x : Theorem} {l r : CanonicalTerm} (he : Derivable C e) (hx : Derivable C x)
    (bool : l.ty = .bool) (view : CanonicalTerm.EqualityViewSemantics e.sequent.concl l r)
    (same : l = x.sequent.concl) (parts : HasParts out axioms (e.sequent.hyp ∪ x.sequent.hyp) r) :
    Derivable C out := by
  obtain ⟨F, he⟩ := he
  obtain ⟨G, hx⟩ := hx
  refine ⟨F ++ G ++ atoms l.term ++ atoms r.term, fun α Γ ν hs own fits given => ?_⟩
  simp only [List.mem_append] at fits
  rw [parts.2.1] at given
  rw [parts.2.2]
  have boolR : r.ty = .bool := view.1.symm.trans bool
  obtain ⟨p, hp⟩ := fitted α l.checked (fun x mem => fits x (by simp [mem])) (by rw [bool, srt_bool])
  obtain ⟨q, hq⟩ := fitted α r.checked (fun x mem => fits x (by simp [mem])) (by rw [boolR, srt_bool])
  have derivedE := he α ν hs own (fun x mem => fits x (by simp [mem]))
    fun h mem => given h (Finset.mem_union_left _ mem)
  obtain ⟨p', image, derivedX⟩ := hx α ν hs own (fun x mem => fits x (by simp [mem]))
    fun h mem => given h (Finset.mem_union_right _ mem)
  rw [view.2, bool] at derivedE
  rw [← same] at image
  obtain rfl := same_proposition (hp.symm.trans image)
  exact ⟨q, hq, (derives_closed reads).eqMp hs p q (equation α reads (srt_bool α) hp hq derivedE) derivedX⟩

theorem derivable_abs {v : SourceVar} {x : Theorem} {l r absL absR equality : CanonicalTerm}
    (hx : Derivable C x) (fresh : ¬ FreeInHypotheses v x.sequent.hyp)
    (view : CanonicalTerm.EqualityViewSemantics x.sequent.concl l r)
    (left : CanonicalTerm.AbstractionSemantics v l absL)
    (right : CanonicalTerm.AbstractionSemantics v r absR)
    (construction : CanonicalTerm.EqualityConstructionSemantics absL absR equality)
    (parts : HasParts out axioms x.sequent.hyp equality) : Derivable C out := by
  obtain ⟨F, hx⟩ := hx
  refine ⟨F ++ atoms l.term ++ atoms r.term, fun α Γ ν hs own fits given => ?_⟩
  simp only [List.mem_append] at fits
  rw [parts.2.1] at given
  have tyL : absL.ty = .function v.ty l.ty := by
    have checked := absL.checked
    rw [show absL.term = _ from left] at checked
    exact DBTerm.inferType_unique checked (l.abstractFree v).checked
  rw [parts.2.2, construction.2, show absL.term = _ from left, show absR.term = _ from right, tyL]
  obtain ⟨l', hl⟩ := fitted α l.checked
    (fun y mem => binding_fits α (ν := ν) v (fits y (by simp [mem]))) rfl
  obtain ⟨r', hr⟩ := fitted α r.checked
    (fun y mem => binding_fits α (ν := ν) v (fits y (by simp [mem]))) (congrArg (srt α) view.1).symm
  have derived := hx α (ν.binding α v) (below (srt α v.ty) hs) own
    (fun y mem => binding_fits α v (fits y (by simp [mem]))) fun h mem => by
      obtain ⟨p, image, member⟩ := given h mem
      refine ⟨_, ?_, theorem_below member⟩
      rw [term_binding α ν (DBTerm.looseBelow_of_inferType h.checked) fun occurs => fresh ⟨h, mem, occurs⟩,
        image]
      rfl
  rw [view.2] at derived
  refine proposition α reads (srt_function α v.ty l.ty) (l' := Abs l') (r' := Abs r') ?_ ?_
    ((derives_closed reads).abs hs _ _ (equation α reads rfl hl hr derived))
  · rw [term, term_close]
    exact congrArg (Any.abs _) hl
  · rw [term, term_close]
    exact congrArg (Any.abs _) hr

theorem derivable_beta {redex reduced equality : CanonicalTerm}
    (reduction : CanonicalTerm.BetaReductionSemantics redex reduced)
    (construction : CanonicalTerm.EqualityConstructionSemantics redex reduced equality)
    (parts : HasParts out axioms ∅ equality) : Derivable C out := by
  obtain ⟨ty, body, x, whole, result⟩ := reduction
  refine ⟨atoms body ++ atoms x.term, fun α Γ ν hs _ fits _ => ?_⟩
  simp only [List.mem_append] at fits
  rw [parts.2.2, construction.2, whole, result]
  have checked := redex.checked
  rw [whole] at checked
  obtain ⟨d, typedAbs, typedX⟩ := DBTerm.inferType_app_eq_some_iff.mp checked
  obtain ⟨c, typedBody, same⟩ := DBTerm.inferType_abs_eq_some_iff.mp typedAbs
  obtain ⟨rfl, tyC⟩ := Mettapedia.Languages.OpenTheory.Ty.function_inj same
  obtain ⟨x', hx⟩ := fitted α typedX (fun y mem => fits y (.inr mem)) rfl
  have sort : (term α (ν.under (srt α d)) body).1 = srt α redex.ty :=
    term_sort α (tyC ▸ typedBody) (fun y mem => by
      have h := fits y (.inl mem)
      cases y <;> exact h) fun n b look => by
        cases n with
        | zero =>
            obtain rfl : d = b := by simpa using look
            rfl
        | succ n => simp at look
  obtain ⟨t', ht⟩ : ∃ t' : T B (srt α d :: Γ) (srt α redex.ty), term α (ν.under (srt α d)) body = ⟨_, t'⟩ := by
    generalize term α (ν.under (srt α d)) body = u at sort ⊢
    obtain ⟨_, u⟩ := u
    obtain rfl : _ = srt α redex.ty := sort
    exact ⟨u, rfl⟩
  refine proposition α reads rfl (l' := Comb (Abs t') x')
    (r' := inst (S := ParametricSource.ParameterTerms (Terms E) B) t' x') ?_ ?_ ((derives_closed reads).beta hs t' x')
  · rw [term, term, ht, hx]
    exact Any.app_mk _ _
  · rw [term_instantiate α (DBTerm.looseBelow_of_inferType x.checked)]
    have unfolded := congrArg (Any.bind (extend (S := ParametricSource.ParameterTerms (Terms E) B) x')) ht
    rw [← term_bind] at unfolded
    refine (term_congr α (DBTerm.looseBelow_of_inferType typedBody) (fun y mem => ?_) fun n lt => ?_).trans unfolded
    · cases y with
      | inl y => exact (Any.weaken_extend x' _).symm
      | inr v => exact (Any.weaken_extend x' _).symm
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp lt
      exact (Valuation.setBound_same _ _ _).trans hx

omit reads in
theorem derivable_subst {S : TypeCorrectTermSubstitution} {x : Theorem} (hx : Derivable C x)
    (image : TheoremSubstitutionSemantics S x out) : Derivable C out := by
  obtain ⟨F, hx⟩ := hx
  let source : Atom → List Atom
    | .inl (c, ty) => [.inl (c, S.raw.types.apply ty)]
    | .inr v => atoms (S.raw.applyDB (.free v))
  refine ⟨F.flatMap source, fun α Γ ν hs own fits given => ?_⟩
  obtain ⟨p, term_eq, derived⟩ := hx (fun b => srt α (S.raw.types.apply b.1)) (ν.before α S.raw) hs
    (own.apply S.raw.types)
    (fun y mem => by
      have fits : ∀ z ∈ source y, ν.Fits α z := fun z inside => fits z (List.mem_flatMap.mpr ⟨y, mem, inside⟩)
      cases y with
      | inl y =>
          have h := fits (.inl (y.1, S.raw.types.apply y.2)) (List.mem_singleton_self _)
          have sort := srt_apply α S.raw.types y.2
          exact (congrArg (fun a => (ν.const y.1 a).1) sort).symm.trans (h.trans sort)
      | inr v =>
          have checked : (DBTerm.free v).inferType [] = some v.ty := by simp
          have h := term_sort α (TermSubst.inferType_applyDB S.typeCorrect checked) fits
            fun _ _ look => by simp at look
          exact h.trans (srt_apply α S.raw.types v.ty))
    fun h mem => by
      have after := (image.2.1 ⟨S.raw.applyDB h.term, _, TermSubst.inferType_applyDB S.typeCorrect h.checked⟩).mpr
        ⟨h, mem, rfl⟩
      obtain ⟨p, term_eq, member⟩ := given _ after
      exact ⟨p, (term_subst α S ν h.term).symm.trans term_eq, member⟩
  refine ⟨p, ?_, derived⟩
  rw [show out.sequent.concl.term = _ from image.2.2, term_subst]
  exact term_eq
end

/-- **HOL Light's inferences have images on the page**, if the axioms it is given have. -/
theorem derivable_of_derives {policy : AxiomPolicy}
    (axioms : ∀ out : Theorem, policy out.sequent → Derivable C out) {out : Theorem}
    (derived : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out) : Derivable C out := by
  induction derived with
  | node premises out rule subs ih =>
      obtain ⟨request, rfl, allowed, ⟨evidence⟩⟩ := rule
      cases evidence with
      | core evidence =>
          cases evidence with
          | «axiom» _ parts =>
              refine axioms out ?_
              rw [Sequent.ext parts.2.1 parts.2.2]
              exact allowed
          | «assume» _ parts => exact derivable_assume reads parts
          | refl _ construction parts => exact derivable_refl reads construction parts
          | app _ _ _ _ _ _ _ viewF viewX left right construction parts =>
              exact derivable_app reads (ih _ (by simp [PrimitiveRequest.premises]))
                (ih _ (by simp [PrimitiveRequest.premises])) viewF viewX left right construction parts
          | deductAntisym _ construction parts =>
              exact derivable_deductAntisym reads (ih _ (by simp [PrimitiveRequest.premises]))
                (ih _ (by simp [PrimitiveRequest.premises]))
                (derives_isBool (subs _ (by simp [PrimitiveRequest.premises]))).1 construction parts
          | eqMp _ _ view same parts =>
              exact derivable_eqMp reads (ih _ (by simp [PrimitiveRequest.premises]))
                (ih _ (by simp [PrimitiveRequest.premises]))
                (same ▸ (derives_isBool (subs _ (by simp [PrimitiveRequest.premises]))).1) view same parts
      | binding evidence =>
          cases evidence with
          | abs fresh _ _ _ _ _ view left right construction parts =>
              exact derivable_abs reads (ih _ (by simp [PrimitiveRequest.premises])) fresh view left right
                construction parts
          | betaConv _ _ reduction construction parts => exact derivable_beta reads reduction construction parts
      | subst image => exact derivable_subst (ih _ (by simp [PrimitiveRequest.premises])) image

/-! ## Extra variables are removed by NONEMPTY -/

omit [DecidableEq AtomicTy] reads in
/-- A name without a value of its sort can be given one: a new variable. -/
theorem Valuation.exists_fitting (ν : Valuation B Γ) (x : Atom) (h : ¬ ν.Fits α x) :
    ∃ ν' : Valuation B (srt α x.ty :: Γ), ν'.Fits α x ∧
      ∀ y, ν.Fits α y → ν'.atom α y = (ν.atom α y).weaken _ := by
  cases x with
  | inr v =>
      refine ⟨ν.binding α v, ?_, fun y fits => binding_other α ν v fun e => h (e ▸ fits)⟩
      simp [Valuation.Fits, Valuation.binding, Valuation.setFree, Valuation.atom, Atom.ty]
  | inl x =>
      obtain ⟨c, ty⟩ := x
      classical
      have apart : ∀ b, ¬ (c = .equality ∧ srt α ty = fn b (fn b bool)) := by
        rintro b ⟨rfl, sort⟩
        apply h
        change (ν.const .equality (srt α ty)).1 = srt α ty
        rw [sort, ν.equality]
      have other : ∀ k : Names.Known E, ¬ (c = Names.constant k ∧ srt α ty = Names.sort k) := by
        rintro k ⟨rfl, sort⟩
        apply h
        change (ν.const (Names.constant k) (srt α ty)).1 = srt α ty
        rw [sort, ν.known]
      let ν' : Valuation B (srt α ty :: Γ) :=
        { ν.under (srt α ty) with
          const := fun d b => if d = c ∧ b = srt α ty then ⟨srt α ty, .var .zero⟩ else (ν.const d b).weaken _
          equality := fun b => by
            rw [ite_eq_right fun e => apart b ⟨e.1.symm, e.2.symm⟩]
            exact (ν.under (srt α ty)).equality b
          known := fun k => by
            rw [ite_eq_right fun e => other k ⟨e.1.symm, e.2.symm⟩]
            exact (ν.under (srt α ty)).known k }
      refine ⟨ν', ?_, fun y fits => ?_⟩
      · change (if c = c ∧ srt α ty = srt α ty then (⟨srt α ty, .var .zero⟩ : Any B _) else _).1 = srt α ty
        rw [ite_eq_left ⟨rfl, rfl⟩]
      · cases y with
        | inr v => rfl
        | inl y =>
            obtain ⟨d, ty'⟩ := y
            refine ite_eq_right fun e => h ?_
            obtain ⟨rfl, same⟩ := e
            change (ν.const d (srt α ty)).1 = srt α ty
            rw [← same]
            exact fits

/-- The names of a sequent. -/
def Named (out : Theorem) (x : Atom) : Prop :=
  x ∈ atoms out.sequent.concl.term ∨ ∃ h ∈ out.sequent.hyp, x ∈ atoms h.term

omit [Names E] [DecidableEq AtomicTy] reads in
theorem weaken_proposition {a : Srt E} {t : Any B Γ} {p : T B (a :: Γ) bool} (h : t.weaken a = ⟨bool, p⟩) :
    ∃ q, t = ⟨bool, q⟩ ∧ p = weaken (S := ParametricSource.ParameterTerms (Terms E) B) q := by
  obtain ⟨s, t⟩ := t
  obtain rfl : s = bool := congrArg Sigma.fst h
  exact ⟨t, rfl, (same_proposition h).symm⟩

/-- The page derives the image of a sequent at a valuation. -/
def Image (C : GuardedPremises.Interpretation B) (out : Theorem) {Γ : List (Srt E)} (ν : Valuation B Γ) : Prop :=
  ∀ hs : Facts (Judged E) B Γ, (∀ h ∈ out.sequent.hyp, ∃ p, term α ν h.term = ⟨bool, p⟩ ∧ «theorem» p ∈ hs) →
    ∃ p, term α ν out.sequent.concl.term = ⟨bool, p⟩ ∧
      FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» p⟩

/-- A name that does not occur in a sequent needs no value. -/
theorem image_without {out : Theorem} {x : Atom} (known : Atom → Prop) (names : ∀ y, Named out y → known y)
    (image : ∀ {Γ : List (Srt E)} (ν : Valuation B Γ), ν.Fits α x → (∀ y, known y → ν.Fits α y) → Image α C out ν)
    {Γ : List (Srt E)} (ν : Valuation B Γ) (fits : ∀ y, known y → ν.Fits α y) : Image α C out ν := by
  by_cases h : ν.Fits α x
  · exact image ν h fits
  intro hs given
  obtain ⟨ν', fitting, weakened⟩ := ν.exists_fitting α x h
  have fits' : ∀ y, ν.Fits α y → ν'.Fits α y := fun y fits => by
    rw [Valuation.Fits, weakened y fits]
    exact fits
  have moved : ∀ t : CanonicalTerm, (∀ y ∈ atoms t.term, Named out y) →
      term α ν' t.term = (term α ν t.term).weaken _ := fun t inside => by
    have closed := DBTerm.looseBelow_of_inferType t.checked
    rw [← term_under α ν _ closed]
    refine term_congr α closed (fun y mem => ?_) fun n lt => absurd lt (Nat.not_lt_zero n)
    rw [weakened y (fits y (names y (inside y mem)))]
    cases y <;> rfl
  obtain ⟨p', concl, derived⟩ := image ν' fitting (fun y named => fits' y (fits y named))
    (below (srt α x.ty) hs) fun h mem => by
      obtain ⟨p, image, member⟩ := given h mem
      refine ⟨_, ?_, theorem_below member⟩
      rw [moved h fun y inside => .inr ⟨h, mem, inside⟩, image]
      rfl
  rw [moved out.sequent.concl fun y inside => .inl inside] at concl
  obtain ⟨p, original, rfl⟩ := weaken_proposition concl
  exact ⟨p, original, (derives_closed reads).nonempty hs _ p derived⟩

/-- **What HOL Light proves, the page derives**, at every valuation of the names that occur. -/
theorem image_of_proved {policy : AxiomPolicy} (axioms : ∀ out : Theorem, policy out.sequent → Derivable C out)
    {out : Theorem} (proved : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out) (own : Own α)
    {Γ : List (Srt E)} (ν : Valuation B Γ) (fits : ∀ x, Named out x → ν.Fits α x) : Image α C out ν := by
  obtain ⟨F, derivable⟩ := derivable_of_derives reads axioms proved
  suffices key : ∀ F : List Atom, (∀ {Γ : List (Srt E)} (ν : Valuation B Γ),
      (∀ x, x ∈ F ∨ Named out x → ν.Fits α x) → Image α C out ν) → ∀ {Γ : List (Srt E)} (ν : Valuation B Γ),
        (∀ x, Named out x → ν.Fits α x) → Image α C out ν from
    key F (fun ν fits hs given => derivable α ν hs own (fun x mem => fits x (.inl mem)) given) ν fits
  intro F
  induction F with
  | nil => exact fun image Γ ν fits => image ν fun x mem => fits x (mem.resolve_left List.not_mem_nil)
  | cons x F ih =>
      refine fun image => ih fun ν fits => image_without α reads (x := x) (fun y => y ∈ F ∨ Named out y)
        (fun _ => .inr) (fun ν fitting fits => image ν fun y mem => ?_) ν fits
      rcases mem with mem | mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact fitting
        · exact fits y (.inl mem)
      · exact fits y (.inr mem)

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
