module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Unfoldings
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Standard
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Sequents

/-!
# The page's connectives are HOL Light's, and HOL Light proves its axioms

Each operation of the page is read as the constant of HOL Light that it stands for, applied to its arguments. In
the other direction each constant has a closed page term, by its definition (`Names`). With these readings HOL
Light proves the nine definitions and the three axioms on the page (`definitions_hold`, `axioms_hold`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter SortExpr)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.ModelInterpretation (selectionConstant)
open GuardedPremises (Query Facts)

/-! ## The operations of the page, as terms of HOL Light -/

/-- The sort of individuals is HOL Light's type `ind`. -/
instance : Types standard where
  base | "Ind" => some SourceProfile.individualBase
       | _ => none

theorem kind_individuals : kind (E := standard) Page.Ind = individuals := by kernel_rfl

section
variable {W : Type} {later : W → W → Prop} {R : W → Srt standard → Meaning → Meaning → Prop} {w : W}
  (respected : Respected W later R)
include respected

theorem Respected.unary (c : Const) {p p' : Meaning} (hp : R w bool p p') :
    R w bool (fun n => .app (.const c (.function .bool .bool)) (p n))
      (fun n => .app (.const c (.function .bool .bool)) (p' n)) :=
  kernel! (respected.comb (respected.const w (fn bool bool) c) hp)

theorem Respected.binary (c : Const) {p p' q q' : Meaning} (hp : R w bool p p') (hq : R w bool q q') :
    R w bool (fun n => .app (.app (.const c (.function .bool (.function .bool .bool))) (p n)) (q n))
      (fun n => .app (.app (.const c (.function .bool (.function .bool .bool))) (p' n)) (q' n)) :=
  kernel! (respected.comb (respected.comb (respected.const w (fn bool (fn bool bool)) c) hp) hq)

theorem Respected.quantifier (c : Const) (a : Srt standard) {p p' : List Meaning → Meaning}
    (h : ∀ w' vs vs', later w w' → Values R w' [a] vs vs' → R w' bool (p vs) (p' vs')) :
    R w bool (fun n => .app (.const c (.function (.function (kind a) .bool) .bool)) (.abs (kind a) (p [level n] (n + 1))))
      (fun n => .app (.const c (.function (.function (kind a) .bool) .bool)) (.abs (kind a) (p' [level n] (n + 1)))) :=
  kernel! (respected.comb (respected.const w (fn (fn a bool) bool) c)
    (respected.abs (a := a) (b := bool) (t := fun v => p [v]) (t' := fun v => p' [v])
      fun w' v v' le r => h w' [v] [v'] le ⟨r, trivial⟩))
end

/-- The connectives, the quantifiers and the choice operator are HOL Light's constants, applied. -/
def connective : (i : Fin standard.operations.length) → (Parameter (standard.operations.get i).names → Srt standard) →
    List (List Meaning → Meaning) → Meaning
  | ⟨0, _⟩, τ, [s, t] => fun n => equalityDB (kind (τ A₁)) (s [] n) (t [] n)
  | ⟨1, _⟩, _, _ => fun _ => truthDB
  | ⟨2, _⟩, _, [p, q] => fun n => andDB (p [] n) (q [] n)
  | ⟨3, _⟩, _, [p, q] => fun n => impDB (p [] n) (q [] n)
  | ⟨4, _⟩, τ, [p] => fun n => forallDB (kind (τ A₁)) (p [level n] (n + 1))
  | ⟨5, _⟩, τ, [p] => fun n => existsDB (kind (τ A₁)) (p [level n] (n + 1))
  | ⟨6, _⟩, _, [p, q] => fun n => orDB (p [] n) (q [] n)
  | ⟨7, _⟩, _, _ => fun _ => falsityDB
  | ⟨8, _⟩, _, [p] => fun n => notDB (p [] n)
  | ⟨9, _⟩, τ, _ => fun _ => .const selectionConstant (.function (.function (kind (τ A₁)) .bool) (kind (τ A₁)))
  | _, _, _ => blank .bool

instance : Operations standard where
  former := connective
  respects {W later R} respected refl {w} := fun
    | ⟨0, _⟩, τ, ms, ms', related => by
        obtain ⟨s, t, s', t', rfl, rfl, hs, ht⟩ := Arguments.two (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := []) (b := τ A₁) (cs := []) (c := τ A₁) (kernel! related)
        exact kernel! (respected.comb (respected.comb (respected.const w (fn (τ A₁) (fn (τ A₁) bool)) Const.equality)
          (hs w [] [] (refl w) trivial)) (ht w [] [] (refl w) trivial))
    | ⟨1, _⟩, _, _, _, _ => kernel! (respected.const w bool (Defined.truth (K := Unit)).constant)
    | ⟨2, _⟩, _, ms, ms', related => by
        obtain ⟨p, q, p', q', rfl, rfl, hp, hq⟩ := Arguments.two (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := []) (b := bool) (cs := []) (c := bool) (kernel! related)
        exact kernel! (respected.binary (Defined.conjunction (K := Unit)).constant (hp w [] [] (refl w) trivial)
          (hq w [] [] (refl w) trivial))
    | ⟨3, _⟩, _, ms, ms', related => by
        obtain ⟨p, q, p', q', rfl, rfl, hp, hq⟩ := Arguments.two (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := []) (b := bool) (cs := []) (c := bool) (kernel! related)
        exact kernel! (respected.binary (Defined.implication (K := Unit)).constant (hp w [] [] (refl w) trivial)
          (hq w [] [] (refl w) trivial))
    | ⟨4, _⟩, τ, ms, ms', related => by
        obtain ⟨p, p', rfl, rfl, hp⟩ := Arguments.one (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := [τ A₁]) (b := bool) (kernel! related)
        exact kernel! (respected.quantifier (Defined.universal ()).constant (τ A₁) hp)
    | ⟨5, _⟩, τ, ms, ms', related => by
        obtain ⟨p, p', rfl, rfl, hp⟩ := Arguments.one (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := [τ A₁]) (b := bool) (kernel! related)
        exact kernel! (respected.quantifier (Defined.existential ()).constant (τ A₁) hp)
    | ⟨6, _⟩, _, ms, ms', related => by
        obtain ⟨p, q, p', q', rfl, rfl, hp, hq⟩ := Arguments.two (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := []) (b := bool) (cs := []) (c := bool) (kernel! related)
        exact kernel! (respected.binary (Defined.disjunction (K := Unit)).constant (hp w [] [] (refl w) trivial)
          (hq w [] [] (refl w) trivial))
    | ⟨7, _⟩, _, _, _, _ => kernel! (respected.const w bool (Defined.falsity (K := Unit)).constant)
    | ⟨8, _⟩, _, ms, ms', related => by
        obtain ⟨p, p', rfl, rfl, hp⟩ := Arguments.one (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := []) (b := bool) (kernel! related)
        exact kernel! (respected.unary (Defined.negation (K := Unit)).constant (hp w [] [] (refl w) trivial))
    | ⟨9, _⟩, τ, _, _, _ => kernel! (respected.const w (fn (fn (τ A₁) bool) (τ A₁)) selectionConstant)
    | ⟨n + 10, inside⟩, _, _, _, _ => absurd (show n + 10 < 10 from inside) (by omega)

/-! ## Closed terms -/

section
variable {E : Extension} [Operations E] {B : Frame (Constructor.signature (Terms E) AtomicTy)} (nm : B.Names → Const)

/-- Equal, when the first is read below `n` further binders. -/
def Shifted (n w : Nat) (_ : Srt E) (m m' : Meaning) : Prop := ∀ k, m (n + (w + k)) = m' (w + k)

theorem shifted_respected (n : Nat) : Respected Nat (· ≤ ·) (Shifted (E := E) n) where
  mono {w w' _ _ _} le h k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_assoc w d k]
    exact h (d + k)
  const _ _ _ _ := rfl
  comb hf hx k := congrArg₂ DBTerm.app (hf k) (hx k)
  abs {w a _ _ _} h k := congrArg (DBTerm.abs (kind a)) (h (w + k) (level (n + (w + k))) (level (w + k))
    (Nat.le_add_right w k) (fun j => congrArg DBTerm.bound (by omega)) 1)

/-- A term without variables is the same kernel term below any number of binders. -/
theorem read_closed {a : Srt E} (ρ : Env []) (t : T B [] a) (n : Nat) : read nm ρ t n = read nm ρ t 0 :=
  read_related (shifted_respected n) Nat.le_refl Nat.le_trans (w := 0) (ρ := ρ) (ρ' := ρ) (fun _ x => nomatch x) t 0
end

/-! ## The constants of HOL Light, as terms of the page -/

/-- The sort of a constant that HOL Light defines. -/
def Defined.sort : Defined (Srt standard) → Srt standard
  | truth => bool | falsity => bool | negation => fn bool bool
  | conjunction => fn bool (fn bool bool) | implication => fn bool (fn bool bool) | disjunction => fn bool (fn bool bool)
  | universal a => fn (fn a bool) bool | existential a => fn (fn a bool) bool
  | oneOne a b => fn (fn a b) bool | onto a b => fn (fn a b) bool

theorem Defined.kind_sort (c : Defined (Srt standard)) : kind c.sort = (c.map kind).type := by
  cases c <;> kernel_rfl

section
variable {B : Frame (Constructor.signature (Terms standard) AtomicTy)} {Γ Δ : List (Srt standard)}

/-- The page term of a defined constant is its definition. -/
def Defined.term : (c : Defined (Srt standard)) → T B Γ c.sort
  | truth => Page.unfoldTruth | falsity => Page.unfoldFalse | negation => Page.notBody
  | conjunction => Page.andBody | implication => Page.impBody | disjunction => Page.orBody
  | universal a => Page.forallBody a | existential a => Page.existsBody a
  | oneOne a b => Page.oneOneBody a b | onto a b => Page.ontoBody a b

theorem Defined.term_bind (c : Defined (Srt standard)) (σ : Sub (ParametricSource.ParameterTerms (Terms standard) B) Γ Δ) :
    bind σ (c.term (B := B)) = c.term := by cases c <;> kernel_rfl

theorem Defined.read_closed (nm : B.Names → Const) (ρ : Env []) (c : Defined (Srt standard)) :
    read nm ρ (c.term (B := B)) 0 = (c.map kind).body := by cases c <;> kernel_rfl

/-- **The page's definitions, read in HOL Light, are HOL Light's definitions.** -/
theorem Defined.read_term (nm : B.Names → Const) (ρ : Env Γ) (n : Nat) (c : Defined (Srt standard)) :
    read nm ρ (c.term (B := B)) n = (c.map kind).body := by
  have closed : rename (S := ParametricSource.ParameterTerms (Terms standard) B) (Γ := []) (Δ := Γ) (fun _ x => nomatch x)
      (c.term (B := B)) = c.term := by cases c <;> kernel_rfl
  rw [← closed, read_rename, HOLLogicSource.read_closed]
  exact c.read_closed nm _
end

theorem Defined.determined {c d : Defined (Srt standard)} (names : c.constant = d.constant) (sorts : c.sort = d.sort) :
    c = d := by
  have names : c.name = d.name := by injection names
  cases c <;> cases d <;> first
    | rfl
    | (obtain ⟨same, _⟩ := fn_injective (show fn (fn _ _) bool = fn (fn _ _) bool from sorts)
       obtain ⟨rfl, _⟩ := fn_injective same
       rfl)
    | (obtain ⟨same, _⟩ := fn_injective (show fn (fn _ _) bool = fn (fn _ _) bool from sorts)
       obtain ⟨rfl, rfl⟩ := fn_injective same
       rfl)
    | exact absurd names (by simp [Defined.name, Name.global])

open Classical in
noncomputable instance : Names standard where
  own x := if x = SourceProfile.individualBase then some Page.Ind else none
  own_kind {x a} same := by
    split at same
    · rename_i h
      obtain rfl := Option.some.inj same
      rw [h, kind_individuals]
      rfl
    · cases same
  own_fixed {x a} same S := by
    split at same
    · rename_i h
      rw [h]
      exact types_individuals S
    · cases same
  Known := Defined (Srt standard) ⊕ Srt standard
  constant := Sum.elim Defined.constant fun _ => selectionConstant
  sort := Sum.elim Defined.sort fun a => fn (fn a bool) a
  value | .inl c => c.term
        | .inr a => Page.Select a
  value_bind := by
    rintro (c | a) B Γ Δ σ
    · exact c.term_bind σ
    · kernel_rfl
  determined {c d} names sorts := by
    rcases c with c | a <;> rcases d with d | b
    · exact congrArg Sum.inl (Defined.determined names sorts)
    · cases c <;> exact absurd names (by simp [Defined.constant, Defined.name, selectionConstant, Name.global])
    · cases d <;> exact absurd names (by simp [Defined.constant, Defined.name, selectionConstant, Name.global])
    · exact congrArg Sum.inr (fn_injective sorts).2
  apart := by
    rintro (c | a)
    · cases c <;> simp [Defined.constant, Defined.name, Const.equality, Name.global]
    · simp [selectionConstant, Const.equality, Name.global]

/-! ## HOL Light proves the page's definitions and axioms -/

section
variable {B : Frame (Constructor.signature (Terms standard) AtomicTy)} (nm : B.Names → Const)
  {Γ : List (Srt standard)}

/-- The theorem of a constant's definition, under hypotheses. -/
theorem Defined.unfolded (θ : Point Γ) (c : Defined (Srt standard)) {hyp : Finset CanonicalTerm}
    (bools : ∀ t ∈ hyp, t.IsBool) :
    KernelProvable Standard hyp (equalityDB (kind c.sort) (.const c.constant (kind c.sort))
      (value nm θ (c.term (B := B)))) := by
  rw [value, c.read_term, c.kind_sort]
  exact c.constant_map kind ▸ (c.map kind).provable.weaken (Finset.empty_subset hyp) bools

theorem applied {policy : AxiomPolicy} (θ : Point Γ) {hyp : Finset CanonicalTerm} (bools : ∀ t ∈ hyp, t.IsBool)
    {a b : Srt standard} {f g : DBTerm} (h : KernelProvable policy hyp (equalityDB (kind (fn a b)) f g)) (x : T B Γ a) :
    KernelProvable policy hyp (equalityDB (kind b) (.app f (value nm θ x)) (.app g (value nm θ x))) := by
  rw [kind_fn] at h
  exact (h.mkComb ((KernelProvable.refl (inferType_value nm θ x)).weaken (Finset.empty_subset hyp) bools)).congr_hyp
    (Finset.union_self hyp)

/-- **HOL Light has the page's nine definitions.** -/
theorem definitions_hold : Unfolds (Valid nm Standard) where
  eq _ _ s t θ hyp bools _ := kernel! ((KernelProvable.refl (policy := Standard)
    (inferType_value nm θ (Page.Eq s t))).weaken (Finset.empty_subset hyp) bools)
  truth _ θ _ bools _ := kernel! (Defined.truth.unfolded nm θ bools)
  and _ p q θ _ bools _ :=
    kernel! (applied nm θ bools (b := bool)
      (applied nm θ bools (b := fn bool bool) (Defined.conjunction.unfolded nm θ bools) p) q)
  imp _ p q θ _ bools _ :=
    kernel! (applied nm θ bools (b := bool)
      (applied nm θ bools (b := fn bool bool) (Defined.implication.unfolded nm θ bools) p) q)
  all _ a p θ _ bools _ := kernel! (applied nm θ bools (b := bool) ((Defined.universal a).unfolded nm θ bools) (Abs p))
  ex _ a p θ _ bools _ := kernel! (applied nm θ bools (b := bool) ((Defined.existential a).unfolded nm θ bools) (Abs p))
  or _ p q θ _ bools _ :=
    kernel! (applied nm θ bools (b := bool)
      (applied nm θ bools (b := fn bool bool) (Defined.disjunction.unfolded nm θ bools) p) q)
  falsity _ θ _ bools _ := kernel! (Defined.falsity.unfolded nm θ bools)
  not _ p θ _ bools _ := kernel! (applied nm θ bools (b := bool) (Defined.negation.unfolded nm θ bools) p)

/-! The three axioms, as propositions of the page. -/

def etaPage (a b : Srt standard) : T B Γ bool :=
  Page.Forall (a := fn a b) (Page.Eq (Abs (Comb (.var (.succ .zero)) (.var .zero))) (.var .zero))

def selectPage (a : Srt standard) : T B Γ bool :=
  Page.Forall (a := fn a bool) (Page.Forall (a := a) (Page.Imp (Comb (.var (.succ .zero)) (.var .zero))
    (Comb (.var (.succ .zero)) (Comb (Page.Select a) (.var (.succ .zero))))))

/-- INFINITY_AX, with terms for `ONE_ONE` and `ONTO`. -/
def infinityPage (one onto : T B (fn Page.Ind Page.Ind :: Γ) (fn (fn Page.Ind Page.Ind) bool)) : T B Γ bool :=
  Page.Exists (Page.And (Comb one (.var .zero)) (Page.Not (Comb onto (.var .zero))))

/-- The page's axioms follow from HOL Light's, in any theory with the page's definitions. -/
theorem axioms_of {D : Query (Judged standard) B → Prop} (closed : Closed D) (unfolds : Unfolds D)
    (eta : ∀ {Ω} (hs : Facts (Judged standard) B Ω) a b, D ⟨Ω, hs, «theorem» (etaPage a b)⟩)
    (select : ∀ {Ω} (hs : Facts (Judged standard) B Ω) a, D ⟨Ω, hs, «theorem» (selectPage a)⟩)
    (infinity : ∀ {Ω} (hs : Facts (Judged standard) B Ω), D ⟨Ω, hs, «theorem» infinite⟩) : Axioms D where
  eta hs a b t := (equation_holds closed unfolds).mp (kernel! (specialize closed unfolds (eta hs a b) t))
  select hs a p x := by
    have h : D ⟨_, hs, «theorem» (Page.Forall (a := a) (Page.Imp
        (Comb (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p) (.var .zero))
        (Comb (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p)
          (Comb (Page.Select a) (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p)))))⟩ :=
      kernel! (specialize closed unfolds (select hs a) p)
    have h := specialize closed unfolds h x
    have same : inst (S := ParametricSource.ParameterTerms (Terms standard) B)
        (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p) x = p := inst_weaken p x
    have h : D ⟨_, hs, «theorem» (Page.Imp
        (Comb (inst (S := ParametricSource.ParameterTerms (Terms standard) B)
          (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p) x) x)
        (Comb (inst (S := ParametricSource.ParameterTerms (Terms standard) B)
            (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p) x)
          (Comb (Page.Select a) (inst (S := ParametricSource.ParameterTerms (Terms standard) B)
            (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) p) x))))⟩ := kernel! h
    rwa [same] at h
  infinity := infinity

theorem infinity_holds (hs : Facts (Judged standard) B Γ) : Valid nm Standard ⟨Γ, hs, «theorem» infinite⟩ := by
  intro θ hyp bools _
  have h : Valid nm Standard ⟨fn (fn Page.Ind Page.Ind) bool :: fn (fn Page.Ind Page.Ind) bool :: Γ,
      [equal (.var (.succ .zero)) (Page.oneOneBody Page.Ind Page.Ind),
        equal (.var .zero) (Page.ontoBody Page.Ind Page.Ind),
        «theorem» (infinityPage (.var (.succ (.succ .zero))) (.var (.succ .zero)))], «theorem» infinite⟩ :=
    (valid_closed nm Standard).eqMp _ _ _ (infinite_unfolded (valid_closed nm Standard) (definitions_hold nm)
      ((valid_closed nm Standard).hypothesis (List.mem_map.mpr ⟨equal (.var (.succ .zero))
        (Page.oneOneBody Page.Ind Page.Ind), List.mem_cons_self, by kernel_rfl⟩))
      ((valid_closed nm Standard).hypothesis (List.mem_map.mpr ⟨equal (.var .zero)
        (Page.ontoBody Page.Ind Page.Ind), List.mem_cons_of_mem _ List.mem_cons_self, by kernel_rfl⟩)))
      ((valid_closed nm Standard).hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h := h ((θ.cons (a := fn (fn Page.Ind Page.Ind) bool) (.const (Defined.oneOne () ()).constant
      (kind (E := standard) (fn (fn Page.Ind Page.Ind) bool))) (by simp [DBTerm.inferType])).cons
        (a := fn (fn Page.Ind Page.Ind) bool) (.const (Defined.onto () ()).constant
          (kind (E := standard) (fn (fn Page.Ind Page.Ind) bool))) (by simp [DBTerm.inferType])) hyp bools ?_
  · exact kernel! h
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kernel! ((Defined.oneOne Page.Ind Page.Ind).unfolded (B := B) nm θ bools)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kernel! ((Defined.onto Page.Ind Page.Ind).unfolded (B := B) nm θ bools)
    obtain rfl := List.mem_singleton.mp mem
    exact kernel! (infinity_provable.weaken (Finset.empty_subset hyp) bools)

/-- **HOL Light has the page's three axioms.** -/
theorem axioms_hold : Axioms (Valid nm Standard) :=
  axioms_of (valid_closed nm Standard) (definitions_hold nm)
    (fun _ a b _ hyp bools _ => kernel! ((eta_provable (kind a) (kind b)).weaken (Finset.empty_subset hyp) bools))
    (fun _ a _ hyp bools _ => kernel! ((select_provable (kind a)).weaken (Finset.empty_subset hyp) bools))
    (infinity_holds nm)

/-- **HOL Light has every further inference of the page.** -/
theorem further_hold [DecidableEq AtomicTy] (C : GuardedPremises.Interpretation B) :
    ∀ r ∈ further, r.Holds B C (Valid nm Standard) :=
  further_iff.mpr ⟨(unfolds_iff (valid_closed nm Standard)).mp (definitions_hold nm), axioms_hold nm⟩
end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
