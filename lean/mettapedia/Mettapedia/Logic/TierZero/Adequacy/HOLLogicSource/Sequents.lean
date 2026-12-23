module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Completeness

/-!
# Page terms that stand for kernel terms

Names for the variables of a context turn a page term into a kernel term. The kernel term turned back need
not be the same page term, since a theory may write `p /\\ q` with an operation where HOL Light applies a
constant. It is enough that the theory proves the two equal: then the page term *stands for* the kernel
term (`Stands`).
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
open GuardedPremises (Query Facts)

variable {E : Extension} [Names E]

/-! ## Sorts and constants of HOL Light -/

/-- The sort of an atomic type: the theory's own, or the type as a parameter. -/
def atom (x : AtomicTy) : Srt E := (Names.own x).getD (.param x)

theorem own_atom : Own (atom (E := E)) := fun x a same => by rw [atom, same]; rfl

theorem kind_atom (x : AtomicTy) : kind (atom (E := E) x) = x.1 := by
  rw [atom]
  cases same : Names.own (E := E) x with
  | none => rfl
  | some a => exact Names.own_kind same

/-- The sorts of HOL Light's types: propositions, functions, and the atomic types. -/
inductive PlainSort : Srt E → Prop
  | bool : PlainSort bool
  | atomic (x : AtomicTy) : PlainSort (atom x)
  | fn {a b : Srt E} : PlainSort a → PlainSort b → PlainSort (fn a b)

theorem srt_kind {a : Srt E} (plain : PlainSort a) : srt atom (kind a) = a := by
  induction plain with
  | bool => exact srt_bool _
  | atomic x => rw [kind_atom, srt_atomic]
  | fn _ _ ha hb => rw [kind_fn, srt_function, ha, hb]

theorem kind_injective {a b : Srt E} (ha : PlainSort a) (hb : PlainSort b) (h : kind a = kind b) : a = b := by
  rw [← srt_kind ha, ← srt_kind hb, h]

theorem kind_srt (ty : Kind) : kind (srt (E := E) atom ty) = ty := by
  have inverse : ∀ t, kind (sortOf (E := E) atom t) = .fromHOL t := by
    intro t
    induction t with
    | prop => rfl
    | base b => exact kind_atom b
    | arr a b ha hb => exact (kind_fn _ _).trans (congrArg₂ _ ha hb)
  rw [srt, inverse, Mettapedia.Languages.OpenTheory.Ty.fromHOL_toHOL]

theorem plain_srt (ty : Kind) : PlainSort (srt (E := E) atom ty) := by
  rw [srt]
  generalize ty.toHOL = t
  induction t with
  | prop => exact .bool
  | base b => exact .atomic b
  | arr a b ha hb => exact .fn ha hb

/-- Constants of HOL Light at sorts of the page, other than the equality, which the page always has. -/
structure Constants (E : Extension) [Names E] where
  members : Set (Const × Srt E)
  plain : ∀ x ∈ members, PlainSort x.2
  apart : ∀ a, (Const.equality, fn a (fn a bool)) ∉ members

namespace Constants
variable (S : Constants E)

/-- The page extended by constants. -/
def frame : Frame (Constructor.signature (Terms E) AtomicTy) := ⟨{x // x ∈ S.members}, fun x => ([], x.1.2)⟩

def name (x : S.frame.Names) : Const := x.1.1

def constant {Γ : List (Srt E)} (x : S.frame.Names) : T S.frame Γ x.1.2 := .op (.inr (.mk x)) .nil

/-- A constant for which the theory has no operation. -/
def New (x : S.frame.Names) : Prop := ∀ c : Names.Known E, ¬ (S.name x = Names.constant c ∧ x.1.2 = Names.sort c)
end Constants

/-- Names for the variables of a context, different for variables of the same sort. -/
structure Naming (Γ : List (Srt E)) where
  name : ∀ s, Var Γ s → Name
  plain : ∀ s, Var Γ s → PlainSort s
  distinct : ∀ s (x y : Var Γ s), name s x = name s y → x = y

def Naming.variable {Γ : List (Srt E)} (names : Naming Γ) (s : Srt E) (x : Var Γ s) : SourceVar := ⟨names.name s x, kind s⟩

theorem Naming.variable_injective {Γ : List (Srt E)} (names : Naming Γ) {s t : Srt E} {x : Var Γ s} {y : Var Γ t}
    (h : names.variable s x = names.variable t y) : (⟨s, x⟩ : Σ s, Var Γ s) = ⟨t, y⟩ := by
  have kinds : kind s = kind t := congrArg (·.ty) h
  obtain rfl := kind_injective (names.plain s x) (names.plain t y) kinds
  rw [names.distinct s x y (congrArg (·.name) h)]

/-- The variables of a context as HOL Light's free variables. -/
def Naming.point {Γ : List (Srt E)} (names : Naming Γ) : Point Γ where
  term s x := .free (names.variable s x)
  typed s x := by simp [Naming.variable]

/-! ## Page terms that stand for kernel terms -/

section
variable {B : Frame (Constructor.signature (Terms E) AtomicTy)} {Γ : List (Srt E)} [DecidableEq AtomicTy]
  (C : GuardedPremises.Interpretation B) (α : AtomicTy → Srt E)

/-- At a valuation, a kernel term has a page term that the theory proves equal to `u`. -/
def Stands (ν : Valuation B Γ) (t : DBTerm) {a : Srt E} (u : T B Γ a) : Prop :=
  (∀ y ∈ atoms t, ν.Fits α y) ∧ ∃ v : T B Γ a, term α ν t = ⟨a, v⟩ ∧
    ∀ hs : Facts (Judged E) B Γ, FamilyFormation.Derives (signature E) B C ⟨Γ, hs, equal v u⟩

variable {C α} {ν : Valuation B Γ} {further : List (FamilyFormation.Reading (signature E))} (reads : E.Reads further)
include reads

theorem Stands.exactly {t : DBTerm} {a : Srt E} {u : T B Γ a} (fits : ∀ y ∈ atoms t, ν.Fits α y)
    (same : term α ν t = ⟨a, u⟩) : Stands C α ν t u :=
  ⟨fits, u, same, fun hs => (derives_closed reads).refl hs u⟩

theorem Stands.trans {t : DBTerm} {a : Srt E} {u u' : T B Γ a} (h : Stands C α ν t u)
    (same : ∀ hs : Facts (Judged E) B Γ, FamilyFormation.Derives (signature E) B C ⟨Γ, hs, equal u u'⟩) :
    Stands C α ν t u' := by
  obtain ⟨fits, v, image, derived⟩ := h
  exact ⟨fits, v, image, fun hs => (derives_closed reads).trans hs _ _ _ (derived hs) (same hs)⟩

omit [DecidableEq AtomicTy] reads in
theorem fits_const {c : Const} {ty : Kind} {a : Srt E} (sort : srt α ty = a) {u : T B Γ a}
    (same : ν.const c a = ⟨a, u⟩) : ∀ y ∈ atoms (.const c ty), ν.Fits α y := by
  subst sort
  intro y mem
  obtain rfl := List.mem_singleton.mp (show y ∈ [.inl (c, ty)] from mem)
  exact congrArg Sigma.fst same

theorem Stands.const {c : Const} {ty : Kind} {a : Srt E} (sort : srt α ty = a) {u : T B Γ a}
    (same : ν.const c a = ⟨a, u⟩) : Stands C α ν (.const c ty) u :=
  .exactly reads (fits_const sort same) (by subst sort; exact same)

/-- A constant for which the theory has an operation stands for the operation's term. -/
theorem Stands.known (c : Names.Known E) {ty : Kind} (sort : srt α ty = Names.sort c) :
    Stands C α ν (.const (Names.constant c) ty) (Names.value c) :=
  .const reads sort (ν.known c)

theorem Stands.equality {ty : Kind} {a : Srt E} (sort : srt α ty = a) :
    Stands C α ν (.const .equality (.equality ty)) (Equal a) := by
  refine .const reads ?_ (ν.equality a)
  rw [srt_equality, sort]

theorem Stands.free {v : SourceVar} {a : Srt E} (sort : srt α v.ty = a) {u : T B Γ a}
    (same : ν.free v = ⟨a, u⟩) : Stands C α ν (.free v) u := by
  subst sort
  refine .exactly reads (fun y mem => ?_) same
  obtain rfl := List.mem_singleton.mp (show y ∈ [.inr v] from mem)
  exact congrArg Sigma.fst same

theorem Stands.variable {i : Nat} {a : Srt E} {x : Var Γ a} (same : ν.bound i = ⟨a, .var x⟩) :
    Stands C α ν (.bound i) (.var x : T B Γ a) :=
  .exactly reads (fun _ mem => absurd mem List.not_mem_nil) same

theorem Stands.comb {f x : DBTerm} {a b : Srt E} {f' : T B Γ (fn a b)} {x' : T B Γ a}
    (hf : Stands C α ν f f') (hx : Stands C α ν x x') : Stands C α ν (.app f x) (Comb f' x') := by
  obtain ⟨fitsF, vf, imageF, derivedF⟩ := hf
  obtain ⟨fitsX, vx, imageX, derivedX⟩ := hx
  refine ⟨fun y mem => (List.mem_append.mp mem).elim (fitsF y) (fitsX y), Comb vf vx, ?_, fun hs =>
    (derives_closed reads).mkComb hs _ _ _ _ (derivedF hs) (derivedX hs)⟩
  rw [term, imageF, imageX, Any.app_mk]

theorem Stands.abs {ty : Kind} {t : DBTerm} {a b : Srt E} (sort : srt α ty = a) {t' : T B (a :: Γ) b}
    (h : Stands C α (ν.under a) t t') : Stands C α ν (.abs ty t) (Abs t') := by
  subst sort
  obtain ⟨fits, v, image, derived⟩ := h
  refine ⟨fun y mem => ?_, Abs v, ?_, fun hs => (derives_closed reads).abs hs _ _ (derived _)⟩
  · have h := fits y mem
    cases y <;> exact h
  · rw [term, image]
    rfl

theorem Stands.equation {ty : Kind} {l r : DBTerm} {a : Srt E} (sort : srt α ty = a) {l' r' : T B Γ a}
    (hl : Stands C α ν l l') (hr : Stands C α ν r r') :
    Stands C α ν (equalityDB ty l r) (Comb (Comb (Equal a) l') r') :=
  .comb reads (.comb reads (.equality reads sort) hl) hr

/-- What the theory proves of the page term, it proves of the kernel term's own image. -/
theorem Stands.prove {t : DBTerm} {p : T B Γ bool} (h : Stands C α ν t p) {hs : Facts (Judged E) B Γ}
    (derived : FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» p⟩) :
    ∃ v, term α ν t = ⟨bool, v⟩ ∧ FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» v⟩ := by
  obtain ⟨_, v, image, same⟩ := h
  exact ⟨v, image, (derives_closed reads).eqMp hs _ _ ((derives_closed reads).symm (same hs)) derived⟩

/-- An axiom of HOL Light, with the page term that it stands for. -/
theorem derivable_of_stands {out : Theorem}
    (h : ∀ (α : AtomicTy → Srt E) {Γ : List (Srt E)} (ν : Valuation B Γ), Own α →
      ∃ p, Stands C α ν out.sequent.concl.term p ∧
        ∀ hs : Facts (Judged E) B Γ, FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» p⟩) : Derivable C out :=
  ⟨[], fun α _ ν hs own _ _ =>
    let ⟨_, stands, derived⟩ := h α ν own
    stands.prove reads (derived hs)⟩
end

/-! ## There and back -/

section
variable (S : Constants E) {Γ : List (Srt E)}

/-- The page's constants and variables for the names of HOL Light that stand for them. -/
noncomputable def valuation (names : Naming Γ) : Valuation S.frame Γ :=
  open Classical in
  { const := fun c a =>
      if h : ∃ k : Names.Known E, c = Names.constant k ∧ a = Names.sort k then ⟨_, Names.value h.choose⟩ else
      if h : (c, a) ∈ S.members then ⟨a, S.constant ⟨_, h⟩⟩ else
      if h : ∃ b, c = .equality ∧ a = fn b (fn b bool) then ⟨_, Equal h.choose⟩ else ⟨_, Equal bool⟩
    free := fun v => if h : ∃ s x, v = names.variable s x then ⟨h.choose, .var h.choose_spec.choose⟩ else ⟨_, Equal bool⟩
    bound := fun _ => ⟨_, Equal bool⟩
    equality := fun a => by
      have h : ∃ b, Const.equality = .equality ∧ fn a (fn a bool) = fn b (fn b bool) := ⟨a, rfl, rfl⟩
      have away : ¬ ∃ k : Names.Known E, Const.equality = Names.constant k ∧ fn a (fn a bool) = Names.sort k :=
        fun ⟨k, same, _⟩ => Names.apart k same.symm
      rw [dite_eq_right away, dite_eq_right (S.apart a), dite_eq_left h]
      have same := (fn_injective h.choose_spec.2).1
      rw [← same]
    known := fun k => by
      have h : ∃ k' : Names.Known E, Names.constant k = Names.constant k' ∧ Names.sort k = Names.sort k' :=
        ⟨k, rfl, rfl⟩
      rw [dite_eq_left h]
      have same : k = h.choose := Names.determined h.choose_spec.1 h.choose_spec.2
      rw [← same] }

theorem valuation_const (names : Naming Γ) (x : S.frame.Names) (new : S.New x) :
    (valuation S names).const (S.name x) x.1.2 = ⟨x.1.2, S.constant x⟩ := by
  classical
  exact (dite_eq_right fun ⟨k, same⟩ => new k same).trans (dite_eq_left (show (S.name x, x.1.2) ∈ S.members from x.2))

theorem valuation_free (names : Naming Γ) (s : Srt E) (x : Var Γ s) :
    (valuation S names).free (names.variable s x) = ⟨s, .var x⟩ := by
  have h : ∃ t y, names.variable s x = names.variable t y := ⟨s, x, rfl⟩
  refine (dite_eq_left h).trans ?_
  have same := names.variable_injective h.choose_spec.choose_spec
  exact (congrArg (fun z : Σ s, Var Γ s => (⟨z.1, .var z.2⟩ : Any S.frame Γ)) same).symm

/-- A meaning of the variables of a context, below `n` binders, that a valuation reads back. -/
def Reads (n : Nat) (ν : Valuation S.frame Γ) (ρ : Env Γ) : Prop :=
  ∀ s x, (∃ v, ρ s x = (fun _ => .free v) ∧ srt atom v.ty = s ∧ ν.free v = ⟨s, .var x⟩) ∨
    ∃ k < n, ρ s x = level k ∧ ν.bound (n - (k + 1)) = ⟨s, .var x⟩

theorem Reads.under {n : Nat} {ν : Valuation S.frame Γ} {ρ : Env Γ} (reads : Reads S n ν ρ) (a : Srt E) :
    Reads S (n + 1) (ν.under a) (Env.push [a] [level n] ρ) := by
  intro s x
  cases x with
  | zero => exact .inr ⟨n, Nat.lt_succ_self n, rfl, by rw [Nat.sub_self]; rfl⟩
  | succ x =>
      rcases reads _ x with ⟨v, same, sort, value⟩ | ⟨k, lt, same, value⟩
      · exact .inl ⟨v, same, sort, congrArg (Any.weaken a) value⟩
      · refine .inr ⟨k, Nat.lt_succ_of_lt lt, same, ?_⟩
        rw [show n + 1 - (k + 1) = n - (k + 1) + 1 by omega]
        exact congrArg (Any.weaken a) value

/-- The new constants have their own page terms. -/
def Keeps (ν : Valuation S.frame Γ) : Prop := ∀ x, S.New x → ν.const (S.name x) x.1.2 = ⟨x.1.2, S.constant x⟩

theorem Keeps.under {ν : Valuation S.frame Γ} (keeps : Keeps S ν) (a : Srt E) : Keeps S (ν.under a) :=
  fun x new => congrArg (Any.weaken a) (keeps x new)

/-- The kernel term of a page term, its variables being free variables with the given names. -/
def Naming.term (names : Naming Γ) {a : Srt E} (t : T S.frame Γ a) : CanonicalTerm :=
  ⟨value S.name names.point t, kind a, inferType_value S.name names.point t⟩

section
variable [DecidableEq AtomicTy] (C : GuardedPremises.Interpretation S.frame)

/-- A page term that stands for its own kernel term, wherever its variables and the new constants have
their own page terms. -/
def Faithful {a : Srt E} (t : T S.frame Γ a) : Prop :=
  ∀ (n : Nat) (ν : Valuation S.frame Γ) (ρ : Env Γ), Reads S n ν ρ → Keeps S ν →
    Stands C atom ν (read S.name ρ t n) t

variable {S C}

theorem Faithful.stands {names : Naming Γ} {a : Srt E} {t : T S.frame Γ a} (h : Faithful S C t) :
    Stands C atom (valuation S names) (names.term S t).term t :=
  h 0 _ _ (fun s x => .inl ⟨_, rfl, srt_kind (names.plain s x), valuation_free S names s x⟩) (valuation_const S names)

variable {further : List (FamilyFormation.Reading (signature E))} (theory : E.Reads further)
include theory

theorem Faithful.var {s : Srt E} (x : Var Γ s) : Faithful S C (.var x : T S.frame Γ s) := by
  intro n ν ρ reads _
  change Stands C atom ν (ρ s x n) _
  rcases reads s x with ⟨v, same, sort, value⟩ | ⟨k, _, same, value⟩
  · rw [same]
    exact .free theory sort value
  · rw [same]
    exact .variable theory value

theorem Faithful.constant (x : S.frame.Names) (new : S.New x) :
    Faithful S C (S.constant x : T S.frame Γ x.1.2) := fun _ _ _ _ keeps =>
  .const theory (srt_kind (S.plain _ x.2)) (keeps x new)

theorem Faithful.equal {a : Srt E} (plain : PlainSort a) : Faithful S C (Equal a : T S.frame Γ _) := fun _ _ _ _ _ =>
  .equality theory (srt_kind plain)

theorem Faithful.comb {a b : Srt E} {f : T S.frame Γ (fn a b)} {x : T S.frame Γ a} (hf : Faithful S C f)
    (hx : Faithful S C x) : Faithful S C (Comb f x) := fun n ν ρ reads keeps =>
  .comb theory (hf n ν ρ reads keeps) (hx n ν ρ reads keeps)

theorem Faithful.abs {a b : Srt E} {t : T S.frame (a :: Γ) b} (plain : PlainSort a) (h : Faithful S C t) :
    Faithful S C (Abs t) := fun n ν _ reads keeps =>
  .abs theory (srt_kind plain) (h (n + 1) (ν.under a) _ (reads.under S a) (keeps.under S a))
end
end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
