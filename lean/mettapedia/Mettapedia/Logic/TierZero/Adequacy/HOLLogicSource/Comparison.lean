module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Sequents

/-!
# A theory and HOL Light

A term is `Plain` if it is written with the operations that the theory declares, at the types of HOL Light. For
such terms a theory derives what HOL Light proves, if the two have the same definitions and axioms (`Matches`,
`Matches.agreement`). Conversely every sequent of HOL Light can be asked of the theory. For a theory without
operations of its own, it is the sequent of some page terms (`exists_sequent`); in general it is one up to equations
that HOL Light proves (`Asks`, `Matches.exists_question`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter SortExpr Occurrence)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open GuardedPremises (Query Facts)

variable {E : Extension} [Names E]

/-! ## The terms that a theory writes -/

section
variable (S : Constants E)

mutual
/-- A term of the theory's own notation: it uses the operations that the theory declares, at the types of HOL Light,
and no constant for which the theory has an operation. -/
def Plain : {Γ : List (Srt E)} → {a : Srt E} → T S.frame Γ a → Prop
  | _, _, .var _ => True
  | _, _, .op (.inr (.mk x)) _ => S.New x
  | _, _, .op (.inl ⟨.declared ⟨.inl _, τ⟩, _⟩) args => (∀ x, PlainSort (τ x)) ∧ PlainArgs args
  | _, _, .op (.inl _) _ => False

def PlainArgs : {as : List (List (Srt E) × Srt E)} → {Γ : List (Srt E)} →
    Args (ParametricSource.ParameterTerms (Terms E) S.frame) as Γ → Prop
  | _, _, .nil => True
  | _, _, .cons t ts => Plain t ∧ PlainArgs ts
end

/-- The term of a declared operation. -/
def operation {Γ : List (Srt E)} (i : Fin (constructors E).length) (τ : Parameter ((constructors E).get i).names → Srt E)
    (args : Args (ParametricSource.ParameterTerms (Terms E) S.frame)
      (Occurrence.arity Constructor.fields (ds := Terms E) ⟨.inl i, τ⟩) Γ) :
    T S.frame Γ (Constructor.resultAt (cs := Terms E) ⟨.inl i, τ⟩) := .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) args

variable [DecidableEq AtomicTy] (C : GuardedPremises.Interpretation S.frame)

/-- Arguments that stand for their own kernel terms. -/
def FaithfulArgs : {as : List (List (Srt E) × Srt E)} → {Γ : List (Srt E)} →
    Args (ParametricSource.ParameterTerms (Terms E) S.frame) as Γ → Prop
  | _, _, .nil => True
  | _, _, .cons t ts => Faithful S C t ∧ FaithfulArgs ts
end

/-! ## The comparison -/

/-- A theory over the core and HOL Light with a set of axioms say the same: HOL Light has the theory's inferences,
the theory proves the axioms, and the theory's operations are HOL Light's constants. -/
structure Matches (E : Extension) [Names E] [DecidableEq AtomicTy]
    (further : List (FamilyFormation.Reading (signature E))) (policy : AxiomPolicy) : Prop where
  reads : E.Reads further
  holds : ∀ {B : Frame (Constructor.signature (Terms E) AtomicTy)} (C : GuardedPremises.Interpretation B)
    (nm : B.Names → Const), ∀ r ∈ further, r.Holds B C (Valid nm policy)
  axioms : ∀ {B : Frame (Constructor.signature (Terms E) AtomicTy)} (C : GuardedPremises.Interpretation B)
    (out : Theorem), policy out.sequent → Derivable C out
  /-- An operation stands for its kernel term if its arguments do. -/
  operations : ∀ (S : Constants E) (C : GuardedPremises.Interpretation S.frame) {Γ : List (Srt E)}
    (n : Nat) (inside : n + 3 < (constructors E).length) (τ : Parameter ((constructors E).get ⟨n + 3, inside⟩).names → Srt E)
    (args : Args (ParametricSource.ParameterTerms (Terms E) S.frame)
      (Occurrence.arity Constructor.fields (ds := Terms E) ⟨.inl ⟨n + 3, inside⟩, τ⟩) Γ),
    (∀ x, PlainSort (τ x)) → FaithfulArgs S C args → Faithful S C (operation S ⟨n + 3, inside⟩ τ args)
  /-- A constant for which the theory has operations is written with them, … -/
  written : ∀ (S : Constants E) (c : Names.Known E) {Γ : List (Srt E)}, PlainSort (Names.sort c) →
    Plain S (Names.value c : T S.frame Γ _)
  /-- … and HOL Light proves the constant equal to what is written. -/
  known : ∀ (c : Names.Known E) {B : Frame (Constructor.signature (Terms E) AtomicTy)} (nm : B.Names → Const)
    {Γ : List (Srt E)} (θ : Point Γ), KernelProvable policy ∅ (equalityDB (kind (Names.sort c))
      (.const (Names.constant c) (kind (Names.sort c))) (value nm θ (Names.value (B := B) c)))

/-! ### Plain terms stand for their kernel terms -/

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))} {policy : AxiomPolicy}
  {S : Constants E} {C : GuardedPremises.Interpretation S.frame}

theorem core_faithful (reads : E.Reads further) {Γ : List (Srt E)} :
    (n : Nat) → (inside : n < (constructors E).length) → n < 3 →
      (τ : Parameter ((constructors E).get ⟨n, inside⟩).names → Srt E) →
      (args : Args (ParametricSource.ParameterTerms (Terms E) S.frame)
        (Occurrence.arity Constructor.fields (ds := Terms E) ⟨.inl ⟨n, inside⟩, τ⟩) Γ) →
      (∀ x, PlainSort (τ x)) → FaithfulArgs S C args → Faithful S C (operation S ⟨n, inside⟩ τ args)
  | 0, _, _, τ, args, plain, _ => by
      obtain ⟨a, rfl⟩ := sorts_one τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms E) S.frame) [] Γ,
          Faithful S C (kernel! operation S ⟨0, Nat.succ_pos _⟩ (sortsAt ["A"] [a] rfl) (kernel! args) :
            T S.frame Γ (fn a (fn a bool)))
        | .nil => kernel! (Faithful.equal (S := S) (C := C) (Γ := Γ) reads (kernel! (plain A₁) : PlainSort a))
      exact kernel! (h (kernel! args))
  | 1, _, _, τ, args, _, faithful => by
      obtain ⟨a, b, rfl⟩ := sorts_two τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms E) S.frame) [([], fn a b), ([], a)] Γ,
          FaithfulArgs S C args → Faithful S C (kernel! operation S ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
            (sortsAt ["A","B"] [a, b] rfl) (kernel! args) : T S.frame Γ b)
        | .cons f (.cons x .nil), ⟨hf, hx, _⟩ => kernel! (Faithful.comb reads (f := f) (x := x) hf hx)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 2, _, _, τ, args, plain, faithful => by
      obtain ⟨a, b, rfl⟩ := sorts_two τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms E) S.frame) [([a], b)] Γ,
          FaithfulArgs S C args → Faithful S C (kernel! operation S
            ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩ (sortsAt ["A","B"] [a, b] rfl) (kernel! args) :
              T S.frame Γ (fn a b))
        | .cons t .nil, ⟨ht, _⟩ => kernel! (Faithful.abs reads (t := t) (kernel! (plain A₂) : PlainSort a) ht)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | _ + 3, _, small, _, _, _, _ => absurd small (by omega)

mutual
/-- **A plain term stands for its kernel term.** -/
theorem Plain.faithful (same : Matches E further policy) : {Γ : List (Srt E)} → {a : Srt E} →
    (t : T S.frame Γ a) → Plain S t → Faithful S C t
  | _, _, .var x, _ => .var same.reads x
  | _, _, .op (.inr (.mk x)) .nil, new => .constant same.reads x new
  | _, _, .op (.inl ⟨.declared ⟨.inl ⟨n, inside⟩, τ⟩, rfl⟩) args, plain =>
      if small : n < 3 then core_faithful same.reads n inside small τ args plain.1 (PlainArgs.faithful same args plain.2)
      else match n, inside, small, τ, args, plain with
        | n + 3, inside, _, τ, args, plain => same.operations S C n inside τ args plain.1 (PlainArgs.faithful same args plain.2)
  | _, _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _, plain => plain.elim
  | _, _, .op (.inl ⟨.lambda _ _, _⟩) _, plain => plain.elim
  | _, _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _, plain => plain.elim
  | _, _, .op (.inl ⟨.substitute _ _, _⟩) _, plain => plain.elim
  | _, _, .op (.inl ⟨.collection _ _ _, _⟩) _, plain => plain.elim

theorem PlainArgs.faithful (same : Matches E further policy) : {as : List (List (Srt E) × Srt E)} → {Γ : List (Srt E)} →
    (ts : Args (ParametricSource.ParameterTerms (Terms E) S.frame) as Γ) → PlainArgs S ts → FaithfulArgs S C ts
  | _, _, .nil, _ => trivial
  | _, _, .cons t ts, plain => ⟨Plain.faithful same t plain.1, PlainArgs.faithful same ts plain.2⟩
end
end

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))} {policy : AxiomPolicy}
  (same : Matches E further policy) (S : Constants E) (C : GuardedPremises.Interpretation S.frame) {Γ : List (Srt E)}
include same

/-! ### Sequents -/

/-- Hypotheses that the others prove are not needed. -/
theorem without_images (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) : ∀ vs : List (T S.frame Γ bool),
    (∀ v ∈ vs, ∃ q ∈ hs, ∀ hs', FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs', equal v q⟩) →
      FamilyFormation.Derives (signature E) S.frame C ⟨Γ, vs.map «theorem» ++ hs.map «theorem», «theorem» p⟩ →
        FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩
  | [], _, derived => derived
  | v :: vs, equals, derived => by
      have closed := derives_closed (B := S.frame) (C := C) same.reads
      obtain ⟨q, mem, equal⟩ := equals v List.mem_cons_self
      have proved : ∀ hs', «theorem» q ∈ hs' →
          FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs', «theorem» v⟩ := fun hs' inside =>
        closed.eqMp hs' q v (closed.symm (equal hs')) (closed.hypothesis inside)
      have inside : «theorem» q ∈ vs.map «theorem» ++ hs.map «theorem» :=
        List.mem_append_right _ (List.mem_map_of_mem mem)
      exact without_images hs p vs (fun v mem => equals v (List.mem_cons_of_mem _ mem))
        (closed.proveHyp derived (proved _ (List.mem_cons_of_mem _ inside)) (proved _ inside))

/-- **What the theory derives is what HOL Light proves**, for sequents of terms that stand for their own
kernel terms. -/
theorem Matches.sequent_iff (names : Naming Γ) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool)
    (faithful : ∀ q ∈ p :: hs, Faithful S C q) :
    FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      KernelProvable policy (hs.map (names.term S)).toFinset (names.term S p).term := by
  constructor
  · intro derived
    have bools : ∀ t ∈ (hs.map (names.term S)).toFinset, t.IsBool := by
      intro t mem
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      rfl
    have h := valid_of_derives S.name policy same.reads (same.holds C S.name) derived names.point _ bools
      fun j mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
        rw [sentence_theorem]
        exact (KernelProvable.assume (names.term S q) rfl).weaken
          (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem inside))) bools
    rwa [sentence_theorem] at h
  · intro proved
    obtain ⟨out, derived, sequent⟩ := (kernelProvable_iff_derives_sequent (names.term S p)).mp proved
    have stands := fun q mem => (faithful q mem).stands (names := names)
    obtain ⟨vs, covers, equals⟩ : ∃ vs : List (T S.frame Γ bool),
        (∀ q ∈ hs, ∃ v ∈ vs, term atom (valuation S names) (names.term S q).term = ⟨bool, v⟩) ∧
          ∀ v ∈ vs, ∃ q ∈ hs, ∀ hs', FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs', equal v q⟩ := by
      have several := fun q mem => stands q (List.mem_cons_of_mem p mem)
      clear derived sequent proved stands faithful
      induction hs with
      | nil => exact ⟨[], fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil⟩
      | cons q hs ih =>
          obtain ⟨vs, covers, equals⟩ := ih fun q mem => several q (List.mem_cons_of_mem _ mem)
          obtain ⟨_, v, image, equal⟩ := several q List.mem_cons_self
          refine ⟨v :: vs, List.forall_mem_cons.mpr ⟨⟨v, List.mem_cons_self, image⟩, fun q mem => ?_⟩,
            List.forall_mem_cons.mpr ⟨⟨q, List.mem_cons_self, equal⟩, fun v mem => ?_⟩⟩
          · obtain ⟨v, inside, image⟩ := covers q mem
            exact ⟨v, List.mem_cons_of_mem _ inside, image⟩
          · obtain ⟨q, inside, equal⟩ := equals v mem
            exact ⟨q, List.mem_cons_of_mem _ inside, equal⟩
    obtain ⟨v, image, derived⟩ := image_of_proved atom same.reads (same.axioms C) derived own_atom (valuation S names)
      (fun x named => by
        rw [Named, sequent] at named
        rcases named with inside | ⟨h, mem, inside⟩
        · exact (stands p List.mem_cons_self).1 x inside
        · obtain ⟨q, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
          exact (stands q (List.mem_cons_of_mem _ member)).1 x inside)
      (vs.map «theorem» ++ hs.map «theorem») fun h mem => by
        rw [sequent] at mem
        obtain ⟨q, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
        obtain ⟨v, inside, image⟩ := covers q member
        exact ⟨v, image, List.mem_append_left _ (List.mem_map_of_mem inside)⟩
    rw [sequent] at image
    obtain ⟨_, v', image', equal⟩ := stands p List.mem_cons_self
    obtain rfl := same_proposition (image'.symm.trans image)
    exact without_images same S C hs p vs equals ((derives_closed same.reads).eqMp _ v' p (equal _) derived)

/-- The theory's equality judgment is provable equality. -/
theorem Matches.equal_iff (names : Naming Γ) (hs : List (T S.frame Γ bool)) {a : Srt E} (sort : PlainSort a)
    (s t : T S.frame Γ a)
    (faithfulS : Faithful S C s) (faithfulT : Faithful S C t) (faithful : ∀ q ∈ hs, Faithful S C q) :
    FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs.map «theorem», equal s t⟩ ↔
      KernelProvable policy (hs.map (names.term S)).toFinset (names.term S (Comb (Comb (Equal a) s) t)).term := by
  have closed := derives_closed (B := S.frame) (C := C) same.reads
  rw [← same.sequent_iff S C names hs]
  · exact ⟨closed.mkEq _ s t, closed.destEq _ s t⟩
  · exact List.forall_mem_cons.mpr
      ⟨.comb same.reads (.comb same.reads (.equal same.reads sort) faithfulS) faithfulT, faithful⟩

/-- **A theory derives what HOL Light proves**, for the sequents that it can write. -/
theorem Matches.agreement (names : Naming Γ) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool)
    (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      KernelProvable policy (hs.map (names.term S)).toFinset (names.term S p).term :=
  same.sequent_iff S C names hs p fun q mem => (plain q mem).faithful same q

/-- **Its equality judgment is provable equality.** -/
theorem Matches.agreement_equal (names : Naming Γ) (hs : List (T S.frame Γ bool)) {a : Srt E} (sort : PlainSort a)
    (s t : T S.frame Γ a) (plainS : Plain S s) (plainT : Plain S t) (plain : ∀ q ∈ hs, Plain S q) :
    FamilyFormation.Derives (signature E) S.frame C ⟨Γ, hs.map «theorem», equal s t⟩ ↔
      KernelProvable policy (hs.map (names.term S)).toFinset (names.term S (Comb (Comb (Equal a) s) t)).term :=
  same.equal_iff S C names hs sort s t (plainS.faithful same s) (plainT.faithful same t)
    fun q mem => (plain q mem).faithful same q
end

/-! ## The sequents of HOL Light -/

/-! ### Contexts for free variables -/

/-- The sorts of the variables of a list. -/
abbrev contextOf (E : Extension) [Names E] (vs : List SourceVar) : List (Srt E) := vs.map fun v => srt atom v.ty

/-- The free variable at a position. -/
def variableAt : (vs : List SourceVar) → ∀ s, Var (contextOf E vs) s → SourceVar
  | v :: _, _, .zero => v
  | _ :: vs, _, .succ x => variableAt vs _ x

theorem variableAt_sort : ∀ (vs : List SourceVar) (s) (x : Var (contextOf E vs) s),
    srt atom (variableAt vs s x).ty = s
  | _ :: _, _, .zero => rfl
  | _ :: vs, _, .succ x => variableAt_sort vs _ x

/-- The position of a variable. -/
def place : {Γ : List (Srt E)} → {s : Srt E} → Var Γ s → Nat
  | _, _, .zero => 0
  | _, _, .succ x => place x + 1

omit [Names E] in
theorem place_injective : ∀ {Γ : List (Srt E)} {s : Srt E} (x y : Var Γ s), place x = place y → x = y
  | _, _, .zero, .zero, _ => rfl
  | _, _, .succ x, .succ y, h => congrArg Var.succ (place_injective x y (Nat.succ_injective h))

theorem variableAt_place : ∀ (vs : List SourceVar) (s) (x : Var (contextOf E vs) s),
    vs[place x]? = some (variableAt vs s x)
  | _ :: _, _, .zero => rfl
  | _ :: vs, _, .succ x => variableAt_place vs _ x

theorem exists_variableAt : ∀ (vs : List SourceVar) (v), v ∈ vs →
    ∃ x : Var (contextOf E vs) (srt atom v.ty), variableAt vs _ x = v
  | w :: vs, v, mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨.zero, rfl⟩
      · obtain ⟨x, same⟩ := exists_variableAt vs v mem
        exact ⟨.succ x, same⟩

/-- The variables of a list without repetitions as a named context. -/
def namingOf (vs : List SourceVar) (distinct : vs.Nodup) : Naming (contextOf E vs) where
  name s x := (variableAt vs s x).name
  plain s x := variableAt_sort vs s x ▸ plain_srt _
  distinct s x y same := by
    have types : (variableAt vs s x).ty = (variableAt vs s y).ty := by
      rw [← kind_srt (E := E) (variableAt vs s x).ty, ← kind_srt (E := E) (variableAt vs s y).ty, variableAt_sort,
        variableAt_sort]
    have equal : variableAt vs s x = variableAt vs s y := by
      generalize variableAt vs s x = v at same types
      generalize variableAt vs s y = w at same types
      cases v; cases w; cases same; cases types; rfl
    have places := variableAt_place vs s x
    refine place_injective x y ((distinct.getElem?_inj (List.getElem?_eq_some_iff.mp places).1).mp ?_)
    rw [places, variableAt_place vs s y, equal]

theorem namingOf_variable (vs : List SourceVar) (distinct : vs.Nodup) (s) (x : Var (contextOf E vs) s) :
    (namingOf vs distinct).variable s x = variableAt vs s x := by
  have sort := variableAt_sort vs s x
  change (⟨(variableAt vs s x).name, kind s⟩ : SourceVar) = _
  generalize variableAt vs s x = v at sort ⊢
  rw [← sort, kind_srt]

/-! ### Terms -/

/-- A kernel term, written on the page as it is: with variables, constants, the equality, applications and
abstractions. -/
inductive Direct (S : Constants E) : {Γ : List (Srt E)} → {a : Srt E} → T S.frame Γ a → Prop
  | var {Γ : List (Srt E)} {s : Srt E} (x : Var Γ s) : Direct S (.var x : T S.frame Γ s)
  | constant {Γ : List (Srt E)} (x : S.frame.Names) : Direct S (S.constant x : T S.frame Γ x.1.2)
  | equal {Γ : List (Srt E)} {a : Srt E} : PlainSort a → Direct S (Equal a : T S.frame Γ _)
  | comb {Γ : List (Srt E)} {a b : Srt E} {f : T S.frame Γ (fn a b)} {x : T S.frame Γ a} : PlainSort a → PlainSort b →
      Direct S f → Direct S x → Direct S (Comb f x)
  | abs {Γ : List (Srt E)} {a b : Srt E} {t : T S.frame (a :: Γ) b} : PlainSort a → PlainSort b →
      Direct S t → Direct S (Abs t)

theorem plain_one {a : Srt E} (ha : PlainSort a) : ∀ x, PlainSort (sortsAt ["A"] [a] rfl x)
  | ⟨_, mem⟩ => by
      obtain rfl := List.mem_singleton.mp mem
      exact ha

theorem plain_two {a b : Srt E} (ha : PlainSort a) (hb : PlainSort b) : ∀ x, PlainSort (sortsAt ["A", "B"] [a, b] rfl x)
  | ⟨_, mem⟩ => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ha
      · obtain rfl := List.mem_singleton.mp mem
        exact hb

theorem plain_none : ∀ x, PlainSort (E := E) (sortsAt [] [] rfl x)
  | ⟨_, mem⟩ => absurd mem List.not_mem_nil

theorem plain_fn {a b : Srt E} (h : PlainSort (fn a b)) : PlainSort a ∧ PlainSort b := by
  have same := srt_kind h
  rw [kind_fn, srt_function] at same
  obtain ⟨ha, hb⟩ := fn_injective same
  exact ⟨ha ▸ plain_srt _, hb ▸ plain_srt _⟩

/-- Without constants for which the theory has operations, the kernel term is a plain term. -/
theorem Direct.plain {S : Constants E} (new : ∀ x, S.New x) {Γ : List (Srt E)} {a : Srt E} {t : T S.frame Γ a}
    (direct : Direct S t) : Plain S t := by
  induction direct with
  | var x => trivial
  | constant x => exact new x
  | equal ha => exact ⟨plain_one ha, trivial⟩
  | comb ha hb _ _ hf hx => exact ⟨plain_two ha hb, hf, hx, trivial⟩
  | abs ha hb _ ht => exact ⟨plain_two ha hb, ht, trivial⟩

/-- **Up to an equation that HOL Light proves, every kernel term is a plain term.** Where the theory has an operation
for a constant, the term is written with the operation. -/
theorem Direct.written [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))}
    {policy : AxiomPolicy} (same : Matches E further policy) {S : Constants E} {Γ : List (Srt E)} {a : Srt E}
    {t : T S.frame Γ a} (direct : Direct S t) :
    ∃ u : T S.frame Γ a, Plain S u ∧ ∀ hs, Valid S.name policy ⟨Γ, hs, HOLLogicSource.equal t u⟩ := by
  have closed := valid_closed S.name policy
  induction direct with
  | var x => exact ⟨.var x, trivial, fun hs => closed.refl hs _⟩
  | constant x =>
      by_cases new : S.New x
      · exact ⟨S.constant x, new, fun hs => closed.refl hs _⟩
      · obtain ⟨c, name, sort⟩ : ∃ c : Names.Known E, S.name x = Names.constant c ∧ x.1.2 = Names.sort c := by
          by_contra none
          exact new fun c both => none ⟨c, both⟩
        obtain ⟨⟨c', s⟩, mem⟩ := x
        obtain rfl : c' = Names.constant c := name
        obtain rfl : s = Names.sort c := sort
        refine ⟨Names.value c, same.written S c (S.plain _ mem), fun hs θ hyp bools _ => ?_⟩
        rw [sentence_equal]
        exact (same.known c S.name θ).weaken (Finset.empty_subset hyp) bools
  | equal ha => exact ⟨Equal _, ⟨plain_one ha, trivial⟩, fun hs => closed.refl hs _⟩
  | comb ha hb _ _ hf hx =>
      obtain ⟨f, plainF, equalF⟩ := hf
      obtain ⟨x, plainX, equalX⟩ := hx
      exact ⟨Comb f x, ⟨plain_two ha hb, plainF, plainX, trivial⟩, fun hs => closed.mkComb hs _ _ _ _ (equalF hs) (equalX hs)⟩
  | abs ha hb _ ht =>
      obtain ⟨u, plainU, equalU⟩ := ht
      exact ⟨Abs u, ⟨plain_two ha hb, plainU, trivial⟩, fun hs => closed.abs hs _ _ (equalU _)⟩

/-- All constants, at the sorts of all types. -/
def allConstants : Constants E where
  members := {x | PlainSort x.2 ∧ ∀ a, x ≠ (Const.equality, fn a (fn a bool))}
  plain _ mem := mem.1
  apart a mem := mem.2 a rfl

/-- **Every well-typed kernel term is the kernel term of a page term.** -/
theorem exists_direct {Γ : List (Srt E)} {t : DBTerm} {Θ : List Kind} {ty : Kind} (typed : t.inferType Θ = some ty)
    (ρ : Env Γ)
    (free : ∀ v, .inr v ∈ atoms t → ∃ x : Var Γ (srt atom v.ty), ρ _ x = fun _ => .free v)
    (bound : ∀ i b, Θ[i]? = some b → ∃ (x : Var Γ (srt atom b)) (k : Nat),
      k < Θ.length ∧ ρ _ x = level k ∧ Θ.length - (k + 1) = i) :
    ∃ t' : Any (allConstants (E := E)).frame Γ, t'.1 = srt atom ty ∧
      Direct allConstants t'.2 ∧ read (allConstants (E := E)).name ρ t'.2 Θ.length = t := by
  induction t generalizing Γ Θ ty with
  | const c a =>
      obtain rfl : a = ty := by simpa [DBTerm.inferType] using typed
      by_cases equality : ∃ b, c = .equality ∧ srt (E := E) atom a = fn b (fn b bool)
      · obtain ⟨b, rfl, sort⟩ := equality
        have type : a = .equality (kind b) := by
          rw [← kind_srt (E := E) a, sort]
          kernel_rfl
        have plain : srt atom (kind b) = b := by
          rw [type, srt_equality] at sort
          exact (fn_injective sort).1
        refine ⟨⟨_, Equal b⟩, sort.symm, .equal (plain ▸ plain_srt (kind b)), ?_⟩
        rw [type]
        rfl
      · let x : (allConstants (E := E)).frame.Names := ⟨(c, srt atom a), plain_srt a, fun b same =>
          equality ⟨b, congrArg Prod.fst same, congrArg Prod.snd same⟩⟩
        refine ⟨⟨_, allConstants.constant x⟩, rfl, .constant x, ?_⟩
        change DBTerm.const c (kind (srt (E := E) atom a)) = _
        rw [kind_srt]
  | free v =>
      obtain rfl : v.ty = ty := by simpa [DBTerm.inferType] using typed
      obtain ⟨x, same⟩ := free v (List.mem_singleton_self _)
      exact ⟨⟨_, .var x⟩, rfl, .var x, congrFun same _⟩
  | bound i =>
      obtain ⟨x, k, _, same, position⟩ := bound i ty (by simpa [DBTerm.inferType] using typed)
      refine ⟨⟨_, .var x⟩, rfl, .var x, ?_⟩
      change ρ _ x Θ.length = _
      rw [same, level, position]
  | app f x hf hx =>
      obtain ⟨a, typedF, typedX⟩ := DBTerm.inferType_app_eq_some_iff.mp typed
      obtain ⟨⟨_, f'⟩, sortF, directF, readF⟩ := hf typedF ρ (fun v mem => free v (List.mem_append_left _ mem)) bound
      obtain ⟨⟨_, x'⟩, sortX, directX, readX⟩ := hx typedX ρ (fun v mem => free v (List.mem_append_right _ mem)) bound
      obtain rfl : _ = srt atom a := sortX
      obtain rfl : _ = fn (srt atom a) (srt atom ty) := sortF.trans (srt_function _ a ty)
      refine ⟨⟨_, Comb f' x'⟩, rfl, .comb (plain_srt a) (plain_srt ty) directF directX, ?_⟩
      exact congrArg₂ DBTerm.app readF readX
  | abs a t ih =>
      obtain ⟨b, typedT, rfl⟩ := DBTerm.inferType_abs_eq_some_iff.mp typed
      obtain ⟨⟨_, t'⟩, sort, direct, readT⟩ := ih typedT (Env.push [srt atom a] [level Θ.length] ρ)
        (fun v mem => by
          obtain ⟨x, same⟩ := free v mem
          exact ⟨.succ x, same⟩)
        fun i b look => by
          cases i with
          | zero =>
              obtain rfl : a = b := by simpa using look
              exact ⟨.zero, Θ.length, Nat.lt_succ_self _, rfl, Nat.sub_self _⟩
          | succ i =>
              obtain ⟨x, k, lt, same, position⟩ := bound i b (by simpa using look)
              refine ⟨.succ x, k, Nat.lt_succ_of_lt lt, same, ?_⟩
              rw [List.length_cons]
              omega
      obtain rfl : _ = srt atom b := sort
      refine ⟨⟨_, Abs t'⟩, (srt_function _ a b).symm, .abs (plain_srt a) (plain_srt b) direct, ?_⟩
      exact congrArg₂ DBTerm.abs (kind_srt a) readT

/-! ### Sequents -/

/-- The free variables of a sequent. -/
noncomputable def variablesOf (ts : List CanonicalTerm) : List SourceVar :=
  open Classical in (ts.flatMap fun t => (atoms t.term).filterMap Sum.getRight?).dedup

theorem variablesOf_nodup (ts : List CanonicalTerm) : (variablesOf ts).Nodup := by
  classical exact List.nodup_dedup _

theorem mem_variablesOf {ts : List CanonicalTerm} {t : CanonicalTerm} (inside : t ∈ ts) {v : SourceVar}
    (mem : .inr v ∈ atoms t.term) : v ∈ variablesOf ts := by
  classical
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, inside, List.mem_filterMap.mpr ⟨_, mem, rfl⟩⟩)

/-- **Every sequent of HOL Light is the sequent of page terms**, in the context of its free variables. -/
theorem exists_sequent (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) (boolean : concl.IsBool)
    (booleans : ∀ t ∈ hyp, t.IsBool) :
    ∃ (Γ : List (Srt E)) (names : Naming Γ) (hs : List (T allConstants.frame Γ bool)) (p : T allConstants.frame Γ bool),
      (∀ q ∈ p :: hs, Direct allConstants q) ∧
        (hs.map (names.term allConstants)).toFinset = hyp ∧ names.term allConstants p = concl := by
  let ts := concl :: hyp.toList
  let names := namingOf (E := E) (variablesOf ts) (variablesOf_nodup ts)
  have single : ∀ t ∈ ts, ∃ q : T allConstants.frame (contextOf E (variablesOf ts)) bool,
      Direct allConstants q ∧ names.term allConstants q = t := by
    intro t inside
    have typed : t.term.inferType [] = some .bool := by
      have bool : t.ty = .bool := by
        rcases List.mem_cons.mp inside with rfl | mem
        · exact boolean
        · exact booleans t (Finset.mem_toList.mp mem)
      exact bool ▸ t.checked
    obtain ⟨⟨_, q⟩, sort, direct, readQ⟩ := exists_direct typed names.point.env
      (fun v mem => by
        obtain ⟨x, same⟩ := exists_variableAt (E := E) (variablesOf ts) v (mem_variablesOf inside mem)
        refine ⟨x, funext fun _ => ?_⟩
        change DBTerm.free (names.variable _ x) = _
        rw [namingOf_variable, same])
      (fun i b look => by simp at look)
    obtain rfl : _ = bool := sort.trans (srt_bool _)
    exact ⟨q, direct, CanonicalTerm.ext_term readQ⟩
  obtain ⟨p, directP, termP⟩ := single concl List.mem_cons_self
  have several : ∀ us : List CanonicalTerm, (∀ t ∈ us, t ∈ ts) →
      ∃ hs : List (T allConstants.frame (contextOf E (variablesOf ts)) bool),
        (∀ q ∈ hs, Direct allConstants q) ∧ hs.map (names.term allConstants) = us := by
    intro us inside
    induction us with
    | nil => exact ⟨[], fun _ mem => absurd mem List.not_mem_nil, rfl⟩
    | cons u us ih =>
        obtain ⟨q, directQ, termQ⟩ := single u (inside u List.mem_cons_self)
        obtain ⟨hs, directs, terms⟩ := ih fun t mem => inside t (List.mem_cons_of_mem _ mem)
        exact ⟨q :: hs, List.forall_mem_cons.mpr ⟨directQ, directs⟩, by rw [List.map_cons, termQ, terms]⟩
  obtain ⟨hs, directs, terms⟩ := several hyp.toList fun t mem => List.mem_cons_of_mem _ mem
  exact ⟨_, names, hs, p, List.forall_mem_cons.mpr ⟨directP, directs⟩, by rw [terms, Finset.toList_toFinset], termP⟩

/-! ### Questions -/

/-- A sequent whose hypotheses are theorems under other hypotheses holds under those. -/
theorem replace_hypotheses {policy : AxiomPolicy} {hyp hyp' : Finset CanonicalTerm} {p : DBTerm}
    (h : KernelProvable policy hyp p) (given : ∀ t ∈ hyp, KernelProvable policy hyp' t.term)
    (bools : ∀ t ∈ hyp', t.IsBool) : KernelProvable policy hyp' p := by
  suffices all : ∀ s : Finset CanonicalTerm, (∀ t ∈ s, t.IsBool) → (∀ t ∈ s, KernelProvable policy hyp' t.term) →
      KernelProvable policy (s ∪ hyp') p → KernelProvable policy hyp' p from
    all hyp h.hyp_isBool given (h.weaken Finset.subset_union_left fun t mem =>
      (Finset.mem_union.mp mem).elim (h.hyp_isBool t) (bools t))
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ h => h.congr_hyp (Finset.empty_union hyp')
  | insert a s _ ih =>
      intro boolS givenS h
      refine ih (fun t mem => boolS t (Finset.mem_insert_of_mem mem)) (fun t mem => givenS t (Finset.mem_insert_of_mem mem))
        ((KernelProvable.proveHyp a (givenS a (Finset.mem_insert_self a s)) h).weaken ?_ fun t mem =>
          (Finset.mem_union.mp mem).elim (fun mem => boolS t (Finset.mem_insert_of_mem mem)) (bools t))
      intro t mem
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_union, Finset.mem_insert] at mem
      rw [Finset.mem_union]
      tauto

/-- Two propositions that HOL Light proves equal. -/
def SameProposition (policy : AxiomPolicy) (t u : CanonicalTerm) : Prop :=
  KernelProvable policy ∅ (equalityDB .bool t.term u.term)

/-- The page's sequent `hs ⊢ p` asks whether `hyp ⊢ concl`: it is written with plain terms, and its propositions are
those of HOL Light's sequent, up to equations that HOL Light proves. -/
structure Asks (policy : AxiomPolicy) {Γ : List (Srt E)} (names : Naming Γ) (hs : List (T allConstants.frame Γ bool))
    (p : T allConstants.frame Γ bool) (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) : Prop where
  plain : ∀ q ∈ p :: hs, Plain allConstants q
  conclusion : SameProposition policy concl (names.term allConstants p)
  /-- Every hypothesis of HOL Light's sequent is on the page, … -/
  covers : ∀ t ∈ hyp, ∃ q ∈ hs, SameProposition policy t (names.term allConstants q)
  /-- … and the page's sequent has no others. -/
  only : ∀ q ∈ hs, ∃ t ∈ hyp, SameProposition policy t (names.term allConstants q)

/-- **Every sequent of HOL Light is a question of the theory**, and the theory derives it exactly when HOL Light
proves it. -/
theorem Matches.exists_question [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))}
    {policy : AxiomPolicy} (same : Matches E further policy) (hyp : Finset CanonicalTerm) (concl : CanonicalTerm)
    (boolean : concl.IsBool) (booleans : ∀ t ∈ hyp, t.IsBool) :
    ∃ (Γ : List (Srt E)) (names : Naming Γ) (hs : List (T allConstants.frame Γ bool)) (p : T allConstants.frame Γ bool),
      Asks policy names hs p hyp concl ∧
        ∀ C, FamilyFormation.Derives (signature E) allConstants.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
          KernelProvable policy hyp concl.term := by
  obtain ⟨Γ, names, hs, p, direct, rfl, rfl⟩ := exists_sequent (E := E) hyp concl boolean booleans
  have single : ∀ q ∈ p :: hs, ∃ u : T allConstants.frame Γ bool, Plain allConstants u ∧
      SameProposition policy (names.term allConstants q) (names.term allConstants u) := fun q mem => by
    obtain ⟨u, plain, equal⟩ := (direct q mem).written same
    have h := equal [] names.point ∅ (fun _ mem => absurd mem (Finset.notMem_empty _))
      fun _ mem => absurd mem List.not_mem_nil
    rw [sentence_equal, kind_bool] at h
    exact ⟨u, plain, h⟩
  obtain ⟨p', plain, sameP⟩ := single p List.mem_cons_self
  obtain ⟨hs', plains, into, back⟩ : ∃ hs' : List (T allConstants.frame Γ bool), (∀ u ∈ hs', Plain allConstants u) ∧
      (∀ q ∈ hs, ∃ u ∈ hs', SameProposition policy (names.term allConstants q) (names.term allConstants u)) ∧
        ∀ u ∈ hs', ∃ q ∈ hs, SameProposition policy (names.term allConstants q) (names.term allConstants u) := by
    have several := fun q mem => single q (List.mem_cons_of_mem p mem)
    clear single booleans boolean direct
    induction hs with
    | nil => exact ⟨[], fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil,
        fun _ mem => absurd mem List.not_mem_nil⟩
    | cons q hs ih =>
        obtain ⟨hs', plains, into, back⟩ := ih fun q mem => several q (List.mem_cons_of_mem _ mem)
        obtain ⟨u, plain, equal⟩ := several q List.mem_cons_self
        refine ⟨u :: hs', List.forall_mem_cons.mpr ⟨plain, plains⟩,
          List.forall_mem_cons.mpr ⟨⟨u, List.mem_cons_self, equal⟩, fun q mem => ?_⟩,
          List.forall_mem_cons.mpr ⟨⟨q, List.mem_cons_self, equal⟩, fun u mem => ?_⟩⟩
        · obtain ⟨u, inside, equal⟩ := into q mem
          exact ⟨u, List.mem_cons_of_mem _ inside, equal⟩
        · obtain ⟨q, inside, equal⟩ := back u mem
          exact ⟨q, List.mem_cons_of_mem _ inside, equal⟩
  have boolean_of : ∀ (us : List (T allConstants.frame Γ bool)), ∀ t ∈ (us.map (names.term allConstants)).toFinset,
      t.IsBool := fun us t mem => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rfl
  have assumed : ∀ {us : List (T allConstants.frame Γ bool)} {u}, u ∈ us →
      KernelProvable policy (us.map (names.term allConstants)).toFinset (names.term allConstants u).term :=
    fun {us u} inside => (KernelProvable.assume (names.term allConstants u) rfl).weaken
      (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem inside))) (boolean_of us)
  refine ⟨Γ, names, hs', p', ⟨List.forall_mem_cons.mpr ⟨plain, plains⟩, sameP, fun t mem => ?_, fun u mem => ?_⟩,
    fun C => ?_⟩
  · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact into q inside
  · obtain ⟨q, inside, equal⟩ := back u mem
    exact ⟨_, List.mem_toFinset.mpr (List.mem_map_of_mem inside), equal⟩
  · rw [same.agreement allConstants C names hs' p' (List.forall_mem_cons.mpr ⟨plain, plains⟩)]
    constructor
    · intro proved
      refine replace_hypotheses ((sameP.sym.eqMp proved).congr_hyp (Finset.empty_union _)) (fun t mem => ?_) (boolean_of hs)
      obtain ⟨u, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      obtain ⟨q, member, equal⟩ := back u inside
      exact (equal.eqMp (assumed member)).congr_hyp (Finset.empty_union _)
    · intro proved
      refine replace_hypotheses ((sameP.eqMp proved).congr_hyp (Finset.empty_union _)) (fun t mem => ?_) (boolean_of hs')
      obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      obtain ⟨u, member, equal⟩ := into q inside
      exact (equal.sym.eqMp (assumed member)).congr_hyp (Finset.empty_union _)

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
