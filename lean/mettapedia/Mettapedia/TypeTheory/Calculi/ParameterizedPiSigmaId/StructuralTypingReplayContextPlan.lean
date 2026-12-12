module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralTypingReplay
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution
public import Mettapedia.Data.List.CheckedUnion

/-! # The context requirements of structural replay

For fixed rules, conversion policy, subject, type and evidence, only variable
leaves consult the ambient context. All remaining conditions can be evaluated
during preparation. Beneath a binder, an older lookup is weakened. A required
type descends to the older scope precisely when it is recovered by weakening
its opening. This retains the exact Boolean verdict even on ill-typed input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralTypingReplay

open FormationSensitive

variable {Head : Type} {ConversionCode : Nat → Type} {n : Nat}

/-- A statically refused judgment or an ordered list of required lookup values. -/
abbrev ContextPlan (Head : Type) (n : Nat) := Option (List (Fin n × Tm Head n))

namespace ContextPlan

def accepts [DecidableEq Head] (Γ : Ctx Head n) : ContextPlan Head n → Bool
  | none => false
  | some conditions => conditions.all fun (i, type) => decide (type = Ctx.lookup Γ i)

def guard (b : Bool) : ContextPlan Head n := if b then some [] else none

def both (left right : ContextPlan Head n) : ContextPlan Head n := do
  return (← left) ++ (← right)

@[simp] theorem accepts_none [DecidableEq Head] (Γ : Ctx Head n) :
    accepts Γ none = false := rfl

@[simp] theorem accepts_singleton [DecidableEq Head] (Γ : Ctx Head n) (slot : Fin n) (type : Tm Head n) :
    accepts Γ (some [(slot, type)]) = decide (type = Ctx.lookup Γ slot) := by
  simp [accepts]

theorem accepts_some_iff [DecidableEq Head] (Γ : Ctx Head n) (entries : List (Fin n × Tm Head n)) :
    accepts Γ (some entries) = true ↔ ∀ e ∈ entries, e.2 = Ctx.lookup Γ e.1 := by
  simp [accepts, List.all_eq_true]

@[simp] theorem accepts_guard [DecidableEq Head] (Γ : Ctx Head n) (b : Bool) :
    accepts Γ (guard b) = b := by cases b <;> rfl

@[simp] theorem accepts_both [DecidableEq Head] (Γ : Ctx Head n) (left right : ContextPlan Head n) :
    accepts Γ (both left right) = (accepts Γ left && accepts Γ right) := by
  cases left <;> cases right <;> simp [both, accepts, List.all_append]

/-- Pull a required lookup back through extension of the context by `A`. -/
def pull [DecidableEq Head] (A : Tm Head n) (slot : Fin (n + 1)) (type : Tm Head (n + 1)) :
    ContextPlan Head n :=
  Fin.cases (guard (decide (type = rename wk A))) (fun older =>
    let lower := inst0 A type
    if type = rename wk lower then some [(older, lower)] else none) slot

theorem accepts_pull [DecidableEq Head] (Γ : Ctx Head n) (A : Tm Head n)
    (slot : Fin (n + 1)) (type : Tm Head (n + 1)) :
    accepts Γ (pull A slot type) = decide (type = Ctx.lookup (.snoc Γ A) slot) := by
  refine Fin.cases ?_ (fun older => ?_) slot
  · change accepts Γ (guard (decide (type = rename wk A))) = _
    rw [accepts_guard]
    exact decide_eq_decide.mpr Iff.rfl
  · simp only [pull, Fin.cases_succ, Ctx.lookup_snoc_succ]
    split <;> rename_i image
    · simp only [accepts, List.all_cons, List.all_nil, Bool.and_true]
      apply decide_eq_decide.mpr
      constructor
      · intro found
        exact image.trans (congrArg (rename wk) found)
      · intro found
        rw [found, inst0_rename_wk]
    · have impossible : type ≠ rename wk (Ctx.lookup Γ older) := by
        intro found
        apply image
        rw [found, inst0_rename_wk]
      exact (decide_eq_false impossible).symm

@[simp] theorem pull_weakened [DecidableEq Head] (A required : Tm Head n) (i : Fin n) :
    pull A i.succ (rename wk required) = some [(i, required)] := by
  simp [pull, inst0_rename_wk]

def underBinder [DecidableEq Head] (A : Tm Head n) : ContextPlan Head (n + 1) → ContextPlan Head n
  | none => none
  | some entries => entries.foldr (fun e rest => both (pull A e.1 e.2) rest) (some [])

@[simp] theorem accepts_underBinder [DecidableEq Head] (Γ : Ctx Head n) (A : Tm Head n)
    (plan : ContextPlan Head (n + 1)) : accepts Γ (underBinder A plan) = accepts (.snoc Γ A) plan := by
  cases plan with
  | none => rfl
  | some entries =>
    induction entries with
    | nil => rfl
    | cons e tail ih =>
      change accepts Γ (both (pull A e.1 e.2) (underBinder A (some tail))) =
        (decide (e.2 = Ctx.lookup (.snoc Γ A) e.1) && accepts (.snoc Γ A) (some tail))
      rw [accepts_both, accepts_pull, ih]

/-- Repeated demands for a slot can share one comparison if they agree on
the type. Incompatible values for the same slot reject every context. -/
def compatible [DecidableEq Head] (x y : Fin n × Tm Head n) : Bool :=
  decide (x.1 = y.1 → x.2 = y.2)

private theorem compatible_refl [DecidableEq Head] (x : Fin n × Tm Head n) : compatible x x = true := by
  simp [compatible]

private theorem compatible_symm [DecidableEq Head] (x y : Fin n × Tm Head n) :
    compatible x y = compatible y x :=
  decide_eq_decide.mpr ⟨fun h same => (h same.symm).symm, fun h same => (h same.symm).symm⟩

def compact [DecidableEq Head] (plan : ContextPlan Head n) : ContextPlan Head n :=
  plan.bind (List.unionCompatible? compatible [])

theorem accepts_compact [DecidableEq Head] (Γ : Ctx Head n) (plan : ContextPlan Head n) :
    accepts Γ (compact plan) = accepts Γ plan := by
  cases plan with
  | none => rfl
  | some entries =>
    change accepts Γ (List.unionCompatible? compatible [] entries) = accepts Γ (some entries)
    apply Bool.eq_iff_iff.mpr
    cases joined : List.unionCompatible? compatible [] entries with
    | some result =>
      rw [accepts_some_iff, accepts_some_iff]
      have same (e) : e ∈ result ↔ e ∈ entries := by
        simpa only [List.not_mem_nil, false_or] using List.unionCompatible?_mem_iff _ _ _ _ joined e
      simp only [same]
    | none =>
      constructor
      · intro h; cases h
      · intro accepted
        have reads := (accepts_some_iff Γ entries).mp accepted
        have consistent : List.AllCompatible compatible ([] ++ entries) := by
          intro x hx y hy
          apply decide_eq_true
          intro coincident
          exact (reads x hx).trans ((congrArg (Ctx.lookup Γ) coincident).trans (reads y hy).symm)
        have success := (List.unionCompatible?_isSome_iff compatible compatible_refl compatible_symm
          [] entries (by simp [List.AllCompatible])).mpr consistent
        simp [joined] at success

/-- At most one comparison remains per ambient slot, irrespective of how
many times the supplied certificate visited it or how deeply it was bound. -/
theorem compact_length_le [DecidableEq Head] {plan : ContextPlan Head n} {remaining}
    (ready : compact plan = some remaining) : remaining.length ≤ n := by
  obtain ⟨entries, _, joined⟩ := Option.bind_eq_some_iff.mp ready
  have compatibleEntries := List.unionCompatible?_allCompatible compatible compatible_refl compatible_symm
    [] entries remaining (by simp [List.AllCompatible]) joined
  have distinct := List.unionCompatible?_nodup compatible [] entries remaining (by simp) joined
  have slots : (remaining.map Prod.fst).Nodup := distinct.map_on fun x hx y hy same =>
    Prod.ext same ((of_decide_eq_true (compatibleEntries x hx y hy)) same)
  simpa only [List.length_map, List.length_finRange] using
    slots.length_le_of_subset (fun slot _ => List.mem_finRange slot)

example : compact (some [(0, .head true), (0, .head false)] : ContextPlan Bool 1) = none := by decide +kernel

example : compact (some [(0, .head true), (0, .head true)] : ContextPlan Bool 1) =
    some [(0, .head true)] := by decide +kernel

/-- Opening with the binder type alone could make a captured index look
valid. The weakening check rejects that obligation before inspecting `Γ`. -/
example :
    let Γ : Ctx Unit 1 := .snoc .nil (.head ())
    let A : Tm Unit 1 := .head ()
    inst0 A (.var 0) = Γ.lookup 0 ∧ pull A (1 : Fin 2) (.var 0) = none := by decide +kernel

end ContextPlan

variable (R : Rules Head) [DecidableEq Head] [DecidableRel R.headTyping]
  [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative]
variable (conversionCheck : {n : Nat} → ConversionCode n → Tm Head n → Tm Head n → Bool)

open ContextPlan (guard both underBinder)

/-- The operations on observations of a typing derivation. A stored static
test can be skipped entirely by an observer of variable accesses. -/
structure ContextAlgebra (Head : Type) (Value : Nat → Type) where
  fixed : {n : Nat} → (Unit → Bool) → Value n
  lookup : {n : Nat} → Fin n → Tm Head n → Value n
  and : {n : Nat} → Value n → Value n → Value n
  underBinder : {n : Nat} → Tm Head n → Value (n + 1) → Value n

/-- Traverse the rule premises in their actual scopes. Declaration formation
is a closed test, so it never introduces a lookup in the caller's context. -/
def observeContext {Value : Nat → Type} (algebra : ContextAlgebra Head Value)
    {n : Nat} (subject type : Tm Head n) : Code Head ConversionCode n → Value n
  | .headType => match subject, type with
    | .head h, .head u => algebra.fixed (fun _ => decide (R.headTyping h u))
    | _, _ => algebra.fixed (fun _ => false)
  | .var => match subject with
    | .var i => algebra.lookup i type
    | _ => algebra.fixed (fun _ => false)
  | .const u formation => match subject with
    | .const name => algebra.fixed (fun _ => match R.constantType name with
      | none => false
      | some declared => decide (R.isUniverse u) && check R conversionCheck .nil declared (.head u) formation &&
          decide (type = liftClosed declared))
    | _ => algebra.fixed (fun _ => false)
  | .piForm u v domain body => match subject, type with
    | .pi A B, .head w =>
      algebra.and (algebra.fixed (fun _ => decide (R.isUniverse u) && decide (R.isUniverse v) && decide (R.join u v w)))
        (algebra.and (observeContext algebra A (.head u) domain) (algebra.underBinder A (observeContext algebra B (.head v) body)))
    | _, _ => algebra.fixed (fun _ => false)
  | .sigmaForm u v domain body => match subject, type with
    | .sigma A B, .head w =>
      algebra.and (algebra.fixed (fun _ => decide (R.isUniverse u) && decide (R.isUniverse v) && decide (R.join u v w)))
        (algebra.and (observeContext algebra A (.head u) domain) (algebra.underBinder A (observeContext algebra B (.head v) body)))
    | _, _ => algebra.fixed (fun _ => false)
  | .lamIntro u formation body => match subject, type with
    | .lam term, .pi A B => algebra.and (algebra.fixed (fun _ => decide (R.isUniverse u)))
        (algebra.and (observeContext algebra (.pi A B) (.head u) formation) (algebra.underBinder A (observeContext algebra term B body)))
    | _, _ => algebra.fixed (fun _ => false)
  | .appElim A B function argument => match subject with
    | .app f a => algebra.and (algebra.and (observeContext algebra f (.pi A B) function) (observeContext algebra a A argument))
        (algebra.fixed (fun _ => decide (type = inst0 a B)))
    | _ => algebra.fixed (fun _ => false)
  | .pairIntro u formation first second => match subject, type with
    | .pair a b, .sigma A B => algebra.and (algebra.fixed (fun _ => decide (R.isUniverse u)))
        (algebra.and (observeContext algebra (.sigma A B) (.head u) formation)
          (algebra.and (observeContext algebra a A first) (observeContext algebra b (inst0 a B) second)))
    | _, _ => algebra.fixed (fun _ => false)
  | .fstElim B pair => match subject with
    | .fst p => observeContext algebra p (.sigma type B) pair
    | _ => algebra.fixed (fun _ => false)
  | .sndElim A B pair => match subject with
    | .snd p => algebra.and (observeContext algebra p (.sigma A B) pair) (algebra.fixed (fun _ => decide (type = inst0 (.fst p) B)))
    | _ => algebra.fixed (fun _ => false)
  | .idForm u formation left right => match subject, type with
    | .id A a b, .head w => algebra.and (algebra.fixed (fun _ => decide (R.isUniverse u))) (algebra.and (observeContext algebra A (.head u) formation)
        (algebra.and (observeContext algebra a A left) (algebra.and (observeContext algebra b A right) (algebra.fixed (fun _ => decide (w = u))))))
    | _, _ => algebra.fixed (fun _ => false)
  | .reflIntro A term => match subject with
    | .refl a => algebra.and (observeContext algebra a A term) (algebra.fixed (fun _ => decide (type = .id A a a)))
    | _ => algebra.fixed (fun _ => false)
  | .cumul u term => match type with
    | .head v => algebra.and (observeContext algebra subject (.head u) term) (algebra.fixed (fun _ => decide (R.cumulative u v)))
    | _ => algebra.fixed (fun _ => false)
  | .convert A u source formation conversion =>
    algebra.and (algebra.fixed (fun _ => decide (R.isUniverse u))) (algebra.and (observeContext algebra subject A source)
      (algebra.and (observeContext algebra type (.head u) formation) (algebra.fixed (fun _ => conversionCheck conversion A type))))

/-- Two interpretations of the same scoped derivation are related whenever
the four observation operations preserve the relation. -/
theorem observeContext_rel {Left Right : Nat → Type} (a : ContextAlgebra Head Left) (b : ContextAlgebra Head Right)
    (rel : {k : Nat} → Left k → Right k → Prop)
    (fixed : ∀ {k} (test : Unit → Bool), @rel k (a.fixed test) (b.fixed test))
    (lookup : ∀ {k} (i : Fin k) (t : Tm Head k), rel (a.lookup i t) (b.lookup i t))
    (conj : ∀ {k} {p q : Left k} {r s : Right k}, rel p r → rel q s → rel (a.and p q) (b.and r s))
    (binder : ∀ {k} (A : Tm Head k) {p q}, rel p q → rel (a.underBinder A p) (b.underBinder A q))
    {n : Nat} (code : Code Head ConversionCode n) :
    ∀ subject type, rel (observeContext R conversionCheck a subject type code)
      (observeContext R conversionCheck b subject type code) := by
  induction code with
  | convert A u left formation conversion ihLeft ihFormation =>
    intro s t
    exact conj (fixed _) (conj (ihLeft s A) (conj (ihFormation t (.head u)) (fixed _)))
  | cumul u term ih =>
    intro s t
    cases t <;> first | exact fixed _ | exact conj (ih _ _) (fixed _)
  | idForm u formation left right ihFormation ihLeft ihRight =>
    intro s t
    cases s <;> first | exact fixed _ | (cases t <;> first | exact fixed _ |
      exact conj (fixed _) (conj (ihFormation _ _) (conj (ihLeft _ _) (conj (ihRight _ _) (fixed _)))))
  | _ =>
    intro subject type
    cases subject <;> first | exact fixed _ | exact lookup _ _ |
      (cases type <;> simp only [observeContext] <;> solve_by_elim (maxDepth := 8) [fixed, lookup, conj, binder])

def planAlgebra
    (combine : {k : Nat} → ContextPlan Head k → ContextPlan Head k → ContextPlan Head k) :
    ContextAlgebra Head (ContextPlan Head) where
  fixed test := guard (test ())
  lookup i type := some [(i, type)]
  and := combine
  underBinder := underBinder

def prepareContextWith (combine : {k : Nat} → ContextPlan Head k → ContextPlan Head k → ContextPlan Head k)
    {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n) : ContextPlan Head n :=
  observeContext R conversionCheck (planAlgebra combine) subject type code

/-- The prepared conditions characterize exactly the contexts in which the
original supplied certificate replays successfully. The equality also
preserves every rejection. -/
theorem accepts_prepareContextWith
    (combine : {k : Nat} → ContextPlan Head k → ContextPlan Head k → ContextPlan Head k)
    (correct : ∀ {k} (Γ : Ctx Head k) (p q : ContextPlan Head k),
      ContextPlan.accepts Γ (combine p q) = (ContextPlan.accepts Γ p && ContextPlan.accepts Γ q))
    {n : Nat} (code : Code Head ConversionCode n) :
    ∀ (Γ : Ctx Head n) (subject type : Tm Head n),
      ContextPlan.accepts Γ (prepareContextWith R conversionCheck combine subject type code) =
        check R conversionCheck Γ subject type code := by
  simp only [prepareContextWith, planAlgebra]
  induction code with
  | const u formation ih =>
    intro Γ subject type
    cases subject <;> simp only [observeContext, check, ContextPlan.accepts_guard]
    rename_i name
    cases h : R.constantType name <;> rfl
  | convert A u left formation conversion ihLeft ihFormation =>
    intro Γ subject type
    simp only [observeContext, check, ContextPlan.accepts_guard, correct,
      ihLeft, ihFormation, Bool.and_assoc]
  | cumul u term ih =>
    intro Γ subject type
    cases type <;> simp only [observeContext, check, ContextPlan.accepts_guard,
      correct, ih]
  | _ =>
    intro Γ subject type
    cases subject <;> simp only [observeContext, check]
    all_goals first | rfl | (cases type <;> first | rfl |
      simp_all only [ContextPlan.accepts_guard,
        ContextPlan.accepts_underBinder, ContextPlan.accepts_singleton, Bool.and_assoc])

/-- The occurrence list records the demands obtained from the certificate
before repeated tests of the same ambient slot are combined. -/
def prepareContext {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n) : ContextPlan Head n :=
  prepareContextWith R conversionCheck both subject type code

theorem accepts_prepareContext {n : Nat} (code : Code Head ConversionCode n) (Γ : Ctx Head n)
    (subject type : Tm Head n) :
    ContextPlan.accepts Γ (prepareContext R conversionCheck subject type code) =
      check R conversionCheck Γ subject type code :=
  accepts_prepareContextWith R conversionCheck both ContextPlan.accepts_both code Γ subject type

/-- Prepare once and compare at most one required type per ambient slot
when replaying the supplied term in a different context of the same scope. -/
def prepareTyping {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n) : ContextPlan Head n :=
  ContextPlan.compact (prepareContextWith R conversionCheck
    (fun p q => ContextPlan.compact (both p q)) subject type code)

theorem accepts_prepareTyping {n : Nat} (Γ : Ctx Head n) (subject type : Tm Head n)
    (code : Code Head ConversionCode n) :
    ContextPlan.accepts Γ (prepareTyping R conversionCheck subject type code) =
      check R conversionCheck Γ subject type code :=
  (ContextPlan.accepts_compact Γ _).trans
    (accepts_prepareContextWith R conversionCheck _ (fun Γ p q =>
      (ContextPlan.accepts_compact Γ (both p q)).trans (ContextPlan.accepts_both Γ p q))
      code Γ subject type)

/-- In the identity function over an ambient type variable, checking the
domain and checking the weakened codomain require the same outer lookup.
The bound variable in the body imposes no further condition. -/
theorem prepare_identity (slot : Fin n) (u w : Head)
    (domainUniverse : R.isUniverse u) (functionUniverse : R.isUniverse w) (joined : R.join u u w) :
    prepareTyping R conversionCheck (.lam (.var 0)) (.pi (.var slot) (.var slot.succ))
      (.lamIntro w (.piForm u u .var .var) .var) = some [(slot, .head u)] := by
  simp [prepareTyping, prepareContextWith, observeContext, planAlgebra, ContextPlan.underBinder, ContextPlan.pull, ContextPlan.both,
    ContextPlan.guard, ContextPlan.compact, List.unionCompatible?, List.insertCompatible?,
    domainUniverse, functionUniverse, joined, Fin.cases_succ, rename, inst0, subst, wk]

#print axioms accepts_prepareTyping
#print axioms ContextPlan.accepts_compact
#print axioms ContextPlan.compact_length_le

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralTypingReplay
