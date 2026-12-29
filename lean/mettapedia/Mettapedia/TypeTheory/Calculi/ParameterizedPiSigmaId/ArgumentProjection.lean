module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-!
# Recovering implicit arguments from selected positions

An address names a field and a path in its type. It contains no candidate
argument. Paths enter product domains, identity fields and the arguments
of declared rigid heads. They never cross a binder.

On syntactic instances of a family of patterns, the addresses recover the
original substitution exactly when they cover every slot. On arbitrary
input they only propose a substitution. Publication still processes the
entire application, including fields the addresses never mention.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace ArgumentProjection

open FormationSensitiveElaboration

variable {Head : Type} {s n k : Nat}

inductive Path where
  | here
  | domain (rest : Path)
  | carrier (rest : Path)
  | left (rest : Path)
  | right (rest : Path)
  | fn (rest : Path)
  | arg (rest : Path)
  deriving DecidableEq

def read : Path → Tm Head n → Option (Tm Head n)
  | .here, t => some t
  | .domain p, .pi a _ => read p a
  | .carrier p, .id a _ _ => read p a
  | .left p, .id _ x _ => read p x
  | .right p, .id _ _ y => read p y
  | .fn p, .app f _ => read p f
  | .arg p, .app _ a => read p a
  | _, _ => none

/-- Only fields of a declared rigid application can supply a parameter.
The result of an arbitrary application might ignore its argument. -/
def rigid (allowed : DeclName → Bool) : Tm Head n → Bool
  | .const name => allowed name
  | .app f _ => rigid allowed f
  | _ => false

def slot (allowed : DeclName → Bool) : Path → Tm Head s → Option (Fin s)
  | .here, .var i => some i
  | .domain p, .pi a _ => slot allowed p a
  | .carrier p, .id a _ _ => slot allowed p a
  | .left p, .id _ x _ => slot allowed p x
  | .right p, .id _ _ y => slot allowed p y
  | .fn p, .app f _ => if rigid allowed f then slot allowed p f else none
  | .arg p, .app f a => if rigid allowed f then slot allowed p a else none
  | _, _ => none

variable {allowed : DeclName → Bool}

/-- The chosen occurrence survives even when the argument itself contains
binders or refers to arbitrary variables of the ambient context. -/
theorem read_subst (p : Path) (t : Tm Head s) (σ : Sub Head s n) {i : Fin s}
    (found : slot allowed p t = some i) :
    read p (subst σ t) = some (σ i) := by
  induction p generalizing t with
  | here =>
    cases t <;> simp [slot] at found
    subst i
    rfl
  | domain p ih | carrier p ih | left p ih | right p ih =>
    cases t <;> simp [slot] at found
    exact ih _ found
  | fn p ih =>
    cases t <;> simp [slot] at found
    exact ih _ found.2
  | arg p ih =>
    cases t <;> simp [slot] at found
    exact ih _ found.2

abbrev Hints (slots fields : Nat) := Fin slots → Fin fields × Path

variable (allowed : DeclName → Bool) (addresses : Hints s k) (patterns : Fin k → Tm Head s)

def Covers : Prop :=
  ∀ i, slot allowed (addresses i).2 (patterns (addresses i).1) = some i

def recover (inputs : Fin k → Tm Head n) : Option (Sub Head s n) :=
  Implicit.complete fun i =>
    if slot allowed (addresses i).2 (patterns (addresses i).1) = some i then
      read (addresses i).2 (inputs (addresses i).1)
    else none

private theorem complete_total (σ : Sub Head s n) :
    Implicit.complete (fun i => some (σ i)) = some σ := by
  induction s with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → Tm Head n) = σ := funext fun i => i.elim0
    simp [Implicit.complete, h]
  | succ s ih =>
    have h : (Fin.cases (σ 0) (fun i : Fin s => σ i.succ) : Fin (s + 1) → Tm Head n) = σ := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp [Implicit.complete, ih (fun i : Fin s => σ i.succ), h]

/-- On exact instances, one address per missing parameter suffices.
A stale address at any position blocks the whole proposal. -/
theorem recover_iff (σ τ : Sub Head s n) :
    recover allowed addresses patterns (subst σ ∘ patterns) = some τ ↔
      Covers allowed addresses patterns ∧ τ = σ := by
  constructor
  · intro h
    have result := Implicit.complete_sound h
    have each (i : Fin s) :
        slot allowed (addresses i).2 (patterns (addresses i).1) = some i ∧ τ i = σ i := by
      have atI := result i
      split at atI
      · next found =>
        refine ⟨found, ?_⟩
        exact Option.some.inj (atI.symm.trans (read_subst _ _ σ found))
      · contradiction
    exact ⟨fun i => (each i).1, funext fun i => (each i).2⟩
  · rintro ⟨cover, rfl⟩
    unfold recover
    convert complete_total τ using 2
    funext i
    rw [ite_eq_left (cover i)]
    exact read_subst _ _ τ (cover i)

/-- Two instances are determined by just the addressed subterms, even
when some slot occurs many times. -/
theorem determined (covered : Covers allowed addresses patterns)
    (σ τ : Sub Head s n) :
    (∀ i, read (addresses i).2 (subst σ (patterns (addresses i).1)) =
          read (addresses i).2 (subst τ (patterns (addresses i).1))) ↔ σ = τ := by
  constructor
  · intro agree
    funext i
    exact Option.some.inj (((read_subst _ _ σ (covered i)).symm.trans (agree i)).trans
      (read_subst _ _ τ (covered i)))
  · rintro rfl _
    rfl

section Layout

variable (domains : Fin s → Tm Head s)

/-- A target, if supplied, is visible before the right-to-left scan.
A hidden input cannot itself provide evidence for another omission. -/
def Visible (target : Option (Tm Head s)) (i : Fin s) : Prop :=
  (∀ t ∈ target, ∀ p, slot allowed p t ≠ some i) ∧
  ∀ j : Fin s, j < i → Visible target j → ∀ p, slot allowed p (domains j) ≠ some i
termination_by i.val

theorem hidden_iff (target : Option (Tm Head s)) (i : Fin s) :
    ¬Visible allowed domains target i ↔
      (∃ t ∈ target, ∃ p, slot allowed p t = some i) ∨
      ∃ j : Fin s, j < i ∧ Visible allowed domains target j ∧
        ∃ p, slot allowed p (domains j) = some i := by
  rw [Visible, not_and_or]
  push Not
  rfl

/-- Agreement on the expected result and the written operands with
their types determines every argument of an exact instance. -/
theorem visible_iff (target : Option (Tm Head s)) (σ τ : Sub Head s n) :
    ((∀ t ∈ target, subst σ t = subst τ t) ∧
      ∀ i, Visible allowed domains target i →
        σ i = τ i ∧ subst σ (domains i) = subst τ (domains i)) ↔ σ = τ := by
  constructor
  · rintro ⟨result, agree⟩
    funext i
    by_cases h : Visible allowed domains target i
    · exact (agree i h).1
    apply Option.some.inj
    rcases (hidden_iff allowed domains target i).mp h with ⟨t, seen, p, found⟩ | ⟨j, _, shown, p, found⟩
    · rw [← read_subst _ _ σ found, result t seen, read_subst _ _ τ found]
    · rw [← read_subst _ _ σ found, (agree j shown).2, read_subst _ _ τ found]
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

abbrev Written := Visible allowed domains none

theorem omitted_iff (i : Fin s) :
    ¬Written allowed domains i ↔
      ∃ j : Fin s, j < i ∧ Written allowed domains j ∧
        ∃ p, slot allowed p (domains j) = some i := by
  simpa [Written] using hidden_iff allowed domains none i

theorem written_iff (σ τ : Sub Head s n) :
    (∀ i, Written allowed domains i →
      σ i = τ i ∧ subst σ (domains i) = subst τ (domains i)) ↔ σ = τ := by
  simpa [Written] using visible_iff allowed domains none σ τ
end Layout

/-- In a computed field such as the list obtained by plugging a cell
into a context, opening the producer recovers its argument in slot zero
and keeps all the old slots. The argument can itself have free variables. -/
theorem open_fields (σ : Sub Head s n) (x : Tm Head n) (body : Tm Head (s+1)) :
    inst0 x (subst (liftSub σ) body) = subst (Fin.cases x σ) body := by
  rw [inst0, subst_comp]
  apply subst_ext
  intro i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    exact inst0_rename_wk x (σ j)

/-- A family of beta steps can reveal the fields used for recovery.
The same coverage criterion is necessary even after the steps. This
cannot recover the argument of a function that ignores it everywhere. -/
theorem beta_recover_iff (root : RootComputation Head) (eq : Head → Head → Prop)
    (paths : Hints (s+1) k) (bodies : Fin k → Tm Head (s+1))
    (σ : Sub Head s n) (x : Tm Head n) (τ : Sub Head (s+1) n) :
    let fields := fun j => inst0 x (subst (liftSub σ) (bodies j))
    (∀ j, StepCore root eq (.app (.lam (subst (liftSub σ) (bodies j))) x) (fields j)) ∧
    (recover allowed paths bodies fields = some τ ↔
      Covers allowed paths bodies ∧ τ 0 = x ∧ ∀ i, τ i.succ = σ i) := by
  refine ⟨fun _ => .betaPi _ _, ?_⟩
  have exposed : (fun j => inst0 x (subst (liftSub σ) (bodies j))) =
      subst (Fin.cases x σ) ∘ bodies := funext fun j => open_fields σ x (bodies j)
  rw [exposed, recover_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨first, rest⟩
    exact funext fun i => Fin.cases first rest i

/-- Paths to variables that do not cross a binder. Checking an address
with `slot` also guards every application by its declared head. -/
def positionsIn : Tm Head s → List Path
  | .var _ => [.here]
  | .pi a _ => (positionsIn a).map .domain
  | .id a x y => (positionsIn a).map .carrier ++
      (positionsIn x).map .left ++ (positionsIn y).map .right
  | .app f x => (positionsIn f).map .fn ++ (positionsIn x).map .arg
  | _ => []

private theorem position_mem {p : Path} {t : Tm Head s} {i : Fin s}
    (found : slot allowed p t = some i) : p ∈ positionsIn t := by
  induction p generalizing t with
  | here => cases t <;> simp [slot, positionsIn] at *
  | domain p ih | carrier p ih | left p ih | right p ih =>
    cases t <;> simp [slot] at found
    simp [positionsIn, ih found]
  | fn p ih | arg p ih =>
    cases t <;> simp [slot] at found
    simp [positionsIn, ih found.2]

/-- Search the declared second-field type, then read the same position
of the proposed instance. An occurrence under a binder is ineligible. -/
def fromSecond (body : Tm Head (n+1)) (offered : Tm Head n) : Option (Tm Head n) := do
  let p ← (positionsIn body).find? fun p => slot allowed p body == some 0
  read p offered

/-- On exact instances the search succeeds iff a visible occurrence of
the bound variable exists. Every such occurrence gives the original term,
including its references to variables in the surrounding context. -/
theorem fromSecond_iff (body : Tm Head (n+1)) (x y : Tm Head n) :
    fromSecond allowed body (inst0 x body) = some y ↔
      (∃ p, slot allowed p body = some 0) ∧ x = y := by
  unfold fromSecond
  cases h : (positionsIn body).find? (fun p => slot allowed p body == some 0) with
  | none =>
    have absent : ¬∃ p, slot allowed p body = some 0 := by
      rintro ⟨p, hp⟩
      exact List.find?_eq_none.mp h p (position_mem allowed hp) (beq_iff_eq.mpr hp)
    simp [absent]
  | some p =>
    have picked := List.find?_some h
    have found : slot allowed p body = some 0 := by simpa using picked
    have seen : ∃ q, slot allowed q body = some 0 := ⟨p, found⟩
    change read p (subst (subst0 x) body) = some y ↔ _
    rw [read_subst p body (subst0 x) found]
    simp [seen, subst0]

section Publication

variable [DecidableEq Head] (R : Rules Head)
    [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
    [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative]
    [DecidableRel R.headEq]
    (decoder : StructuralConversionCode.RootDecoder R.computation)
    (choices : Choices Head decoder.Code)
    (fuel : Nat) (context : Ctx Head n) (telescope : Ctx Head s)
    (fn : Tm Head n) (args : List (Tm Head n)) (expected : Tm Head n)

/-- An untrusted producer may supply arbitrary paths and field types.
The actual function, arguments and target remain the caller's. -/
def publish (inputs : Fin k → Tm Head n) :
    Option (Implicit.Result Head decoder.Code s n) := do
  let σ ← recover allowed addresses patterns inputs
  let submission ← elaborate R decoder choices fuel context
    (Implicit.render telescope σ fn args) expected
  return ⟨σ, submission⟩

theorem publish_sound {inputs : Fin k → Tm Head n}
    {result : Implicit.Result Head decoder.Code s n}
    (made : publish allowed addresses patterns R decoder choices fuel context telescope
      fn args expected inputs = some result) :
    FormationSensitive.Judgment R context
      (Implicit.render telescope result.substitution fn args) expected := by
  cases h : recover allowed addresses patterns inputs with
  | none => simp [publish, h] at made
  | some σ =>
    cases er : elaborate R decoder choices fuel context
        (Implicit.render telescope σ fn args) expected with
    | none => simp [publish, h, er] at made
    | some submission =>
      have same : Implicit.Result.mk σ submission = result := by
        simpa [publish, h, er] using made
      subst result
      exact elaborate_sound R decoder choices _ _ _ _ _ er

/-- At every allowance the same complete application is presented to
the producer. This preserves a failed attempt as well as a successful
submission, including the actual proof code produced on success. -/
theorem publish_eq_explicit (covered : Covers allowed addresses patterns) (σ : Sub Head s n) :
    publish allowed addresses patterns R decoder choices fuel context telescope fn args
        expected (subst σ ∘ patterns) =
      (elaborate R decoder choices fuel context (Implicit.render telescope σ fn args)
        expected).map (Implicit.Result.mk σ) := by
  simp [publish, (recover_iff allowed addresses patterns σ σ).mpr ⟨covered, rfl⟩]
  cases elaborate R decoder choices fuel context (Implicit.render telescope σ fn args) expected <;> rfl

/-- The inferred type is a hint. The caller still supplies the second
field and the requested type, and the checker sees the complete pair. -/
def publishPair (domain : Tm Head n) (body : Tm Head (n+1)) (second offered : Tm Head n) :
    Option (Tm Head n × Submission Head decoder.Code n) := do
  let first ← fromSecond allowed body offered
  let code ← elaborate R decoder choices fuel context (.pair first second) (.sigma domain body)
  return (first, code)

theorem publishPair_sound {domain second offered first : Tm Head n} {body : Tm Head (n+1)}
    {code : Submission Head decoder.Code n}
    (accepted : publishPair allowed R decoder choices fuel context domain body second offered =
      some (first, code)) :
    FormationSensitive.Judgment R context (.pair first second) (.sigma domain body) := by
  cases h : fromSecond allowed body offered with
  | none => simp [publishPair, h] at accepted
  | some a =>
    cases e : elaborate R decoder choices fuel context (.pair a second) (.sigma domain body) with
    | none => simp [publishPair, h, e] at accepted
    | some sub =>
      have same : (a, sub) = (first, code) := by simpa [publishPair, h, e] using accepted
      cases same
      exact elaborate_sound R decoder choices _ _ _ _ _ e

/-- Equality of submissions at each budget, including failure. -/
theorem publishPair_eq_explicit (domain first second : Tm Head n) (body : Tm Head (n+1))
    (visible : ∃ p, slot allowed p body = some 0) :
    publishPair allowed R decoder choices fuel context domain body second (inst0 first body) =
      (elaborate R decoder choices fuel context (.pair first second) (.sigma domain body)).map
        (Prod.mk first) := by
  have found := (fromSecond_iff allowed body first first).mpr ⟨visible, rfl⟩
  simp [publishPair, found]
  cases elaborate R decoder choices fuel context (.pair first second) (.sigma domain body) <;> rfl

end Publication

namespace Controls

/-- The state type can be read from the domain of a step relation.
The second slot is the index of a vector. -/
def shapes : Fin 2 → Tm Empty 2 :=
  ![.pi (.var 1) (.pi (.var 2) (.const `Sort)), .app (.app (.const `Vec) (.var 1)) (.var 0)]

def allowVector (name : DeclName) := decide (name = `Vec)

/-- In (A, x : A, y : Mark x) write A and y. Reading x from y
leaves no written x whose domain could also supply A. -/
def chain : Fin 3 → Tm Empty 3 :=
  ![.app (.const `Mark) (.var 1), .var 2, .const `Sort]

theorem chain_layout :
    Written (fun _ => true) chain 0 ∧ ¬Written (fun _ => true) chain 1 ∧
      Written (fun _ => true) chain 2 := by
  have last : Written (fun _ => true) chain 0 := by
    rw [Written, Visible]
    refine ⟨by simp, ?_⟩
    intro j lt
    exact absurd lt (Fin.not_lt_zero j)
  have middle : ¬Written (fun _ => true) chain 1 :=
    (omitted_iff ..).mpr ⟨0, by decide, last, .arg .here, rfl⟩
  refine ⟨last, middle, ?_⟩
  rw [Written, Visible]
  refine ⟨by simp, ?_⟩
  intro j lt shown p
  have hj : j = 0 := by
    by_contra hn
    exact middle (by rwa [show j = 1 by omega] at shown)
  subst j
  cases p with
  | here | domain | carrier | left | right => simp [chain, slot]
  | fn q | arg q => cases q <;> simp [chain, slot, rigid]

def positions : Hints 2 2 := ![(1, .arg .here), (0, .domain .here)]

theorem covered : Covers allowVector positions shapes := by
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => z.elim0) j) i
  · simp [positions, shapes, slot, rigid, allowVector]
  · rfl

theorem recover_both (σ : Sub Empty 2 n) :
    recover allowVector positions shapes (subst σ ∘ shapes) = some σ :=
  (recover_iff ..).mpr ⟨covered, rfl⟩

/-- A revised vector declaration moves the index. The old address
would now read the state type twice. The revision is detected before use. -/
def swapped : Fin 2 → Tm Empty 2 :=
  ![shapes 0, .app (.app (.const `Vec) (.var 0)) (.var 1)]

theorem stale (inputs : Fin 2 → Tm Empty n) :
    recover allowVector positions swapped inputs = none := by
  cases h : recover allowVector positions swapped inputs with
  | none => rfl
  | some σ =>
    have bad := Implicit.complete_sound h 0
    have misplaced : slot allowVector (positions 0).2 (swapped (positions 0).1) ≠ some 0 :=
      by simp [positions, swapped, slot, rigid, allowVector]
    rw [ite_eq_right misplaced] at bad
    contradiction

/-- Reading an argument of an erasing application would not recover
it from its computed result. Both instances take a real beta step. -/
theorem erasure (root : RootComputation Empty) (eq : Empty → Empty → Prop) :
    let body : Tm Empty 1 := .const `Clock
    let erase := fun (x : Tm Empty 0) => Tm.app (.lam body) x
    erase (.lam (.var 0)) ≠ erase (.const `right) ∧
    StepCore root eq (erase (.lam (.var 0))) (.const `Clock) ∧
    StepCore root eq (erase (.const `right)) (.const `Clock) ∧
    slot allowVector (.arg .here)
      (.app (.lam (.const `Clock)) (.var 0) : Tm Empty 1) = none := by
  refine ⟨?_, .betaPi _ _, .betaPi _ _, by decide⟩
  intro h
  cases h

/-- Congruence has inputs A, B, f, x, y, p. Its result exposes the
carrier B. The proof type exposes A, x and y. Neither application of f
licenses recovery of its operand by inversion. -/
def congruenceResult : Tm Empty 6 :=
  .id (.var 4) (.app (.var 3) (.var 2)) (.app (.var 3) (.var 1))

theorem congruence_fields (σ : Sub Empty 6 n) :
    read (.carrier .here) (subst σ congruenceResult) = some (σ 4) ∧
    read (.left .here) (subst σ (.id (.var 5) (.var 2) (.var 1))) = some (σ 2) ∧
    slot allowVector (.left (.arg .here)) congruenceResult = none := by
  refine ⟨read_subst (allowed := allowVector) _ _ _ ?_,
    read_subst (allowed := allowVector) _ _ _ ?_, ?_⟩ <;> rfl

/-- The first endpoint suffices for a proposal. When the second endpoint
disagrees, no instantiation produces this type. Both endpoints still need
the full check. A variable only in a product body is out of reach. -/
theorem pair_conflict (x y : Tm Empty n) (diff : x ≠ y) :
    let both : Tm Empty (n+1) := .id (.const `A) (.var 0) (.var 0)
    let offered := Tm.id (.const `A) x y
    fromSecond allowVector both offered = some x ∧
    (∀ a, inst0 a both ≠ offered) ∧
    fromSecond allowVector (.pi (.const `A) (.var 1)) (.pi (.const `A) (.const `B) : Tm Empty n)
      = none := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fromSecond, positionsIn, slot, read]
  · intro a h
    change Tm.id (.const `A) a a = Tm.id (.const `A) x y at h
    exact diff ((Tm.id.inj h).2.1.symm.trans (Tm.id.inj h).2.2)
  · simp [fromSecond, positionsIn]

end Controls

#print axioms read_subst
#print axioms recover_iff
#print axioms determined
#print axioms visible_iff
#print axioms written_iff
#print axioms Controls.congruence_fields
#print axioms Controls.chain_layout
#print axioms beta_recover_iff
#print axioms publish_sound
#print axioms publish_eq_explicit
#print axioms fromSecond_iff
#print axioms publishPair_sound
#print axioms publishPair_eq_explicit
#print axioms Controls.recover_both
#print axioms Controls.stale
#print axioms Controls.erasure
#print axioms Controls.pair_conflict

end ArgumentProjection
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
