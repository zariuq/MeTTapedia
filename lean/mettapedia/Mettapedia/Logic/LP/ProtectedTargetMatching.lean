module

public import Mettapedia.Logic.LP.DirectionalMatching
public import Mettapedia.Logic.LP.Matching

/-!
# Rigid caller identities in a ground-target matching oracle

For a freshly opened rule, the exact caller variables can be encoded as
an additional, disjoint family of constants. Ordinary ground-target
matching then decides the same head application as protected open
matching. The token for a caller variable carries its identity; its
printed name alone is not enough. This is a correspondence between two
first-order matchers, not a change to the meaning of either.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ProtectedTargetMatching

universe u v
variable {σ : LPSignature.{u, u, v, u}}

def protectedSig (σ : LPSignature.{u, u, v, u}) : LPSignature.{u, u, v, u} :=
  { σ with constants := σ.constants ⊕ σ.vars }

/-- Local schema variables remain matchable; written constants occupy a
different summand from caller identities. -/
def schema : Term σ → Term (protectedSig σ)
  | .var x => .var x
  | .const c => .const (.inl c)
  | .app f args => .app f fun i => schema (args i)

def target : Term σ → GroundTerm (protectedSig σ)
  | .var x => .const (.inr x)
  | .const c => .const (.inl c)
  | .app f args => .app f fun i => target (args i)

def readback : Term (protectedSig σ) → Term σ
  | .var x => .var x
  | .const (.inl c) => .const c
  | .const (.inr x) => .var x
  | .app f args => .app f fun i => readback (args i)

theorem readback_target (value : Term σ) : readback (target value).toTerm = value := by
  induction value with
  | var | const => rfl
  | app f args ih => simp [target, GroundTerm.toTerm, readback, ih]

theorem readback_application (sub : Subst (protectedSig σ)) (pat : Term σ) :
    readback (sub.applyTerm (schema pat)) = Subst.applyTerm (fun x => readback (sub x)) pat := by
  induction pat with
  | var | const => rfl
  | app f args ih => simp [Subst.applyTerm, schema, readback, ih]

theorem target_application (sub : Subst σ) (pat : Term σ) :
    (target (sub.applyTerm pat)).toTerm =
      Subst.applyTerm (σ := protectedSig σ) (fun x => (target (sub x)).toTerm) (schema pat) := by
  induction pat with
  | var | const => rfl
  | app f args ih =>
      simp only [Subst.applyTerm, schema, target, GroundTerm.toTerm]
      exact congrArg (Term.app (σ := protectedSig σ) f) (funext ih)

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

instance : DecidableEq (protectedSig σ).vars := ‹DecidableEq σ.vars›
instance : DecidableEq (protectedSig σ).constants := inferInstanceAs (DecidableEq (σ.constants ⊕ σ.vars))
instance : DecidableEq (protectedSig σ).functionSymbols := ‹DecidableEq σ.functionSymbols›

def decideMatch (pat subject : Term σ) : Option (Subst σ) :=
  match matchTerm (schema pat) (target subject) with
  | .failure => none
  | .success answer => some fun x => readback (answer x)

theorem decideMatch_sound {pat value : Term σ} {answer : Subst σ}
    (accepted : decideMatch pat value = some answer) : answer.applyTerm pat = value := by
  unfold decideMatch at accepted
  cases h : matchTerm (schema pat) (target value) with
  | failure => simp [h] at accepted
  | success image =>
      have result := congrArg readback (matchTerm_sound _ _ image h)
      simp only [h] at accepted
      rw [readback_application, readback_target] at result
      exact (congrArg (fun s : Subst σ => s.applyTerm pat) (Option.some.inj accepted)).symm.trans result

theorem decideMatch_complete {pat value : Term σ} (answer : Subst σ)
    (matched : answer.applyTerm pat = value) : ∃ actual, decideMatch pat value = some actual := by
  have encoded := (target_application answer pat).symm.trans
    (congrArg (fun t => (target t).toTerm) matched)
  obtain ⟨actual, eq⟩ := matchTerm_complete (schema pat) (target value) _ encoded
  exact ⟨fun x => readback (actual x), by simp [decideMatch, eq]⟩

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- Restoring identity on the caller's variables is harmless exactly on
the fresh-frame side of the interface. -/
theorem protected_witness {pat value : Term σ} (answer : Subst σ)
    (apart : Disjoint pat.freeVars value.freeVars) (matched : answer.applyTerm pat = value) :
    ∃ actual : Subst σ,
      RigidUnification.Fixes (fun x => x ∈ DirectionalMatching.subjectVars [(pat, value)]) actual ∧
      DirectionalMatching.Matches actual [(pat, value)] := by
  let actual : Subst σ := fun x => if x ∈ value.freeVars then .var x else answer x
  refine ⟨actual, ?_, ?_⟩
  · intro x member
    have hv : x ∈ value.freeVars := by simpa [DirectionalMatching.subjectVars] using member
    simp [actual, hv]
  · intro pair member
    obtain rfl := List.mem_singleton.mp member
    have agree : ∀ x ∈ pat.freeVars, actual x = answer x := fun x hx =>
      ite_eq_right (fun hv => Finset.disjoint_left.mp apart hx hv)
    rw [Subst.applyTerm_congr agree, matched]

/-- The ground-target oracle is complete and sound for actual protected
open matching when the installed rule opens apart from the caller. -/
theorem agrees_with_directional {pat value : Term σ}
    (apart : Disjoint pat.freeVars value.freeVars) :
    (∃ a, decideMatch pat value = some a) ↔
      ∃ a, DirectionalMatching.matchMany [(pat, value)] = some a := by
  constructor
  · intro h
    obtain ⟨a, accepted⟩ := h
    obtain ⟨actual, fixed, matched⟩ := protected_witness a apart (decideMatch_sound accepted)
    exact DirectionalMatching.matchMany_complete _ actual fixed matched
  · rintro ⟨a, accepted⟩
    have matched := (DirectionalMatching.matchMany_sound _ a accepted).2
    exact decideMatch_complete a (matched (pat, value) (by simp))

/-- If both routes match, their pattern-variable images—and hence the
instance of every head-bound body—are the same. -/
theorem head_bound_body_exact {pat value body : Term σ} {encoded actual : Subst σ}
    (oracle : decideMatch pat value = some encoded)
    (direct : DirectionalMatching.matchMany [(pat, value)] = some actual)
    (bound : body.freeVars ⊆ pat.freeVars) :
    encoded.applyTerm body = actual.applyTerm body := by
  have matched := (DirectionalMatching.matchMany_sound _ actual direct).2
  apply Subst.applyTerm_congr
  intro x hx
  exact DirectionalMatching.images_equal_of_term_equal
    ((decideMatch_sound oracle).trans (matched (pat, value) (by simp)).symm) x (bound hx)

section Controls

abbrev two : LPSignature :=
  { constants := Bool, vars := Nat, relationSymbols := Unit,
    relationArity := fun _ => 0, functionSymbols := Unit, functionArity := fun _ => 2 }

def pair (left right : Term two) : Term two := .app () ![left, right]

private theorem apply_pair (sub : Subst two) (left right : Term two) :
    sub.applyTerm (pair left right) = pair (sub.applyTerm left) (sub.applyTerm right) := by
  apply congrArg (Term.app (σ := two) ())
  funext i
  fin_cases i <;> rfl

private theorem pair_args {a b c d : Term two} (eq : pair a b = pair c d) :
    a = c ∧ b = d := by
  have same := (Term.app.inj eq).2
  rw [heq_eq_eq] at same
  exact ⟨congrFun same 0, congrFun same 1⟩

/-- Two occurrences of one pattern variable may both read the caller's
same still-open variable. They may not merge two caller identities. -/
theorem repeated_caller_identity :
    (∃ result, decideMatch (pair (.var 0) (.var 0)) (pair (.var 7) (.var 7)) = some result ∧
      result 0 = .var 7) ∧
      decideMatch (pair (.var 0) (.var 0)) (pair (.var 7) (.var 8)) = none := by
  constructor
  · let sub : Subst two := fun _ => Term.var 7
    have witness : sub.applyTerm (pair (.var 0) (.var 0)) = pair (.var 7) (.var 7) :=
      apply_pair sub (.var 0) (.var 0)
    obtain ⟨a, h⟩ := decideMatch_complete _ witness
    have same := decideMatch_sound h
    rw [apply_pair] at same
    exact ⟨a, h, (pair_args same).1⟩
  · cases h : decideMatch (pair (.var 0) (.var 0)) (pair (.var 7) (.var 8)) with
    | none => rfl
    | some a =>
      have same := decideMatch_sound h
      rw [apply_pair] at same
      obtain ⟨left, right⟩ := pair_args same
      have bad : (Term.var 7 : Term two) = .var 8 := left.symm.trans right
      cases bad

theorem literal_does_not_instantiate_caller :
    decideMatch (σ := two) (.const true) (.var 7) = none := by
  cases h : decideMatch (σ := two) (.const true) (.var 7) with
  | none => rfl
  | some a =>
    have bad : (Term.const true : Term two) = .var 7 := decideMatch_sound h
    cases bad

/-- Without opening a fresh rule frame, interpreting both roles as
independent would incorrectly accept this example. -/
theorem opening_apart_is_necessary :
    (∃ a, decideMatch (σ := two) (.var 0) (pair (.var 0) (.const true)) = some a) ∧
      DirectionalMatching.matchMany (σ := two) [(.var 0, pair (.var 0) (.const true))] = none := by
  constructor
  · exact decideMatch_complete (fun _ => pair (.var 0) (.const true)) rfl
  · apply (DirectionalMatching.matchMany_none_iff _).mpr
    rintro ⟨a, fixed, matched⟩
    let subject := pair (.var 0) (.const true)
    let rule : Term two := .var 0
    have occurs : 0 ∈ subject.freeVars :=
      Term.mem_freeVars_app.mpr ⟨0, by simp [Term.freeVars]⟩
    have caller : 0 ∈ DirectionalMatching.subjectVars [(rule, subject)] :=
      (DirectionalMatching.mem_subjectVars _ _).mpr ⟨(rule, subject), by simp, occurs⟩
    have bad : (Term.var 0 : Term two) = subject :=
      (fixed 0 caller).symm.trans (matched (rule, subject) (by simp [subject, rule]))
    unfold subject pair at bad
    cases bad

end Controls

end Mettapedia.Logic.LP.ProtectedTargetMatching
