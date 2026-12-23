import Mettapedia.GSLT.Compilation.Correctness.OpenBodyImages

/-!
# Two ordered calls with a shared answer

Twice asks for a Return step at two different positions. The first
answer creates y, the second checks its agreement with y. Even if both
proofs have the same endpoints they occupy distinct caller slots.
The entire proof may itself be used under Box.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Twice

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open EngineCoded.Schematic.Uniform
open Conversion (Claim rules dataOf)
open CertifiedStages.Partitions (first)
open AuthoredStages AuthoredStages.Derived
open Body (ret returns box translate)

def same (t : Pattern) := Pattern.apply "Same" [t]
def asks := Premise.congruence (ret (.fvar "x")) (.fvar "y")
def rule : RewriteRule :=
  ⟨"Twice",[("x",.base "T"),("y",.base "T")],[asks,asks],same (.fvar "x"),done,none⟩

theorem declared (k : CollType) : (language k).rewrites[5]? = some rule := by
  cases k <;> decide +kernel

abbrev start := Inputs.schematic.start rule
def initial (x : Pattern) : Bindings := [("x",x)]
def assign (x y : Pattern) : Bindings := [("y",y),("x",x)]
def field (x y : Pattern) (w : Witness) :=
  Witness.premiseStep w y [("y",y)] (assign x y)
def proof (x y : Pattern) (d e : Witness) :=
  Witness.rule 5 (initial x) [field x y d,field x y e]

/-- At the second premise we must read x through the binding of y
and match the answer against that same binding. -/
def before (next : Bool) (x y : Pattern) := if next then assign x y else initial x
def frame (next : Bool) := if next then Inputs.schematic.next start else start

theorem entry (x : Pattern) :
    initial x ∈ Inputs.schematic.matchLeft rule (same x) := by
  change initial x ∈ [[("x",Substitution.liftBVars 0 0 x)]]
  rw [Substitution.liftBVars_zero]
  exact List.mem_singleton_self _

theorem sent (next : Bool) (x y : Pattern) :
    Inputs.schematic.request? (frame next) (before next x y) 0 (ret (.fvar "x")) (assign x y)
      = some (ret x) := by
  cases next <;>
    change some (ret (Substitution.liftBVars 0 0 x)) = _ <;>
    rw [Substitution.liftBVars_zero]

theorem replied (next : Bool) (x y : Pattern) :
    [("y",y)] ∈ Inputs.schematic.outputs (frame next) 0 (.fvar "y") y
      (Inputs.schematic.enter? (before next x y) (ret (.fvar "x")) (assign x y)) := by
  cases next <;>
    change [("y",y)] ∈ [[("y",Substitution.liftBVars 0 0 y)]] <;>
    rw [Substitution.liftBVars_zero] <;> exact List.mem_singleton_self _

theorem reconciled (next : Bool) (x y : Pattern) :
    Inputs.schematic.resolve? (before next x y) (ret (.fvar "x")) [("y",y)] (assign x y)
      = some (assign x y) := by
  cases next with
  | false => rfl
  | true =>
    have consistent : Frame.agrees y y := Frame.agrees_iff.mpr rfl
    change mergeBindingsWith Frame.agrees (assign x y) [("y",y)] = _
    simp [mergeBindingsWith,assign,consistent]

variable {D : Type} {k : CollType}

theorem premise {Γ : List (D → Claim)} (next : Bool) (x y : D → Pattern) (d : D → Witness)
    (given : Open .empty (language k) Γ (fun σ => .step (ret (x σ)) (d σ) (y σ))) :
    Open .empty (language k) Γ (fun σ => .premise (frame next) (before next (x σ) (y σ))
      asks (field (x σ) (y σ) (d σ)) (assign (x σ) (y σ))) := by
  refine Open.premise _ (ret ∘ x) (ret ∘ x) y y y d ?_ (Open.refl _) given
    (Open.refl _) (Open.refl _)
  intro σ
  have read : stepEndpoints asks = some (ret (.fvar "x"),.fvar "y") := rfl
  have depth : Inputs.schematic.level (frame next) asks = 0 := by cases next <;> rfl
  simp only [rules,Conversion.premiseStepRule,field,Conversion.witnessStep,read,depth,
    sent,Conversion.listed_iff.mpr (replied next (x σ) (y σ)),
    decide_eq_true (reconciled next (x σ) (y σ)),decide_true,Bool.and_self,ite_true]
  rfl

def calls (x y : D → Pattern) (d e : D → Witness) : List (D → Claim) :=
  [fun σ => .step (ret (x σ)) (d σ) (y σ),fun σ => .step (ret (x σ)) (e σ) (y σ)]

/-- Use each caller slot at its own position in the actual parent.
No claim of uniqueness is needed for either proof. -/
theorem derive (k : CollType) (x y : D → Pattern) (d e : D → Witness) :
    Open .empty (language k) (calls x y d e)
      (fun σ => .step (same (x σ)) (proof (x σ) (y σ) (d σ) (e σ)) done) := by
  let bs := fun σ => assign (x σ) (y σ)
  let a := fun σ => field (x σ) (y σ) (d σ)
  let b := fun σ => field (x σ) (y σ) (e σ)
  refine Open.rule (same ∘ x) (fun _ => done)
    (fun σ => proof (x σ) (y σ) (d σ) (e σ)) bs
    (fun σ => .premises start (initial (x σ)) [asks,asks] [a σ,b σ] (bs σ)) ?_ ?_
  · intro σ
    have result : ruleReduct? rule (bs σ) .schematic = some done := rfl
    simp only [rules,Conversion.stepRule,proof,Conversion.witnessRule,dataOf,declared,
      Function.comp_apply,Conversion.listed_iff.mpr (entry _),result,decide_true,Bool.and_self,ite_true]
    rfl
  refine Open.cons (fun _ => start) (initial ∘ x) bs bs (fun _ => asks) (fun _ => [asks])
    a (fun σ => [b σ]) (premise false x y d ?_) ?_
  · exact .caller (Γ := calls x y d e) ⟨0,Nat.zero_lt_succ _⟩
  refine Open.cons (fun _ => frame true) bs bs bs (fun _ => asks) (fun _ => []) b
    (fun _ => []) (premise true x y e ?_)
    (Open.nil (fun _ => Inputs.schematic.next (frame true)) bs)
  exact .caller (Γ := calls x y d e) ⟨1,by exact Nat.lt_succ_self 1⟩

def nested (u : Pattern) (d e : Witness) :=
  box.proof (same u) done (proof u u d e)

/-- Both local derivations specialize at the *same* lifted assignment,
even when the two proof terms differ. -/
theorem composed (x : D → Pattern) (d e : D → Witness) (display : Option String)
    (σ : D)
    (one : StepValid .empty (language k) (ret (x σ)) (d σ) (x σ)
      (declaredBoundaryPolicy .empty (language k)))
    (two : StepValid .empty (language k) (ret (x σ)) (e σ) (x σ)
      (declaredBoundaryPolicy .empty (language k))) :
    StepValid .empty (language k) (box.wrap (same (x σ)) display)
      (nested (x σ) (d σ) (e σ)) (box.wrap done)
      (declaredBoundaryPolicy .empty (language k)) := by
  have openProof := box.lift (Body.sites k).1 (same ∘ x) (fun _ => done)
    (fun τ => proof (x τ) (x τ) (d τ) (e τ)) display (derive k x x d e)
  apply openProof.holds σ
  intro i
  match i with
  | ⟨0,_⟩ => exact one
  | ⟨1,_⟩ => exact two

theorem wrappers (v : View) (t : Pattern) (display : Option String) :
    translate k v (box.wrap (same t) display) =
      box.wrap (same (translate k v t)) display ∧
    translate k v (box.wrap done) = box.wrap done := by
  cases v <;> exact ⟨rfl,rfl⟩

/-- Both rewritten sibling calls are present in the emitted proof,
under the same local binder, for arbitrary open input terms. -/
theorem from_text (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧
    ∀ {n m} (t : Pattern), t.isWellScopedAt (n+1) →
    ∀ (σ : Context n m) (display : Option String) (v : View) (order : Nat → Bool),
      let x := under 0 (box.wrap (same t) display) σ
      let y := box.wrap done
      let f := translate k v
      let z := under 1 t σ
      let run := ScopedContexts.fires .equational order (a.result .empty).program
      x.isWellScopedAt m ∧
      run x (nested z (returns z) (returns z)) y ∧
      run (f x) (nested (f z) (returns (f z)) (returns (f z))) (f y) := by
  obtain ⟨a,choice,eq⟩ := received k
  refine ⟨a,choice,?_⟩
  intro n m t scope σ display v order
  have fire (value : Context n m → Pattern) :
      ScopedContexts.fires .equational order (a.result .empty).program
        (box.wrap (same (value σ)) display)
        (nested (value σ) (returns (value σ)) (returns (value σ))) (box.wrap done) := by
    apply (a.firings _ _ _ _ _ _).mpr
    rw [eq]
    have use := stepValid_equational_of_presentation (equivalentSetoid .empty (language k))
      _ (Body.contract k (value σ))
    exact composed value (returns ∘ value) (returns ∘ value) display σ use use
  have startEq : under 0 (box.wrap (same t) display) σ =
      box.wrap (same (under 1 t σ)) display := by
    rw [box.substitutes]
    rfl
  dsimp only
  rw [startEq,(wrappers v _ display).1,(wrappers v (under 1 t σ) display).2]
  refine ⟨?_,fire (under 1 t),fire (fun τ => translate k v (under 1 t τ))⟩
  simp [BindingField.Schema.wrap,same,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,
    (local_binders 1 σ scope).1]

/-- The direct checker is exact even at untyped or open inputs.
The two tests use separate witness arguments and the same answer. -/
theorem argument_iff (next : Bool) (x y : Pattern) (w : Witness) (bs : Bindings) :
    PremiseValid .empty (language k) (frame next) (before next x y) asks (field x y w) bs ↔
      StepValid .empty (language k) (ret x) w y ∧ bs = assign x y := by
  constructor
  · intro h
    cases h with
    | step read sentAt taken =>
      have ep : stepEndpoints asks = some (ret (.fvar "x"),.fvar "y") := rfl
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans ep))
      have depth : Inputs.schematic.level (frame next) asks = 0 := by cases next <;> rfl
      rw [depth,sent] at sentAt
      cases Option.some.inj sentAt
      exact ⟨taken,rfl⟩
  · rintro ⟨taken,rfl⟩
    have depth : Inputs.schematic.level (frame next) asks = 0 := by cases next <;> rfl
    exact .step (source := ret (.fvar "x")) (target := .fvar "y") rfl
      (by rw [depth]; exact sent next x y) taken
      (by rw [depth]; exact replied next x y) (reconciled next x y)

theorem exact_calls (k : CollType) (x y : Pattern) (d e : Witness) :
    checkStep .empty (language k) (same x) (proof x y d e) = some done ↔
      checkStep .empty (language k) (ret x) d = some y ∧
      checkStep .empty (language k) (ret x) e = some y := by
  rw [checkStep_eq_some_iff,checkStep_eq_some_iff,checkStep_eq_some_iff]
  constructor
  · intro step
    cases step with
    | rule atRule _ children =>
      cases Option.some.inj (atRule.symm.trans (declared k))
      cases children with
      | cons fst tail =>
        obtain ⟨a,rfl⟩ := (argument_iff false x y d _).mp fst
        cases tail with
        | cons snd _ => exact ⟨a,((argument_iff true x y e _).mp snd).1⟩
  · rintro ⟨a,b⟩
    exact .rule (final := assign x y) (declared k) (entry x)
      (.cons ((argument_iff false x y d _).mpr ⟨a,rfl⟩)
        (.cons ((argument_iff true x y e _).mpr ⟨b,rfl⟩) (.nil _))) rfl

theorem nested_iff (k : CollType) (x : Pattern) (display : Option String) (d e : Witness) :
    checkStep .empty (language k) (box.wrap (same x) display) (nested x d e) =
      some (box.wrap done) ↔
      checkStep .empty (language k) (ret x) d = some x ∧
      checkStep .empty (language k) (ret x) e = some x :=
  (box.check (Body.sites k).1 _ _ _ display).trans (exact_calls k x x d e)

#print axioms nested_iff

/-- Reusing the right child at the wrong argument, or dropping one
of the two equal calls, invalidates the enclosing root proof. -/
theorem second_required :
    let x := under 1 Body.termAt Body.assignment
    let ask := box.wrap (same x) (some "s")
    let run := checkStep .empty (language .hashBag) ask
    run (nested x (returns x) (returns x)) = some (box.wrap done) ∧
    run (nested x (returns x) (returns Body.captured)) = none ∧
    run (nested x (returns Body.captured) (returns x)) = none ∧
    run (box.proof (same x) done (.rule 5 (initial x) [field x x (returns x)])) = none := by
  decide +kernel

#print axioms second_required
#print axioms from_text
#print axioms composed
#print axioms derive

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Twice
