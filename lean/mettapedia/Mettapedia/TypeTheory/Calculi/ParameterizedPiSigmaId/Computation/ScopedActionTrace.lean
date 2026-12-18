module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationInterpretation

/-!
# State-independent answers and state-dependent effects

A primitive can return a fixed term while changing the state and
recording intentions. Record each branch decision and an optional
operation label. Interpreting this word from its initial state must
reproduce the primitive's secondary effects; no agreement of the final
state alone is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

variable {H O E S I : Type} {n m : ℕ}

abbrev Log (E : Type) := List (Bool ⊕ E)

structure Reading (H E : Type) (m : ℕ) where
  answer : Tm H m
  history : Log E

structure Plan (H E : Type) (m : ℕ) where
  readings : List (Reading H E m)
  cost : ℕ

namespace Plan

def ret (x : Tm H m) : Plan H E m := ⟨[⟨x,[]⟩],0⟩

def prefixWith (head : Bool ⊕ E) (x : Reading H E m) : Reading H E m :=
  {x with history := head :: x.history}

def emit (e : E) (p : Plan H E m) : Plan H E m :=
  ⟨p.readings.map (prefixWith (.inr e)),1+p.cost⟩

def choice (p q : Plan H E m) : Plan H E m :=
  ⟨p.readings.map (prefixWith (.inl false)) ++ q.readings.map (prefixWith (.inl true)),
    p.cost+q.cost⟩

def pairIf (keep : Bool) (x y : Tm H m) := if keep then Tm.pair x y else y

def combine (keep : Bool) (x y : Reading H E m) : Reading H E m :=
  ⟨pairIf keep x.answer y.answer, x.history ++ y.history⟩

def seq (keep : Bool) (p : Plan H E m) (body : Tm H m → Plan H E m) :
    Plan H E m :=
  ⟨p.readings.flatMap fun x => (body x.answer).readings.map (combine keep x),
    p.cost + (p.readings.map fun x => (body x.answer).cost).sum⟩

end Plan

def plan (tag : O → Option E) (answer : O → Tm H m → Tm H m)
    {n : ℕ} (σ : Sub H n m) : ScopedComputation.Code H O n → Plan H E m
  | .returnValue x => .ret (subst σ x)
  | .sequence p q => .seq false (plan tag answer σ p) (fun x => plan tag answer (consSub x σ) q)
  | .sequenceSigma p q => .seq true (plan tag answer σ p) (fun x => plan tag answer (consSub x σ) q)
  | .choose p q => .choice (plan tag answer σ p) (plan tag answer σ q)
  | .call op x =>
    let v := answer op (subst σ x)
    match tag op with
    | none => .ret v
    | some e => .emit e (.ret v)

abbrev Action (E S I : Type) := E → S → BranchTrace → S × List I

def playback (act : Action E S I) : Log E → S → BranchTrace → S × BranchTrace × List I
  | [], s, b => (s,b,[])
  | .inl r :: tail, s, b => playback act tail s (r :: b)
  | .inr e :: tail, s, b =>
    let step := act e s b
    let later := playback act tail step.1 b
    (later.1,later.2.1,step.2 ++ later.2.2)

def restore (act : Action E S I) (s : S) (b : BranchTrace) (x : Reading H E m) :
    WorldResult S (Tm H m) I :=
  let out := playback act x.history s b
  ⟨out.2.1,x.answer,out.1,out.2.2⟩

variable (act : Action E S I)

theorem playback_append (l r : Log E) (s : S) (b : BranchTrace) :
    playback act (l ++ r) s b =
      let x := playback act l s b
      let y := playback act r x.1 x.2.1
      (y.1,y.2.1,x.2.2 ++ y.2.2) := by
  induction l generalizing s b with
  | nil => simp [playback]
  | cons h t ih =>
    cases h <;> simp only [List.cons_append, playback, ih, List.append_assoc]

def joint (keep : Bool) (x y : WorldResult S (Tm H m) I) : WorldResult S (Tm H m) I :=
  ⟨y.branch,Plan.pairIf keep x.answer y.answer,y.state,x.intents ++ y.intents⟩

theorem restore_combine (keep : Bool) (x y : Reading H E m) (s : S) (b : BranchTrace) :
    restore act s b (Plan.combine keep x y) =
      let prior := restore act s b x
      joint keep prior (restore act prior.state prior.branch y) := by
  simp only [restore, Plan.combine, joint, playback_append]

variable (tag : O → Option E) (answer : O → Tm H m → Tm H m)
  (primitive : O → Tm H m → S → BranchTrace → List (WorldResult S (Tm H m) I))

/-- Individual labels may depend on the operation, but cannot
inspect the input term or the current world. The returned term
may inspect the input but cannot depend on the world. -/
def Factors : Prop :=
  ∀ o t s b, primitive o t s b = match tag o with
    | none => [⟨b,answer o t,s,[]⟩]
    | some e => [⟨b,answer o t,(act e s b).1,(act e s b).2⟩]

theorem restore_seq (p : Plan H E m) (q : Tm H m → Plan H E m)
    (keep : Bool) (s : S) (b : BranchTrace) :
    (Plan.seq keep p q).readings.map (restore act s b) =
      (p.readings.map (restore act s b)).flatMap fun prior =>
        ((q prior.answer).readings.map (restore act prior.state prior.branch)).map
          (joint keep prior) := by
  simp only [Plan.seq, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, restore_combine]
  rfl

/-- Replaying the independent translation gives the full source
semantics, for every open substitution and initial state. -/
theorem restore_exact (law : Factors act tag answer primitive)
    (code : ScopedComputation.Code H O n) (σ : Sub H n m) (s : S) (b : BranchTrace) :
    (plan tag answer σ code).readings.map (restore act s b) =
      code.worlds primitive σ s b := by
  induction code generalizing s b with
  | returnValue => rfl
  | call o x =>
    rw [ScopedComputation.Code.worlds, law, plan]
    cases tag o <;> simp [Plan.ret, Plan.emit, restore, Plan.prefixWith, playback]
  | choose p q ip iq =>
    rw [ScopedComputation.Code.worlds, ← ip, ← iq]
    simp only [plan, Plan.choice, List.map_append, List.map_map, Function.comp_def,
      Plan.prefixWith, restore, playback]
    rfl
  | sequence p q ip iq | sequenceSigma p q ip iq =>
    rw [ScopedComputation.Code.worlds, plan, restore_seq, ip]
    simp only [iq]
    rfl

/-- Calls themselves test the whole primitive contract. The
condition is necessary for this fixed word and playback interface,
not for every possible state representation. -/
theorem restore_iff :
    (∀ n (code : ScopedComputation.Code H O n) (σ : Sub H n m) s b,
      (plan tag answer σ code).readings.map (restore act s b) =
        code.worlds primitive σ s b) ↔ Factors act tag answer primitive := by
  constructor
  · intro test o x s b
    have single := (test m (.call o x) ids s b).symm
    rw [ScopedComputation.Code.worlds, plan, subst_ids] at single
    cases decision : tag o <;>
      simpa [decision, Plan.ret, Plan.emit, Plan.prefixWith, restore, playback] using single
  · exact fun h _ => restore_exact act tag answer primitive h

def step (act : Action E S I) : Option E → S → BranchTrace → S × List I
  | none => fun s _ => (s, [])
  | some e => act e

/-- A fixed alphabet is sufficient to replay a family of actions
precisely when it separates distinguishable actions and only erases
silent ones. -/
theorem alphabet_iff (tag : O → Option E) (δ : Action O S I) :
    (∃ run : Action E S I, ∀ o, step run (tag o) = δ o) ↔
      (∀ a b, tag a = tag b → δ a = δ b) ∧
      (∀ a, tag a = none → δ a = fun s _ => (s, [])) := by
  classical
  constructor
  · rintro ⟨run, h⟩
    constructor
    · intro a b same
      rw [← h, ← h, same]
    · intro a silent
      rw [← h, silent]
      rfl
  · rintro ⟨separates, quiet⟩
    let run : Action E S I := fun label =>
      if h : ∃ o, tag o = some label then δ h.choose else fun s _ => (s, [])
    refine ⟨run, fun o => ?_⟩
    cases eq : tag o with
    | none => exact (quiet o eq).symm
    | some e =>
      have hit : ∃ a, tag a = some e := ⟨o,eq⟩
      change run e = _
      rw [show run e = δ hit.choose from dite_eq_left hit]
      exact separates _ _ (hit.choose_spec.trans eq.symm)

def interpreted (answer : O → Tm H m → Tm H m) (δ : Action O S I)
    (o : O) (x : Tm H m) (s : S) (b : BranchTrace) :=
  [WorldResult.mk b (answer o x) (δ o s b).1 (δ o s b).2]

theorem factors_iff_step (δ : Action O S I) :
    Factors act tag answer (interpreted answer δ) ↔
      ∀ o, step act (tag o) = δ o := by
  constructor
  · intro test o
    funext s b
    have result := test o (.lam (.var 0)) s b
    cases decision : tag o <;>
      simp only [interpreted, decision, List.cons.injEq, WorldResult.mk.injEq] at result <;>
        exact Prod.ext result.1.2.2.1.symm result.1.2.2.2.symm
  · intro ok o t s b
    rw [interpreted, ← ok o]
    cases tag o <;> rfl

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace
