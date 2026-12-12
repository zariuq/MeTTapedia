module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Hosting
public import Mettapedia.Data.Fin.OptionSequence
public import Mathlib.Data.Fintype.Pi
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AlgebraicSchema

/-! # Recovering a dependent rule instance from its observed source

Each occurrence exposes a value for its declared variable. Beneath a
binder, a value can leave that binder only if weakening it again recovers
the term. Substitution checks all repeated occurrences and the full source.
Typing and conversion certificates are still checked by the dependent host.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.Matching

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
variable {H : Type} {n m : Nat}

/-- Remove one bound variable only when the proposed lowering is an exact
inverse to weakening. The raw filler disappears on the entire accepted domain. -/
def strengthenWith [DecidableEq H] (filler : Tm H m) (t : Tm H (m+1)) : Option (Tm H m) :=
  let candidate := inst0 filler t
  if rename wk candidate = t then some candidate else none

theorem strengthen_iff [DecidableEq H] (filler : Tm H m) (t : Tm H (m+1)) (u : Tm H m) :
    strengthenWith filler t = some u ↔ rename wk u = t := by
  constructor
  · intro h
    dsimp only [strengthenWith] at h
    split at h
    · rename_i correct
      exact Option.some.inj h ▸ correct
    · cases h
  · rintro rfl
    simp [strengthenWith, inst0_rename_wk]

theorem filler_independent [DecidableEq H] (a b : Tm H m) (t : Tm H (m+1)) :
    strengthenWith a t = strengthenWith b t := by
  apply Option.ext
  intro u
  rw [strengthen_iff, strengthen_iff]

def lower [DecidableEq H] (t : Tm H (m+1)) : Option (Tm H m) :=
  strengthenWith (.lam (.var 0)) t

/-- Read every occurrence of one slot, distinguishing local binders from
the surrounding variables. The caller validates the full constructor shape. -/
def values [DecidableEq H] : {n m : Nat} → Fin n → Tm H n → Tm H m → List (Tm H m)
  | _, _, i, .var j, s => if j = i then [s] else []
  | _, _, i, .pi a b, .pi c d | _, _, i, .sigma a b, .sigma c d =>
    values i a c ++ (values i.succ b d).filterMap lower
  | _, _, i, .lam b, .lam d => (values i.succ b d).filterMap lower
  | _, _, i, .app a b, .app c d | _, _, i, .pair a b, .pair c d => values i a c ++ values i b d
  | _, _, i, .id a b c, .id x y z => values i a x ++ values i b y ++ values i c z
  | _, _, i, .fst a, .fst b | _, _, i, .snd a, .snd b | _, _, i, .refl a, .refl b => values i a b
  | _, _, _, _, _ => []

private theorem lower_replicate [DecidableEq H] (n : Nat) (t : Tm H m) :
    (List.replicate n (rename wk t)).filterMap lower = List.replicate n t := by
  have exactLower : lower (rename wk t) = some t := (strengthen_iff _ _ _).mpr rfl
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, exactLower, ih]

/-- On any actual instance, every occurrence gives the same term and
appears once, including uses under dependent product and lambda binders. -/
theorem values_subst [DecidableEq H] (p : Tm H n) (i : Fin n) (σ : Sub H n m) :
    values i p (subst σ p) = List.replicate (AlgebraicSchema.variableMultiplicity i p) (σ i) := by
  induction p generalizing m with
  | var j => by_cases same : j = i <;> simp [values, subst, AlgebraicSchema.variableMultiplicity, same]
  | const | head => rfl
  | pi a b ha hb | sigma a b ha hb =>
    simp only [subst, values, AlgebraicSchema.variableMultiplicity, ha, hb, liftSub, Fin.cases_succ,
      lower_replicate, List.replicate_add]
  | lam b hb =>
    simp only [subst, values, AlgebraicSchema.variableMultiplicity, hb, liftSub, Fin.cases_succ, lower_replicate]
  | app _ _ ha hb | pair _ _ ha hb =>
    simp only [subst, values, AlgebraicSchema.variableMultiplicity, ha, hb, List.replicate_add]
  | id _ _ _ ha hb hc =>
    simp only [subst, values, AlgebraicSchema.variableMultiplicity, ha, hb, hc, List.replicate_add]
  | fst _ h | snd _ h | refl _ h => exact h _ _

def covered (p : Tm H n) := (List.finRange n).all fun i => decide (0 < AlgebraicSchema.variableMultiplicity i p)

def recover [DecidableEq H] (p : Tm H n) (source : Tm H m) : Option (Sub H n m) := do
  let σ ← Fin.sequenceOption n (fun i => (values i p source).head?)
  if subst σ p = source then some σ else none

theorem recover_sound [DecidableEq H] {p : Tm H n} {s : Tm H m} {σ : Sub H n m}
    (found : recover p s = some σ) : subst σ p = s := by
  unfold recover at found
  cases guessed : Fin.sequenceOption n (fun i => (values i p s).head?) with
  | none => simp [guessed] at found
  | some assignment =>
    by_cases exactSource : subst assignment p = s
    · have same : assignment = σ := by simpa [guessed,exactSource] using found
      exact same ▸ exactSource
    · simp [guessed,exactSource] at found

/-- Every full instance is recovered without searching the space of
substitutions, as long as each declared slot has an accessible occurrence. -/
theorem recover_instance [DecidableEq H] (p : Tm H n) (allSlots : covered p = true) (σ : Sub H n m) :
    recover p (subst σ p) = some σ := by
  have read (i : Fin n) : (values i p (subst σ p)).head? = some (σ i) := by
    have occurs := of_decide_eq_true ((List.all_eq_true.mp allSlots) i (List.mem_finRange i))
    rw [values_subst]
    cases count : AlgebraicSchema.variableMultiplicity i p with
    | zero => simp [count] at occurs
    | succ k => simp [List.replicate_succ]
  obtain ⟨τ,assignment⟩ := Fin.sequenceOption_complete n _ fun i => ⟨σ i,read i⟩
  have same : τ = σ := funext fun i => Option.some.inj ((Fin.sequenceOption_sound n assignment i).symm.trans (read i))
  subst τ
  simp [recover,assignment]

theorem unique_assignment [DecidableEq H] (p : Tm H n) (allSlots : covered p = true)
    {σ τ : Sub H n m} (same : subst σ p = subst τ p) : σ = τ := by
  have h := recover_instance p allSlots σ
  rw [same,recover_instance p allSlots τ] at h
  exact (Option.some.inj h).symm

/-- A slot absent from the source ranges over the explicitly supplied
choices. An observed slot uses the value at its occurrence. The final
substitution check also enforces all repetitions and binder constraints. -/
def candidates [DecidableEq H] (p : Tm H n) (s : Tm H m) (supply : Fin n → Finset (Tm H m)) :
    Finset (Sub H n m) :=
  (Fintype.piFinset fun i => if AlgebraicSchema.variableMultiplicity i p = 0 then supply i
    else (values i p s).head?.toFinset).filter (fun σ => subst σ p = s)

theorem mem_candidates [DecidableEq H] (p : Tm H n) (s : Tm H m) (supply : Fin n → Finset (Tm H m))
    (σ : Sub H n m) :
    σ ∈ candidates p s supply ↔ subst σ p = s ∧
      ∀ i, AlgebraicSchema.variableMultiplicity i p = 0 → σ i ∈ supply i := by
  simp only [candidates, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨fields,same⟩
    exact ⟨same,fun i missing => by simpa [missing] using fields i⟩
  · rintro ⟨rfl,allowed⟩
    refine ⟨fun i => ?_,rfl⟩
    rw [values_subst]
    cases h : AlgebraicSchema.variableMultiplicity i p with
    | zero => simpa using allowed i h
    | succ k => simp [List.replicate_succ]

/-- Finite arity gives one common budget whenever each extra variable is
eventually offered and offers persist with budget. -/
theorem eventually_mem [DecidableEq H] (p : Tm H n) (s : Tm H m) (σ : Sub H n m)
    (supplies : Nat → Fin n → Finset (Tm H m))
    (increasing : ∀ k j, k ≤ j → ∀ i, supplies k i ⊆ supplies j i) :
    (∃ k, σ ∈ candidates p s (supplies k)) ↔ subst σ p = s ∧
      ∀ i, AlgebraicSchema.variableMultiplicity i p = 0 → ∃ k, σ i ∈ supplies k i := by
  classical
  constructor
  · rintro ⟨k, found⟩
    obtain ⟨exactSource, fields⟩ := (mem_candidates _ _ _ _).mp found
    exact ⟨exactSource,fun i absent => ⟨k,fields i absent⟩⟩
  · rintro ⟨exactSource, fields⟩
    let index (i : Fin n) := if h : AlgebraicSchema.variableMultiplicity i p = 0 then Nat.find (fields i h) else 0
    let budget := Finset.univ.sup index
    refine ⟨budget,(mem_candidates _ _ _ _).mpr ⟨exactSource,?_⟩⟩
    intro i absent
    have room : index i ≤ budget := Finset.le_sup (s := Finset.univ) (f := index) (Finset.mem_univ i)
    apply increasing (index i) budget room i
    simpa [index,absent] using (Nat.find_spec (fields i absent))

/-- Under a lambda, its bound variable cannot be mistaken for the value
of an ambient variable. A genuinely ambient value is recovered there. -/
example :
    let p : Tm Unit 1 := .lam (.var 1)
    recover (m := 0) p (.lam (.var 0)) = none ∧
      (recover (m := 0) p (.lam (.head ())) ).map (fun σ => σ 0) = some (.head ()) := by decide

/-- A one-sided variable receives only values offered for that slot. -/
example : let input : Tm Bool 1 := .head true
    let σ : Sub Bool 1 0 := fun _ => .head false
    σ ∈ candidates input (.head true) (fun _ => {.head false}) ∧
      σ ∉ candidates input (.head true) (fun _ => ∅) := by decide

variable {R : Rules H} [DecidableEq H]
variable (D : StructuralConversionCode.RootDecoder R.computation) (E P : List (Schema H))
variable {Γ : Ctx H n} (A : Tm H n)

def proposals (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) (source : Tm H n) :
    List (Receipts.Move D E P Γ) :=
  (List.finRange P.length).filterMap fun i => do
    let σ ← recover P[i].left source
    let receipt ← Hosting.propose D P A choices fuel i σ
    return Hosting.rootMove D receipt

theorem proposes_instance (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) (i : Fin P.length)
    (allSlots : covered P[i].left = true) (σ : Sub H P[i].arity n) {receipt : Receipts.Instance D P Γ}
    (accepted : Hosting.propose D P A choices fuel i σ = some receipt) :
    Hosting.rootMove D receipt ∈ proposals D E P A choices fuel (subst σ P[i].left) := by
  apply List.mem_filterMap.mpr
  refine ⟨i,List.mem_finRange i,?_⟩
  change (do
    let guess ← recover P[i].left (subst σ P[i].left)
    let cert ← Hosting.propose D P A choices fuel i guess
    return Hosting.rootMove D cert) = some (Hosting.rootMove D receipt)
  rw [recover_instance _ allSlots σ]
  simp [accepted]

end Mettapedia.GSLT.LanguageDef.DependentSignatures.Matching
