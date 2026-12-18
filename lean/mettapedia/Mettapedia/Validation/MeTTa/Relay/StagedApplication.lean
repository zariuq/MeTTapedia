module

public import Mettapedia.Languages.MeTTa.Relay.StagedApplication
public import Mettapedia.Languages.MeTTa.Relay.ConversionArticle

/-!
# Replay for staged application trees

The receiver owns the context and the base checker. No rule takes a
cached positive verdict for a literal, nor an offered result family.
A mismatch of literal types is a refusal to certify, not evidence that
conversion could not succeed by another derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.StagedApplication

open Mettapedia.Languages.MeTTa.Relay.StagedApplication
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ClosedCode TypedEquality TypedEquality.Normalization

variable {H : Type} {n : Nat}

def infer [DecidableEq H] (judge : ATm H 0 → Option (Tm H 0))
    (Γ : Context H n) : Plan H n → Option (Term H n)
  | .source t => do
    let A ← judge t
    return (Term.embed A).reindex Fin.elim0
  | .input i => match Γ.lookup i with
    | .code a => some a
    | _ => none
  | .apply f a => do
    let .pi A B ← infer judge Γ f | none
    let actual ← infer judge Γ a
    guard (actual = A)
    return B.openWith (.run a.program)

variable {R : Rules H} {Γ : Context H n} {p : Plan H n}
    {judge : ATm H 0 → Option (Tm H 0)}

def Faithful (R : Rules H) (judge : ATm H 0 → Option (Tm H 0)) :=
  ∀ t A, judge t = some A → ATyped R .nil t A

theorem sound [DecidableEq H] (checked : Faithful R judge) {A : Term H n}
    (yes : infer judge Γ p = some A) : Proof R (.has Γ p.program (.code A)) := by
  induction p generalizing A with
  | source t =>
    simp [infer, Option.bind_eq_some_iff] at yes
    obtain ⟨B,h,rfl⟩ := yes
    exact .literal (.checked (checked t B h))
  | input i =>
    rw [infer] at yes
    split at yes
    next t h =>
      cases yes
      have typed := Proof.slot (Γ := Γ) (R := R) i
      rw [h] at typed
      exact typed
    next => contradiction
  | apply f a ihf iha =>
    rw [infer] at yes
    cases ef : infer judge Γ f with
    | none => simp [ef] at yes
    | some T =>
      cases T <;> simp only [ef] at yes <;> try contradiction
      simp [Option.bind_eq_some_iff] at yes
      obtain ⟨arg,rfl⟩ := yes
      exact .splice (ihf ef) (iha arg)

variable (level : LevelExpr Nat) (budget : Nat)

/-- A concrete leaf service, with the cumulative tower and natural
recursion. Failure at a budget does not refute a judgment. -/
def checkLeaf (t : ATm Tower.Head 0) :=
  ExecutableTowerNumbersWeakHead.inferSource level budget .nil t

theorem faithful : Faithful (TowerNumbersModel.rules level) (checkLeaf level budget) :=
  fun _ _ h => (ExecutableTowerNumbersWeakHead.inferSource_sound level h).2

open Mettapedia.Languages.MeTTa.Relay
open NativeSyntax

abbrev Closed := ATm Tower.Head 0

/-- For fully supplied inputs, recover a pure family at the next
argument. For open plans the syntax-directed checker above instead
keeps the dependency on the local code slot. -/
def predict : Plan Tower.Head 0 → Option (Tm Tower.Head 0)
  | .input i => i.elim0
  | .source t => checkLeaf level budget t
  | .apply f a => do
    let .pi A B ← predict f | none
    let actual ← predict a
    guard (actual = A)
    return inst0 (a.assemble Fin.elim0).erase B

theorem predict_sound {tree : Plan Tower.Head 0} {T : Tm Tower.Head 0}
    (yes : predict level budget tree = some T) :
    Plan.Realizes (TowerNumbersModel.rules level) tree T := by
  induction tree generalizing T with
  | input i => exact i.elim0
  | source t => exact .source (faithful level budget t T yes)
  | apply f a ihf iha =>
    rw [predict] at yes
    cases ef : predict level budget f with
    | none => simp [ef] at yes
    | some F =>
      cases F <;> simp only [ef] at yes <;> try contradiction
      simp [Option.bind_eq_some_iff] at yes
      obtain ⟨arg,rfl⟩ := yes
      have fn := ihf ef
      obtain ⟨_,_,pi⟩ := Typed.isType
        (S := TowerNumbersModel.setting level fun _ => 0) fn.typed .nil
      obtain ⟨_,_,_,_,_,codomain,universeOk,_,_⟩ := pi.generation
      exact .apply fn (iha arg) codomain universeOk

def check (sort : Nat) (tree : Plan Tower.Head 0) (out T : Closed) : Bool :=
  if encode out = encode (tree.assemble Fin.elim0) then
    match predict level budget tree with
    | none => false
    | some A =>
      ExecutableTowerNumbersWeakHead.acceptsSource level budget .nil out T &&
      ConversionArticle.compareAt level budget .nil (.ofTm A) T
        (.head (.sort (.const sort)))
  else false

/-- Verify a dependent code application without confusing the written
result and an arbitrary term convertible to it. The comparison to the
offered payload type is at the ordinary, interpreted universe. -/
theorem check_sound {sort : Nat} {tree : Plan Tower.Head 0} {out T : Closed}
    (ok : check level budget sort tree out T = true) :
    out = tree.assemble Fin.elim0 ∧
    ATyped (TowerNumbersModel.rules level) .nil out T.erase ∧
    Proof (TowerNumbersModel.rules level) (.has .nil tree.program (.code (Term.embed T.erase))) ∧
    Proof (TowerNumbersModel.rules level) (.eqAt .nil (.run tree.program)
      (Term.annotated out) (Term.embed T.erase)) := by
  unfold check at ok
  split at ok
  next exactOutput =>
    split at ok
    next => contradiction
    next A h =>
      obtain ⟨checked,same⟩ := Bool.and_eq_true_iff.mp ok
      have result := predict_sound level budget h
      have typed : ATyped (TowerNumbersModel.rules level) .nil out T.erase :=
        ExecutableTowerNumbersWeakHead.acceptsSource_sound level checked
      have eq : Equal (TowerNumbersModel.rules level) .nil A T.erase (.head (.sort (.const sort))) := by
        simpa only [ATm.erase_ofTm, ATm.erase, ExecutableWrittenChecking.SourceContext.erase]
          using (ConversionArticle.compareAt_sound level same).2.2
      have move := Proof.base (j := .equality .nil A T.erase (.head (.sort (.const sort)))) eq
      have u : (TowerNumbersModel.rules level).isUniverse (.sort (.const sort)) :=
        LevelTower.IsUniverse.sort _
      refine ⟨encode_injective exactOutput, typed,
        .convert result.staged (.codeCong move u) u, ?_⟩
      obtain rfl := encode_injective exactOutput
      exact .trans (.convEq result.value move u) (.symm (.checkedEq typed))
  next => contradiction

end Mettapedia.Validation.MeTTa.Relay.StagedApplication
