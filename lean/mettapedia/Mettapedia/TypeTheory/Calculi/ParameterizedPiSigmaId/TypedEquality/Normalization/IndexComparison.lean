module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ComparisonPlan
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralArguments
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenPrefix

/-!
# Comparing indices under a fixed operation

The generated equation supplies the left indices. Client arguments can
be different presentations of the same indices. Retain the domains
used for this comparison, including the dependencies on earlier inputs.
The head is not part of the list of replaceable arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.IndexComparison

open Mettapedia.TypeTheory.UniverseLevel (LevelOrder)
open ExecutableWrittenChecking (SourceContext)
open NeutralArguments (Aligned)
open WrittenPrefix (spine)

variable {H L : Type} [LevelOrder L] {R : Rules H} {n : Nat}

inductive Reading (R : Rules H) (Γ : Ctx H n) :
    Tm H n → List (ATm H n) → List (ATm H n) → List (Tm H n) → Tm H n → Prop where
  | done {T} : Reading R Γ T [] [] [] T
  | next {T A B x y xs ys ds U} :
      TypeEq R Γ T (.pi A B) → AEqual R Γ x y A →
      Reading R Γ (inst0 x.erase B) xs ys ds U →
      Reading R Γ T (x::xs) (y::ys) (A::ds) U

variable {Γ : Ctx H n} {T U V : Tm H n}
    {xs ys : List (ATm H n)} {ds : List (Tm H n)}

theorem Reading.append {as bs : List (ATm H n)} {es}
    (first : Reading R Γ T xs ys ds U) (rest : Reading R Γ U as bs es V) :
    Reading R Γ T (xs ++ as) (ys ++ bs) (ds ++ es) V := by
  induction first with
  | done => exact rest
  | next pi arg _ ih => exact .next pi arg (ih rest)

theorem Reading.attach {ps qs : List (Tm H n)} (d : Reading R Γ T xs ys ds U)
    (earlier : Aligned R Γ V ps qs T) :
    Aligned R Γ V (ps ++ xs.map ATm.erase) (qs ++ ys.map ATm.erase) U := by
  induction d generalizing ps qs with
  | done => simpa using earlier
  | next pi arg _ ih =>
    simpa using ih (Aligned.next earlier pi arg.2.2)

theorem Reading.aligned (d : Reading R Γ T xs ys ds U) :
    Aligned R Γ T (xs.map ATm.erase) (ys.map ATm.erase) U := by
  simpa using d.attach (.empty (start := T))

variable {S : Setting H L}

theorem Reading.apply (wf : CtxFormed S.R Γ) {f g : ATm H n} (d : Reading S.R Γ T xs ys ds U)
    (eq : AEqual S.R Γ f g T) :
    AEqual S.R Γ (spine f xs) (spine g ys) U := by
  induction d generalizing f g with
  | done => exact eq
  | next pi arg _ ih =>
    obtain ⟨u,hu,family⟩ := (TypeEq.isType (S := S) pi wf).2.pi_parts.2
    have fibre := TypeEq.of_instantiateEq family hu arg.1.erase arg.2.2
    apply ih
    exact ⟨.appElim (ATyped.convTypeEq eq.1 pi) arg.1,
      ATyped.convTypeEq (.appElim (ATyped.convTypeEq eq.2.1 pi) arg.2.1) fibre.symm,
      .appCong (Equal.convType eq.2.2 pi) arg.2.2⟩

section Execute

variable (S : Setting H L) [DecidableEq H] [DecidableRel S.R.headEq]
    [∀ h, Decidable (S.R.isUniverse h)] [DecidableRel S.R.cumulative]
    (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)
    (declared : DeclaredTypesFormed S.R) (choices : ExecutableChecking.HeadChoices S.R)
    (reduce : ExecutableReduction.Reducer S.R) (policy : ComparisonPlan.Strategy H)
    (fuel depth : Nat)

/-- One domain recovery per index; keep the two original annotated
terms for checking even when erasure would make them identical. -/
def scan (Γ : Ctx H n) (wf : CtxFormed S.R Γ) :
    (T : Tm H n) → IsType S.R Γ T →
    (xs ys : List (ATm H n)) →
    Option (Σ u : List (Tm H n) × Tm H n, PLift (Reading S.R Γ T xs ys u.1 u.2))
  | T, _, [], [] => some ⟨([],T), ⟨.done⟩⟩
  | T, good, x::xs, y::ys => do
    let head ← reduce fuel T
    match exposed : head.val with
    | .pi A B =>
      have change := Reduces.typeEq facts roots heads wf (exposed ▸ head.property) good
      have valid := (TypeEq.isType change wf).2.pi_parts
      let tx ← ExecutableWrittenChecking.check S facts roots heads algebra declared choices
        reduce fuel Γ wf x A valid.1
      let ty ← ExecutableWrittenChecking.check S facts roots heads algebra declared choices
        reduce fuel Γ wf y A valid.1
      let plan := ComparisonPlan.prepare S.R reduce policy fuel depth A x.erase y.erase
      let checked ← ComparisonPlan.run S.R reduce fuel plan Γ
      have arg := (ComparisonPlan.compare facts roots heads
        (ComparisonPlan.leaf_sound facts roots heads algebra)
        plan wf tx.down.erase ty.down.erase).1 checked.down
      have next : IsType S.R Γ (inst0 x.erase B) := by
        obtain ⟨u,hu,b⟩ := valid.2
        exact ⟨u,hu,b.instantiate tx.down.erase⟩
      let tail ← scan Γ wf (inst0 x.erase B) next xs ys
      return ⟨(A :: tail.1.1, tail.1.2), ⟨.next change ⟨tx.down,ty.down,arg⟩ tail.2.down⟩⟩
    | _ => none
  | _, _, _, _ => none
termination_by _ _ xs _ => xs.length

/-- Successful readback specifies the exact checked head and indices;
none includes search exhaustion and unequal list lengths. -/
def read (C : SourceContext H n) (op : ATm H n) (xs ys : List (ATm H n)) :
    Option (List (Tm H n) × Tm H n) := do
  let h ← ExecutableWrittenChecking.synthesizeSource S facts roots heads algebra declared choices
    reduce fuel C op
  let more ← scan S facts roots heads algebra declared choices reduce policy fuel depth
    C.erase h.contextChecked.erase h.type
    (Typed.isType (S := S) h.termChecked.erase h.contextChecked.erase) xs ys
  return more.1

theorem sound {C : SourceContext H n} {op : ATm H n}
    (yes : read S facts roots heads algebra declared choices reduce policy fuel depth
      C op xs ys = some (ds,U)) :
    C.Formed S.R ∧
    (∃ T, ATyped S.R C.erase op T ∧ Reading S.R C.erase T xs ys ds U) ∧
    AEqual S.R C.erase (spine op xs) (spine op ys) U := by
  unfold read at yes
  obtain ⟨h,_,yes⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨⟨⟨ds',U'⟩,ok⟩,_,eq⟩ := Option.bind_eq_some_iff.mp yes
  have e : (ds',U') = (ds,U) := Option.some.inj eq
  cases e
  exact ⟨h.contextChecked, ⟨_,h.termChecked,ok.down⟩,
    ok.down.apply h.contextChecked.erase (.refl h.termChecked)⟩

/-- A constructor equation can be used at the client's indices.
Neither its method vector nor its last argument is changed. The
result remains in the originally instantiated dependent fibre. -/
theorem reindex {C : SourceContext H n} {op : ATm H n}
    {D major answer : Tm H n} {B : Tm H (n+1)}
    (yes : read S facts roots heads algebra declared choices reduce policy fuel depth
      C op xs ys = some (ds,.pi D B))
    (majorTyped : Typed S.R C.erase major D)
    (law : Equal S.R C.erase (.app (spine op xs).erase major) answer (inst0 major B)) :
    Equal S.R C.erase (.app (spine op ys).erase major) answer (inst0 major B) := by
  obtain ⟨_,_,eq⟩ := sound S facts roots heads algebra declared choices reduce policy fuel depth yes
  exact .trans (.symm (.appCong eq.2.2 (.refl majorTyped))) law

end Execute

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.IndexComparison
