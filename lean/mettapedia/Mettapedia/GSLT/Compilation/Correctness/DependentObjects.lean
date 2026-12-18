module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorApplications
public import Mettapedia.GSLT.Compilation.Correctness.DependentListings

/-!
# Object formation at an occurrence of a dependent operation

The operation is looked up in the same declaration view as a judgment
argument. Reading a constructor returns its application and the checks
for its arguments in order. At field j the preceding fields already
instantiate its type. In particular a collection can have an element
type that mentions an earlier field.

A formed object retains the source pattern, the ambient telescope, the
expected result type and the derivation of the displayed application.
A different expected type can be used only with its own evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (ContextFormation DeclarationSpine Typing)
open Motion (Endpoint)

variable {n : Nat} (e : Entry) (Γ : Context n) (p : Pattern) (a : Term n)

/-- A reserved application is read by the expression grammar. An
ordinary operation supplies its own declaration and original arity. -/
def head (f : String) := if f = Pattern.evalHead then none else constructor e f

/-- An operation determines its argument telescope before its result
is compared with the caller's expected type. -/
def application (i : ConstructorNames.Interpretation) (xs : List Pattern) :
    Option (Term n × List Check) := do
  let args ← readTelescope e (fun _ => none) i.before.arguments (n := n) Fin.elim0 xs
  let σ ← vector i.before.arity args
  return (ConstructorNames.apply i σ,slots i.before.arguments Γ σ)

def read : Option (Term n × List Check) :=
  let ordinary := (expressionAt e (some a) (fun _ => none) p).map (·,[])
  match p with
  | .apply f xs =>
    match head e f with
    | none => ordinary
    | some i => application e Γ i xs
  | _ => ordinary

theorem same_value :
    (read e Γ p a).map Prod.fst = expressionAt e (some a) (fun _ => none) p := by
  have ordinary : ∀ t : Option (Term n), (t.map (·, ([] : List Check))).map Prod.fst = t := by
    intro t; cases t <;> rfl
  cases p with
  | apply f xs =>
    by_cases reserved : f = Pattern.evalHead
    · simpa only [read,head,reserved,ite_true] using ordinary
        (expressionAt e (some a) (fun _ => none) (.apply f xs))
    cases h : constructor e f with
    | none =>
      simpa only [read,head,reserved,ite_false,h] using ordinary
        (expressionAt e (some a) (fun _ => none) (.apply f xs))
    | some i =>
      simp only [read,application,head,reserved,ite_false,h,expressionAt]
      cases readTelescope e (fun _ => none) i.before.arguments (n := n) Fin.elim0 xs with
      | none => rfl
      | some args =>
        simp only [bind,pure,Option.bind_some]
        cases vector i.before.arity args <;> rfl
  | _ => simp only [read,ordinary]

def requirements (v : Term n) (fields : List Check) :=
  fields ++ (Endpoint.mk a v).requirements Γ

/-- The expected type is itself a type in this context, and all
formal arguments are simultaneously well typed after substitution. -/
def Admissible : Prop :=
  p.isGroundAt n ∧ ∃ v fields, read e Γ p a = some (v,fields) ∧ Valid e fields ∧
    ContextFormation (rules e) (.snoc Γ a) ∧ ContextFormation (rules e) Γ ∧
    Typing (rules e) Γ v a

structure Formed where
  value : Term n
  fields : List Check
  closed : p.isGroundAt n
  located : read e Γ p a = some (value,fields)
  evidence : Receipts (requirements Γ a value fields)
  checked : replay e (requirements Γ a value fields) evidence

theorem requires (v : Term n) (fields : List Check) :
    (∃ h, replay e (requirements Γ a v fields) h) ↔
      Valid e fields ∧ ContextFormation (rules e) (.snoc Γ a) ∧
        ContextFormation (rules e) Γ ∧ Typing (rules e) Γ v a := by
  rw [← Endpoint.checked e Γ ⟨a,v⟩,replay_iff,replay_iff]
  simp only [requirements,Valid,List.mem_append,or_imp,forall_and]

theorem formed_iff : Nonempty (Formed e Γ p a) ↔ Admissible e Γ p a := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.closed,x.value,x.fields,x.located,(requires ..).mp ⟨x.evidence,x.checked⟩⟩
  · rintro ⟨scope,v,fields,readAt,typed⟩
    obtain ⟨h,checked⟩ := (requires ..).mpr typed
    exact ⟨⟨v,fields,scope,readAt,h,checked⟩⟩

abbrev Proposal := (qs : List Check) → Option (Receipts qs)

/-- A missing proposal leaves the question open. Every returned value
contains the verification of the very obligations induced by its syntax. -/
def admitWith (give : Proposal) : Option (Formed e Γ p a) :=
  if scope : p.isGroundAt n then
    match h : read e Γ p a with
    | none => none
    | some (v,fields) => do
      let proof ← give (requirements Γ a v fields)
      if ok : replay e (requirements Γ a v fields) proof then
        some ⟨v,fields,scope,h,proof,ok⟩
      else none
  else none

def search (rank : Nat) := admitWith e Γ p a (fun qs => (Listing.receipts qs).atRank rank)

theorem eventually (x : Formed e Γ p a) : ∃ rank, search e Γ p a rank = some x := by
  obtain ⟨v,fields,scope,h,proof,ok⟩ := x
  obtain ⟨rank,listed⟩ := (Listing.receipts _).reaches proof
  refine ⟨rank,?_⟩
  unfold search admitWith
  rw [dite_eq_left scope]
  split
  · rename_i eq; rw [h] at eq; contradiction
  · rename_i eq
    cases Option.some.inj (h.symm.trans eq)
    simp only [listed,bind,Option.bind_some,dite_eq_left ok]

theorem search_iff : (∃ n, (search e Γ p a n).isSome) ↔ Admissible e Γ p a := by
  rw [← formed_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨(search e Γ p a n).get h⟩
  · rintro ⟨x⟩
    obtain ⟨n,h⟩ := eventually e Γ p a x
    exact ⟨n,by rw [h]; rfl⟩

namespace Formed

variable {e Γ p a}

theorem expression (x : Formed e Γ p a) :
    expressionAt e (some a) (fun _ => none) p = some x.value := by
  rw [←same_value e Γ,x.located]; rfl

theorem typed (x : Formed e Γ p a) :
    ContextFormation (rules e) (.snoc Γ a) ∧ ContextFormation (rules e) Γ ∧
      Typing (rules e) Γ x.value a :=
  ((requires ..).mp ⟨x.evidence,x.checked⟩).2

/-- The field substitution comes from this occurrence of this operation.
It types the application in the final registration, even when the name
or the order of its fields has changed since its declaration. -/
theorem application {L : Language} (formed : DependentJudgments.Formed L)
    {f : String} {xs : List Pattern} {i : ConstructorNames.Interpretation}
    (x : Formed L.entry Γ (.apply f xs) a) (named : head L.entry f = some i) :
    ∃ σ : Assignment i.before.arity n,
      readTelescope L.entry (fun _ => none) i.before.arguments Fin.elim0 xs = some (forward σ) ∧
      FormationSensitive.CtxMor (rules L.entry) i.before.arguments Γ σ ∧
      x.value = ConstructorNames.apply i σ ∧
      DeclarationSpine (rules L.entry) Γ x.value (subst σ i.before.result) := by
  have pos := x.located
  simp only [read,Objects.application,named,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at pos
  obtain ⟨args,seen,σ,readArgs,live,checks⟩ := pos
  have valid := ((requires ..).mp ⟨x.evidence,x.checked⟩).1
  rw [←checks] at valid
  have morphism := ((slots_iff ..).mp valid).2
  have op : constructor L.entry f = some i := by
    unfold head at named; split at named
    · contradiction
    · assumption
  have declared := declared_head formed.objects (position := none) (current := L.entry) rfl op Γ
  exact ⟨σ,seen.trans (congrArg some ((vector_iff ..).mp readArgs)),morphism,live.symm,
    live ▸ ConstructorNames.typed i declared morphism⟩

end Formed

#print axioms search_iff
#print axioms Formed.application
#print axioms Formed.expression

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects
