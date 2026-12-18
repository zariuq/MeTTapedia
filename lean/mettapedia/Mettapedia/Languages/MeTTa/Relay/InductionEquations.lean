module

public import Mettapedia.Languages.MeTTa.Relay.InductionClient

/-!
# Computation laws of a local induction operation

The receiver asks about every constructor at arbitrary parameters,
motive, methods and fields. The left side eliminates the constructed
object. The right side supplies the corresponding method with its
fields and recursive calls, using exactly the paths that generated
the induction hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InductionEquations

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle SignatureFormation InductionPrinciple InductionClient TransparentComparison

variable {n : Nat}

structure Equation (n : Nat) where
  type : Term n
  left : Term n
  right : Term n

def Equation.bind (A : Term n) (eq : Equation (n+1)) : Equation n :=
  ⟨.pi A eq.type,.lam eq.left,.lam eq.right⟩

def Equation.compare (eq : Equation 0) : Comparison :=
  ⟨.ofTm eq.left,.ofTm eq.right,.ofTm eq.type⟩

def constructor (d : Article) : List Shape → {n : Nat} → Term n → Term n →
    Term n → Term n → Term n → List (Term n) → Option (Equation n)
  | [],_,target,ctor,motive,op,arm,extra => do
    let T ← atChild d.name d.params motive target ctor
    let lhs ← atChild d.name d.params op target ctor
    return ⟨T,lhs,applyArgs arm extra⟩
  | q::qs,_,.pi a b,ctor,motive,op,arm,extra => do
    let calls := bundle d.name d.params .call q (rename wk a) (.var 0) (rename wk op)
    guard (calls.isSome == q.needed)
    let rest ← constructor d qs b (next ctor) (rename wk motive)
      (rename wk op) (next arm) (extra.map (rename wk) ++ calls.toList)
    return .bind a rest
  | _::_,_,_,_,_,_,_,_ => none

/-- Bind the shared arguments to the induction operation. At the end
of this walk the remaining arguments would be the indices and major
premise. Here those are determined by the chosen constructor. -/
def shared (q : Request) (i : Nat) (e : Entry) :
    Nat → {n : Nat} → Term n → List (Term n) → Option (Equation n)
  | j+1,_,.pi a b,args => do
    let eq ← shared q i e j b (args.map (rename wk) ++ [.var 0])
    return .bind a eq
  | 0,_,_,args => do
    let ps := args.take q.family.params
    let motive ← args[q.family.params]?
    let arm ← args[q.family.params + 1 + i]?
    let telescope ← specialize (liftClosed e.body) ps
    constructor q.family e.printed telescope (applyArgs (.const e.label) ps) motive
      (applyArgs (.const q.key) args) arm []
  | _+1,_,_,_ => none

def law (q : Request) (i : Nat) : Option (Equation 0) := do
  let e ← q.family.constructors[i]?
  let A ← principle q.family q.level
  shared q i e (q.family.params + 1 + q.family.constructors.length) A []

def Respects (Q : Rules Tower.Head) (s : Frame) (r : Reading s) (q : Request) : Prop :=
  ∀ i < q.family.constructors.length,
    ∃ eq, law q i = some eq ∧ Agrees Q s r eq.compare

/-- All the displayed comparisons and the observation of the original
program use the very same assignment. -/
structure Realization (Q : Rules Tower.Head) (ds : List Item) (qs : List Request)
    (vs : Supply) (c : Comparison) extends InstanceAt Q ds qs vs c where
  computes : ∀ q ∈ qs, Respects Q review.context (reading values) q

open TypedEquality TypedEquality.Normalization

variable {Q : Rules Tower.Head} {Γ : Ctx Tower.Head n}

/-- Arguments may themselves be replaced by checked equals. The
subsequent domains are instantiated by the left arguments. -/
inductive Arguments (Q : Rules Tower.Head) (Γ : Ctx Tower.Head n) :
    Tm Tower.Head n → List (Tm Tower.Head n) → List (Tm Tower.Head n) → Tm Tower.Head n → Prop where
  | nil {A} : Arguments Q Γ A [] [] A
  | cons {x y A T : Tm Tower.Head n} {B : Tm Tower.Head (n+1)} {xs ys} :
      Equal Q Γ x y A → Arguments Q Γ (inst0 x B) xs ys T →
      Arguments Q Γ (.pi A B) (x::xs) (y::ys) T

theorem Arguments.apply {A T f g : Tm Tower.Head n} {xs ys}
    (args : Arguments Q Γ A xs ys T) (eq : Equal Q Γ f g A) :
    Equal Q Γ (applyArgs f xs) (applyArgs g ys) T := by
  induction args generalizing f g with
  | nil => exact eq
  | cons h _ ih => exact ih (.appCong eq h)

variable {ds : List Item} {qs : List Request} {vs : Supply} {c : Comparison}

/-- Each equation is valid at arbitrary typed inputs in any larger
context, not just at the input used for the observed answer. -/
theorem Realization.atConstructor (model : Realization Q ds qs vs c)
    {q : Request} (requested : q ∈ qs) {i : Nat} (index : i < q.family.constructors.length) :
    let s := model.review.context
    let σ := ATm.eraseSub model.values
    ∃ eq x y T, law q i = some eq ∧ read s.names eq.left = some x ∧
      read s.names eq.right = some y ∧ read s.names eq.type = some T ∧
      ∀ {m} {Δ : Ctx Tower.Head m} {args args' A},
        Arguments Q Δ (liftClosed (subst σ T)) args args' A →
        Equal Q Δ (applyArgs (liftClosed (subst σ x)) args)
          (applyArgs (liftClosed (subst σ y)) args') A := by
  obtain ⟨eq,generated,_,_,x,y,T,left,right,ty,h⟩ := model.computes q requested i index
  simp only [Equation.compare,ATm.erase_ofTm] at left right ty
  refine ⟨eq,x,y,T,generated,left,right,ty,?_⟩
  intro m Δ args args' A inputs
  exact inputs.apply (h.rename (ρ := Fin.elim0) (by intro j; exact j.elim0))

/-- The declarations and a supplied interpretation do not depend on
the client's question. Only typed bindings, never previous answers,
enter the next comparison. -/
structure Environment (Q : Rules Tower.Head) (ds : List Item) (qs : List Request) (vs : Supply) where
  context : Review Q ds qs []
  values : ATm.ASub Tower.Head context.context.size 0
  named : Supplies context.context vs values
  typed : ASubstMor Q context.context.context .nil values

def Environment.holds (e : Environment Q ds qs vs) (c : Comparison) :=
  Agrees Q e.context.context (reading e.values) c

def Environment.apply (e : Environment Q ds qs vs) (proof : e.holds c) :
    InstanceAt Q ds qs vs c where
  review := ⟨e.context.base,e.context.context,e.context.loaded,e.context.bound,by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl | rfl)
    · exact proof.1
    · exact proof.2.1⟩
  values := e.values
  named := e.named
  typed := e.typed
  result := proof

def Environment.lawful (e : Environment Q ds qs vs) :=
  ∀ q ∈ qs, Respects Q e.context.context (reading e.values) q

def Environment.realize (e : Environment Q ds qs vs)
    (all : e.lawful) (proof : e.holds c) : Realization Q ds qs vs c :=
  ⟨e.apply proof,all⟩

end Mettapedia.Languages.MeTTa.Relay.InductionEquations
