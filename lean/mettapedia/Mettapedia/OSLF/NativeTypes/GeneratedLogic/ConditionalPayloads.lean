module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversion
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedQuotient

/-!
# Typed payloads of conditional rule derivations

The observation is computed from an ordinary witness and the preorder of
formation choices. It reads a capture at its declaration telescope,
a recursive request and reply at the scope of the call, a provider's
instantiated columns at the current scope, and every quantified member
at the home of its collection. Repeated members have separate positions.

The same definition reads the actual source operations or the operations
obtained from the compiled instructions. Missing local fillers are outside
this observation. They need not occur in the ordinary witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

structure Interface where
  scope : List TypeExpr
  sort : TypeExpr
  deriving DecidableEq, Repr

inductive Role
  | captured (name : String)
  | returned (name : String)
  | sent
  | reply
  | argument (name : String)
  | member (name : String)
  deriving DecidableEq, Repr

structure Position where
  role : Role
  kind : Interface
  deriving DecidableEq, Repr

abbrev Payload := Position × Pattern

def Sorted (J : Typing) (xs : List Payload) : Prop :=
  ∀ x ∈ xs, J x.1.kind.scope x.2 x.1.kind.sort

variable {J : Typing} {xs ys : List Payload}

theorem Sorted.cons {role : Role} {Γ : List TypeExpr} {p : Pattern} {a : TypeExpr}
    (tail : Sorted J xs) (head : J Γ p a) :
    Sorted J ((⟨role,Γ,a⟩,p) :: xs) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact head
  · exact tail _ m

theorem Sorted.append (left : Sorted J xs) (right : Sorted J ys) : Sorted J (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨left,right⟩

theorem nil_sorted : Sorted J [] := fun _ h => by cases h

def localFields (role : String → Role) (Γ : List TypeExpr) (locals : TypedOccurrences.Context)
    (bs : Bindings) : List Payload :=
  locals.filterMap fun (x,Δ,a) => (bs.lookup x).map fun v => (⟨role x,Δ ++ Γ,a⟩,v)

def arguments (Γ : List TypeExpr) (name : String) : List Pattern → List TypeExpr → List Payload
  | x :: xs,t :: ts => (⟨.argument name,Γ,t⟩,x) :: arguments Γ name xs ts
  | _,_ => []

theorem locals_sorted {Γ : List TypeExpr} {locals : TypedOccurrences.Context} {bs : Bindings}
    (assigned : TypedOccurrences.WithTyping.Assigned J Γ locals bs) (role : String → Role) :
    Sorted J (localFields role Γ locals bs) := by
  intro field member
  obtain ⟨⟨x,Δ,t⟩,present,eq⟩ := List.mem_filterMap.mp member
  obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact assigned x Δ t present v read

theorem args_sorted {Γ : List TypeExpr} {ps : List Pattern} {ts : List TypeExpr}
    (typed : List.Forall₂ (J Γ) ps ts) (name : String) :
    Sorted J (arguments Γ name ps ts) := by
  induction typed with
  | nil => exact nil_sorted
  | cons h _ ih => exact ih.cons h

def after (before : Bindings) : Witness → Bindings
  | .base bs | .premiseStep _ _ _ bs => bs
  | _ => before

variable {I : Type} (P : TypedConversion.Operations I)

mutual
  def fields (Γ : List TypeExpr) (visits : List I) : Witness → List Payload
    | .rule _ bs ws =>
      match visits with
      | [] => []
      | i :: ids =>
        let f := P.formation i
        localFields .captured Γ f.locals bs ++
          sequence Γ f.locals bs (P.tests i) f.premises ids ws
    | _ => []
  termination_by structural w => w

  def action (Γ Ω : List TypeExpr) (before : Bindings) (port : TypedConversion.Port)
      (d : Demand) (visits : List I) : Witness → List Payload
    | .base final =>
      match port,d with
      | .relation name offer _ _,.relation ts =>
        arguments (Ω ++ Γ) name ((offer final).getD []) ts
      | _,_ => []
    | .premiseStep child result _ final =>
      match port,d with
      | .call _ _ send _ _,.call Δ a b =>
        let entry := ((send before final).map fun request => (⟨Role.sent,Δ ++ Γ,a⟩,request) : Option Payload)
        entry.toList ++ fields (Δ ++ Γ) visits child ++ [(⟨.reply,Δ ++ Γ,b⟩,result)]
      | _,_ => []
    | .forAll ws =>
      match port,d with
      | .each _ c x nested,.each Λ a inner =>
        match before.lookup c with
        | some (.collection _ elems none) =>
          members Γ (TypedOccurrences.nested Ω Λ) Λ before x a nested inner visits elems ws
        | _ => []
      | _,_ => []
    | _ => []
  termination_by structural w => w

  def members (Γ Ω Λ : List TypeExpr) (before : Bindings) (x : String) (a : TypeExpr)
      (body : TypedConversion.Port) (d : Demand) (visits : List I) :
      List Pattern → List Witness → List Payload
    | elem :: elems,w :: ws =>
      (⟨.member x,Λ ++ Γ,a⟩,elem) ::
        (action Γ Ω (bindParameter before x elem) body d visits w ++
          members Γ Ω Λ before x a body d (visits.drop (positions w).length) elems ws)
    | _,_ => []
  termination_by structural _ ws => ws

  def sequence (Γ : List TypeExpr) (locals : TypedOccurrences.Context) (before : Bindings)
      (ps : List TypedConversion.Port) (ds : List Demand) (visits : List I) :
      List Witness → List Payload
    | [] => []
    | w :: ws =>
      match ps,ds with
      | p :: ports, d :: demands =>
        let current := after before w
        action Γ [] before p d visits w ++ localFields .returned Γ locals current ++
          sequence Γ locals current ports demands (visits.drop (positions w).length) ws
      | _,_ => []
  termination_by structural ws => ws
end

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
