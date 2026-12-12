module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaQuotedEquationSelection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedSaturationRounds

/-! # Explicit positive closure with rules returned by an equation
This client accepts exactly one read group and one make group, in that
order. The caller supplies its fact decoder, so any restrictions on the
accepted data constructors stay explicit. Grammar or fact decoding
failure declines the whole call; it does not discard an alternative. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaQuotedClosure
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.GSLT.Causality.ResourceInteraction (System)
open Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Proofs (Presentation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence)
open Mettapedia.Machines.BoundedPositiveClosure (bounded)
open PeTTaQuotedEquationSelection (word)
variable {R : Type}

structure Rule (R : Type) where
  origin : Nat
  name : String
  reads : List R
  makes : List R
  deriving Repr

def decode (fact : Atom → Option R) (offer : Nat × Atom) : Option (Rule R) := do
  let .expression [.symbol "rule",.symbol n,.expression (.symbol "read"::as_),.expression (.symbol "make"::bs)] := offer.2 | none
  let a ← as_.mapM fact
  let b ← bs.mapM fact
  return ⟨offer.1,n,a,b⟩

def system (R : Type) : System R where
  Site := Unit
  Instance := fun _ => Rule R
  consume _ := 0
  read r := r.reads
  produce r := r.makes

def syntax_ (R : Type) : Presentation (system R) where
  args e := e.2.reads
  exact _ := rfl
  makes e := e.2.makes
  ports _ := rfl

def entries (cs : List (Rule R)) : List (system R).Entry := cs.map (⟨(),·⟩)

def quotedCall (decodeFact : Atom → Option R) (atoms : List Atom) (head : String) (vs : List Atom) :=
  (word atoms head vs).bind (·.mapM (decode decodeFact))

theorem decoded {fact : Atom → Option R} {offer : Nat × Atom} {r : Rule R} :
    decode fact offer=some r ↔ ∃ as_ bs,
      offer=(r.origin,.expression [.symbol "rule",.symbol r.name,.expression (.symbol "read"::as_),.expression (.symbol "make"::bs)]) ∧
      as_.mapM fact=some r.reads ∧ bs.mapM fact=some r.makes := by
  obtain ⟨i,body⟩ := offer
  constructor
  · intro yes; unfold decode at yes; split at yes
    · rename_i n a b shape
      change body=_ at shape; subst body
      cases ha : a.mapM fact <;> cases hb : b.mapM fact <;> simp [ha,hb] at yes
      subst r; exact ⟨_,_,rfl,ha,hb⟩
    · contradiction
  · rintro ⟨a,b,eq,ha,hb⟩; cases eq; simp [decode,ha,hb]

private theorem members {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f=some ys) : List.Forall₂ (fun x y => f x=some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    cases h : f x <;> cases t : xs.mapM f <;> simp [List.mapM_cons,h,t] at ok
    subst ys; exact .cons h (ih _ t)

/-- The handoff to closure is the exact ordered word produced by the
guest's entered call. Each destination rule is decoded independently at
its issuing declaration occurrence. The state before and after the
equation application is the same. -/
theorem source {fact : Atom → Option R} {atoms : List Atom} {head : String} {vs : List Atom}
    {cs : List (Rule R)} (ok : quotedCall fact atoms head vs=some cs) (state : Effects.State)
    (env : Subst) (i : Nat) (io : Eval.ioHead head=false) (lib : StdLib.known head=false) :
    ∃ offers, word atoms head vs=some offers ∧
      (Eval.theory (SpaceSemantics.index atoms)).MultiStep
        {state,control := .arguments env (.function head) [] vs i}
        (Eval.finished state (offers.map Prod.snd) [] []) ∧
      List.Forall₂ (fun t r => decode fact t=some r) offers cs := by
  obtain ⟨offers,present,all_⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨offers,present,PeTTaQuotedEquationSelection.application atoms head vs state env i io lib present,
    members _ _ _ all_⟩

variable [DecidableEq R] [Hashable R]
/-- The extra operation is explicitly requested; opening an equation word
by itself never runs this machine. -/
def saturate {w : Nat} (key : R → Fin w) (fact : Atom → Option R)
    (atoms : List Atom) (head : String) (vs : List Atom) (seeds : List R) (fuel : Nat) :
    Option ((R → Presence) × Bool) :=
  (quotedCall fact atoms head vs).bind (fun cs =>
    WeightedSaturationRounds.guest (system R) (syntax_ R) key (entries cs) seeds fuel)

theorem exact_result {w : Nat} (key : R → Fin w) (fact : Atom → Option R)
    (atoms : List Atom) (head : String) (vs : List Atom) (seeds : List R) (fuel : Nat) :
    saturate key fact atoms head vs seeds fuel =
      (quotedCall fact atoms head vs).map (fun cs =>
        let out := bounded (WeightedSaturationRounds.rules (system R) (syntax_ R) (entries cs)) seeds.toFinset fuel
        (WeightedSaturationRounds.facts out.1,out.2)) := by
  cases h : quotedCall fact atoms head vs with
  | none => simp [saturate,h]
  | some cs =>
    have adm : WeightedSaturationRounds.admitted (system R) (entries cs)=true :=
      (WeightedSaturationRounds.admitted_iff ..).mpr (fun _ _ => rfl)
    simp [saturate,h,WeightedSaturationRounds.public_exact,adm]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaQuotedClosure
