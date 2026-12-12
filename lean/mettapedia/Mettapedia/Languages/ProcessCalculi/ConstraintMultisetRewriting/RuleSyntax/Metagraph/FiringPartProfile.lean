module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartRequests

/-! # Recognizing a source firing's equality requests
An address is checked against the selected opened input, not a string that
looks like a variable in the caller's store. This check is for one lowering;
a declined profile says nothing against the original rule. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartProfile
open Mettapedia.Logic.LP PrincipalPart JointPartRequests FiringPartRequests
open OneFrame (frames Terms)
open FiniteOpeningObservation (FO)
variable {σ : LPSignature} {O : Type} [DecidableEq O] [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] {P : Program (Terms (Term σ))}
local notation "X" => frames (FO σ)

def showsFormal (p : List Nat) (v : σ.vars) (t : Term σ) :=
  match follow t p with
  | .hit (.var w) => decide (w = v)
  | _ => false

omit [DecidableEq O] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem showsFormal_exact (p : List Nat) (v : σ.vars) (t : Term σ) :
    showsFormal p v t = true ↔ follow t p = .hit (.var v) := by
  cases h : follow t p with
  | hit u => cases u <;> simp [showsFormal,h]
  | invalid | blocked => simp [showsFormal,h]

def port? (s : S σ O) (f : F σ O P) (x : Port σ O) :=
  let inputs := (f.opened X).take.zip f.selection.taken ++ (f.opened X).read.zip f.selection.read
  decide (x.occurrence ∈ s.present) && inputs.any fun (t,o) =>
    decide (o = x.occurrence) && showsFormal x.path x.localName t

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem port_exact (s : S σ O) (f : F σ O P) (x : Port σ O) :
    port? s f x = true ↔ Captured s f x := by
  unfold port? Captured
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_append]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨⟨t,o⟩,mem,eq⟩
    obtain ⟨rfl,term⟩ := eq
    exact ⟨t,(showsFormal_exact ..).mp term,mem⟩
  · rintro ⟨t,h,m⟩
    exact ⟨(t,x.occurrence),m,by simp [(showsFormal_exact ..).mpr h]⟩

def sameChecks : List (Check (Term σ)) → List (Port σ O) → Bool
  | [],[] => true
  | .equal l r::cs,x::xs => decide (l = .var x.localName ∧ r = x.wanted) && sameChecks cs xs
  | _,_ => false

omit [DecidableEq O] in
theorem sameChecks_exact (cs : List (Check (Term σ))) (xs : List (Port σ O)) :
    sameChecks cs xs = true ↔ cs = xs.map Port.check := by
  induction cs generalizing xs with
  | nil => cases xs <;> simp [sameChecks]
  | cons c cs ih =>
    cases xs with
    | nil => cases c <;> simp [sameChecks]
    | cons x xs => cases c <;> simp [sameChecks,Port.check,ih,and_assoc]

def accepts (s : S σ O) (f : F σ O P) (ts qs : List (Port σ O)) : Bool :=
  (ts++qs).all (port? s f) && decide ((f.opened X).tell = ts.map Port.tell) &&
    sameChecks (f.opened X).checks qs && (f.collectOpened X).isEmpty

theorem exact_profile (s : S σ O) (f : F σ O P) (ts qs : List (Port σ O)) :
    accepts s f ts qs = true ↔ Profile s f ts qs := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,port_exact,decide_eq_true_eq,
    sameChecks_exact,List.isEmpty_iff]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,fun p => ⟨⟨⟨p.ports,p.tells⟩,p.checks⟩,p.collects⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartProfile
