module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationPlanning
public import Mettapedia.Logic.ConstraintTypes.TraceProgress

/-!
# Ordered planning alternatives of a free PeTTa declaration

For a completely free assignment result, the arrow initialization
constructs `->` and uses `append(Inputs, [Result], Fields)` to offer each
length, starting with no inputs. This is translation search. It is not a
new arity selection after instantiation. The finite observation preserves
its produced plans and leaves the unused search open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationAlternatives

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Chain)
open MainlineOpenApplication (Plan)
open MainlineDeclarationPlanning (Call decode chain selected route checkedAt)

variable {Code Fault Effect : Type}

def support (call : Call) (visible live : List TypeTerm) : List TypeTerm :=
  call.head.carrier.base :: (call.head.carrier.bound ++ call.supplied ++ live ++ visible ++
    (match call.head.evidence with
      | none => []
      | some saved => saved.carrier.base :: (saved.carrier.bound ++ saved.seen ++ saved.chains.map MainlineOpenChains.chainShape)))

def firstName (call : Call) (visible live : List TypeTerm) : Nat := FiniteNameFloor.floor (σ := signature) id (support call visible live)

theorem reserve_caller (call : Call) (visible live : List TypeTerm) (term : TypeTerm) (name : Nat)
    (mentioned : term ∈ support call visible live) (occurs : name ∈ term.freeVars) : name < firstName call visible live :=
  FiniteNameFloor.below (σ := signature) (coordinate := id) mentioned occurs

structure FreshChain where
  contract : Chain
  nextName : Nat

def generated (first arity : Nat) : FreshChain :=
  ⟨chain ((List.range arity).map (fun position => .var (first + position))) (.var (first + arity)), first + arity + 1⟩

theorem generated_input_count (first arity : Nat) : (generated first arity).contract.parameters.length = arity := by
  simp [generated, chain]

/-- Arms of one decoder call start at the same private-name floor. In each
arm the fields are freshly distinct and the continuation receives the new
floor, not a reference to another arm's bindings. -/
def choices (stop : Fault) (first : Nat) : Nat → Nat → Trace FreshChain Fault Effect
  | 0, _ => .fault stop
  | window + 1, arity => .answer (generated first arity) (choices stop first window (arity + 1))

theorem chosen_arities (stop : Fault) (first window arity : Nat) :
    ((choices (Effect := Effect) stop first window arity).answers.map (fun picked => picked.contract.parameters.length)) =
      List.range' arity window := by
  induction window generalizing arity with
  | zero => rfl
  | succ window ih => simp [choices, Trace.answers, generated_input_count, List.range'_succ, ih]

theorem unused_arities_remain_open (stop : Fault) (first window arity : Nat) :
    (choices (Effect := Effect) stop first window arity).terminalFault = some stop := by
  induction window generalizing arity with
  | zero => rfl
  | succ window ih => exact ih _

private theorem choices_extend (retry : Fault → Prop) (stop : Fault) (pending : retry stop)
    (first window extra arity : Nat) :
    Trace.Progress retry (choices (Effect := Effect) stop first window arity) (choices stop first (window + extra) arity) := by
  induction window generalizing arity with
  | zero => exact .reopen pending _
  | succ window ih =>
    rw [Nat.succ_add]
    exact .answer (generated first arity) (ih (arity + 1))

def alternatives (stop : TypeTerm → Fault) (window : Nat) : List TypeTerm → Nat → Trace (List Chain) Fault Effect
  | [], _ => .answer [] .done
  | raw :: rest, first =>
    match decode raw with
    | .refusal => .done
    | .finite shape => (alternatives stop window rest first).map (shape :: ·)
    | .free _ =>
      (choices (stop raw) first window 0).bind (fun generated =>
        (alternatives stop window rest generated.nextName).map (generated.contract :: ·))

theorem finite_family_has_one_alternative (stop : TypeTerm → Fault) (window : Nat)
    {raw : List TypeTerm} {contracts : List Chain} (decoded : MainlineDeclarationPlanning.Decodes raw contracts) (first : Nat) :
    alternatives (Effect := Effect) stop window raw first = .answer contracts .done := by
  induction decoded generalizing first with
  | nil => rfl
  | cons this _ ih => simp [alternatives, this, ih, Trace.map]

def OpenStop (stop : TypeTerm → Fault) (reason : Fault) : Prop := ∃ term, stop term = reason

theorem alternatives_extend (stop : TypeTerm → Fault) (window extra : Nat) (raw : List TypeTerm) (first : Nat) :
    Trace.Progress (OpenStop stop) (alternatives (Effect := Effect) stop window raw first)
      (alternatives stop (window + extra) raw first) := by
  induction raw generalizing first with
  | nil => exact .refl _
  | cons term rest ih =>
    cases found : decode term with
    | refusal => simp only [alternatives, found]; exact .done
    | finite shape => simpa only [alternatives, found] using (ih first).map (shape :: ·)
    | free name =>
      simp only [alternatives, found]
      exact (choices_extend _ _ ⟨term, rfl⟩ first window extra 0).bind
        (fun picked => (ih picked.nextName).map (picked.contract :: ·))

def planWindow (stop : TypeTerm → Fault) (window : Nat) (call : Call) (visible live : List TypeTerm)
    (headGoals : Option Code) (ordinary : Code) : Trace (Plan Code) Fault Effect :=
  match MainlineDeclarationPlanning.plan call visible headGoals ordinary with
  | .refused => .done
  | .suspendedDeclaration _ =>
    let raw := selected call visible
    (alternatives stop window raw (firstName call visible live)).filterMap fun contracts =>
      if contracts.all (fun contract => decide (call.head.carrier.bound.length ≤ contract.parameters.length)) then
        some (checkedAt headGoals (call.request (route call raw) contracts))
      else none
  | fixed => .answer fixed .done

theorem refusal_is_not_an_ordinary_alternative (stop : TypeTerm → Fault) (window : Nat) (call : Call)
    (visible live : List TypeTerm) (headGoals : Option Code) (ordinary : Code)
    (refused : MainlineDeclarationPlanning.plan call visible headGoals ordinary = .refused) :
    planWindow (Effect := Effect) stop window call visible live headGoals ordinary = .done := by simp [planWindow, refused]

theorem larger_windows_keep_the_prepared_prefix (stop : TypeTerm → Fault) (window extra : Nat) (call : Call)
    (visible live : List TypeTerm) (headGoals : Option Code) (ordinary : Code) :
    Trace.Progress (OpenStop stop) (planWindow (Effect := Effect) stop window call visible live headGoals ordinary)
      (planWindow stop (window + extra) call visible live headGoals ordinary) := by
  cases found : MainlineDeclarationPlanning.plan call visible headGoals ordinary with
  | suspendedDeclaration _ =>
    simpa only [planWindow, found] using (alternatives_extend (Effect := Effect) stop window extra
      (selected call visible) (firstName call visible live)).filterMap (fun contracts =>
        if contracts.all (fun contract => decide (call.head.carrier.bound.length ≤ contract.parameters.length)) then
          some (checkedAt headGoals (call.request (route call (selected call visible)) contracts))
        else none)
  | checked _ | checkedAfter _ _ | ordinary _ | refused => simp only [planWindow, found]; exact .refl _

end Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationAlternatives
