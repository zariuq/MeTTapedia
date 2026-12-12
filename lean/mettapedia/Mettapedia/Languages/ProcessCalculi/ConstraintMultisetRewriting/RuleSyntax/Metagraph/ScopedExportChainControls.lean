module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportPolicyFootprints
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningControls

/-! # Two producers and a consumer under object binders
C reads A's duplicated export, preserves the caller, and introduces its
own unknown at the escaped part. B can move past C, but A cannot. An
unrelated live occurrence holds scope 41. It is not free for allocation. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Chain
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Export
open ScopedOpening.Controls (S Slot localAr sharedAr D T E scope lam pair caller exportAt blank)
open ScopedEncoding (Scope)
local instance baseEq : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance extEq : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)
local instance headEq (s : E.Srt) : DecidableEq (E.Op s) :=
  inferInstanceAs (DecidableEq (ContextualFrame.Controls.Operator ⊕ ContextualFamily.Operator D s))

local instance answerEq (Γ : Ctx S) (s : S.Srt) : DecidableEq (Term E Γ s) :=
  Mettapedia.OSLF.Binding.decEqTerm (S:=E)
local instance bodyEq : DecidableEq (Body D (localAr Slot.matcher)) := answerEq scope ()

def seed : Term E scope () := lam (pair (pair (.var (.succ .zero)) (.var (.succ .zero))) (pair (.var .zero) caller))
def product (a : Nat) : Term E scope () := lam (pair (pair (exportAt a) (exportAt a)) (pair (.var .zero) caller))
def consumption (a c : Nat) : Term E scope () := pair (pair (exportAt a) (exportAt a)) (pair (exportAt c) caller)
def root (a b c : Term E scope ()) : Term E [] () := pair (lam seed) (pair (lam a) (pair (lam b) (lam c)))
def initial : ScopedOccurrences.Roots (S:=E) Controls.outer := fun o =>
  if o=0 then some (root blank blank blank) else if o=3 then some (lam (exportAt 41)) else none
def sites := [0,3]
def reservedScopes := ({7} : Finset Nat) ∪ Single.inventory initial sites
theorem inventory_exact : Ledger.Covers reservedScopes initial := by
  apply Single.inventory_covers; intro o t hit
  by_cases a : o=0
  · simp [sites,a]
  · by_cases b : o=3
    · simp [sites,b]
    · simp [initial,a,b] at hit

abbrev R := Recipe localAr sharedAr Nat Slot.matcher
def aPath : Path := [1,0,0]
def bPath : Path := [1,1,0,0]
def cPath : Path := [1,1,1,0]
def port (p : Path) (ctx : Ctx S) : ScopedTransfers.Live.Key E Nat := ((0,p),(ctx,()))
def leftPort := port (aPath++[0,0,0]) [(),()]
def rightPort := port (aPath++[0,0,1]) [(),()]

def producer (p : Path) : R :=
  ⟨(0,[0,0]),(0,p),scope,scope,Controls.cs,Controls.us,.pure true,fun _ _ => .pure true⟩
def guard (b v : Term E scope ()) : ScopedTransfers.Live.Q E Nat Bool :=
  @ite _ (b=v) (answerEq scope () b v) (.pure false) (both leftPort rightPort)

set_option backward.isDefEq.respectTransparency false in
private theorem guard_law (π : Equiv.Perm Nat) (b v : Term E scope ()) :
    query π (guard b v) = guard (instantiate (action π) b) (instantiate (action π) v) := by
  let change_ := fun (x : Term E scope ()) => instantiate (action π) x
  have faithful : Function.Injective change_ := Function.LeftInverse.injective (fun t => inverse π t)
  unfold guard
  by_cases eq : b=v
  · rw [ite_eq_left eq,ite_eq_left (congrArg change_ eq)]; rfl
  · rw [ite_eq_right eq,ite_eq_right (fun same => eq (faithful same))]
    exact both_invariant π leftPort rightPort

def consumer : R :=
  ⟨(0,aPath++[0]),(0,cPath),[(),()],scope,.cons (.var .zero) .nil,Controls.us,present leftPort,
    guard⟩

def book : Catalogue localAr sharedAr Nat Nat := ⟨fun _ => .matcher,fun i =>
  if i=0 then producer aPath else if i=1 then producer bPath else consumer⟩

theorem natural (π : Equiv.Perm Nat) (i : Nat) : NaturalAt π (book.recipe i) := by
  change NaturalAt π (if i=0 then producer aPath else if i=1 then producer bPath else consumer)
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  · split
    · exact ⟨rfl,fun _ _ => rfl⟩
    · exact ⟨present_invariant π leftPort,guard_law π⟩

def start : ScopedTransfers.Schedules.World S D Controls.outer (Nat × Nat) := ⟨initial,[]⟩
def execute := JointRound.run (ScopedTransfers.Schedules.step (Single.original book)) start
def policies : Single.Registry book :=
  fun i => some ⟨∅,fun π _ => natural π i⟩
def verify := Single.check book policies initial reservedScopes

/-- An authority that inspects the actual numeric scope is deliberately
not a member of this invariant fragment. -/
def numbered : R := {consumer with writer := fun _ v => .pure (decide (Activation.key 10 Slot.output ∈ support v))}
def numberedBook : Catalogue localAr sharedAr Nat Nat :=
  ⟨fun _ => .matcher,fun i => if i=2 then numbered else book.recipe i⟩

theorem numbered_exact (π : Equiv.Perm Nat) : NaturalAt π numbered ↔ π 10=10 := by
  constructor
  · intro law
    have test := law.writer blank (exportAt 10)
    have renamedValue : instantiate (action π) (exportAt (Γ:=scope) 10) = exportAt (π 10) := rfl
    change Mettapedia.Machines.ReadOnlyQuery.Program.pure (Key:=ScopedTransfers.Live.Key E Nat)
      (Value:=ScopedTransfers.Live.Reply E) true =
      .pure (decide (Activation.key 10 Slot.output ∈ support (instantiate (action π) (exportAt (Γ:=scope) 10)))) at test
    rw [renamedValue] at test
    have seen := of_decide_eq_true (Mettapedia.Machines.ReadOnlyQuery.Program.pure.inj test).symm
    exact (congrArg Mettapedia.Logic.LP.ScopedVar.scope (Sum.inl.inj (List.mem_singleton.mp seen))).symm
  · intro fixed
    refine ⟨present_invariant π leftPort,?_⟩
    intro b v
    change Mettapedia.Machines.ReadOnlyQuery.Program.pure (Key:=ScopedTransfers.Live.Key E Nat)
      (Value:=ScopedTransfers.Live.Reply E) (decide (Activation.key 10 Slot.output ∈ support v)) =
      .pure (decide (Activation.key 10 Slot.output ∈ support (instantiate (action π) v)))
    apply congrArg Mettapedia.Machines.ReadOnlyQuery.Program.pure
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (Single.literal π 10 Slot.output fixed v).symm

set_option backward.isDefEq.respectTransparency false in
def numberedPolicies (register : Bool) : Single.Registry numberedBook := fun i =>
  if h : i=2 then
    if register then some ⟨{10},fun π fixed => by
      change NaturalAt π (if i=2 then numbered else book.recipe i)
      rw [ite_eq_left h]; exact (numbered_exact π).mpr (fixed 10 (Finset.mem_singleton_self _))⟩ else none
  else some ⟨∅,fun π _ => by
    change NaturalAt π (if i=2 then numbered else book.recipe i)
    rw [ite_eq_right h]; exact natural π i⟩

def sameTerm {Γ : Ctx S} (a b : Term E Γ ()) := @decide (a=b) (answerEq Γ () a b)
def sameReads (a b : ScopedTransfers.Live.Trace E Nat) := decide (a=b)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Chain
