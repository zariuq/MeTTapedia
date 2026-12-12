module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FramedTransform
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedSearch

/-! # Structural return templates for dependent evaluation places

The fixed return pattern includes every enclosing constructor and the
abstractions contributed by the local telescope. Its condition can supply
only the transported variable fields required by that pattern.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransformTemplates
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open RelativeBindingTelescope (Locals)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst inst_congr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm symTerm inst_appTerm)
open StructuralPhaseRules (frame)
open FramedTransform
abbrev Row := RuleSyntax.Presentation.Schematic.Tm

def base (t : Row) := t.freeVars.sup id + 1

/-- Three fresh registers hold the caller display, saved subject, and
returned child row. All other registers retain their ordinary slot/depth reading. -/
def assign (template : Row) (ty subject reply : Expr) (θ : Nat → Expr) (i : Nat) : Expr :=
  if i = base template then ty else if i = base template + 1 then subject else if i = base template + 2 then reply else θ i

private theorem inst_assign (t : Row) (ty s v : Expr) (θ : Nat → Expr) : inst (assign t ty s v θ) t = inst θ t := by
  apply inst_congr
  intro i iv
  have max := Finset.le_sup (f := id) iv
  change i ≤ t.freeVars.sup id at max
  have lt : (i : Nat) < base t := Nat.lt_succ_of_le max
  simp only [assign,if_neg (Nat.ne_of_lt lt),if_neg (Nat.ne_of_lt (lt.trans_le (Nat.le_add_right _ 1))),
    if_neg (Nat.ne_of_lt (lt.trans_le (Nat.le_add_right _ 2)))]


def parts : Expr → Option (Expr × Expr)
  | .app a b => some (a,b)
  | _ => none

private theorem parts_iff (x a b : Expr) : parts x = some (a,b) ↔ Expr.app a b = x := by
  cases x <;> simp [parts,eq_comm]

def leave (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) : Gate where
  lhs := bracket (appTerm (.var (base t)) (.var (base t+1))) (phase true (.var (base t+2)))
  rhs := phase true (appTerm (.var (base t)) t)
  propose x := do
    let (saved,inside) ← unbox x
    let (a,s) ← parts saved
    let v ← unframe 1 inside
    let θ ← fields saved v
    return assign t a s v θ

def Returned (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) (saved v out : Expr) :=
  ∃ a s θ, Expr.app a s = saved ∧ fields saved v = some θ ∧ Expr.app a (inst θ t) = out


/-- Every return-guard field belongs to the fixed reconstruction template.
The three caller registers are bound by the input row. -/
theorem return_field (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) (k : Nat)
    (needed : k ∈ StructuralOpenGuards.needed (leave t fields).lhs (leave t fields).rhs) :
    k ∈ t.freeVars := by
  obtain ⟨onRight,missing⟩ := List.mem_filter.mp needed
  have occurs := List.mem_dedup.mp onRight
  change k ∈ RuleSyntax.Machines.unknowns (phase true (appTerm (.var (base t)) t)) at occurs
  simp only [phase,Compilation.RootRewritesOnTheStep.unknowns_appTerm,Compilation.RootRewritesOnTheStep.unknowns_symTerm,
    List.nil_append,RuleSyntax.Machines.unknowns,List.singleton_append,List.mem_cons] at occurs
  rcases occurs with rfl | occurs
  · have bound : base t ∈ RuleSyntax.Machines.unknowns (leave t fields).lhs := by
      simp [leave,bracket,Compilation.RootRewritesOnTheStep.unknowns_appTerm,
        Compilation.RootRewritesOnTheStep.unknowns_symTerm,RuleSyntax.Machines.unknowns]
    exact (of_decide_eq_true missing bound).elim
  · exact RuleSyntax.Machines.vars_of_mem_unknowns _ occurs

/-- On the emitted table the boundary assignment agrees exactly with the
transported substitution. No complete caller result is read from a guard. -/
theorem return_table (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) (sort subject reply : Expr) (θ : Nat → Expr) :
    let ks := StructuralOpenGuards.needed (leave t fields).lhs (leave t fields).rhs
    inst (assign t sort subject reply θ) (StructuralOpenGuards.table ks) = inst θ (StructuralOpenGuards.table ks) := by
  have point := RuleSyntax.Presentation.Schematic.agree_of_inst_eq t (inst_assign t sort subject reply θ)
  have tableEq (ks : List Nat) (all : ∀ j ∈ ks, j ∈ t.freeVars) :
      inst (assign t sort subject reply θ) (StructuralOpenGuards.table ks) = inst θ (StructuralOpenGuards.table ks) := by
    induction ks with
    | nil => rfl
    | cons j rest ih =>
      change Expr.app (assign t sort subject reply θ j) _ = Expr.app (θ j) _
      exact congrArg₂ Expr.app (point j (all j (.head _))) (ih (fun i hi => all i (.tail _ hi)))
  exact tableEq _ (return_field t fields)
private theorem left_assign (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) (a s v : Expr) (θ : Nat → Expr) :
    inst (assign t a s v θ) (leave t fields).lhs = box (.app a s) (frame true v) := by
  change box (.app (assign t a s v θ (base t)) (assign t a s v θ (base t+1)))
    (frame true (assign t a s v θ (base t+2))) = _
  simp [assign]

private theorem right_assign (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) (a s v : Expr) (θ : Nat → Expr) :
    inst (assign t a s v θ) (leave t fields).rhs = frame true (.app a (inst θ t)) := by
  change frame true (.app (assign t a s v θ (base t)) (inst (assign t a s v θ) t)) = _
  rw [inst_assign]
  simp [assign]

theorem leave_iff (t : Row) (fields : Expr → Expr → Option (Nat → Expr)) (x z : Expr) :
    (leave t fields).output x = some z ↔
      ∃ s v y, box s (frame true v) = x ∧ Returned t fields s v y ∧ frame true y = z := by
  rw [gate_output]
  constructor
  · rintro ⟨τ,offered,_,made⟩
    obtain ⟨⟨saved,inside⟩,readS,rest⟩ := Option.bind_eq_some_iff.mp offered
    obtain ⟨⟨a,s⟩,readA,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v,readV,body⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨θ,returned,eq⟩ := Option.bind_eq_some_iff.mp body
    obtain rfl := Option.some.inj eq
    obtain rfl := (unbox_iff ..).mp readS
    obtain rfl := (unframe_iff ..).mp readV
    rw [right_assign] at made
    exact ⟨saved,v,_,rfl,⟨a,s,θ,(parts_iff ..).mp readA,returned,rfl⟩,made⟩
  · rintro ⟨saved,v,y,rfl,⟨a,s,θ,rfl,found,rfl⟩,rfl⟩
    have proposed : (leave t fields).propose (box (.app a s) (frame true v)) = some (assign t a s v θ) := by
      simp [leave,box,unbox,parts,frame,unframe,found]
    exact ⟨_,proposed,left_assign ..,right_assign ..⟩

variable {H : Type} {R : Rules H} {n k : Nat}
variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)

def abstractions : {m : Nat} → Locals H n m → Row → Row
  | _,.empty,t => t
  | _,.snoc before _,t => abstractions before (StructuralPrograms.constructorRow "prime-tm-lam" [t])

theorem instantiate_abstractions (loc : Locals H n k) (θ : Nat → Expr) (r : Row) (s : Tm H k)
    (ok : inst θ r = (Hosting.termEncoding codec k scalars).store s) :
    inst θ (abstractions loc r) = (Hosting.termEncoding codec n scalars).store (loc.closeBody s) := by
  induction loc generalizing r with
  | empty => exact ok
  | snoc before dom ih =>
    apply ih _ (.lam s)
    change Expr.app (.sym 2) (.app _ (.app (inst θ r) (.sym 0))) = _
    rw [ok]
    rfl

def template {Γ : Ctx H n} (p : TypedPlace R Γ) :=
  abstractions p.locals (StructuralOpenPrograms.lowerAt codec scalars 0 p.body)

/-- The return pattern reads the changed hole through its scope-correct
field values. Instantiating it reconstructs the place's actual filled term. -/
theorem build {Γ : Ctx H n} (p : TypedPlace R Γ) (r : Tm H p.scope) :
    inst (StructuralOpenPrograms.transport codec scalars (subst0 r)) (template codec scalars p) =
      (Hosting.termEncoding codec n scalars).store (p.filled r) :=
  instantiate_abstractions codec scalars p.locals _ _ (inst0 r p.body) (StructuralOpenPrograms.inst_lower codec scalars p.body (subst0 r))

end Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransformTemplates
