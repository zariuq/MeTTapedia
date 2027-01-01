module

public import Mettapedia.Languages.Lean.Spec.Versions.MarkedFamilies
public import Mettapedia.Languages.Lean.Spec.RecursorReadbackControls
public import Mettapedia.Languages.Lean.Spec.NestedChecks

/-!
# Negative inputs, erased occurrences and historical metadata

The type former, constructor, recursor type and rule below are written
independently of the record generator. The recursive method has exactly
one extra argument. The two positive beta examples separate the raw
historical bit from that extra argument in both directions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.MarkedFamilies.Controls

open Lean4Lean (VLevel)
open Check Layout Block

def ty : Expr := .sort (.succ .zero)
def P : Expr := .sort .zero
def C : Expr := .const `C []
def mk : Expr := .const `C.mk []
def allow : AxiomPolicy := {allowUnsafe := true, allowedAxioms := some []}

def negative := Expr.forallE C P
def both := Expr.forallE C C
def erased := Expr.forallE P (.app (.lam ty P) C)
def exposed := Expr.app (.lam ty (.forallE P C)) P

def one (A : Expr) (input : Option Expr) (level : VLevel := .succ .zero) : InductDecl :=
  let role := match input with
    | none => FieldKind.nonrecursive
    | some B => FieldKind.recursive [B] 0 []
  ⟨0, [], [⟨`C,ty,[],.succ .zero,[⟨`C.mk,[],[⟨A,A,level,role⟩],[]⟩],none⟩]⟩

def motive := Expr.forallE C (.sort (.param 0))

/-- The extra domain is a product over the function's input, ending
in the motive applied to that function's value. -/
def minor (A : Expr) (input : Option Expr) : Expr :=
  match input with
  | none => .forallE A (.app (.bvar 1) (.app mk (.bvar 0)))
  | some B =>
    let ih := Expr.forallE B (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))
    .forallE A (.forallE ih (.app (.bvar 2) (.app mk (.bvar 1))))

def signature (A : Expr) (input : Option Expr) : Expr :=
  .forallE motive (.forallE (minor A input) (.forallE C (.app (.bvar 2) (.bvar 0))))

def body (A : Expr) (input : Option Expr) : Expr :=
  let start := Expr.app (.bvar 1) (.bvar 0)
  let result := match input with
    | none => start
    | some B =>
      let call := Expr.app (.app (.const `C.rec [.param 0]) (.bvar 3)) (.bvar 2)
      .app start (.lam B (.app call (.app (.bvar 1) (.bvar 0))))
  .lam motive (.lam (minor A input) (.lam A result))

def offer (A : Expr) (input : Option Expr) (reflexive marked : Bool) : Request :=
  ⟨one A input,marked,some [⟨false,true,false,false,false⟩],
    [.inductInfo `C 0 ty 0 0 0 [`C] [`C.mk] true reflexive marked,
     .ctorInfo `C.mk 0 (.forallE A C) `C 0 0 1 marked],
    [.recInfo `C.rec 1 (signature A input) [`C] 0 0 1 1
      [⟨`C.mk,1,body A input⟩] false marked]⟩

def earlier (r : Request) : Request := {r with explicit := none}

def oldCheck (r : Request) :=
  Layout.verify .v436 .strictNeverZero allow Env.empty [] 48 (earlier r)

def newCheck (r : Request) := Core.checkBlock allow Theory.empty [] 48 r

def settled (d : InductDecl) (b : Bool) : Res Unit :=
  verdict false .semEqZero allow Env.empty [] [] 24 (.inductDecl b d)

def accepted (r : Request) := oldCheck r && newCheck r

set_option maxHeartbeats 2400000 in
theorem negative_marked :
    accepted (offer negative none true true) = true ∧
    accepted (offer both (some C) true true) = true := by decide +kernel

/-- The nonpositive recursive argument is used inside the lambda
passed to the minor. The type of this equation follows from the input
checks before checking any proposed equality proof. -/
def selfRule : Equation :=
  let under := fun e => Expr.lam motive (.lam (minor both (some C)) (.lam both e))
  let target := Expr.app mk (.bvar 0)
  let recursor := Expr.app (.app (.const `C.rec [.param 0]) (.bvar 2)) (.bvar 1)
  { uvars := 1
    lhs := under (.app recursor target)
    rhs := body both (some C)
    type := .forallE motive (.forallE (minor both (some C)) (.forallE both (.app (.bvar 2) target)))
    isUnsafe := true }

/-- Form the basis without submitting either side of the equation
or the recursor type to the bounded conversion search. -/
theorem self_formed : FamilyBasis.Basis allow Theory.empty (offer both (some C) true true) :=
  RecursorReadback.sufficient (eqL := []) (prior := []) (fuel := 48)
    (fun _ m => nomatch m) (by decide +kernel)

theorem self_typed :
    Theory.RuleTyped (Revision.signature Theory.empty (offer both (some C) true true)) selfRule := by
  exact ((FamilyBasis.exact_criterion Theory.init).mp self_formed).2 selfRule (List.mem_cons_self ..)

theorem self_protected :
    (addFamily Theory.empty (offer both (some C) true true)).equations selfRule ∧
    ¬ eqAllowed .safe selfRule ∧ ¬ eqAllowed .partial selfRule ∧ eqAllowed .unsafe selfRule := by
  have family := self_formed.family Theory.init
  have valid := ((self_formed.step Theory.init).preserves Theory.init).2
  exact ⟨(family_equations Theory.init family valid).mpr (.inr (List.mem_cons_self ..)),
    fun h => (nomatch h rfl),fun h => (nomatch h rfl),fun _ => rfl⟩

set_option maxHeartbeats 3200000 in
/-- The old bit is set in the first case, without an IH. It is clear
in the second case, where both the method and recursive call use an IH. -/
theorem opposite_readings (b : Bool) :
    accepted (offer erased none true b) = true ∧
    accepted (offer exposed (some P) false b) = true := by
  cases b <;> decide +kernel

theorem wrong_bits (b : Bool) :
    (earlier (offer erased none false b)).agrees .v436 = false ∧
    (earlier (offer exposed (some P) true b)).agrees .v436 = false := by
  cases b <;> decide +kernel

theorem ordinary_refusal :
    settled (one negative none) false = .no ∧ settled (one both (some C)) false = .no :=
  ⟨rfl,rfl⟩

theorem ordinary_no_admission (fuel : Nat) :
    checkDecl false .semEqZero allow Env.empty [] [] fuel (.inductDecl false (one negative none)) = false ∧
    checkDecl false .semEqZero allow Env.empty [] [] fuel (.inductDecl false (one both (some C))) = false :=
  ⟨no_admission ordinary_refusal.1 fuel,no_admission ordinary_refusal.2 fuel⟩

/-- Replace a correct submitted recursion rule with a method lacking
its induction argument. The descriptor and the recursor type are kept. -/
def missingCall : Request :=
  { offer both (some C) true true with
    recs := [.recInfo `C.rec 1 (signature both (some C)) [`C] 0 0 1 1
      [⟨`C.mk,1,.lam motive (.lam (minor both (some C)) (.lam both (.app (.bvar 1) (.bvar 0))))⟩]
      false true] }

theorem altered :
    missingCall.agrees .v438 = false ∧ (earlier missingCall).agrees .v436 = false ∧
    newCheck missingCall = false := by decide +kernel

theorem forbidden :
    Core.checkBlock .standard Theory.empty [] 48 (offer both (some C) true true) = false ∧
    Layout.verify .v436 .strictNeverZero .standard Env.empty [] 48
      (earlier (offer both (some C) true true)) = false := by decide +kernel

/-- The declaration reader ignores the supplied role. Both calls
start with the wrong classification. -/
theorem recomputes :
    Nested.expand Env.empty 24 (one negative (some C)) false .unsafe =
      .ok ⟨one negative none (.imax (.succ .zero) (.succ .zero)),[]⟩ ∧
    Nested.expand Env.empty 24 (one both none) false .unsafe =
      .ok ⟨one both (some C) (.imax (.succ .zero) (.succ .zero)),[]⟩ :=
  ⟨rfl,rfl⟩

def hidden (a : Expr) := Expr.app (.lam ty P) (.app C a)

def parameterized (a : Expr) : InductDecl :=
  let f : Field := ⟨hidden a, hidden a, .succ .zero, .nonrecursive⟩
  ⟨0, [ty], [⟨`C,.forallE ty ty,[],.succ .zero,[⟨`C.mk,[ty],[f],[]⟩],none⟩]⟩

/-- A nonuniform occurrence disappears in the representative accepted
by strict positivity. It remains visible at the public boundary. -/
theorem erased_wrong_parameter :
    ¬ RawUniform (parameterized P) ∧ RawUniform (parameterized (.bvar 0)) := by
  decide +kernel

theorem subjudgment_survives :
    Core.stages Theory.empty (Core.insert Theory.empty (typeInfos (parameterized P) false))
      [] .safe [] 24 (parameterized P) = true := by decide +kernel

/-- The original, strictly positive judgment alone cannot certify
the raw preflight, even for this single public constructor. -/
theorem lacks_preflight :
    let d := parameterized P
    let h := Core.insert Theory.empty (typeInfos d false)
    WF (typedJ false Theory.empty.guard Theory.empty.visible Theory.empty.equations .safe)
      (Available Theory.empty .safe)
      (typedJ false h.guard h.visible Theory.empty.equations .safe) d ∧ ¬ RawUniform d := by
  exact ⟨(Nested.ordinary_iff rfl).mp
    (Core.stages_sound (eqL := []) (fun _ m => nomatch m) subjudgment_survives),
    erased_wrong_parameter.1⟩

theorem parameter_verdict (marked : Bool) :
    settled (parameterized P) marked = .no ∧
    settled (parameterized (.bvar 0)) marked = .ok () := by
  cases marked <;> exact ⟨rfl,rfl⟩

theorem wrong_parameter_never (marked : Bool) (fuel : Nat) :
    checkDecl false .semEqZero allow Env.empty [] [] fuel
        (.inductDecl marked (parameterized P)) = false :=
  no_admission (parameter_verdict marked).1 fuel

def wrongReturn : InductDecl :=
  let f : Field := ⟨negative,negative,.succ .zero,.nonrecursive⟩
  ⟨0, [], [⟨`C,ty,[],.succ .zero,[⟨`C.mk,[],[f],[C]⟩],none⟩]⟩

theorem marked_limits :
    settled (one negative none (.param 0)) true = .no ∧
    settled wrongReturn true = .no ∧
    settled (one negative (some C)) true = .no ∧
    settled (one (.forallE C (.bvar 1)) none) true = .no :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- With a neutral head there is no evidence for a family-free
terminal. The answer remains open. -/
def neutral : Env := extendN Env.empty (.axiomInfo `T 0 (.forallE ty ty) false)

theorem unresolved :
    verdict false .semEqZero allow neutral [] [] 24
      (.inductDecl true (one (.app (.const `T []) C) none)) = .out := by rfl

theorem missing_exposure (levels : SortOracle) :
    fieldClaims ⟨levels,fun _ _ _ => .no⟩ (one negative none) []
      ⟨negative,negative,.succ .zero,.nonrecursive⟩ true = .out := by rfl

/-- This alleged copy loses its only family occurrence on substitution.
It has no argument mentioning the public family and cannot certify a
genuine specialization. -/
def malformed : Nested.Expansion :=
  let A := Expr.forallE P (.const `Aux [])
  let c : Constructor := ⟨`C.mk,[],[⟨A,A,.succ .zero,.recursive [P] 1 []⟩],[]⟩
  ⟨⟨0, [], [⟨`C,ty,[],.succ .zero,[c],none⟩,⟨`Aux,ty,[],.succ .zero,[],none⟩]⟩,
    [⟨⟨`Detached,[],[]⟩,[]⟩]⟩

theorem incompatible_copy :
    isReflexiveB malformed.auxiliary = true ∧
    isReflexiveB (Nested.restore malformed) = false ∧
    Nested.checkDomains malformed = .out :=
  ⟨rfl,rfl,rfl⟩

end Mettapedia.Languages.Lean.Spec.Revision.MarkedFamilies.Controls
