module

public import Mettapedia.Languages.MeTTa.Relay.DependentInterface
public import Mettapedia.Languages.MeTTa.Relay.InterfaceProjection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentityConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithFamilies
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSyntax
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedContextualFibres
import all Init.Prelude

/-!
# Discharging the assumptions hidden by a checked interface

A client may reason with an opaque entry as a variable. Installing the
library requires a body even for that entry. Interpret the variables by
these bodies, in order, before applying closed canonicity. Merely scanning
a list of proposed types does not justify this step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClosedChecking

open SignatureFormation TransparentComparison DependentInterface
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization NumbersWithIdentity

variable {Q : Rules Tower.Head} {s t : Frame} {r : Reading s} {dest : Reading t}
    {bs : List Binding} {l : Levels} {fuel : Nat} {client : Claim}

/-- Every target interpreting the initial context also interprets the
final one. Only the opaque case adds an assumption to discharge. -/
theorem extend {m : Nat} {Δ : Ctx Tower.Head m}
    (block : Admits Q s r bs t dest)
    {σ : Sub Tower.Head r.size m} (start : SubstMor Q r.target Δ σ) :
    ∃ τ, SubstMor Q dest.target Δ τ := by
  induction block with
  | nil => exact ⟨_,start⟩
  | @cons s r b bs A z t dest _ _ _ _ body _ ih =>
    have val := body.erase.substitute start
    obtain ⟨name,ty,term,visible⟩ := b
    cases visible
    · exact ih start
    · exact ih (start.cons _ val)

/-- Read the client's original names, then instantiate the entire
dependent meaning, including names used only in its type. -/
theorem realize {m : Nat} {Δ : Ctx Tower.Head m}
    (block : Admits Q s r bs t dest) (ok : Checked Q dest client)
    {σ : Sub Tower.Head r.size m} (start : SubstMor Q r.target Δ σ) :
    ∃ A x, ∃ ρ : Sub Tower.Head t.size m,
      read t.names client.type.erase = some A ∧ read t.names client.term.erase = some x ∧
      Typed Q Δ (subst ρ x) (subst ρ A) := by
  obtain ⟨τ,hτ⟩ := extend block start
  obtain ⟨A,x,ha,hx,_,val⟩ := ok
  refine ⟨_,_,subComp τ dest.assign,erase_resolution _ _ _ ha,erase_resolution _ _ _ hx,?_⟩
  simpa only [ATm.erase_through,subst_subComp] using val.erase.substitute hτ

/-- Installation from the empty frame and an accepted client determine
a single closed interpretation for the two written expressions. -/
theorem installed {k : Nat}
    (built : install l fuel ⟨Frame.empty,Reading.initial Frame.empty⟩ bs = some ⟨t,dest⟩)
    (yes : check l k ⟨t,dest⟩ client = true) :
    ∃ A x, ∃ ρ : Sub Tower.Head t.size 0,
      read t.names client.type.erase = some A ∧ read t.names client.term.erase = some x ∧
      Typed (rules l) .nil (subst ρ x) (subst ρ A) :=
  realize (install_sound built) (check_sound yes)
    (SubstMor.identity (R := rules l) (.nil : Ctx Tower.Head 0))

def clash : ATm Nat 0 :=
  .id (.const `Nat) (.const `zero) (.app (.const `succ) (.const `zero))

def bottom (i : Nat) : ATm Nat 0 := .pi (.head i) (.var 0)

theorem excludes {p : ATm Nat 0}
    (block : Admits (rules l) Frame.empty (Reading.initial Frame.empty) bs t dest) :
    ¬ Checked (rules l) dest ⟨clash,p⟩ := by
  intro ok
  obtain ⟨A,x,ρ,h,_,proof⟩ := realize block ok
    (SubstMor.identity (R := rules l) (.nil : Ctx Tower.Head 0))
  have eq : A = Examples.emptyId := Option.some.inj (h.symm.trans rfl)
  rw [eq] at proof
  exact zero_ne_succ l (k := Examples.Z) proof

/-- No implementation of the polymorphic empty type can be accepted in
a block installed from the empty frame, at any source universe. -/
theorem consistency {i : Nat} {p : ATm Nat 0}
    (block : Admits (rules l) Frame.empty (Reading.initial Frame.empty) bs t dest) :
    ¬ Checked (rules l) dest ⟨bottom i,p⟩ := by
  intro ok
  obtain ⟨A,x,ρ,h,_,proof⟩ := realize block ok
    (SubstMor.identity (R := rules l) (.nil : Ctx Tower.Head 0))
  have eq : A = .pi (.head (sortAt i)) (.var 0) := Option.some.inj (h.symm.trans rfl)
  rw [eq] at proof
  exact Examples.consistency l (.const i) proof

/-- An implementation can be hidden from the client, not omitted from
installation. This also applies when the client checked a different
block with the same disclosed interface. -/
theorem transferred {p : ATm Nat 0} {i k : Nat} {cs : List Binding} (use : DeclName → Bool)
    (built : install l fuel ⟨Frame.empty,Reading.initial Frame.empty⟩ cs = some ⟨t,dest⟩)
    (same : cs.map (present use) = bs.map (present use)) :
    let source := (⟨Frame.empty,Reading.initial Frame.empty⟩ : State)
    assess l k source (bs.map (present use)) ⟨clash,p⟩ = false ∧
    assess l k source (bs.map (present use)) ⟨bottom i,p⟩ = false := by
  have block := install_sound built
  constructor
  · exact Bool.eq_false_iff.mpr fun yes => excludes block (transfer use yes built same)
  · exact Bool.eq_false_iff.mpr fun yes => consistency block (transfer use yes built same)

namespace Indices

open NumbersWithIdentity.Arithmetic
open NumbersWithIdentity.Examples (N Z levels0)

/-- Multiple occurrences of a slot receive one answer. -/
inductive Expr (Slot : Type) where
  | number (k : Nat)
  | slot (i : Slot)
  | succ (x : Expr Slot)
  | double (x : Expr Slot)
  | add (x y : Expr Slot)

variable {Slot : Type} {n : Nat} (answer : Slot → Nat)

def value : Expr Slot → Nat
  | .number k => k
  | .slot i => answer i
  | .succ x => (value x).succ
  | .double x => value x + value x
  | .add x y => value x + value y

def numeral : Nat → ATm Nat 0
  | 0 => .const `zero
  | k+1 => .app (.const `succ) (numeral k)

def addAt (x y : ATm Nat n) : ATm Nat n :=
  .app (.app (.app (.app (.const `IndG) (.lamBare (.const `Nat)))
    y) (.lamBare (.lamBare (.app (.const `succ) (.var 0))))) x

/-- Write the induction at the declared name. A large numeral can
share the tail of its binary expansion via an ordinary abstraction. -/
def write : Expr Slot → ATm Nat 0
  | .number k => numeral k
  | .slot i => numeral (answer i)
  | .succ x => .app (.const `succ) (write x)
  | .double x => .app (.lamTyped (.const `Nat) (addAt (.var 0) (.var 0))) (write x)
  | .add x y => addAt (write x) (write y)

def denote : Expr Slot → Tm Tower.Head n
  | .number k => literal k
  | .slot i => literal (answer i)
  | .succ x => .app (.const TowerNumbersModel.succ) (denote x)
  | .double x => .app (.lam (plus (.var 0) (.var 0))) (denote x)
  | .add x y => plus (denote x) (denote y)

theorem read_numeral (env : Names n) (k : Nat) :
    read env (numeral k).erase = some (literal k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold SignatureFormation.read at *
    rw [numeral, ATm.erase, bindNames, ih]
    rfl

theorem read_write (env : Names n) (e : Expr Slot) :
    read env (write answer e).erase = some (denote answer e) := by
  induction e with
  | number k => exact read_numeral env k
  | slot i => exact read_numeral env _
  | succ x ih | double x ih =>
    unfold SignatureFormation.read at *
    rw [write, ATm.erase, bindNames, ih]
    rfl
  | add x y left right =>
    unfold SignatureFormation.read at *
    simp only [write, addAt, ATm.erase, bindNames, left, right]
    rfl

theorem instantiate {m : Nat} (ρ : Sub Tower.Head n m) (e : Expr Slot) :
    subst ρ (denote answer e) = denote answer e := by
  have digits (k : Nat) : subst ρ (literal k) = literal k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [literal, subst, ih]; rfl
  induction e with
  | number k => exact digits k
  | slot i => exact digits _
  | succ x ih | double x ih => rw [denote, subst, ih]; rfl
  | add x y left right =>
    simp only [denote, plus, Examples.fold, appSpine_cons, appSpine_nil, subst, left, right]
    rfl

variable (profile : Levels)

theorem add_reduces {x y : Tm Tower.Head 0} {i j : Nat}
    (left : Reduces (rules profile) x (literal i))
    (right : Reduces (rules profile) y (literal j)) :
    Reduces (rules profile) (plus x y) (literal (i+j)) := by
  have move := Reduces.congr (R := rules profile) (f := fun z => plus z y)
    (fun step => .congAppArg step) left
  exact move.trans ((Reduces.congr (R := rules profile)
    (f := plus (literal i))
    (fun step => .congAppFun (.congAppFun (.congAppArg step))) right).trans (sum profile i j))

theorem computes (e : Expr Slot) :
    Typed (rules profile) .nil (denote answer e) N ∧
      Reduces (rules profile) (denote answer e : Tm Tower.Head 0) (literal (value answer e)) := by
  induction e with
  | number k => exact ⟨literal_typed _ k, .refl⟩
  | slot i => exact ⟨literal_typed _ (answer i), .refl⟩
  | succ x ih =>
    have nat := Examples.numeral_type profile (Γ := .nil)
    refine ⟨.appElim (.const ((numbers profile).constantType
      (TowerNumbersModel.declaredSucc profile.number)) (.piForm nat (.sort _)
        (Examples.numeral_type profile) (.sort _) (.sorts _ _)) (.sort _)) ih.1, ?_⟩
    exact Reduces.congr (R := rules profile) (f := Tm.app (.const TowerNumbersModel.succ))
      (fun step => .congAppArg step) ih.2
  | double x ih =>
    have pi : Typed (rules profile) .nil (.pi N N)
        (.head (.sort (.max (.const 0) (.const 0)))) :=
      .piForm (Examples.numeral_type profile) (.sort _)
        (Examples.numeral_type profile) (.sort _) (.sorts _ _)
    have arg : Typed (rules profile) (.snoc .nil N) (.var 0) N := .var 0
    refine ⟨.appElim (.lamIntro pi (.sort _) (plus_typed profile arg arg)) ih.1, ?_⟩
    exact .head (.betaPi _ _) (add_reduces profile ih.2 ih.2)
  | add x y left right => exact ⟨plus_typed profile left.1 right.1, add_reduces profile left.2 right.2⟩

/-- The crossover affects size alone. It can be chosen independently
of the input and of the semantics of addition. -/
def compact (limit k : Nat) : Expr Slot :=
  if k ≤ limit then .number k
  else
    let high : Expr Slot := .double (compact limit (k / 2))
    if k % 2 = 0 then high else .succ high
termination_by k
decreasing_by omega

theorem compact_value (limit k : Nat) : value answer (compact limit k) = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [compact]
    split
    · rfl
    · have half := ih (k / 2) (by omega)
      dsimp only
      split <;> simp only [value, half] <;> omega

/-- Every assignment, including an assignment reused by both sides,
admits an identity witness precisely when the two natural values agree. -/
theorem equation_iff (x y : Expr Slot) :
    (∃ p, Typed (rules profile) .nil p (.id N (denote answer x) (denote answer y))) ↔
      value answer x = value answer y := by
  have eval (e : Expr Slot) := (preservation profile .nil
    (computes answer profile e).2 (computes answer profile e).1).2
  rw [identity_iff]
  constructor
  · intro h
    exact literal_injective profile (.trans (.symm (eval x)) (.trans h (eval y)))
  · intro h
    have same := eval x
    rw [h] at same
    exact .trans same (.symm (eval y))

/-- The arithmetic comparison needs only the two values. Its specification
is the general typed algorithm on the entire elaborated recursor terms. -/
def compare (x y : Expr Slot) : Bool := value answer x == value answer y

theorem compare_iff (x y : Expr Slot) :
    compare answer x y = true ↔
      Algorithm (rules profile) (.compare .nil (denote answer x) (denote answer y) N) := by
  rw [compare, beq_iff_eq,
    algorithm_iff profile .nil (computes answer profile x).1 (computes answer profile y).1,
    ← identity_iff profile, equation_iff]

theorem no_witness (x y : Expr Slot) (no : compare answer x y = false) :
    ¬ ∃ p, Typed (rules profile) .nil p (.id N (denote answer x) (denote answer y)) := by
  rw [equation_iff]
  intro same
  simp [compare, same] at no

def claim (x y : Expr Slot) (proof : ATm Nat 0) : Claim :=
  ⟨.id (.const `Nat) (write answer x) (write answer y), proof⟩

/-- The proof can use any installed opaque or transparent name. -/
theorem checked (x y : Expr Slot) {k : Nat} {p : ATm Nat 0}
    (built : install profile fuel ⟨Frame.empty,Reading.initial Frame.empty⟩ bs = some ⟨t,dest⟩)
    (yes : check profile k ⟨t,dest⟩ (claim answer x y p) = true) :
    value answer x = value answer y := by
  obtain ⟨A,z,ρ,hA,_,proof⟩ := installed built yes
  have ident : A = .id N (denote answer x) (denote answer y) := by
    have left := read_write answer t.names x
    have right := read_write answer t.names y
    unfold SignatureFormation.read at hA left right
    simp only [claim, ATm.erase, bindNames, left, right] at hA
    exact Option.some.inj (hA.symm.trans rfl)
  rw [ident, subst, instantiate, instantiate] at proof
  exact (equation_iff answer profile x y).mp ⟨_,proof⟩

theorem twice (i : Slot) {k : Nat} {p : ATm Nat 0}
    (built : install profile fuel ⟨Frame.empty,Reading.initial Frame.empty⟩ bs = some ⟨t,dest⟩)
    (yes : check profile k ⟨t,dest⟩
      (claim answer (.add (.slot i) (.slot i)) (.number 6) p) = true) :
    answer i = 3 := by
  have eq : answer i + answer i = 6 := checked answer profile _ _ built yes
  omega

theorem concrete :
    let c := claim id (.add (.slot 3) (.slot 3)) (.number 6) (.refl (numeral 6))
    check levels0 96 ⟨Frame.empty, Reading.initial Frame.empty⟩ c = true := by
  decide +kernel

theorem shifted :
    let high : Levels := ⟨.const 2, .const 0, .const 1⟩
    let e : Expr Nat := .add (.double (.slot 1)) (.number 1)
    let start : State := ⟨Frame.empty, Reading.initial Frame.empty⟩
    check high 96 start (claim id e (.number 3) (.refl (numeral 3))) = true ∧
      ∀ p, check high 96 start (claim id e (.number 2) p) = false := by
  intro high e start
  constructor
  · unfold high e start
    decide +kernel
  · intro p
    exact Bool.eq_false_iff.mpr fun ok =>
      (by decide : (3 : Nat) ≠ 2) (checked id high e (.number 2)
        (bs := []) (fuel := 96) (t := Frame.empty) (dest := Reading.initial Frame.empty)
        (p := p) rfl ok)

end Indices

namespace Controls

open DependentInterface.Controls (levels base num z)

def request : Claim := ⟨clash,.const `promise⟩
def pretend (body : ATm Nat 0) : Binding := ⟨`promise,clash,body,true⟩

/-- Even a well-formed signature can request an impossible service. -/
theorem assumption_only :
    assess levels 96 base [present (fun _ => false) (pretend (.refl z))] request = true ∧
    (install levels 96 base [pretend (.refl z)]).isNone = true := by
  decide +kernel

theorem no_implementation (body : ATm Nat 0) :
    install levels 96 base [pretend body] = none := by
  cases build : install levels 96 base [pretend body] with
  | none => rfl
  | some pair =>
    obtain ⟨t,dest⟩ := pair
    have contra := transferred (p := .const `promise) (k := 96) (i := 0)
      (bs := [pretend (.refl z)]) (fun _ => false) build rfl
    exact Bool.noConfusion (assumption_only.1.symm.trans contra.1)

def same : ATm Nat 0 := .id num z z
def honest : Binding := ⟨`promise,same,.refl z,true⟩

/-- An opaque implementation can discharge the corresponding true claim. -/
theorem hidden_body :
    let goal : Claim := ⟨same,.const `promise⟩
    assess levels 96 base [present (fun _ => false) honest] goal = true ∧
    ∃ t, ∃ d : Reading t, install levels 96 base [honest] = some ⟨t,d⟩ ∧
      Checked (rules levels) d goal := by
  intro goal
  have yes : assess levels 96 base [present (fun _ => false) honest] goal = true := by
    unfold goal
    decide +kernel
  have built : (install levels 96 base [honest]).isSome = true := by decide +kernel
  obtain ⟨⟨t,d⟩,ok⟩ := Option.isSome_iff_exists.mp built
  exact ⟨yes,t,d,ok,transfer (bs := [honest]) (fun _ => false) yes ok rfl⟩

end Controls

namespace Observation

open NumbersWithFamilies (Library)
open NativeSyntax

/-- A readout can depend on the input. Its result need not have the
same type as the value returned by the program. -/
structure View where
  input : ATm Tower.Head 0
  value : ATm Tower.Head 0
  result : ATm Tower.Head 0
  read : ATm Tower.Head 0

def applied (p : ATm Tower.Head 0) : ATm Tower.Head 1 :=
  .app (ATm.rename wk p) (.var 0)

def function (v : View) := ATm.pi v.input (applied v.value)

def reader (v : View) : ATm Tower.Head 0 :=
  .ascribe (.pi v.input (.pi (applied v.value) (ATm.rename wk (applied v.result)))) v.read

def side (v : View) (f : ATm Tower.Head 0) :=
  ATm.app (applied (reader v)) (applied (.ascribe (function v) f))

def pointwise (v : View) (f g : ATm Tower.Head 0) :=
  ATm.pi v.input (.id (applied v.result) (side v f) (side v g))

def output (v : View) (f : ATm Tower.Head 0) (a : Tm Tower.Head 0) :=
  Tm.app (.app v.read.erase a) (.app f.erase a)

variable (s : Library l) {v : View} {f g p : ATm Tower.Head 0} {x : Tm Tower.Head 0}

theorem applied_at (a : Tm Tower.Head 0) (r : ATm Tower.Head 0) :
    inst0 a (applied r).erase = .app r.erase a := by
  change Tm.app (inst0 a (ATm.rename wk r).erase) a = _
  rw [ATm.erase_rename, inst0_rename_wk]

/-- The two ascriptions survive formation, then disappear by two
administrative steps. Neither observes or runs the supplied program. -/
theorem read_at (v : View) (f : ATm Tower.Head 0) (a : Tm Tower.Head 0) :
    Reduces (NumbersWithFamilies.rules s) (inst0 a (side v f).erase) (output v f a) := by
  change Reduces _ (.app (inst0 a (applied (reader v)).erase)
      (inst0 a (applied (.ascribe (function v) f)).erase)) _
  rw [applied_at,applied_at]
  exact .head (.congAppFun (.congAppFun (.betaPi (.var 0) v.read.erase)))
    (.single (.congAppArg (.congAppFun (.betaPi (.var 0) f.erase))))

/-- A proof about all inputs gives a conversion at each closed input.
The conclusion compares the selected results. It does not identify
the functions or their code. -/
theorem at_input {proof : Tm Tower.Head 0}
    (law : Typed (NumbersWithFamilies.rules s) .nil proof (pointwise v f g).erase)
    (arg : Typed (NumbersWithFamilies.rules s) .nil x v.input.erase) :
    Equal (NumbersWithFamilies.rules s) .nil (output v f x) (output v g x) (.app v.result.erase x) := by
  have point : Typed (NumbersWithFamilies.rules s) .nil (.app proof x)
      (.id (inst0 x (applied v.result).erase)
        (inst0 x (side v f).erase) (inst0 x (side v g).erase)) := .appElim law arg
  rw [applied_at] at point
  have same := (NumbersWithFamilies.identity_iff s).mp ⟨_,point⟩
  obtain ⟨left,right⟩ := Equal.typed (S := NumbersWithFamilies.setting s) same .nil
  have move := fun {a b T : Tm Tower.Head 0} (step : Reduces (NumbersWithFamilies.rules s) a b)
      (typed : Typed (NumbersWithFamilies.rules s) .nil a T) =>
    (Reduces.preserve (S := NumbersWithFamilies.setting s) (NumbersWithFamilies.facts s)
      (NumbersWithFamilies.roots s) (NumbersWithFamilies.heads s) .nil step typed).2
  exact .trans (move (read_at s v f x) left).symm (.trans same (move (read_at s v g x) right))

/-- The receiving checker checks the whole proposed law, including
the written observation and the domains of both functions. -/
theorem checked (accept : ExecutableNumbersWithFamilies.check s fuel .nil p (pointwise v f g) = true)
    (arg : Typed (NumbersWithFamilies.rules s) .nil x v.input.erase) :
    Equal (NumbersWithFamilies.rules s) .nil (output v f x) (output v g x) (.app v.result.erase x) :=
  at_input s (ExecutableNumbersWithFamilies.checked s accept).2.2.erase arg

/-- A downstream client can use the result in its own dependent
index, provided it only receives the observed value. -/
theorem downstream (accept : ExecutableNumbersWithFamilies.check s fuel .nil p (pointwise v f g) = true)
    (arg : Typed (NumbersWithFamilies.rules s) .nil x v.input.erase)
    {k : Tm Tower.Head 0} {D : Tm Tower.Head 1}
    (client : Typed (NumbersWithFamilies.rules s) .nil k (.pi (.app v.result.erase x) D)) :
    Equal (NumbersWithFamilies.rules s) .nil
      (.app k (output v f x)) (.app k (output v g x)) (inst0 (output v f x) D) :=
  .appCong (.refl client) (checked s accept arg)

/-- One separating observation defeats every proposed proof at
every search budget. A timeout alone cannot supply this premise. -/
theorem separates (arg : Typed (NumbersWithFamilies.rules s) .nil x v.input.erase)
    (apart : ¬ Algorithm (NumbersWithFamilies.rules s)
      (.compare .nil (output v f x) (output v g x) (.app v.result.erase x)))
    (candidate : ATm Tower.Head 0) (budget : ℕ) :
    ExecutableNumbersWithFamilies.check s budget .nil candidate (pointwise v f g) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have same := checked s yes arg
  obtain ⟨left,right⟩ := Equal.typed (S := NumbersWithFamilies.setting s) same .nil
  exact apart ((NumbersWithFamilies.algorithm_iff s .nil left right).mpr same)

/-- An arbitrary reduction of the checked source preserves its
declared type and conversion, even if re-synthesis could lose a
lambda domain. Literal inspection still recovers the source. -/
theorem shared {t A : ATm Tower.Head 0} {z : Tm Tower.Head 0}
    (yes : ExecutableNumbersWithFamilies.check s fuel .nil t A = true)
    (step : Reduces (NumbersWithFamilies.rules s) t.erase z) :
    decode 0 (encode t) = some t ∧
    Typed (NumbersWithFamilies.rules s) .nil z A.erase ∧
    Equal (NumbersWithFamilies.rules s) .nil t.erase z A.erase :=
  ⟨decode_encode _,Reduces.preserve (S := NumbersWithFamilies.setting s)
    (NumbersWithFamilies.facts s) (NumbersWithFamilies.roots s) (NumbersWithFamilies.heads s)
    .nil step (ExecutableNumbersWithFamilies.checked s yes).2.2.erase⟩

/-- Behavior is a function on all checked closed inputs. Its values
are typed output classes. A finite sample can miss a difference. -/
abbrev Input (v : View) := {a : Tm Tower.Head 0 //
    Typed (NumbersWithFamilies.rules s) .nil a v.input.erase}

def Total (v : View) (f : ATm Tower.Head 0) :=
  ∀ a : Input s v, Typed (NumbersWithFamilies.rules s) .nil
    (output v f a.val) (.app v.result.erase a.val)

open TypedContextual (QTerm TypeOver Term)

noncomputable def target (ok : Total s v f) (a : Input s v) :
    TypeOver (TypedContextual.empty (NumbersWithFamilies.rules s)) :=
  let ty := Typed.isType (S := NumbersWithFamilies.setting s) (ok a) .nil
  ⟨.app v.result.erase a.val,Classical.choose ty,(Classical.choose_spec ty).1,
    (Classical.choose_spec ty).2⟩

noncomputable def result (ok : Total s v f) (a : Input s v) :
    Term (TypedContextual.empty (NumbersWithFamilies.rules s)) (target s ok a) :=
  ⟨output v f a.val,ok a⟩

noncomputable def behavior (ok : Total s v f) : Input s v →
    QTerm (NumbersWithFamilies.setting s).levels
      (TypedContextual.empty (NumbersWithFamilies.rules s)) :=
  fun a => QTerm.mk (NumbersWithFamilies.setting s).levels (result s ok a)

theorem extensionality (left : Total s v f) (right : Total s v g) :
    behavior s left = behavior s right ↔
      ∀ a : Input s v, Equal (NumbersWithFamilies.rules s) .nil
        (output v f a.val) (output v g a.val) (.app v.result.erase a.val) := by
  constructor
  · intro same a
    exact ((QTerm.mk_eq_iff (NumbersWithFamilies.setting s).levels
      (result s left a) (result s right a)).mp (congrFun same a)).2
  · intro same
    funext a
    exact (QTerm.mk_eq_iff (NumbersWithFamilies.setting s).levels
      (result s left a) (result s right a)).mpr ⟨(target s left a).isType.refl,same a⟩

/-- All input cases follow from a single checked law. The two
literal programs remain distinguishable to inspection. -/
theorem reflection (accept : ExecutableNumbersWithFamilies.check s fuel .nil p (pointwise v f g) = true)
    (different : f ≠ g) :
    encode f ≠ encode g ∧
    ∃ (left : Total s v f) (right : Total s v g), behavior s left = behavior s right := by
  have law := fun a : Input s v => checked s accept a.property
  have both := fun a : Input s v =>
    Equal.typed (S := NumbersWithFamilies.setting s) (law a) .nil
  exact ⟨fun eq => different (encode_injective eq),
    fun a => (both a).1,fun a => (both a).2,(extensionality s _ _).mpr law⟩

end Observation

/-! ## Named modules over an ordered family library -/

namespace Packages

open NumbersWithFamilies (Library)
open ExecutableWrittenChecking (SourceContext)

variable (lib : Library l)

/-- The extra annotations guide bounded search. Erasure is fixed by
the reading, including under the opaque binders introduced later. -/
structure Inputs (r : Reading s) where
  written : ATm.ASub Tower.Head s.size r.size
  erases : ATm.eraseSub written = r.assign

def Inputs.bare (r : Reading s) : Inputs r :=
  ⟨ATm.plain r.assign,ATm.plain_erase _⟩

def Inputs.add (w : Inputs r) (b : Binding) (A : Tm Tower.Head s.size) (z : ATm Tower.Head s.size) :
    Inputs (r.add b A z.erase) := by
  unfold Reading.add
  split
  · exact ⟨ATm.liftSub w.written,(ATm.erase_liftSub w.written).trans (congrArg liftSub w.erases)⟩
  · refine ⟨Fin.cases (ATm.subst w.written z) w.written,?_⟩
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact (ATm.erase_subst w.written z).trans (congrArg (fun σ => subst σ z.erase) w.erases)
    · rename_i i
      exact congrFun w.erases i

/-- A selected primitive is a closed constant in the installed theory.
The frame supplies a local name and the interpretation fills its slot. -/
structure Imports where
  frame : Frame
  values : Sub Tower.Head frame.size 0
  written : ATm.ASub Tower.Head frame.size 0
  erases : ATm.eraseSub written = values

def Imports.reading (e : Imports) : Reading e.frame := ⟨0,.nil,e.values⟩

def Imports.present (e : Imports) : Inputs e.reading := ⟨e.written,e.erases⟩

def Imports.add (e : Imports) (key : DeclName) (A : Tm Tower.Head 0) (v : ATm Tower.Head 0) :
    Imports where
  frame := e.frame.add key (liftClosed A)
  values := consSub v.erase e.values
  written := Fin.cases v e.written
  erases := by
    funext j
    exact Fin.cases rfl (fun i => congrFun e.erases i) j

def empty : Imports := ⟨Frame.empty,ids,ATm.ids,rfl⟩

theorem Imports.add_valid {e : Imports} {k : DeclName} {A : Tm Tower.Head 0} {x : ATm Tower.Head 0}
    (start : e.reading.Valid Q) (body : ATyped Q .nil x A) :
    (e.add k A x).reading.Valid Q := by
  refine ⟨.nil,TypedEquality.SubstMor.cons start.2 (liftClosed A) ?_⟩
  change Typed Q (.nil : Ctx Tower.Head 0) x.erase (subst e.values (liftClosed A))
  rw [subst_liftClosed,TelescopeAbstraction.liftClosed_zero]
  exact body.erase

def expose : Imports → List DeclName → Option Imports
  | e, [] => some e
  | e, k :: ks => do
    guard (resolve e.frame.names k).isNone
    let A ← (NumbersWithFamilies.rules lib).constantType k
    expose (e.add k A (.const k)) ks

theorem expose_valid {start done : Imports} {ks : List DeclName}
    (old : start.reading.Valid (NumbersWithFamilies.rules lib))
    (ok : expose lib start ks = some done) :
    done.reading.Valid (NumbersWithFamilies.rules lib) := by
  induction ks generalizing start with
  | nil => cases ok; exact old
  | cons k ks ih =>
    rw [expose] at ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨A,decl,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,form⟩ := NumbersWithFamilies.formed lib decl
    apply ih (start := start.add k A (.const k)) _ rest
    exact Imports.add_valid old (by
      have known : ATyped (NumbersWithFamilies.rules lib) .nil (.const k) (liftClosed A) :=
        .const decl form hu
      rwa [TelescopeAbstraction.liftClosed_zero] at known)

theorem imports_valid {done : Imports} {ks : List DeclName}
    (ok : expose lib empty ks = some done) :
    done.reading.Valid (NumbersWithFamilies.rules lib) :=
  expose_valid lib ⟨.nil,SubstMor.identity (R := NumbersWithFamilies.rules lib)
    (.nil : Ctx Tower.Head 0)⟩ ok

theorem plain_formed {n : ℕ} {Γ : Ctx Tower.Head n} (wf : CtxFormed Q Γ) :
    (plain Γ).Formed Q := by
  induction wf with
  | nil => exact .nil
  | snoc _ dom ih =>
    obtain ⟨u,hu,ty⟩ := dom
    exact .snoc ih (by rw [plain_erase]; exact ATyped.ofTyped ty) hu

abbrev Article := List ExecutableNumbersWithFamilies.Articles.Row × ℕ

inductive Method where
  | bounded (fuel : ℕ)
  | given (proof : Article)

/-- Both methods ask the same written question, after interpreting the
names of earlier declarations. A failed search is inconclusive. -/
def testWith (w : Inputs r) (x A : ATm Tower.Head s.size) : Method → Bool
  | .bounded fuel => ExecutableNumbersWithFamilies.check lib fuel (plain r.target)
      (ATm.subst w.written x) (ATm.subst w.written A)
  | .given (rows,i) => ExecutableNumbersWithFamilies.Articles.verify lib
      (.has (plain r.target) (ATm.through r.assign x) (ATm.through r.assign A)) rows i

theorem admitted_with {w : Inputs r} {x A : ATm Tower.Head s.size} {how : Method}
    (yes : testWith lib w x A how = true) :
    Domain (NumbersWithFamilies.rules lib) r A ∧ At (NumbersWithFamilies.rules lib) r x A := by
  cases how with
  | given proof =>
    have result := (ExecutableNumbersWithFamilies.Articles.has_iff lib (plain r.target)
      (ATm.through r.assign x) (ATm.through r.assign A)).mpr ⟨proof.1,proof.2,yes⟩
    simp only [plain_erase,ATm.erase_through] at result
    exact result.2
  | bounded fuel =>
    obtain ⟨_,⟨u,hu,domain⟩,body⟩ := ExecutableNumbersWithFamilies.checked lib yes
    rw [plain_erase] at domain body
    have da := ATyped.forget_inputs domain
    have xa := ATyped.forget_inputs body
    rw [ATm.erase_subst] at xa
    rw [w.erases] at da xa
    exact ⟨⟨u,hu,da⟩,xa⟩

def test (r : Reading s) := testWith lib (Inputs.bare r)

theorem supply_article {x A : ATm Tower.Head s.size}
    (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target)
    (dom : Domain (NumbersWithFamilies.rules lib) r A)
    (body : At (NumbersWithFamilies.rules lib) r x A) :
    ∃ p, test lib r x A (.given p) = true := by
  have term := ExecutableNumbersWithFamilies.Articles.has_iff lib (plain r.target)
    (ATm.through r.assign x) (ATm.through r.assign A)
  obtain ⟨rows,i,ok⟩ := term.mp ⟨plain_formed wf,by rw [plain_erase]; exact dom,
    by rw [plain_erase,ATm.erase_through]; exact body⟩
  exact ⟨(rows,i),ok⟩

abbrev Presented := (st : State) × Inputs st.2

/-- Consume exactly one instruction per declaration, including opaque
definitions. Extra evidence cannot be silently ignored. -/
def linkWith : Presented → List Binding → List Method → Option Presented
  | state, [], [] => some state
  | ⟨⟨s,r⟩,w⟩, d::ds, how::tail => do
    guard (resolve s.names d.name).isNone
    let A ← readSource s d.type
    let z ← readSource s d.value
    guard (testWith lib w z A how)
    linkWith ⟨⟨s.add d.name A.erase,r.add d A.erase z.erase⟩,w.add d A.erase z⟩ ds tail
  | _, _, _ => none

theorem linkWith_sound {steps : List Method} {w : Inputs r} {final : Inputs dest}
    (built : linkWith lib ⟨⟨s,r⟩,w⟩ bs steps = some ⟨⟨t,dest⟩,final⟩) :
    Admits (NumbersWithFamilies.rules lib) s r bs t dest := by
  induction bs generalizing s steps with
  | nil => cases steps <;> cases built; exact .nil
  | cons b bs ih =>
    cases steps with
    | nil => contradiction
    | cons how tail =>
      rw [linkWith] at built
      obtain ⟨_,fresh,h⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨A,readA,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z,readZ,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,tested,next⟩ := Option.bind_eq_some_iff.mp h
      have clear : resolve s.names b.name = none := by
        simpa [guard] using congrArg Option.isSome fresh
      have ok : testWith lib w z A how = true := by
        simpa [guard] using congrArg Option.isSome tested
      obtain ⟨domain,body⟩ := admitted_with lib ok
      exact .cons clear readA readZ domain body (ih next)

theorem linkWith_iff (w : Inputs r) (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target) :
    Admits (NumbersWithFamilies.rules lib) s r bs t dest ↔
      ∃ (proofs : List Article) (final : Inputs dest),
        linkWith lib ⟨⟨s,r⟩,w⟩ bs (proofs.map Method.given) = some ⟨⟨t,dest⟩,final⟩ := by
  refine ⟨?_,fun ⟨_,_,yes⟩ => linkWith_sound lib yes⟩
  intro valid
  induction valid with
  | nil => exact ⟨[],w,rfl⟩
  | @cons s r b bs A z t out fresh readA readZ dom body _ ih =>
    obtain ⟨proof,passed⟩ := supply_article lib wf dom body
    have one : Admits (NumbersWithFamilies.rules lib) s r [b] _ (r.add b A.erase z.erase) :=
      .cons fresh readA readZ dom body .nil
    obtain ⟨proofs,last,done⟩ := ih (w.add b A.erase z) (one.formed wf)
    exact ⟨proof::proofs,last,by
      cases proof
      simp only [test,testWith] at passed
      simp [linkWith,fresh,readA,readZ,testWith,passed,done]⟩

def link (start : State) (bs : List Binding) (steps : List Method) : Option State :=
  (linkWith lib ⟨start,Inputs.bare start.2⟩ bs steps).map Sigma.fst

theorem link_sound {steps : List Method}
    (built : link lib ⟨s,r⟩ bs steps = some ⟨t,dest⟩) :
    Admits (NumbersWithFamilies.rules lib) s r bs t dest := by
  obtain ⟨⟨state,last⟩,linked,eq⟩ := Option.map_eq_some_iff.mp built
  change state = _ at eq
  subst state
  exact linkWith_sound lib linked

/-- Every and only mathematically admissible blocks have a finite
list of supplied proofs. No assumption about bounded search finding
those proofs is needed. -/
theorem link_iff (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target) :
    Admits (NumbersWithFamilies.rules lib) s r bs t dest ↔
      ∃ proofs : List Article, link lib ⟨s,r⟩ bs (proofs.map Method.given) = some ⟨t,dest⟩ := by
  refine ⟨?_,fun ⟨_,yes⟩ => link_sound lib yes⟩
  intro valid
  obtain ⟨proofs,last,done⟩ := (linkWith_iff lib (Inputs.bare r) wf).mp valid
  exact ⟨proofs,Option.map_eq_some_iff.mpr ⟨_,done,rfl⟩⟩

def askWith (state : Presented) (claim : Claim) (how : Method) : Bool :=
  match readSource state.1.1 claim.type, readSource state.1.1 claim.term with
  | some A, some x => testWith lib state.2 x A how
  | _, _ => false

theorem askWith_sound {how : Method} {w : Inputs r}
    (yes : askWith lib ⟨⟨s,r⟩,w⟩ client how = true) :
    Checked (NumbersWithFamilies.rules lib) r client := by
  unfold askWith at yes
  split at yes <;> try contradiction
  exact ⟨_,_,by assumption,by assumption,admitted_with lib yes⟩

def ask (state : State) := askWith lib ⟨state,Inputs.bare state.2⟩

theorem ask_sound {how : Method} (yes : ask lib ⟨s,r⟩ client how = true) :
    Checked (NumbersWithFamilies.rules lib) r client :=
  askWith_sound lib yes

theorem askWith_iff (w : Inputs r) (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target) :
    Checked (NumbersWithFamilies.rules lib) r client ↔
      ∃ proof, askWith lib ⟨⟨s,r⟩,w⟩ client (.given proof) = true := by
  refine ⟨?_,fun ⟨_,yes⟩ => askWith_sound lib yes⟩
  rintro ⟨A,x,ty,read,dom,body⟩
  obtain ⟨proof,ok⟩ := supply_article lib wf dom body
  refine ⟨proof,?_⟩
  simp only [askWith,ty,read]
  exact ok

theorem ask_iff (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target) :
    Checked (NumbersWithFamilies.rules lib) r client ↔
      ∃ proof, ask lib ⟨s,r⟩ client (.given proof) = true :=
  askWith_iff lib (Inputs.bare r) wf

variable {steps : List Method} {how : Method} {e : Imports}

/-- The admitting frame and the client may use different methods. A
graph checked against a public interface can accompany a bounded check
of its implementation, or conversely. -/
theorem reuse_checked (use : DeclName → Bool) {cs : List Binding}
    {v : Frame} {publicView : Reading v}
    (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target)
    (record : scan ⟨s,r⟩ (bs.map (present use)) = some ⟨v,publicView⟩)
    (accepted : ask lib ⟨v,publicView⟩ client how = true)
    (target : link lib ⟨s,r⟩ cs steps = some ⟨t,dest⟩)
    (same : cs.map (present use) = bs.map (present use)) :
    ∃ proof, ask lib ⟨t,dest⟩ client (.given proof) = true := by
  have moduleOk := link_sound lib target
  have yes := reuse use record moduleOk same (ask_sound lib accepted)
  exact (ask_iff lib (moduleOk.formed wf)).mp yes

/-- Every opaque hypothesis of a successfully linked package has
an implementation. Discharge all of them before using consistency. -/
theorem close
    (built : link lib ⟨e.frame,e.reading⟩ bs steps = some ⟨t,dest⟩)
    (ok : ask lib ⟨t,dest⟩ client how = true) :
    ∃ A x, ∃ ρ : Sub Tower.Head t.size 0,
      read t.names client.type.erase = some A ∧ read t.names client.term.erase = some x ∧
      Typed (NumbersWithFamilies.rules lib) .nil (subst ρ x) (subst ρ A) :=
  realize (link_sound lib built) (ask_sound lib ok)
    (SubstMor.identity (R := NumbersWithFamilies.rules lib) (.nil : Ctx Tower.Head 0))

theorem impossible (nat : NumbersWithFamilies.naturals l ∈ lib.blocks)
    (built : Admits (NumbersWithFamilies.rules lib) e.frame e.reading bs t dest)
    {i : ℕ} {p : ATm Nat 0} (ok : Checked (NumbersWithFamilies.rules lib) dest ⟨bottom i,p⟩) :
    False := by
  obtain ⟨A,x,ρ,h,_,proof⟩ := realize built ok
    (SubstMor.identity (R := NumbersWithFamilies.rules lib) (.nil : Ctx Tower.Head 0))
  have eq : A = .pi (.head (sortAt i)) (.var 0) := Option.some.inj (h.symm.trans rfl)
  rw [eq] at proof
  exact NumbersWithFamilies.consistency lib nat (p := subst ρ x) (.const i) proof

theorem no_bottom (nat : NumbersWithFamilies.naturals l ∈ lib.blocks)
    (built : link lib ⟨e.frame,e.reading⟩ bs steps = some ⟨t,dest⟩)
    (i : ℕ) (p : ATm Nat 0) (method : Method) :
    ask lib ⟨t,dest⟩ ⟨bottom i,p⟩ method = false :=
  Bool.eq_false_iff.mpr fun yes =>
    impossible lib nat (e := e) (link_sound lib built) (ask_sound lib yes)

/-! ## Written equations in an interpreted frame -/

variable {c : Comparison}

/-- Both annotated terms are checked after interpreting the earlier
definitions. Their erasures are compared at that same indicated type. -/
def Compared (Q : Rules Tower.Head) (r : Reading s) (c : Comparison) : Prop :=
  ∃ x y A, readSource s c.left = some x ∧ readSource s c.right = some y ∧
    readSource s c.type = some A ∧ Domain Q r A ∧ At Q r x A ∧ At Q r y A ∧
    Equal Q r.target (subst r.assign x.erase) (subst r.assign y.erase) (subst r.assign A.erase)

def equationWith (w : Inputs r) (x y A : ATm Tower.Head s.size) : Method → Bool
  | .bounded fuel => ExecutableNumbersWithFamilies.compare lib fuel (plain r.target)
      (ATm.subst w.written x) (ATm.subst w.written y) (ATm.subst w.written A)
  | .given (rows,i) => ExecutableNumbersWithFamilies.Articles.verify lib
      (.equal (plain r.target) (ATm.through r.assign x) (ATm.through r.assign y)
        (ATm.through r.assign A)) rows i

def compareWith (state : Presented) (claim : Comparison) (how : Method) : Bool :=
  let s := state.1.1
  match readSource s claim.left, readSource s claim.right, readSource s claim.type with
  | some x, some y, some A => equationWith lib state.2 x y A how
  | _, _, _ => false

theorem compareWith_sound {w : Inputs r} (yes : compareWith lib ⟨⟨s,r⟩,w⟩ c how = true) :
    Compared (NumbersWithFamilies.rules lib) r c := by
  simp only [compareWith] at yes
  split at yes <;> try contradiction
  rename_i x y A left right domain
  refine ⟨x,y,A,left,right,domain,?_⟩
  cases how with
  | given proof =>
    have result := (ExecutableNumbersWithFamilies.Articles.equal_iff lib (plain r.target)
      (ATm.through r.assign x) (ATm.through r.assign y) (ATm.through r.assign A)).mpr
      ⟨proof.1,proof.2,yes⟩
    simp only [ExecutableWrittenChecking.Agreement,AEqual,plain_erase,ATm.erase_through] at result
    exact result.2
  | bounded fuel =>
    have result := ExecutableNumbersWithFamilies.compared lib yes
    simp only [ExecutableWrittenChecking.Agreement,AEqual,plain_erase,ATm.erase_subst,w.erases] at result
    obtain ⟨_,⟨i,level,form⟩,lx,ry,eq⟩ := result
    have da := ATyped.forget_inputs form
    have xa := ATyped.forget_inputs lx
    have ya := ATyped.forget_inputs ry
    rw [w.erases] at da xa ya
    exact ⟨⟨i,level,da⟩,xa,ya,eq⟩

theorem compareWith_iff (w : Inputs r) (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target) :
    Compared (NumbersWithFamilies.rules lib) r c ↔
      ∃ proof, compareWith lib ⟨⟨s,r⟩,w⟩ c (.given proof) = true := by
  refine ⟨?_,fun ⟨_,yes⟩ => compareWith_sound lib yes⟩
  rintro ⟨x,y,A,left,right,domain,form,lx,ry,eq⟩
  have claim : ExecutableWrittenChecking.Agreement (NumbersWithFamilies.rules lib)
      (plain r.target) (ATm.through r.assign x) (ATm.through r.assign y) (ATm.through r.assign A) := by
    simp only [ExecutableWrittenChecking.Agreement,AEqual,plain_erase,ATm.erase_through]
    exact ⟨plain_formed wf,form,lx,ry,eq⟩
  obtain ⟨rows,i,ok⟩ := (ExecutableNumbersWithFamilies.Articles.equal_iff lib _ _ _ _).mp claim
  refine ⟨(rows,i),?_⟩
  simp only [compareWith,left,right,domain]
  exact ok

def compare (state : State) := compareWith lib ⟨state,Inputs.bare state.2⟩

theorem compare_sound (yes : compare lib ⟨s,r⟩ c how = true) :
    Compared (NumbersWithFamilies.rules lib) r c :=
  compareWith_sound lib yes

theorem compare_iff (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target) :
    Compared (NumbersWithFamilies.rules lib) r c ↔
      ∃ proof, compare lib ⟨s,r⟩ c (.given proof) = true :=
  compareWith_iff lib (Inputs.bare r) wf

theorem Compared.supply {view : Reading s} (env : PartialTransparency.Factors Q view r)
    (ok : Compared Q view c) : Compared Q r c := by
  obtain ⟨x,y,A,left,right,domain,⟨u,level,form⟩,lx,ry,eq⟩ := ok
  have equal := env.equal eq
  obtain ⟨σ,typed,assign⟩ := env
  refine ⟨x,y,A,left,right,domain,⟨u,level,?_⟩,?_,?_,equal⟩
  · simpa only [ATm.through_comp,assign,subst] using form.through typed
  · unfold At at lx ⊢
    simpa only [ATm.through_comp,subst_subComp,assign] using lx.through typed
  · unfold At at ry ⊢
    simpa only [ATm.through_comp,subst_subComp,assign] using ry.through typed

/-- An interface-preserving implementation change still licenses an
equation proved with that interface. Its new proof may be different. -/
theorem reuse_equation (use : DeclName → Bool) {cs : List Binding}
    {v : Frame} {publicView : Reading v}
    (wf : CtxFormed (NumbersWithFamilies.rules lib) r.target)
    (record : scan ⟨s,r⟩ (bs.map (present use)) = some ⟨v,publicView⟩)
    (accepted : compare lib ⟨v,publicView⟩ c how = true)
    (target : link lib ⟨s,r⟩ cs steps = some ⟨t,dest⟩)
    (same : cs.map (present use) = bs.map (present use)) :
    ∃ proof, compare lib ⟨t,dest⟩ c (.given proof) = true := by
  have block := link_sound lib target
  obtain ⟨view, actual, relation⟩ := interpreted use block (.refl _ r)
  apply (compare_iff lib (block.formed wf)).mp
  apply Compared.supply relation
  rw [same,record] at actual
  let property : State → Prop := fun state => Compared (NumbersWithFamilies.rules lib) state.2 c
  exact (congrArg property (Option.some.inj actual)).mp (compare_sound lib accepted)

/-- Both sides and their type use one closing substitution, even if
their terms mention different declarations of the package. -/
theorem close_equation
    (built : link lib ⟨e.frame,e.reading⟩ bs steps = some ⟨t,dest⟩)
    (ok : compare lib ⟨t,dest⟩ c how = true) :
    ∃ x y A, ∃ ρ : Sub Tower.Head t.size 0,
      read t.names c.left.erase = some x ∧ read t.names c.right.erase = some y ∧
      read t.names c.type.erase = some A ∧
      Equal (NumbersWithFamilies.rules lib) .nil (subst ρ x) (subst ρ y) (subst ρ A) := by
  obtain ⟨x,y,A,left,right,ty,_,_,_,eq⟩ := compare_sound lib ok
  obtain ⟨σ,hσ⟩ := extend (link_sound lib built)
    (SubstMor.identity (R := NumbersWithFamilies.rules lib) (.nil : Ctx Tower.Head 0))
  exact ⟨_,_,_,subComp σ dest.assign,erase_resolution _ _ _ left,erase_resolution _ _ _ right,
    erase_resolution _ _ _ ty,by simpa only [subst_subComp] using eq.substitute hσ⟩

/-! ## The public constructor names of an elaborated family -/

namespace FamilyImports

open ExecutableNumbersWithFamilies

def constructors : Imports → Declaration.Layouts → Option Imports
  | e, [] => some e
  | e, (k,p)::ps => do
    guard (resolve e.frame.names k).isNone
    constructors (e.add k p.source.erase (p.ascribed k)) ps

theorem constructors_valid {start done : Imports} {ps : Declaration.Layouts}
    (initial : start.reading.Valid (NumbersWithFamilies.rules lib))
    (licensed : ∀ row ∈ ps, ATyped (NumbersWithFamilies.rules lib) .nil
      (row.2.ascribed row.1) row.2.source.erase)
    (ok : constructors start ps = some done) :
    done.reading.Valid (NumbersWithFamilies.rules lib) := by
  induction ps generalizing start with
  | nil => cases ok; exact initial
  | cons row rest ih =>
    obtain ⟨k,p⟩ := row
    rw [constructors] at ok
    obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (start := start.add k p.source.erase (p.ascribed k))
      (Imports.add_valid initial (licensed _ (List.mem_cons_self ..)))
      (fun r mem => licensed r (List.mem_cons_of_mem _ mem)) later

/-- At the public interface each name has the type originally supplied
by the author. Its interpretation checks at that type inside every
extension of the installed library. -/
theorem import_constructors {s t : NumbersWithFamilies.Library l} {budget : ℕ}
    {d : Declaration.Source} {ps : Declaration.Layouts} {start done : Imports}
    (admission : Declaration.elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ lib.blocks)
    (initial : start.reading.Valid (NumbersWithFamilies.rules lib))
    (ok : constructors start ps = some done) :
    done.reading.Valid (NumbersWithFamilies.rules lib) := by
  apply constructors_valid lib initial _ ok
  rintro ⟨k,p⟩ row
  have data := (Declaration.elaborated admission).2.1 _ row
  have older : s.blocks ⊆ lib.blocks := fun _ h => inc (Declaration.elaboration_includes admission h)
  have now := inc (Declaration.added admission)
  exact data.ascribed older (NumbersWithFamilies.declared lib (NumbersWithFamilies.head_mem lib now))
    (NumbersWithFamilies.declared lib (NumbersWithFamilies.ctor_mem lib now (Declaration.member row)))

/-- A family is written in the same language as the following definitions.
Only its own head is added when reading the rows. A reference to an
earlier constructor uses its public telescope, including written domains. -/
structure Header where
  name : DeclName
  elim : DeclName
  constructors : List (DeclName × ATm Nat 0)
  universeLevel : ℕ
  motive : ℕ

def Header.scope (d : Header) (e : Imports) :=
  e.add d.name (.head (sortAt d.universeLevel)) (.const d.name)

def rows (e : Imports) : List (DeclName × ATm Nat 0) → Option Declaration.Types
  | [] => some []
  | (key,type) :: rest => do
    let x ← readSource e.frame type
    return (key,ATm.subst e.written x) :: (← rows e rest)

def Header.read (d : Header) (e : Imports) : Option Declaration.Source := do
  guard (resolve e.frame.names d.name).isNone
  guard (resolve e.frame.names d.elim).isNone
  return ⟨d.name,d.elim,← rows (d.scope e) d.constructors,.const d.universeLevel,.const d.motive⟩

theorem read_row {e : Imports} {source : List (DeclName × ATm Nat 0)} {result : Declaration.Types}
    {k : DeclName} {A : ATm Nat 0} (ok : rows e source = some result) (member : (k,A) ∈ source) :
    ∃ B, readSource e.frame A = some B ∧ (k,ATm.subst e.written B) ∈ result := by
  induction source generalizing result with
  | nil => contradiction
  | cons row rest ih =>
    obtain ⟨key,type⟩ := row
    rw [rows] at ok
    obtain ⟨x,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,tail,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rcases List.mem_cons.mp member with pair | later
    · cases pair
      exact ⟨x,parsed,List.mem_cons_self ..⟩
    obtain ⟨B,h,mem⟩ := ih tail later
    exact ⟨B,h,List.mem_cons_of_mem _ mem⟩

/-- After any further growth of the library, each original declaration
still names an inhabitant of the type obtained by reading its source
and supplying its imports. The raw type uses the same resolution. -/
theorem exported_row {d : Header} {source : Declaration.Source} {start : Imports}
    {k : DeclName} {A : ATm Nat 0} {t later : NumbersWithFamilies.Library l}
    {budget : ℕ} {ps : Declaration.Layouts}
    (read : d.read start = some source) (ok : Declaration.elaborate lib budget source = some (ps,t))
    (inc : t.blocks ⊆ later.blocks) (member : (k,A) ∈ d.constructors) :
    let env := d.scope start
    ∃ B p, readSource env.frame A = some B ∧
      SignatureFormation.read env.frame.names A.erase = some B.erase ∧
      (k,p) ∈ ps ∧ p.source = ATm.subst env.written B ∧
      Typed (NumbersWithFamilies.rules later) .nil (p.constructor k) (subst env.values B.erase) := by
  unfold Header.read at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨ys,parsed,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  obtain ⟨B,rb,mem⟩ := read_row parsed member
  obtain ⟨p,row,same,_,body⟩ := Declaration.exported ok inc mem
  rw [ATm.erase_subst,(d.scope start).erases] at body
  exact ⟨B,p,rb,erase_resolution _ _ _ rb,row,same,body⟩

def addFamily (start : Imports) (budget : ℕ) (d : Header) :
    Option (NumbersWithFamilies.Library l × Imports) := do
  let source ← d.read start
  let (rows,next) ← Declaration.elaborate lib budget source
  let e ← expose next start [source.name]
  let visible ← constructors e rows
  guard (resolve visible.frame.names source.elim).isNone
  return (next,visible.add source.elim (source.principle rows) (source.induction rows))

theorem family_valid {start done : Imports} {budget : ℕ} {d : Header}
    {t : NumbersWithFamilies.Library l}
    (initial : start.reading.Valid (NumbersWithFamilies.rules lib))
    (ok : addFamily lib start budget d = some (t,done)) :
    lib.blocks ⊆ t.blocks ∧ done.reading.Valid (NumbersWithFamilies.rules t) := by
  unfold addFamily at ok
  obtain ⟨source,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨rows,next⟩,admission,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e,head,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨updated,ready,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  have inc := Declaration.elaboration_includes admission
  have base : start.reading.Valid (NumbersWithFamilies.rules t) :=
    ⟨.nil,fun i => Derivable.mono (NumbersWithFamilies.extension lib inc) (initial.2 i)⟩
  have exposed := import_constructors t admission (fun _ h => h) (expose_valid t base head) ready
  exact ⟨inc,Imports.add_valid exposed (Declaration.induction_typed admission (fun _ h => h))⟩

def addAll (lib : NumbersWithFamilies.Library l) (start : Imports) (budget : ℕ) :
    List Header → Option (NumbersWithFamilies.Library l × Imports)
  | [] => some (lib,start)
  | d :: ds => do
    let (next,e) ← addFamily lib start budget d
    addAll next e budget ds

theorem all_valid {start done : Imports} {budget : ℕ} {ds : List Header}
    {t : NumbersWithFamilies.Library l}
    (initial : start.reading.Valid (NumbersWithFamilies.rules lib))
    (ok : addAll lib start budget ds = some (t,done)) :
    lib.blocks ⊆ t.blocks ∧ done.reading.Valid (NumbersWithFamilies.rules t) := by
  induction ds generalizing start lib with
  | nil => cases ok; exact ⟨fun _ h => h,initial⟩
  | cons d ds ih =>
    rw [addAll] at ok
    obtain ⟨⟨next,e⟩,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨included,valid⟩ := family_valid lib initial head
    obtain ⟨larger,wf⟩ := ih next valid rest
    exact ⟨fun _ h => larger (included h),wf⟩

abbrev Question := Claim ⊕ Comparison

def answer (lib : NumbersWithFamilies.Library l) (state : Presented) : Question → Method → Bool
  | .inl typing => askWith lib state typing
  | .inr equality => compareWith lib state equality

def Holds (Q : Rules Tower.Head) (r : Reading s) : Question → Prop
  | .inl typing => Checked Q r typing
  | .inr equality => Compared Q r equality

/-- Starting with numbers and identity, read the families in order,
then the definitions, then a typing or equation. Each definition and
the client independently choose search or replay. -/
def review (levels : Levels) (budget : ℕ) (ds : List Header)
    (bs : List Binding) (steps : List Method) (question : Question) (how : Method) : Bool :=
  match addAll (NumbersWithFamilies.Library.numbers levels) empty budget ds with
  | none => false
  | some (t,e) =>
    match linkWith t ⟨⟨e.frame,e.reading⟩,e.present⟩ bs steps with
    | none => false
    | some state => answer t state question how

variable {ds : List Header} {budget : ℕ} {q : Question}

theorem review_sound (yes : review l budget ds bs steps q how = true) :
    ∃ (t : NumbersWithFamilies.Library l) (e : Imports) (v : Frame) (final : Reading v),
      addAll (NumbersWithFamilies.Library.numbers l) empty budget ds = some (t,e) ∧
      Admits (NumbersWithFamilies.rules t) e.frame e.reading bs v final ∧
      Holds (NumbersWithFamilies.rules t) final q := by
  unfold review at yes
  split at yes
  · contradiction
  rename_i library env read
  split at yes
  · contradiction
  rename_i state built
  obtain ⟨⟨v,out⟩,final⟩ := state
  refine ⟨library,env,v,out,read,linkWith_sound library built,?_⟩
  cases q with
  | inl typing => exact askWith_sound library yes
  | inr eq => exact compareWith_sound library yes

/-- The budget concerns only the family reader here. Once the family
part is admitted, the definitions and the question have finite proofs
exactly when their interpreted judgments hold. -/
theorem review_iff :
    (∃ (proofs : List Article) (proof : Article),
      review l budget ds bs (proofs.map Method.given) q (.given proof) = true) ↔
    ∃ (t : NumbersWithFamilies.Library l) (e : Imports) (v : Frame) (final : Reading v),
      addAll (NumbersWithFamilies.Library.numbers l) empty budget ds = some (t,e) ∧
      Admits (NumbersWithFamilies.rules t) e.frame e.reading bs v final ∧
      Holds (NumbersWithFamilies.rules t) final q := by
  refine ⟨fun ⟨_,_,yes⟩ => review_sound yes,?_⟩
  rintro ⟨t,e,v,out,read,ok,typed⟩
  obtain ⟨ps,last,built⟩ := (linkWith_iff t e.present .nil).mp ok
  have found : ∃ p, answer t ⟨⟨v,out⟩,last⟩ q (.given p) = true := by
    cases q with
    | inl typing => exact (askWith_iff t last (ok.formed .nil)).mp typed
    | inr eq => exact (compareWith_iff t last (ok.formed .nil)).mp typed
  obtain ⟨p,checked⟩ := found
  exact ⟨ps,p,by simp only [review,read,built]; exact checked⟩

theorem replayable (yes : review l budget ds bs steps q how = true) :
    ∃ (proofs : List Article) (proof : Article),
      review l budget ds bs (proofs.map Method.given) q (.given proof) = true :=
  review_iff.mpr (review_sound yes)

/-- Discharging opaque definitions rules out a closed inhabitant of
the empty type, including when searches and articles are interleaved. -/
theorem consistency (l : Levels) (budget : ℕ) (ds : List Header)
    (bs : List Binding) (steps : List Method) (i : ℕ) (p : ATm Nat 0) (how : Method) :
    review l budget ds bs steps (.inl ⟨bottom i,p⟩) how = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨library,env,v,out,read,built,accepted⟩ := review_sound yes
  have ready : empty.reading.Valid (NumbersWithFamilies.rules (NumbersWithFamilies.Library.numbers l)) :=
    ⟨.nil,SubstMor.identity (R := NumbersWithFamilies.rules (NumbersWithFamilies.Library.numbers l))
      (.nil : Ctx Tower.Head 0)⟩
  have inc := (all_valid _ ready read).1
  exact impossible library (e := env) (inc (List.mem_cons_self ..)) built accepted

end FamilyImports

/-! ## A proof at the selected public declarations -/

namespace Public

open InterfaceProjection (View Slot entries build names pick)
open InterfaceAbstraction (Indexed)
open WrittenTelescope (abstractValue abstractType)
open FamilyImports (Question)
open DeclarativeArticles (Meaning)

variable {v : View} {slots : List Slot} {items : List Slot} {q : Question}

def selected (items : List Slot) : Question → List Slot
  | .inl typing => pick items.reverse (names typing.term ++ names typing.type)
  | .inr c => pick items.reverse
      (names c.left ++ names c.right ++ names c.type)

/-- Both operands and the common type use the very same telescope. -/
def close (v : View) : Question → Option ExecutableNumbersWithFamilies.Articles.Claim
  | .inl typing => do
    let (x,A) ← InterfaceAbstraction.close v.frame v.context typing
    return .has .nil x A
  | .inr c => do
    let x ← readSource v.frame c.left
    let y ← readSource v.frame c.right
    let A ← readSource v.frame c.type
    return .equal .nil (abstractValue v.context x) (abstractValue v.context y)
      (abstractType v.context A)

def Supports (Q : Rules Tower.Head) (s : Frame) : Question → Prop
  | .inl typing => Supported Q s typing
  | .inr c => Agrees Q s (Reading.initial s) c

theorem equation_iff {S : Setting Tower.Head ℕ} (facts : FormFacts S.R S.roles) (c : Comparison) :
    (∃ goal, close v (.inr c) = some goal ∧ Meaning S.R goal) ↔
      v.context.Formed S.R ∧ Agrees S.R v.frame (Reading.initial v.frame) c := by
  constructor
  · rintro ⟨goal,formed,checked⟩
    simp [close,Option.bind_eq_some_iff] at formed
    obtain ⟨x,left,y,right,A,ty,rfl⟩ := formed
    obtain ⟨ctx,⟨u,hu,domain⟩,lx,ry,eq⟩ := (WrittenTelescope.agreement_iff facts).mp checked
    rw [v.fits] at domain lx ry eq
    refine ⟨ctx,⟨A,x,u,ty,left,domain,hu,lx⟩,⟨A,y,u,ty,right,domain,hu,ry⟩,
      _,_,_,erase_resolution _ _ _ left,erase_resolution _ _ _ right,erase_resolution _ _ _ ty,?_⟩
    simpa only [Reading.initial,subst_ids] using eq
  · rintro ⟨ctx,⟨A,x,u,ty,left,domain,hu,lx⟩,⟨B,y,_,ty',right,_,_,ry⟩,a,b,T,lx',ry',type',eq⟩
    obtain rfl := Option.some.inj (ty.symm.trans ty')
    obtain rfl := Option.some.inj (lx'.symm.trans (erase_resolution _ _ _ left))
    obtain rfl := Option.some.inj (ry'.symm.trans (erase_resolution _ _ _ right))
    obtain rfl := Option.some.inj (type'.symm.trans (erase_resolution _ _ _ ty))
    simp only [Reading.initial,subst_ids] at eq
    rw [← v.fits] at domain lx ry eq
    exact ⟨.equal .nil (abstractValue v.context x) (abstractValue v.context y)
      (abstractType v.context A),by simp [close,left,right,ty],
      (WrittenTelescope.agreement_iff facts).mpr ⟨ctx,⟨u,hu,domain⟩,lx,ry,eq⟩⟩

theorem close_iff {S : Setting Tower.Head ℕ} (facts : FormFacts S.R S.roles) :
    (∃ goal, close v q = some goal ∧ Meaning S.R goal) ↔
      v.context.Formed S.R ∧ Supports S.R v.frame q := by
  cases q with
  | inr c => exact equation_iff facts c
  | inl claim =>
    refine Iff.trans ?_ (InterfaceAbstraction.close_iff facts v.fits claim)
    constructor
    · rintro ⟨goal,formed,checked⟩
      unfold close at formed
      obtain ⟨⟨x,A⟩,read,eq⟩ := Option.bind_eq_some_iff.mp formed
      cases eq
      obtain ⟨ctx,ty,term⟩ := checked
      exact ⟨x,A,read,ctx,ty,AEqual.refl term⟩
    · rintro ⟨x,A,read,ctx,ty,term⟩
      exact ⟨.has .nil x A,by simp [close,read],ctx,ty,term.1⟩

/-- Bounded proof discovery and checking a supplied graph concern
the same closed question. -/
def judge (goal : ExecutableNumbersWithFamilies.Articles.Claim) : Method → Bool
  | .given (rows,i) => ExecutableNumbersWithFamilies.Articles.verify lib goal rows i
  | .bounded k => match goal with
    | .has Γ x A => ExecutableNumbersWithFamilies.check lib k Γ x A
    | .equal Γ x y A => ExecutableNumbersWithFamilies.compare lib k Γ x y A
    | _ => false

theorem judge_sound {goal : ExecutableNumbersWithFamilies.Articles.Claim}
    (ok : judge lib goal how = true) : Meaning (NumbersWithFamilies.rules lib) goal := by
  cases how with
  | given proof =>
    let _ := ExecutableNumbersWithFamilies.Articles.decisions lib
    exact (DeclarativeArticles.graph_iff (NumbersWithFamilies.rules lib) (0 : ℕ) goal).mpr
      ⟨proof.1,proof.2,ok⟩
  | bounded k =>
    cases goal with
    | has => exact ExecutableNumbersWithFamilies.checked lib ok
    | equal => exact ExecutableNumbersWithFamilies.compared lib ok
    | _ => contradiction

def check (items : List Slot) (q : Question) (method : Method) : Bool :=
  match build (selected items q) with
  | none => false
  | some view =>
    match close view q with
    | none => false
    | some goal => judge lib goal method

theorem sound (ok : check lib items q how = true) :
    ∃ view, build (selected items q) = some view ∧ view.context.Formed (NumbersWithFamilies.rules lib) ∧
      Supports (NumbersWithFamilies.rules lib) view.frame q := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i view built
  split at ok
  · contradiction
  rename_i goal read
  exact ⟨view,built,(close_iff (S := NumbersWithFamilies.setting lib) (NumbersWithFamilies.facts lib)).mp
    ⟨goal,read,judge_sound lib ok⟩⟩

theorem article_iff :
    (∃ proof, check lib items q (.given proof) = true) ↔
    ∃ view, build (selected items q) = some view ∧ view.context.Formed (NumbersWithFamilies.rules lib) ∧
      Supports (NumbersWithFamilies.rules lib) view.frame q := by
  refine ⟨fun ⟨_,accepted⟩ => sound lib accepted,?_⟩
  rintro ⟨view,built,wf,valid⟩
  obtain ⟨goal,read,checked⟩ := (close_iff (S := NumbersWithFamilies.setting lib)
    (v := view) (q := q) (NumbersWithFamilies.facts lib)).mpr ⟨wf,valid⟩
  let _ := ExecutableNumbersWithFamilies.Articles.decisions lib
  obtain ⟨rows,i,ok⟩ :=
    (DeclarativeArticles.graph_iff (NumbersWithFamilies.rules lib) (0 : ℕ) goal).mp checked
  exact ⟨(rows,i),by simp only [check,built,read]; exact ok⟩

/-- Even when a later domain required computation at a transparent
slot, its implementation supplies a typed substitution. -/
theorem valid (block : Admits Q s r bs t dest) (initial : r.Valid Q) : dest.Valid Q := by
  induction block with
  | nil => exact initial
  | @cons s r b bs A z t out _ _ _ dom body _ ih =>
    have val : Typed Q r.target (subst r.assign z.erase) (subst r.assign A.erase) := by
      simpa only [ATm.erase_through] using body.erase
    apply ih
    unfold Reading.add
    split
    · exact ⟨.snoc initial.1 dom.formed,initial.2.lift A.erase⟩
    · exact ⟨initial.1,TypedEquality.SubstMor.cons initial.2 A.erase val⟩

/-- A receiver may implement an abstract slot by computation. Its
internal field type need not be written with the same names. -/
def Implements (Q : Rules Tower.Head) (r : Reading t) (slot : Slot) : Prop :=
  ∃ x A, resolve t.names slot.name = some x ∧ read t.names slot.type.erase = some A ∧
    Typed Q r.target (subst r.assign x) (subst r.assign A)

theorem implemented {slot : Slot} (env : dest.Valid Q)
    (has : Declared t slot.name slot.type.erase) : Implements Q dest slot := by
  obtain ⟨i,name,ty⟩ := has
  exact ⟨_,_,name,ty,env.2 i⟩

theorem implemented_by_check {slot : Slot} (ok : Checked Q dest ⟨slot.type,.const slot.name⟩) :
    Implements Q dest slot := by
  obtain ⟨A,x,ty,value,_,body⟩ := ok
  have name := erase_resolution _ _ _ value
  exact ⟨_,_,name,erase_resolution _ _ _ ty,by simpa only [ATm.erase_through] using body.erase⟩

theorem assignments (built : build slots = some v)
    (offers : ∀ d ∈ slots, Implements Q dest d) :
    ∃ ρ : Ren v.frame.size t.size, Keeps v.frame.names t.names ρ ∧
      SubstMor Q v.frame.context dest.target (fun i => dest.assign (ρ i)) := by
  induction slots generalizing v with
  | nil =>
    cases built
    refine ⟨Fin.elim0,?_,fun i => i.elim0⟩
    intro x u found
    change resolve Frame.empty.names x = some u at found
    unfold resolve at found ⊢
    split at found
    · cases found; rfl
    contradiction
  | cons d ds ih =>
    rw [build] at built
    split at built <;> try contradiction
    rename_i prev prior
    split at built <;> try contradiction
    rename_i fresh
    obtain ⟨A,ty,rfl⟩ := Option.map_eq_some_iff.mp built
    obtain ⟨ρ,keys,typed⟩ := ih prior (fun e h => offers e (List.mem_cons_of_mem _ h))
    obtain ⟨x,T,name,seen,value⟩ := offers d (List.mem_cons_self ..)
    have free : builtin d.name = none := by
      unfold resolve at fresh
      split at fresh <;> first | assumption | contradiction
    have find : (t.names d.name).map Tm.var = some x := by simpa [resolve,free] using name
    obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp find
    obtain rfl := Option.some.inj
      (seen.symm.trans (read_rename keys _ (erase_resolution _ _ _ ty)))
    rw [subst_rename] at value
    refine ⟨Fin.cases i ρ,InterfaceProjection.keep_name keys fresh name,?_⟩
    have next := TypedEquality.SubstMor.cons typed A.erase (term := dest.assign i) value
    have eq : (fun j => dest.assign (Fin.cases i ρ j)) =
        consSub (dest.assign i) (fun j => dest.assign (ρ j)) :=
      funext fun j => Fin.cases rfl (fun _ => rfl) j
    rw [← eq] at next
    exact next

theorem use_type {ρ : Ren s.size t.size} (keys : Keeps s.names t.names ρ)
    (values : SubstMor Q s.context dest.target (fun i => dest.assign (ρ i)))
    (typed : Supported Q s client) : Checked Q dest client := by
  obtain ⟨A,x,u,ty,value,form,level,body⟩ := typed
  have reads {b : ATm Nat 0} {z} (h : readSource s b = some z) :
      readSource t b = some (ATm.rename ρ z) := by
    have e := InterfaceProjection.annotated_rename keys Fin.elim0 b h
    rwa [show (fun i : Fin 0 => ρ (Fin.elim0 i)) = Fin.elim0 from funext fun i => i.elim0] at e
  refine ⟨_,_,reads ty,reads value,⟨u,level,?_⟩,?_⟩
  · rw [ATm.through, ATm.subst_rename]
    exact form.through values
  · unfold At
    rw [ATm.through,ATm.subst_rename,ATm.erase_rename,subst_rename]
    exact body.through values

theorem use_equation {ρ : Ren s.size t.size} (keys : Keeps s.names t.names ρ)
    (values : SubstMor Q s.context dest.target (fun i => dest.assign (ρ i)))
    (agree : Agrees Q s (Reading.initial s) c) : Compared Q dest c := by
  obtain ⟨left,right,x,y,A,lx,ry,ty,same⟩ := agree
  obtain ⟨T,a,readT,reada,dom,left⟩ := use_type keys values left
  obtain ⟨U,b,readU,readb,_,right⟩ := use_type keys values right
  obtain rfl := Option.some.inj (readT.symm.trans readU)
  have ex := Option.some.inj ((erase_resolution _ _ _ reada).symm.trans (read_rename keys _ lx))
  have ey := Option.some.inj ((erase_resolution _ _ _ readb).symm.trans (read_rename keys _ ry))
  have eA := Option.some.inj ((erase_resolution _ _ _ readT).symm.trans (read_rename keys _ ty))
  refine ⟨a,b,T,reada,readb,readT,dom,left,right,?_⟩
  simp only [Reading.initial,subst_ids] at same
  rw [ex,ey,eA,subst_rename,subst_rename,subst_rename]
  exact same.substitute values

/-- Only the selected declarations must be implemented. No ordering
of those names in the receiving frame is required. -/
theorem apply_at (ok : check lib items q how = true)
    (available : ∀ d ∈ selected items q, Implements (NumbersWithFamilies.rules lib) dest d) :
    FamilyImports.Holds (NumbersWithFamilies.rules lib) dest q := by
  obtain ⟨view,built,_,supported⟩ := sound lib ok
  obtain ⟨_,keys,values⟩ := assignments built available
  cases q with
  | inl claim => exact use_type keys values supported
  | inr eq => exact use_equation keys values supported

theorem receiver (ok : check lib items q how = true)
    (env : dest.Valid (NumbersWithFamilies.rules lib))
    (available : ∀ d ∈ selected items q, Declared t d.name d.type.erase) :
    FamilyImports.Holds (NumbersWithFamilies.rules lib) dest q :=
  apply_at lib ok (fun d h => implemented env (available d h))

/-- Each slot receives exactly one instruction. A proof for one
implementation cannot be reused at the next slot merely because
their domains happen to agree. -/
def supplies (state : Presented) : List Slot → List Method → Bool
  | [], [] => true
  | d :: ds, how :: rest =>
    askWith lib state ⟨d.type,.const d.name⟩ how && supplies state ds rest
  | _, _ => false

theorem provided {w : Inputs dest} {methods : List Method}
    (ok : supplies lib ⟨⟨t,dest⟩,w⟩ slots methods = true) :
    ∀ d ∈ slots, Checked (NumbersWithFamilies.rules lib) dest ⟨d.type,.const d.name⟩ := by
  induction slots generalizing methods with
  | nil => simp
  | cons d ds ih =>
    cases methods with
    | nil => contradiction
    | cons h ms =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact askWith_sound lib head
      exact ih tail _ m

theorem supplies_iff (w : Inputs dest) (formed : CtxFormed (NumbersWithFamilies.rules lib) dest.target) :
    (∃ ps : List Article, supplies lib ⟨⟨t,dest⟩,w⟩ slots (ps.map Method.given) = true) ↔
      ∀ d ∈ slots, Checked (NumbersWithFamilies.rules lib) dest ⟨d.type,.const d.name⟩ := by
  refine ⟨fun ⟨_,yes⟩ => provided lib yes,?_⟩
  intro valid
  induction slots with
  | nil => exact ⟨[],rfl⟩
  | cons d ds ih =>
    obtain ⟨p,head⟩ := (askWith_iff lib w formed).mp (valid d (List.mem_cons_self ..))
    obtain ⟨ps,tail⟩ := ih (fun x m => valid x (List.mem_cons_of_mem _ m))
    exact ⟨p::ps,by simp [supplies,head,tail]⟩

/-- A successful public check at a selected view implies finite
articles for the entire recipient, including its private definitions
and final judgment. The latter can have more equations available. -/
theorem packaged {ds : List FamilyImports.Header} {budget : ℕ} {e : Imports}
    {final : Inputs dest} {methods : List Method}
    (read : FamilyImports.addAll (NumbersWithFamilies.Library.numbers l) empty budget ds = some (lib,e))
    (block : linkWith lib ⟨⟨e.frame,e.reading⟩,e.present⟩ bs steps = some ⟨⟨t,dest⟩,final⟩)
    (ok : check lib items q how = true)
    (available : supplies lib ⟨⟨t,dest⟩,final⟩ (selected items q) methods = true) :
    ∃ (ps : List Article) (p : Article),
      FamilyImports.review l budget ds bs (ps.map Method.given) q (.given p) = true := by
  refine FamilyImports.review_iff.mpr ⟨lib,e,t,dest,read,linkWith_sound lib block,apply_at lib ok ?_⟩
  intro d h
  exact implemented_by_check (provided lib available d h)

def signature (ds : List FamilyImports.Header) (bs : List Binding) : List Slot :=
  ds.flatMap (fun d => ⟨d.name,.head d.universeLevel⟩ ::
    d.constructors.map (fun row => ⟨row.1,row.2⟩)) ++ bs.map (fun b => ⟨b.name,b.type⟩)

/-- From the family's and constructors' written types and the ordinary
definitions, select one shared telescope. Check the client with the
selected slots abstract, then supply those slots from the actual
library. The implementation need not store the same representation. -/
def certify (l : Levels) (budget : ℕ) (ds : List FamilyImports.Header)
    (bs : List Binding) (steps : List Method) (q : Question) (how : Method)
    (methods : List Method) : Bool :=
  match FamilyImports.addAll (NumbersWithFamilies.Library.numbers l) empty budget ds with
  | none => false
  | some (t,e) =>
    match linkWith t ⟨⟨e.frame,e.reading⟩,e.present⟩ bs steps with
    | none => false
    | some state =>
      check t (signature ds bs) q how && supplies t state (selected (signature ds bs) q) methods

/-- The selected abstraction and a checked implementation together
give proofs of the actual definitions and the unabstracted question.
The implementation and the public proof may both use bounded search. -/
theorem direct {ds : List FamilyImports.Header} {budget : ℕ} {methods : List Method}
    (ok : certify l budget ds bs steps q how methods = true) :
    ∃ (ps : List Article) (p : Article),
      FamilyImports.review l budget ds bs (ps.map Method.given) q (.given p) = true := by
  unfold certify at ok
  split at ok
  · contradiction
  rename_i library env read
  split at ok
  · contradiction
  rename_i state built
  obtain ⟨⟨_,_⟩,_⟩ := state
  obtain ⟨checked,supplied⟩ := Bool.and_eq_true_iff.mp ok
  exact packaged library read built checked supplied

/-- The same public judgment has a replay with a separate article
for each implementation. No bound on discovery is asserted. -/
theorem replayable {ds : List FamilyImports.Header} {budget : ℕ} {methods : List Method}
    (ok : certify l budget ds bs steps q how methods = true) :
    ∃ (p : Article) (ps : List Article),
      certify l budget ds bs steps q (.given p) (ps.map Method.given) = true := by
  unfold certify at ok ⊢
  split at ok
  · contradiction
  rename_i library env read
  split at ok
  · contradiction
  rename_i state built
  obtain ⟨⟨v,out⟩,final⟩ := state
  obtain ⟨checked,supplied⟩ := Bool.and_eq_true_iff.mp ok
  have initial : empty.reading.Valid (NumbersWithFamilies.rules (NumbersWithFamilies.Library.numbers l)) :=
    ⟨.nil,SubstMor.identity (R := NumbersWithFamilies.rules (NumbersWithFamilies.Library.numbers l))
      (.nil : Ctx Tower.Head 0)⟩
  have ready := valid (linkWith_sound library built) (FamilyImports.all_valid _ initial read).2
  obtain ⟨p,hp⟩ := (article_iff library).mpr (sound library checked)
  obtain ⟨ps,hps⟩ := (supplies_iff library final ready.1).mpr (provided library supplied)
  exact ⟨p,ps,by simp only [hp,hps,Bool.and_self]⟩

/-- A fixed view determines a unique reading of names, including
the ones in annotations underneath local binders. -/
theorem indexed (built : build slots = some v) : Indexed v.frame := by
  induction slots generalizing v with
  | nil => cases built; exact InterfaceAbstraction.empty_indexed
  | cons d ds ih =>
    rw [build] at built
    split at built <;> try contradiction
    rename_i prev prior
    split at built <;> try contradiction
    obtain ⟨A,_,rfl⟩ := Option.map_eq_some_iff.mp built
    exact (ih prior).add _ _

private theorem named (inv : Indexed s) {a b : ATm Nat 0} {z : ATm Tower.Head s.size}
    (l : readSource s a = some z) (r : readSource s b = some z) : a = b := by
  obtain ⟨_,idx⟩ := inv
  exact Option.some.inj ((InterfaceAbstraction.restore_annotated idx l).symm.trans
    (InterfaceAbstraction.restore_annotated idx r))

theorem unique (built : build slots = some v) {a b : Question} {goal}
    (l : close v a = some goal) (r : close v b = some goal) : a = b := by
  have inv := indexed built
  cases a <;> cases b <;>
    simp [close,InterfaceAbstraction.close,Option.bind_eq_some_iff] at l r
  · obtain ⟨x,hx,T,hT,rfl⟩ := l
    obtain ⟨y,hy,U,hU,eq⟩ := r
    obtain ⟨_,_,obj,ty⟩ := DeclarativeArticles.Question.has.inj eq
    obtain rfl := WrittenTelescope.value_injective v.context (eq_of_heq obj)
    obtain rfl := WrittenTelescope.type_injective v.context (eq_of_heq ty)
    exact congrArg Sum.inl (congrArg₂ Claim.mk (named inv hT hU) (named inv hx hy))
  · obtain ⟨_,_,_,_,rfl⟩ := l
    obtain ⟨_,_,_,_,_,_,eq⟩ := r
    contradiction
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := l
    obtain ⟨_,_,_,_,eq⟩ := r
    contradiction
  · rename_i c d
    obtain ⟨x,hx,y,hy,T,hT,rfl⟩ := l
    obtain ⟨u,hu,w,hw,U,hU,eq⟩ := r
    obtain ⟨_,_,left,right,ty⟩ := DeclarativeArticles.Question.equal.inj eq
    obtain rfl := WrittenTelescope.value_injective v.context (eq_of_heq left)
    obtain rfl := WrittenTelescope.value_injective v.context (eq_of_heq right)
    obtain rfl := WrittenTelescope.type_injective v.context (eq_of_heq ty)
    cases c
    cases d
    exact congrArg Sum.inr ((Comparison.mk.injEq ..).mpr
      ⟨named inv hx hu,named inv hy hw,named inv hT hU⟩)

namespace Controls

open TowerNumbersModel (num zero succ)
open ExecutableNumbersWithFamilies.Examples (base)
open FamilyImports (review)

def field : Binding := ⟨`sample,.const `Nat,.const `zero,false⟩
def self : Question := .inr ⟨.const `sample,.const `sample,.const `Nat⟩
def body : Question := .inr ⟨.const `sample,.const `zero,.const `Nat⟩

theorem parametric : check base (entries (.definition field)) self (.bounded 48) = true := by
  decide +kernel

/-- This calculation succeeds with its body. At the interface there
cannot be any proof, even with unlimited search. Another lawful
implementation sends the slot to the successor of zero. -/
theorem needs_body :
    review NumbersWithIdentity.Examples.levels0 48 [] [field] [.bounded 48] body (.bounded 48) = true ∧
    ∀ method, check base (entries (.definition field)) body method = false := by
  refine ⟨by decide +kernel,?_⟩
  intro method
  apply Bool.eq_false_iff.mpr
  intro yes
  let one : ATm Tower.Head 0 := .app (.const succ) (.const zero)
  let other := empty.add `sample (.const num) one
  have term : ExecutableNumbersWithFamilies.check base 48 .nil one (.const num) = true := by
    decide +kernel
  have env : other.reading.Valid (NumbersWithFamilies.rules base) :=
    Imports.add_valid (e := empty) ⟨.nil,SubstMor.identity (R := NumbersWithFamilies.rules base)
      (.nil : Ctx Tower.Head 0)⟩ (ExecutableNumbersWithFamilies.checked base term).2.2
  have different : Compared (NumbersWithFamilies.rules base) other.reading
      ⟨.const `sample,.const `zero,.const `Nat⟩ := by
    apply receiver base (q := body) yes env
    intro d mem
    have single : selected (entries (.definition field)) body = [⟨`sample,.const `Nat⟩] := rfl
    rw [single,List.mem_singleton] at mem
    subst d
    exact ⟨(0 : Fin 1),rfl,rfl⟩
  obtain ⟨x,y,A,l,r,ty,_,_,_,eq⟩ := different
  have lx : x = .var (0 : Fin 1) := Option.some.inj (l.symm.trans rfl)
  have ry : y = .const zero := Option.some.inj (r.symm.trans rfl)
  have dom : A = .const num := Option.some.inj (ty.symm.trans rfl)
  subst x y A
  have wrong : Equal (NumbersWithFamilies.rules base) .nil (.app (.const succ) (.const zero))
      (.const zero) (.const num) := eq
  obtain ⟨p,proof⟩ := (NumbersWithFamilies.identity_iff base).mpr wrong
  exact NumbersWithFamilies.disjoint base (b := NumbersWithFamilies.naturals _)
    (List.mem_cons_self ..) (k := succ) (fs := [.recursive]) (k' := zero) (gs := [])
    (xs := [.const zero]) (ys := []) (by exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..) (by decide) proof

end Controls

end Public

namespace Examples

open ExecutableNumbersWithFamilies.Declaration (load)
open ExecutableNumbersWithFamilies.Examples (base palette diagram)

def names : List DeclName := [`Colour,`select,`red,`blue]

def colour : Binding := ⟨`Shade,.head 0,.const `Colour,false⟩
def pick (k : DeclName) : Binding := ⟨`choice,.const `Shade,.const k,true⟩
def reason : Binding :=
  ⟨`proof,.id (.const `Colour) (.const `choice) (.const `choice),.refl (.const `choice),false⟩

def certificate (k : DeclName) : Method := .given (diagram k `Colour [5,4,7],5)

def build (imported : List DeclName) (k : DeclName) (plan : List Method)
    (request : Claim) : Bool := Id.run do
  let some library := load base 48 [palette] | return false
  let some e := expose library empty imported | return false
  let some finalState := link library ⟨e.frame,e.reading⟩ [colour,pick k,reason] plan | return false
  return ask library finalState request (.bounded 48)

def plan (k : DeclName) : List Method := [.bounded 48,certificate k,.bounded 48]
def own : Claim := ⟨reason.type,.const `proof⟩
def inspect : Claim := ⟨.id (.const `Colour) (.const `choice) (.const `red),.const `proof⟩

/-- A transparent type alias, a hidden value and a visible proof
about that value. Both implementations work with their own article. -/
theorem linked :
    build names `red (plan `red) own = true ∧ build names `blue (plan `blue) own = true := by
  constructor <;> decide +kernel

/-- A correct proof for red does not implement a declaration of blue.
Even a checked implementation of red does not expose a hidden equation. -/
theorem changed :
    build names `blue (plan `red) own = false ∧
    build names `red (plan `red) inspect = false ∧
    build names `red (plan `red ++ [.bounded 48]) own = false ∧
    build [`Colour,`blue] `red (plan `red) own = false ∧
    build (`red :: names) `red (plan `red) own = false := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

def appendZero (rest : ATm Nat 0) (proof : ATm Nat 0) : ATm Nat 0 :=
  .app (.app (.app (.const `add) (.const `zero)) proof) rest

open FamilyImports (Header)

def colours : Header :=
  ⟨`Colour,`select,[(`red,.const `Colour),(`blue,.const `Colour)],0,1⟩

def sequenceHeader : Header :=
  ⟨`Series,`foldSeries,
    [(`stop,.const `Series),
     (`add,.pi (.const `Nat) (.pi (.id (.const `Nat) (.var 0) (.var 0))
         (.pi (.const `Series) (.const `Series))))],0,0⟩

def recordOf (value : ATm Nat 0) : Header :=
  ⟨`Record,`foldRecord,
    [(`record,.pi (.id (.const `Series) value value) (.const `Record))],0,0⟩

/-- Both the later field type and the ordinary client refer to an
earlier dependent constructor by name. -/
def checkRecord (witness : ATm Nat 0) (early : Bool) : Bool :=
  let v := appendZero (.const `stop) witness
  let row := recordOf v
  let ds := if early then [row,sequenceHeader] else [sequenceHeader,row]
  FamilyImports.review NumbersWithIdentity.Examples.levels0 72 ds [] []
    (.inl ⟨.const `Record,.app (.const `record) (.refl v)⟩) (.bounded 84)

theorem later_header :
    checkRecord (.refl (.const `zero)) false = true ∧
    checkRecord (.refl (.const `zero)) true = false ∧
    checkRecord (.refl (.app (.const `succ) (.const `zero))) false = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def checkSeries (v : ATm Nat 0) : Bool :=
  let first : Binding := ⟨`first,.const `Series,v,true⟩
  let second : Binding :=
    ⟨`second,.const `Series,appendZero (.const `first) (.refl (.const `zero)),false⟩
  FamilyImports.review NumbersWithIdentity.Examples.levels0 48
    [colours,sequenceHeader] [first,second] [.bounded 64,.bounded 64]
    (.inl ⟨.const `Series,.const `second⟩) (.bounded 72)

theorem imported_series :
    checkSeries (appendZero (.const `stop) (.refl (.const `zero))) = true ∧
    checkSeries (appendZero (.const `stop) (.refl (.app (.const `succ) (.const `zero)))) = false ∧
    checkSeries (.const `red) = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def seriesEquation (rhs : ATm Nat 0) : Bool :=
  let first : Binding := ⟨`first,.const `Series,.const `stop,true⟩
  let second : Binding :=
    ⟨`second,.const `Series,appendZero (.const `first) (.refl (.const `zero)),false⟩
  FamilyImports.review NumbersWithIdentity.Examples.levels0 48
    [colours,sequenceHeader] [first,second] [.bounded 64,.bounded 64]
    (.inr ⟨.const `second,rhs,.const `Series⟩) (.bounded 72)

/-- The transparent equation mentions the opaque name. Replacing
that name by its implementation is unavailable at this interface. -/
theorem imported_equation :
    seriesEquation (appendZero (.const `first) (.refl (.const `zero))) = true ∧
    seriesEquation (appendZero (.const `stop) (.refl (.const `zero))) = false ∧
    seriesEquation (.const `red) = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def seriesHead (subject answer : ATm Nat 0) : Bool :=
  let motive : ATm Nat 0 := .lamBare (.const `Nat)
  let method : ATm Nat 0 := .lamBare (.lamBare (.lamBare (.lamBare (.var 3))))
  let apply : ATm Nat 0 :=
    .app (.app (.app (.app (.const `foldSeries) motive) (.const `zero)) method) subject
  FamilyImports.review NumbersWithIdentity.Examples.levels0 64 [sequenceHeader] [] []
    (.inr ⟨apply,answer,.const `Nat⟩) (.bounded 128)

/-- The input method has four binders, one for each of the three
fields and one for the recursive answer. The first field determines
the result and the second field must establish its identity. -/
theorem imported_fold :
    let one : ATm Nat 0 := .app (.const `succ) (.const `zero)
    let push := fun h => ATm.app (.app (.app (.const `add) one) h) (.const `stop)
    seriesHead (push (.refl one)) one = true ∧
    seriesHead (push (.refl one)) (.const `zero) = false ∧
    seriesHead (push (.refl (.const `zero))) one = false ∧
    seriesHead (.const `stop) (.const `zero) = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- An earlier eliminator may itself decide the stored field type.
The first colour selects numbers while the second selects colours. -/
def coloured (colour payload : DeclName) : Bool :=
  let selected : ATm Nat 0 := .app (.app (.app (.app (.const `select) (.lamBare (.head 0)))
    (.const `Nat)) (.const `Colour)) (.const colour)
  let tint : Header := ⟨`Tint,`untint,[(`paint,.pi selected (.const `Tint))],0,0⟩
  FamilyImports.review NumbersWithIdentity.Examples.levels0 128 [colours,tint] [] []
    (.inl ⟨.const `Tint,.app (.const `paint) (.const payload)⟩) (.bounded 128)

theorem imported_type :
    coloured `red `zero = true ∧ coloured `blue `red = true ∧
    coloured `blue `zero = false ∧ coloured `red `red = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- The unused colour declarations contribute no slots. The Series
head and its two constructors need three implementations, even when
the same dependent term occurs on both sides. -/
def abstractSeries (proof : ATm Nat 0) (slots : ℕ) : Bool :=
  let v := appendZero (.const `stop) proof
  Public.certify NumbersWithIdentity.Examples.levels0 64 [colours,sequenceHeader] [] []
    (.inr ⟨v,v,.const `Series⟩) (.bounded 128) (List.replicate slots (.bounded 128))

theorem shared_slots :
    abstractSeries (.refl (.const `zero)) 3 = true ∧
    abstractSeries (.refl (.const `zero)) 2 = false ∧
    abstractSeries (.refl (.const `zero)) 4 = false ∧
    abstractSeries (.refl (.app (.const `succ) (.const `zero))) 3 = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Examples

end Packages

end Mettapedia.Languages.MeTTa.Relay.ClosedChecking
