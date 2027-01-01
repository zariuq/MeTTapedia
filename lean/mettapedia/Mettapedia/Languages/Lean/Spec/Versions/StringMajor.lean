module

public import Mettapedia.Languages.Lean.Spec.Versions.StringDirect
public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservation
public import Mettapedia.Languages.Lean.Spec.Versions.DemandImage

/-!
# Permissions for string and byte-array majors

An observation of a field and a request to reconstruct the major of
a recursor are separate operations. The latter must see the relevant
record permission and an enabled recursor. The family of the major
comes from the recursor signature. A stored equation still needs its
own registration before it can be used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open _root_.Lean (Name)
open Lean4Lean Recursors

namespace LiteralMajor

variable {t : Theory} {d : InductDecl} {p : Policy} {i : Nat} {n : Name}

/-- The gate for exposing this family as the major of this eliminator.
It grants no equation by itself. -/
def allowed (t : Theory) (n : Name) (d : InductDecl) (p : Policy) (i : Nat) :=
  t.revision == .v438 && nameEqB (majorName d i) n &&
  t.allow Features.projections n && t.allow Features.eta n && Release.usable t d p i

theorem allowed_iff :
    allowed t n d p i ↔ t.revision = .v438 ∧ majorName d i = n ∧
      t.allow Features.projections n ∧ t.allow Features.eta n ∧
      p.computes ∧ t.allow Features.large n := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq,nameEqB_iff,Release.usable_iff,and_assoc]
  constructor <;> rintro ⟨edition,rfl,fields,eta,computes,large⟩ <;>
    exact ⟨edition,rfl,fields,eta,computes,large⟩

theorem profile (modern : t.revision = .v438) (level : VLevel) :
    allowed t n d p i ↔ majorName d i = n ∧ p.computes ∧
      ∃ flags, t.index n = some flags ∧ flags.projections ∧
        Release.record .v438 d p level flags := by
  rw [allowed_iff]
  cases h : t.index n <;> simp [Theory.allow,modern,h,Release.record]
  grind

theorem denied :
    allowed t n d p i = false ↔ t.revision ≠ .v438 ∨ majorName d i ≠ n ∨
      t.allow Features.projections n = false ∨ t.allow Features.eta n = false ∨
      p.computes = false ∨ t.allow Features.large n = false := by
  simp only [Bool.eq_false_iff,ne_eq,allowed_iff]
  grind

/-- Registration and the major's actual permission license precisely
the registered rule, in the signature in which it was requested. -/
theorem law {df : Equation} (yes : allowed t n d p i)
    (registered : t.registered (.recursor n) df) : t.equations df := by
  obtain ⟨edition,rfl,_,_,compute,large⟩ := allowed_iff.mp yes
  exact Release.equation_of_usable edition ((Release.usable_iff ..).mpr ⟨compute,large⟩) registered

/-- For an unindexed wrapper in Type, take the branch that returns
the sole field. The operation must use the named recursor of this
declaration. Both the actual type and the open equation are checked. -/
def forward (d : InductDecl) (i : Nat) (A B : Expr) :=
  Expr.app (.app (.const (d.recNameOf i) [.succ .zero]) (.lam A B.lift)) (.lam B (.bvar 0))

structure Folds (t : Theory) (Γ : List LocalDecl) (d : InductDecl) (i : Nat)
    (c : Name) (A B : Expr) : Prop where
  head : Derives t 0 .safe Γ (forward d i A B) (forward d i A B) (.forallE A B.lift)
  branch : Derives t 0 .safe (.cdecl B :: Γ)
    (.app (forward d i A B).lift (.app (.const c []) (.bvar 0))) (.bvar 0) B.lift

variable {Γ : List LocalDecl} {A B e x : Expr} {c : Name}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

theorem Folds.constructor_case (rules : Folds t Γ d i c A B)
    (closed : EnvClosed t.visible t.equations) (argument : J x x B) :
    J (.app (forward d i A B) (.app (.const c []) x)) x B := by
  have law := rules.branch.inst_cdecl closed argument
  change J (.app ((forward d i A B).lift.inst x)
    (.app (.const c []) ((Expr.bvar 0).inst x))) ((Expr.bvar 0).inst x) (B.lift.inst x) at law
  simp only [Expr.lift,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at law
  exact law

theorem Folds.reduce (rules : Folds t Γ d i c A B)
    (closed : EnvClosed t.visible t.equations) (argument : J x x B)
    (restore : J e (.app (.const c []) x) A) :
    J (.app (forward d i A B) e) x B := by
  have applied := Derives.appDF rules.head restore
  rw [Expr.lift,Expr.inst_lift_self] at applied
  exact .trans applied (rules.constructor_case closed argument)

end LiteralMajor

namespace Bytes

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors} {xs : List UInt8}
    {x y T : Expr} {n : Name} {i j : Nat} {d : InductDecl} {p : Policy}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

def readField (t : Theory) (k : Constructors) (n : Name) (i : Nat) (xs : List UInt8) :
    Option Expr :=
  if nameEqB n `ByteArray && i == 0 && payload t k then some (data xs) else none

theorem readField_iff :
    readField t k n i xs = some y ↔
      n = `ByteArray ∧ i = 0 ∧ Access t k ∧ y = data xs := by
  simp [readField,nameEqB_iff,payload_iff,and_assoc,eq_comm (a := y)]

theorem readField_sound (seen : Observed t k Γ xs x)
    (yes : readField t k n i xs = some y) :
    J (.proj n i x) y (array k) := by
  obtain ⟨rfl,rfl,_,rfl⟩ := readField_iff.mp yes
  exact seen.field

theorem major (seen : Observed t k Γ xs x) (canRead : payload t k)
    (permission : LiteralMajor.allowed t `ByteArray d p j)
    {f : Expr} (head : J f f (.forallE bytes T)) :
    J (.app f x) (.app f (expand k xs)) (T.inst x) := by
  have details := LiteralMajor.allowed_iff.mp permission
  exact .appDF head (seen.to_constructor (Bool.and_eq_true_iff.mpr ⟨canRead,details.2.2.2.1⟩))

theorem eliminate (seen : Observed t k Γ xs x) (canRead : payload t k)
    (permission : LiteralMajor.allowed t `ByteArray d p j)
    (rules : LiteralMajor.Folds t Γ d j k.pack bytes (array k))
    (closed : EnvClosed t.visible t.equations) :
    J (.app (LiteralMajor.forward d j bytes (array k)) x) (data xs) (array k) := by
  have eta := (LiteralMajor.allowed_iff.mp permission).2.2.2.1
  exact rules.reduce closed ((payload_sound canRead).ready.data_revised xs)
    (seen.to_constructor (Bool.and_eq_true_iff.mpr ⟨canRead,eta⟩))

end Bytes

namespace Text

open Bytes

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors} {s : String}
    {e b x y T : Expr} {i : Nat} {d : InductDecl} {p : Policy} {shape : Shape}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

def canRestore (t : Theory) (k : Constructors) (s : String) : Bool :=
  (render t k s).isSome && t.allow Features.projections stringName &&
    t.allow Features.eta stringName

def canExpand (t : Theory) (k : Constructors) (s : String) : Bool :=
  canRestore t k s && compareConstructor t k

theorem canRestore_iff :
    canRestore t k s ↔ Available t k ∧ t.allow Features.projections stringName ∧
      t.allow Features.eta stringName := by
  simp [canRestore,available_iff,and_assoc]

theorem canExpand_iff :
    canExpand t k s ↔ Available t k ∧ t.allow Features.projections stringName ∧
      t.allow Features.eta stringName ∧ Bytes.Access t k ∧ t.allow Features.eta `ByteArray := by
  simp [canExpand,canRestore_iff,compareConstructor,payload_iff,and_assoc]

/-- Comparison with an explicit constructor passing through both
record boundaries needs both eta permissions. -/
theorem expanded (seen : Observed t k Γ s e b) (declaration : Shape.Installed t shape)
    (project : t.allow Features.projections stringName) (eta : t.allow Features.eta stringName)
    (through : compareConstructor t k) {proof : Option Expr}
    (valid : Shape.ProofAt t Γ (expand k (utf8 s)) shape.condition proof proof) :
    J e (shape.wrap (expand k (utf8 s)) proof) typeOf :=
  declaration.compare project eta seen.typed (.trans seen.octets
    (seen.content.to_constructor through)) valid

/-- Exposing just the string major retains the byte representative
and the original proof. It needs no eta permission on the byte array. -/
theorem major (given : render t k s = some e)
    (permission : LiteralMajor.allowed t stringName d p i)
    {f : Expr} (head : J f f (.forallE typeOf T)) :
    ∃ actual : Shape, actual.Installed t ∧
      J (.app f e) (.app f (actual.wrap (expand k (utf8 s)) (actual.proofField e))) (T.inst e) := by
  obtain ⟨actual,installed,_⟩ := render_iff.mp given
  obtain ⟨_,_,project,eta,_⟩ := LiteralMajor.allowed_iff.mp permission
  exact ⟨actual,installed,.appDF head (installed.open_major project eta (typed given)
    (direct given project))⟩

/-- A closed source representation may occur more than once or under
additional binders in a comparison. The replacement is admissible in
both directions along typed demand paths. -/
theorem replacement (given : render t k s = some e) (installed : Shape.Installed t shape)
    (yes : canRestore t k s) (closed : EnvClosed t.visible t.equations)
    (path : DemandImage.Plan t 0 .safe Γ e typeOf x T) :
    J (DemandImage.fixed e (shape.wrap (expand k (utf8 s)) (shape.proofField e)) x) y T ↔ J x y T := by
  obtain ⟨_,project,eta⟩ := canRestore_iff.mp yes
  exact path.closed_equivalent closed (installed.open_major project eta (typed given)
    (direct given project))

/-- A one-field wrapper can be eliminated to its byte literal without
any comparison between the byte literal and a byte constructor. -/
theorem eliminate {c : Name} (declaration : Shape.Installed t ⟨c,none⟩)
    (input : J e e typeOf) (actual : J (field e) b bytes)
    (permission : LiteralMajor.allowed t stringName d p i)
    (rules : LiteralMajor.Folds t Γ d i c typeOf bytes)
    (closed : EnvClosed t.visible t.equations) :
    J (.app (LiteralMajor.forward d i typeOf bytes) e) b bytes := by
  obtain ⟨_,_,project,eta,_⟩ := LiteralMajor.allowed_iff.mp permission
  exact rules.reduce closed (.trans (.symm actual) actual)
    (declaration.open_major project eta input actual)

end Text
end Mettapedia.Languages.Lean.Spec.Revision
