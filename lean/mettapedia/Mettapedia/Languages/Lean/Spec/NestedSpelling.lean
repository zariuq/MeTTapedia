module

public import Mettapedia.Languages.Lean.Spec.SourceExpressions
public import Mettapedia.Languages.Lean.Spec.Versions.Quotient

/-!
# Spelling of nested parameters

The syntax of typed conversion omits information that participates
in allocation of nested families. A source reading keeps a second
view for this purpose. Both views use the same local indices and the
same level parameters.

The earlier comparison ignores names and binder kinds. Both comparisons
retain the non-dependence bit of a let and the presence of metadata.
At the object boundary metadata entries are ordered. An archive that
restores each wrapper with an empty map conveys only its presence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name BinderInfo MData DataValue Syntax)
open Lean4Lean (VLevel)

local instance : DecidableEq Name := fun _ _ => decidable_of_iff _ nameEqB_iff
local instance : DecidableEq _root_.Lean.Literal := fun _ _ => decidable_of_iff _ litEqB_iff
local instance : DecidableEq BinderInfo := by
  intro x y
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

/-- Syntax inside a metadata payload is compared without source
locations. An explicit node arity preserves the tree boundaries. -/
inductive Token where
  | missing
  | node (kind : Name) (arity : Nat)
  | atom (value : String)
  | ident (raw : String) (value : Name) (resolved : List (Name × Option (List String)))
  deriving DecidableEq

def resolved : Syntax.Preresolved → Name × Option (List String)
  | .namespace n => (n,none)
  | .decl n fields => (n,some fields)

def tokens : Syntax → List Token
  | .missing => [.missing]
  | .node _ kind args => .node kind args.size :: args.toList.flatMap tokens
  | .atom _ value => [.atom value]
  | .ident _ raw value earlier => [.ident raw.toString value (earlier.map resolved)]
decreasing_by
  rename_i x h
  have smaller := Array.sizeOf_lt_of_mem (as := args) (a := x) ⟨h⟩
  simp_wf
  omega

inductive Datum where
  | string (s : String)
  | boolean (b : Bool)
  | name (n : Name)
  | nat (n : Nat)
  | int (i : Int)
  | tree (content : List Token)
  deriving DecidableEq

def datum : DataValue → Datum
  | .ofString s => .string s
  | .ofBool b => .boolean b
  | .ofName n => .name n
  | .ofNat n => .nat n
  | .ofInt i => .int i
  | .ofSyntax s => .tree (tokens s)

inductive Medium
  | object
  | archive
  deriving DecidableEq

def entries : Medium → MData → List (Name × Datum)
  | .object, data => data.entries.map (fun p => (p.1,datum p.2))
  | .archive, _ => []

structure Profile where
  revision : Revision
  medium : Medium

def label (p : Profile) (n : Name) (b : BinderInfo) : Option (Name × BinderInfo) :=
  match p.revision with
  | .v436 => none
  | .v438 => some (n,b)

def letLabel (p : Profile) (n : Name) : Option Name :=
  match p.revision with
  | .v436 => none
  | .v438 => some n

/-- The extra labels live only here. No new conversion rule acts on them. -/
inductive Term where
  | bvar (i : Nat)
  | sort (u : VLevel)
  | const (n : Name) (ls : List VLevel)
  | lit (v : _root_.Lean.Literal)
  | app (f a : Term)
  | lam (binder : Option (Name × BinderInfo)) (A b : Term)
  | forallE (binder : Option (Name × BinderInfo)) (A b : Term)
  | letE (binder : Option Name) (nondep : Bool) (A v b : Term)
  | mdata (data : List (Name × Datum)) (e : Term)
  | proj (n : Name) (i : Nat) (e : Term)
  deriving DecidableEq

def Term.erase : Term → Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n ls => .const n ls
  | .lit v => .lit v
  | .app f a => .app f.erase a.erase
  | .lam _ A b => .lam A.erase b.erase
  | .forallE _ A b => .forallE A.erase b.erase
  | .letE _ _ A v b => .letE A.erase v.erase b.erase
  | .mdata _ e => e.erase
  | .proj n i e => .proj n i e.erase

variable (p : Profile) (us : List Name) in
def read : Nat → _root_.Lean.Expr → Option Term
  | k, .bvar i => if i < k then some (.bvar i) else none
  | _, .fvar _ | _, .mvar _ => none
  | _, .sort u => return .sort (← VLevel.ofLevel us u)
  | _, .const n ls => return .const n (← ls.mapM (VLevel.ofLevel us))
  | k, .app f a => return .app (← read k f) (← read k a)
  | k, .lam n A b bi => return .lam (label p n bi) (← read k A) (← read (k+1) b)
  | k, .forallE n A b bi => return .forallE (label p n bi) (← read k A) (← read (k+1) b)
  | k, .letE n A v b dep =>
    return .letE (letLabel p n) dep (← read k A) (← read k v) (← read (k+1) b)
  | _, .lit v => some (.lit v)
  | k, .mdata data e => return .mdata (entries p.medium data) (← read k e)
  | k, .proj n i e => return .proj n i (← read k e)

/-- Reading and then erasing agrees with the existing source reader,
including its refusal of loose indices, free variables and missing levels. -/
theorem read_erase (p : Profile) (us : List Name) (k : Nat) (e : _root_.Lean.Expr) :
    (read p us k e).map Term.erase = Source.read us k e := by
  induction e generalizing k with
  | bvar i => by_cases h : i < k <;> simp [read,Source.read,h,Term.erase]
  | fvar | mvar | lit => rfl
  | sort u => cases h : VLevel.ofLevel us u <;> simp [read,Source.read,h,Term.erase]
  | const n ls =>
    cases h : ls.mapM (VLevel.ofLevel us) <;> simp [read,Source.read,h,Term.erase]
  | proj n i e ih | mdata _ e ih =>
    rw [read,Source.read,← ih]
    cases read p us k e <;> rfl
  | app f a ihf iha =>
    rw [read,Source.read,← ihf,← iha]
    cases read p us k f <;> cases read p us k a <;> rfl
  | lam _ A b _ ihA ihb | forallE _ A b _ ihA ihb =>
    rw [read,Source.read,← ihA,← ihb]
    cases read p us k A <;> cases read p us (k+1) b <;> rfl
  | letE _ A v b _ ihA ihv ihb =>
    rw [read,Source.read,← ihA,← ihv,← ihb]
    cases read p us k A <;> cases read p us k v <;> cases read p us (k+1) b <;> rfl

theorem scope {p : Profile} {us : List Name} {k : Nat} {e : _root_.Lean.Expr} {t : Term}
    (ok : read p us k e = some t) : t.erase.ClosedN k ∧ t.erase.LevelWF us.length := by
  exact Source.in_scope (by rw [← read_erase p,ok]; rfl)

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
