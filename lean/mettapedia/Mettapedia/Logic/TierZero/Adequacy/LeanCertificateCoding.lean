module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclOwner
public import Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-!
# Effective search space for Lean Tier-0 certificates

An enumeration is needed only for a complete fallback when faster proposals
fail. The coding into patterns retains field depths, binder structure,
level lists and the full equations carried by rule names. Decoding an
arbitrary number confers no authority. The proof checker sees the original
terms and rule names and must accept the resulting certificate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration
open LeanHypotheticalSearch.Candidates (name readName name_roundtrip universeTerm universeAt level_roundtrip)

/-- Citations are terms. Only their `given` judgments can be used as hypotheses. -/
structure Certificate where
  cited : List Tm
  proof : List (RuleNameX × List Kid)
  root : Kid

namespace Certificate
namespace Coding

def head : Head → Pattern
  | .sym s => .fvar s
  | .str s => .apply s []
  | .num n => .bvar n
  | .fv n => .apply "fv" [.bvar n]
  | .expr => .apply "expr" [.fvar ""]
  | .bind => .apply "bind" [.fvar ""]

def readHead : Pattern → Head
  | .fvar s => .sym s
  | .apply s [] => .str s
  | .bvar n => .num n
  | .apply _ [.bvar n] => .fv n
  | .apply "expr" _ => .expr
  | _ => .bind

theorem read_head (h : Head) : readHead (head h) = h := by cases h <;> rfl

mutual
def term : Tm → Pattern
  | .idx n => .bvar n
  | .node h fs => .apply "node" [head h, fields fs]
def fields : Fields Head → Pattern
  | .nil => .apply "nil" []
  | .cons n t ts => .apply "cons" [.bvar n, term t, fields ts]
end

mutual
def readTerm : Pattern → Tm
  | .bvar n => .idx n
  | .apply _ [h,fs] => .node (readHead h) (readFields fs)
  | _ => .idx 0
def readFields : Pattern → Fields Head
  | .apply _ [.bvar n, t, ts] => .cons n (readTerm t) (readFields ts)
  | _ => .nil
end

mutual
theorem read_term : ∀ t : Tm, readTerm (term t) = t
  | .idx _ => rfl
  | .node h fs => by simp only [term, readTerm, read_head, read_fields fs]
theorem read_fields : ∀ fs : Fields Head, readFields (fields fs) = fs
  | .nil => rfl
  | .cons n t ts => by simp only [fields, readFields, read_term t, read_fields ts]
end

def expr : Expr → Pattern
  | .bvar i => .bvar i
  | .sort u => .apply "sort" [universeTerm u]
  | .const n us => .apply "const" [name n, .collection .vec (us.map universeTerm) none]
  | .app f a => .apply "app" [expr f, expr a]
  | .lam a b => .apply "lam" [expr a, .lambda none (expr b)]
  | .forallE a b => .apply "pi" [expr a, .lambda none (expr b)]
  | .letE a v b => .apply "let" [expr a, expr v, .lambda none (expr b)]
  | .lit (.natVal n) => .apply "nat" [.bvar n]
  | .lit (.strVal s) => .fvar s
  | .proj n i t => .apply "proj" [name n, .bvar i, expr t]

def readExpr : Pattern → Expr
  | .bvar i => .bvar i
  | .fvar s => .lit (.strVal s)
  | .apply "sort" [u] => .sort (universeAt u)
  | .apply "const" [n,.collection .vec us none] => .const (readName n) (us.map universeAt)
  | .apply "app" [f,a] => .app (readExpr f) (readExpr a)
  | .apply "lam" [a,.lambda _ b] => .lam (readExpr a) (readExpr b)
  | .apply "pi" [a,.lambda _ b] => .forallE (readExpr a) (readExpr b)
  | .apply "let" [a,v,.lambda _ b] => .letE (readExpr a) (readExpr v) (readExpr b)
  | .apply "nat" [.bvar n] => .lit (.natVal n)
  | .apply "proj" [n,.bvar i,t] => .proj (readName n) i (readExpr t)
  | _ => .bvar 0

theorem read_expr (e : Expr) : readExpr (expr e) = e := by
  induction e with
  | lit l => cases l <;> rfl
  | const n us =>
    have inv : universeAt ∘ universeTerm = id := funext level_roundtrip
    simp [expr, readExpr, name_roundtrip, List.map_map, inv]
  | _ => simp only [expr, readExpr, name_roundtrip, level_roundtrip, *]

def flag (b : Bool) : Pattern := .bvar (if b then 1 else 0)

def unflag : Pattern → Bool
  | .bvar 1 => true
  | _ => false

theorem read_flag (b : Bool) : unflag (flag b) = b := by cases b <;> rfl

def rule : RuleNameX → Pattern
  | .core s => .fvar s
  | .const n => .apply "const" [name n]
  | .delta n => .apply "delta" [name n]
  | .extra df => .apply "extra"
      [.bvar df.uvars, expr df.lhs, expr df.rhs, expr df.type, flag df.isUnsafe]
  | .natLit n => .bvar n
  | .strLit s => .apply s []
  | .proj n i g => .apply "proj" [name n, .bvar i, flag g]
  | .projAt n i g ts l => .apply "projAt"
      [name n, .bvar i, flag g, .collection .vec (ts.map expr) none, universeTerm l]
  | .projBeta n i => .apply "projBeta" [name n, .bvar i]
  | .structEta n => .apply "structEta" [name n]
  | .level l m => .apply "level" [universeTerm l, universeTerm m]
  | .levelZero l => .apply "levelZero" [universeTerm l]
  | .neverProp l => .apply "neverProp" [universeTerm l]

def readRule : Pattern → RuleNameX
  | .fvar s => .core s
  | .bvar n => .natLit n
  | .apply s [] => .strLit s
  | .apply "const" [n] => .const (readName n)
  | .apply "delta" [n] => .delta (readName n)
  | .apply "extra" [.bvar u,l,r,t,b] =>
    .extra ⟨u, readExpr l, readExpr r, readExpr t, unflag b⟩
  | .apply "proj" [n,.bvar i,g] => .proj (readName n) i (unflag g)
  | .apply "projAt" [n,.bvar i,g,.collection .vec ts none,l] =>
    .projAt (readName n) i (unflag g) (ts.map readExpr) (universeAt l)
  | .apply "projBeta" [n,.bvar i] => .projBeta (readName n) i
  | .apply "structEta" [n] => .structEta (readName n)
  | .apply "level" [l,m] => .level (universeAt l) (universeAt m)
  | .apply "levelZero" [l] => .levelZero (universeAt l)
  | .apply "neverProp" [l] => .neverProp (universeAt l)
  | _ => .core ""

theorem read_rule (r : RuleNameX) : readRule (rule r) = r := by
  have all : readExpr ∘ expr = id := funext read_expr
  cases r <;> simp only [rule, readRule, name_roundtrip, level_roundtrip, read_expr, read_flag,
    List.map_map, all, List.map_id]

def kid : Kid → Bool × ℕ
  | .hyp i => (false,i)
  | .node i => (true,i)

def readKid (p : Bool × ℕ) := if p.1 then Kid.node p.2 else Kid.hyp p.2

local instance : Encodable Kid :=
  Encodable.ofLeftInverse kid readKid (fun k => by cases k <;> rfl)
local instance : Encodable RuleNameX := Encodable.ofLeftInverse rule readRule read_rule
local instance : Encodable Tm := Encodable.ofLeftInverse term readTerm read_term

instance : Encodable Certificate :=
  Encodable.ofLeftInverse
    (fun c => (c.cited, c.proof, c.root)) (fun (ts, ns, k) => ⟨ts, ns, k⟩) (fun _ => rfl)

end Coding
end Certificate
end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner
