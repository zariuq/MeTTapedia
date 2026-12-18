module

public import Mettapedia.Validation.Lean.DerivationReplay
public import Mettapedia.Languages.MM0.LeanLogic.ProjDerive
public import Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.Invariants
public import Mettapedia.Languages.Lean.Spec.LiteralAdmission
public import Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
public import Mettapedia.Languages.MM0.Formats.MMB.FastVerify
public import Mettapedia.Validation.Lean.AsWritten
public import Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
import Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity

/-!
# Replay of equality graphs with structure projections

A projection supplies the argument that is projected, the formation of its
type at the type former's declared sort, and the evidence the constructor's
declared type needs when it is walked literally: a proof that a dependent
field is a proposition (when the structure may be one) and the field type's
sort. A projection of a constructor application supplies one typing per
constructor argument. All field positions and the substitutions at earlier
fields are determined here. The ordered premises also produce the derivation
used for MM0 export.

Literal steps (the compact vocabulary) are closed: a natural-number or string
literal's typing, its one-constructor expansion, and an operation of the kernel's
literal arithmetic on two literals, whose value the replay computes. Literal typing
and expansion need `Nat` to be the Prelude's inductive type with `Nat.zero : Nat` and
`Nat.succ : Nat → Nat` (and a declared `String` whose constructor form is typed);
an operation needs its defining equations to hold in the environment
(`LiteralAdmission.check`), so no constant is trusted by its name.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ProjectionReplay

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics (WalkTrace ArgTrace LitWalk)
open DerivationReplay (ReadGraph readGraph readGraphCache)

abbrev History := List ProjAdmittedEntry

/-- All claims use the strict projection guard and the safe fragment. -/
abbrev Equal (h : History) (u : Nat) (Γ : List Expr) :=
  TypedDefEq true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
    u .safe (Γ.map LocalDecl.cdecl)

/-- The three extra operations consume ordered, earlier proofs. A field
number never licenses a projection by itself. -/
inductive Step where
  | core (s : DerivationReplay.Step)
  | field (index structureTy receiver : Nat) (telescope : List Nat)
  | project (field value : Nat) (args : List Nat)
  | expand (element expansion : Nat)
  /-- `lit n ≡ lit n : Nat`. -/
  | natLit (n : Nat)
  /-- `lit s ≡ lit s : String`. -/
  | strLit (s : String)
  /-- `lit n ≡ Nat.zero` or `lit (k+1) ≡ Nat.succ (lit k)`, at `Nat`. -/
  | natExpand (n : Nat)
  /-- `lit s ≡ String.ofList [chars]`, at `String`. -/
  | strExpand (s : String)
  /-- `op (lit m) (lit n) ≡ v`, `v` computed here. A well-founded operation names the
  family node that licenses it. -/
  | natOp (op : String) (args : List Nat) (family : Option Nat)
  /-- A family of a well-founded operation or of a Boolean helper, proved from the
  role nodes named by its keys. -/
  | family (kind : String) (name : Option Lean.Name) (roles : List (String × Nat))

private structure Entry (h : History) (u : Nat) (Γ : List Expr) where
  left : Expr
  right : Expr
  type : Expr
  deriv : ProjDeriv
  valid : Equal h u Γ left right type

variable {h : History} {u : Nat} {Γ : List Expr}

private def Entry.expect (d : Entry h u Γ) (a b T : Expr) :
    Option (PLift (Equal h u Γ a b T)) :=
  if ok : d.left = a ∧ d.right = b ∧ d.type = T then
    some ⟨by rw [← ok.1, ← ok.2.1, ← ok.2.2]; exact d.valid⟩
  else none

/-- The Boolean function of a bitwise operation: `Nat.land`, `Nat.lor` and `Nat.xor` are
`Nat.bitwise` of these. -/
inductive BitOp where
  | land | lor | xor
  deriving DecidableEq

def BitOp.fn : BitOp → Bool → Bool → Bool
  | .land => and
  | .lor => or
  | .xor => bne

open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
open Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
open NatLitArith (natE zeroE succC succE litE app2 binTy)

/-- A family, by the operation constant or the helper terms it is about. -/
inductive FamKey where
  | add (c : Lean.Name) | pred (c : Lean.Name) | sub (c : Lean.Name) | mul (c : Lean.Name)
  | pow (c : Lean.Name) | shl (c : Lean.Name) | beq (c : Lean.Name) | ble (c : Lean.Name)
  | cond (e : Expr) | branch (R br : Expr) | eager (e : Expr)
  | div (c : Lean.Name) | mod (c : Lean.Name) | gcd (c : Lean.Name) | log2 (c : Lean.Name)
  | bitwise (c : Lean.Name) | land (c : Lean.Name) | lor (c : Lean.Name) | xor (c : Lean.Name)
  | shr (c : Lean.Name)
  deriving DecidableEq

/-- The family key of a bitwise operation's constant. -/
def BitOp.key : BitOp → Lean.Name → FamKey
  | .land => .land
  | .lor => .lor
  | .xor => .xor

/-- What a receipt needs of a verified family: the families its `mk*` rule cites, in the rule's
order; its auxiliary terms; its variant (`mod`: core 0, wrap 1; `eager`: identity 0,
equality 1); the typing of its constant or own term; and the derivations of the rule's
premises, in the rule's order. -/
structure FamilyCert where
  key : FamKey
  deps : List FamKey := []
  extra : List Expr := []
  variant : Nat := 0
  opTy : ProjDeriv
  roles : List ProjDeriv

/-- A verified family, with the terms it is about and its certificate data. -/
private inductive Fam (h : History) : Type where
  | branch (R br : Expr) (cert : FamilyCert)
      (ok : PLift (IsBoolBranchFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        natName `Bool `Bool.true `Bool.false R br))
  | cond (e : Expr) (cert : FamilyCert)
      (ok : PLift (IsBoolCondFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        natName `Bool `Bool.true `Bool.false e))
  | eager (e : Expr) (cert : FamilyCert)
      (ok : PLift (IsNatEagerFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) e))
  | div (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatDivFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | mod (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatModFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | gcd (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatGcdFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | log2 (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatLog2Family (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | bitwise (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatBitwiseFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        `Bool `Bool.true `Bool.false c))
  | bitop (op : BitOp) (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (∀ (U : Nat) (Γ : List LocalDecl) (m n : Nat),
        TypedDefEq true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h) U .safe Γ
          (app2 c (litE m) (litE n)) (litE (Nat.bitwise op.fn m n)) natE))
  | shr (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatShrFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | add (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatAddFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | pred (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatPredFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | sub (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatSubFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | mul (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatMulFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | pow (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatPowFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | shl (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatShlFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | beq (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatBeqFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        c `Bool `Bool.true `Bool.false))
  | ble (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatBleFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        c `Bool `Bool.true `Bool.false))

private def Fam.cert : Fam h → FamilyCert
  | .branch _ _ c _ | .cond _ c _ | .eager _ c _ | .div _ c _ | .mod _ c _ | .gcd _ c _
  | .log2 _ c _ | .bitwise _ c _ | .bitop _ _ c _ | .shr _ c _ | .add _ c _ | .pred _ c _
  | .sub _ c _ | .mul _ c _ | .pow _ c _ | .shl _ c _ | .beq _ c _ | .ble _ c _ => c

/-- A node is read at a context, or, if it is a family node, at no context. -/
private inductive Slot where
  | ctx (Γ : List Expr)
  | family
  deriving DecidableEq

private def Result (h : History) (u : Nat) : Slot → Type
  | .ctx Γ => Entry h u Γ
  | .family => Fam h

private abbrev Read (h : History) (u : Nat) := ReadGraph (Result h u)

private def equation (h : History) (u : Nat) (Γ : List Expr) (i j : Nat) (ls : List VLevel) :
    Option (Entry h u Γ) := do
  match he : h[i]? with
  | none => none
  | some entry =>
    match hj : entry.equations[j]? with
    | some df =>
      have mem : specEqsOfProjHistory h df :=
        List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? he,List.mem_of_getElem? hj⟩
      if ok : eqAllowed .safe df ∧ df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧
          df.type.LevelWF df.uvars ∧ (∀ l ∈ ls, l.WF u) ∧ ls.length = df.uvars then
        return ⟨df.lhs.instL ls,df.rhs.instL ls,df.type.instL ls,
          .equation df.uvars df.lhs df.rhs df.type ls,
          .extra mem ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2⟩
      else none
    | none =>
      guard (j == 0)
      let [ci] := entry.constInfos | none
      let some value := ci.deltaValue? | none
      match hd : Check.deltaJ (specEnvOfProjHistory h) u .safe ci.name ls with
      | none => none
      | some (r,T) =>
        return ⟨.const ci.name ls,r,T,
          .equation ci.uvars (.const ci.name (VLevel.params ci.uvars)) value ci.type ls,
          Check.deltaJ_sound hd⟩

private def coreStep (h : History) (u : Nat) (Γ : List Expr)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ)) (op : DerivationReplay.Step) :
    Read h u (Entry h u Γ) := do
  match op with
  | .var i =>
    match hv : localTy? (Γ.map LocalDecl.cdecl) i with
    | none => failure
    | some t => return ⟨.bvar i,.bvar i,t,.bvar i t,.bvar (localTy?_sound hv)⟩
  | .sortEq l m =>
    if ok : l.WF u ∧ m.WF u ∧ l ≈ m then
      return ⟨.sort l,.sort m,.sort (.succ l),.sortDF l m,.sortDF ok.1 ok.2.1 ok.2.2⟩
    else failure
  | .const c ls ms =>
    let some ci := (specEnvOfProjHistory h).lookup c | failure
    match hc : Check.constJ (specEnvOfProjHistory h) u .safe c ls ms with
    | none => failure
    | some T => return ⟨.const c ls,.const c ms,T,.constDF c ci.uvars ci.type ls ms,Check.constJ_sound hc⟩
  | .defeq i j ls =>
    let some r := equation h u Γ i j ls | failure
    return r
  | .symm i =>
    let a ← child Γ i
    return ⟨a.right,a.left,a.type,.symm a.left a.right a.type a.deriv,.symm a.valid⟩
  | .trans i j =>
    let a ← child Γ i
    let b ← child Γ j
    let some ⟨p⟩ := b.expect a.right b.right a.type | failure
    return ⟨a.left,b.right,a.type,.trans a.left a.right b.right a.type a.deriv b.deriv,.trans a.valid p⟩
  | .app i j =>
    let f ← child Γ i
    let .forallE A B := f.type | failure
    let some ⟨p⟩ := f.expect f.left f.right (.forallE A B) | failure
    let a ← child Γ j
    let some ⟨q⟩ := a.expect a.left a.right A | failure
    return ⟨.app f.left a.left,.app f.right a.right,B.inst a.left,
      .appDF f.left f.right a.left a.right A B f.deriv a.deriv,.appDF p q⟩
  | .lam i j =>
    let a ← child Γ i
    let .sort l := a.type | failure
    let some ⟨p⟩ := a.expect a.left a.right (.sort l) | failure
    let b ← child (a.left :: Γ) j
    return ⟨.lam a.left b.left,.lam a.right b.right,.forallE a.left b.type,
      .lamDF a.left a.right b.left b.right b.type l a.deriv b.deriv,.lamDF p b.valid⟩
  | .pi i j =>
    let a ← child Γ i
    let .sort l := a.type | failure
    let some ⟨p⟩ := a.expect a.left a.right (.sort l) | failure
    let b ← child (a.left :: Γ) j
    let .sort m := b.type | failure
    let some ⟨q⟩ := b.expect b.left b.right (.sort m) | failure
    return ⟨.forallE a.left b.left,.forallE a.right b.right,.sort (.imax l m),
      .forallEDF a.left a.right b.left b.right l m a.deriv b.deriv,.forallEDF p q⟩
  | .conv i j =>
    let a ← child Γ i
    let .sort l := a.type | failure
    let some ⟨p⟩ := a.expect a.left a.right (.sort l) | failure
    let b ← child Γ j
    let some ⟨q⟩ := b.expect b.left b.right a.left | failure
    return ⟨b.left,b.right,a.right,
      .defeqDF a.left a.right b.left b.right l a.deriv b.deriv,.defeqDF p q⟩
  | .beta i j =>
    let a ← child Γ j
    let some ⟨p⟩ := a.expect a.left a.left a.type | failure
    let b ← child (a.type :: Γ) i
    let some ⟨q⟩ := b.expect b.left b.left b.type | failure
    return ⟨.app (.lam a.type b.left) a.left,b.left.inst a.left,b.type.inst a.left,
      .beta a.type b.left a.left b.type b.deriv a.deriv,.beta q p⟩
  | .eta i =>
    let f ← child Γ i
    let .forallE A B := f.type | failure
    let some ⟨p⟩ := f.expect f.left f.left (.forallE A B) | failure
    return ⟨.lam A (.app f.left.lift (.bvar 0)),f.left,.forallE A B,.eta A B f.left f.deriv,.eta p⟩
  | .proofIrrel i j k =>
    let a ← child Γ i
    let some ⟨p⟩ := a.expect a.left a.left (.sort .zero) | failure
    let x ← child Γ j
    let y ← child Γ k
    let some ⟨q⟩ := x.expect x.left x.left a.left | failure
    let some ⟨r⟩ := y.expect y.left y.left a.left | failure
    return ⟨x.left,y.left,a.left,
      .proofIrrel a.left x.left y.left a.deriv x.deriv y.deriv,.proofIrrel p q r⟩

/-- A literal walk of a declared telescope over arguments: each type met is a
product. When the walk is guarded and a step's body depends on its bound
variable, the next proof shows that the step's domain is a proposition. -/
private structure Walk (h : History) (u : Nat) (Γ : List Expr)
    (guarded : Bool) (args : List Expr) (start : Expr) where
  stop : Expr
  props : List (Option ProjDeriv)
  rest : List (Entry h u Γ)
  trace : WalkTrace guarded (specEnvOfProjHistory h) (specEqsOfProjHistory h) u
    (Γ.map LocalDecl.cdecl) args start stop

private def walk (guarded : Bool) : (args : List Expr) → (t : Expr) → List (Entry h u Γ) →
    Option (Walk h u Γ guarded args t)
  | [], t, steps => some ⟨t,[],steps,WalkTrace.nil⟩
  | arg :: args, .forallE a b, steps => do
    let ⟨(extra,rest),checked⟩ ←
      (show Option { _out : Option ProjDeriv × List (Entry h u Γ) //
          guarded = true → b.hasLooseBVar 0 = true → Equal h u Γ a a (.sort .zero) } from do
        if need : guarded = true ∧ b.hasLooseBVar 0 = true then
          let e :: rest := steps | none
          let some ⟨q⟩ := e.expect a a (.sort .zero) | none
          return ⟨(some e.deriv,rest),fun _ _ => q⟩
        else
          return ⟨(none,steps),fun g dep => (need ⟨g,dep⟩).elim⟩)
    let w ← walk guarded args (b.inst arg) rest
    return ⟨w.stop,extra :: w.props,w.rest,WalkTrace.cons rfl checked w.trace⟩
  | _ :: _, _, _ => none

/-- A literal walk of a constructor's declared type over its arguments, each
argument typed at its step's domain by the next proof. -/
private structure ArgWalk (h : History) (u : Nat) (Γ : List Expr)
    (args : List Expr) (start : Expr) where
  stop : Expr
  derivs : List ProjDeriv
  trace : ArgTrace (specEnvOfProjHistory h) (specEqsOfProjHistory h) u
    (Γ.map LocalDecl.cdecl) args start stop

private def argWalk : (args : List Expr) → (t : Expr) → List (Entry h u Γ) →
    Option (ArgWalk h u Γ args t)
  | [], t, [] => some ⟨t,[],ArgTrace.nil⟩
  | arg :: args, .forallE a b, e :: rest => do
    let some ⟨q⟩ := e.expect arg arg a | none
    let w ← argWalk args (b.inst arg) rest
    return ⟨w.stop,e.deriv :: w.derivs,ArgTrace.cons rfl q w.trace⟩
  | _, _, _ => none

private def record (tn : Lean.Name) (r : Check.StructRec) : StructInfoRecord :=
  ⟨tn,r.ctorNm,r.indU,r.nP,r.nI,r.nF,r.ctorTy,r.lT,r.isRec⟩

private theorem field_valid {tn : Lean.Name} {r : Check.StructRec}
    {i : Nat} {ls : List VLevel} {ps indices : List Expr} {s t fieldType body : Expr}
    {fl : VLevel}
    (found : Check.structRec? (specEnvOfProjHistory h) tn = some r)
    (sorts : ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF u) ∧
      r.ctorTy.LevelWF r.ctorU)
    (sizes : i < r.nF ∧ ps.length = r.nP ∧ indices.length = r.nI)
    (typed : Equal h u Γ ((Expr.const tn ls).appN (ps ++ indices))
      ((Expr.const tn ls).appN (ps ++ indices)) (.sort (r.lT.inst ls)))
    (eq : Equal h u Γ s t ((Expr.const tn ls).appN (ps ++ indices)))
    (params : Walk h u Γ false ps (r.ctorTy.instL ls))
    (fields : Walk h u Γ (!levelNeverZero (r.lT.inst ls))
      ((List.range i).map fun j => .proj tn j s) params.stop)
    (stop : fields.stop = .forallE fieldType body)
    (field : Equal h u Γ fieldType fieldType (.sort fl))
    (allow : projFieldAllowed .strictNeverZero (r.lT.inst ls) fl) :
    Equal h u Γ (.proj tn i s) (.proj tn i t) fieldType := by
  obtain ⟨nN,names,isRefl,iu,cu,hi,hc,hΓT,hΔC⟩ := Check.structRec?_sound found
  obtain ⟨ty,domains,bodies,ht,hd,hb,h0,he,hpi,hinst,_,hg⟩ :=
    LitWalk.append params.trace fields.trace
  simp only [sizes.2.1,List.length_map,List.length_range] at ht hd hb he
  refine .projDF rfl hi hc hΓT hΔC sizes.1 sizes.2.1 sizes.2.2 sorts.1 sorts.2.1 sorts.2.2.1
    sorts.2.2.2 typed eq ht hd hb h0
    (fun k => hpi ⟨k.val,by simp [sizes.2.1,k.isLt]⟩)
    (fun k => hinst ⟨k.val,by simp [sizes.2.1,k.isLt]⟩) ?_ (he.trans (congrArg some stop))
    field allow
  intro k ge possibly dep
  have guard : (!levelNeverZero (r.lT.inst ls)) = true := by
    cases heq : levelNeverZero (r.lT.inst ls)
    · rfl
    · exact (possibly (isNeverZero_of_levelNeverZero heq)).elim
  exact hg ⟨k.val,by simp [sizes.2.1,k.isLt]⟩ (by simpa [sizes.2.1] using ge) guard dep

/-- A projection: the structure type's proof at the type former's declared
sort, the receiver's proof, then (in `steps`) the propositionality proofs of
the dependent fields in walk order, when the structure may be a proposition,
and the field type's sort. -/
private def projectField (i : Nat) (st s : Entry h u Γ)
    (steps : List (Entry h u Γ)) : Option (Entry h u Γ) := do
  let (.const tn ls,args) := Check.spine s.type [] | none
  match found : Check.structRec? (specEnvOfProjHistory h) tn with
  | none => none
  | some r =>
    let some ⟨typed⟩ := st.expect s.type s.type (.sort (r.lT.inst ls)) | none
    let ps := args.take r.nP
    let indices := args.drop r.nP
    if sizes : i < r.nF ∧ ps.length = r.nP ∧ indices.length = r.nI then
      if sorts : ls.length = r.indU ∧ ls.length = r.ctorU ∧
          (∀ l ∈ ls, l.WF u) ∧ r.ctorTy.LevelWF r.ctorU then
        if target : s.type = (Expr.const tn ls).appN (ps ++ indices) then
          let params ← walk false ps (r.ctorTy.instL ls) []
          let fields ← walk (!levelNeverZero (r.lT.inst ls))
            ((List.range i).map fun j => .proj tn j s.left) params.stop steps
          let [t] := fields.rest | none
          match stop : fields.stop with
          | .forallE a b =>
            let .sort fl := t.type | none
            let some ⟨field⟩ := t.expect a a (.sort fl) | none
            let ⟨proof,allow⟩ ←
              (show Option { _proof : ProjDeriv //
                  projFieldAllowed .strictNeverZero (r.lT.inst ls) fl } from do
                if yes : levelNeverZero (r.lT.inst ls) = true then
                  let nz ← buildNeverZero? (r.lT.inst ls)
                  return ⟨.projEq (record tn r) i ls ps indices s.left s.right fl a b
                    st.deriv s.deriv t.deriv nz,
                    .inl (isNeverZero_of_levelNeverZero yes)⟩
                else if prop : fl ≈ .zero then
                  return ⟨.projEqProp (record tn r) i ls ps indices s.left s.right fl a b
                    st.deriv s.deriv fields.props t.deriv,.inr prop⟩
                else none)
            return ⟨.proj tn i s.left,.proj tn i s.right,a,proof,
              field_valid found sorts sizes (target ▸ typed) (target ▸ s.valid)
                params fields stop field allow⟩
          | _ => none
        else none
      else none
    else none

/-- A projection of a constructor application: the projection's typing, the
field's typing, and one typing per constructor argument along the
constructor's declared type, walked literally. -/
private def projectCtor (p v : Entry h u Γ) (argProofs : List (Entry h u Γ)) :
    Option (Entry h u Γ) := do
  let .proj tn i s := p.left | none
  let (.const _ ls,args) := Check.spine s [] | none
  match found : Check.structRec? (specEnvOfProjHistory h) tn with
  | none => none
  | some r =>
    let lhs := Expr.proj tn i ((Expr.const r.ctorNm ls).appN args)
    let some ⟨de⟩ := p.expect lhs lhs p.type | none
    let some ⟨dv⟩ := v.expect v.left v.left p.type | none
    if ok : i < r.nF ∧ args.length = r.nP + r.nF ∧ args[r.nP + i]? = some v.left ∧
        ls.length = r.ctorU then
      let w ← argWalk args (r.ctorTy.instL ls) argProofs
      return ⟨lhs,v.left,p.type,.projBeta (record tn r) i ls (args.take r.nP) (args.drop r.nP)
        v.left p.type (w.derivs.take r.nP) (w.derivs.drop r.nP) p.deriv v.deriv, by
          obtain ⟨_,_,_,_,_,hi,hc,hΓT,hΔC⟩ := Check.structRec?_sound found
          obtain ⟨aTys,doms,bodies,hlen,hdl,hbl,h0,_,hlit,hnext,htyped⟩ := w.trace
          rw [ok.2.1] at hlen hdl hbl
          have fit (k : Fin (r.nP + r.nF)) : k.val < args.length := by
            rw [ok.2.1]; exact k.isLt
          exact .projBeta rfl hi hc hΓT hΔC ok.2.2.2 ok.1 ok.2.1 ok.2.2.1 hlen hdl hbl h0
            (fun k => hlit ⟨k.val,fit k⟩) (fun k => hnext ⟨k.val,fit k⟩)
            (fun k => htyped ⟨k.val,fit k⟩) de dv⟩
    else none

private def expandStruct (e a : Entry h u Γ) : Option (Entry h u Γ) := do
  let (.const tn ls,ps) := Check.spine e.type [] | none
  match found : Check.structRec? (specEnvOfProjHistory h) tn with
  | none => none
  | some r =>
    let T := (Expr.const tn ls).appN ps
    let rhs := Check.etaExpand tn r.ctorNm ls ps r.nF e.left
    let some ⟨de⟩ := e.expect e.left e.left T | none
    let some ⟨da⟩ := a.expect rhs rhs T | none
    if ok : r.nI = 0 ∧ r.isRec = false ∧ ps.length = r.nP ∧ ls.length = r.indU then
      return ⟨e.left,rhs,T,.structEta (record tn r) ls ps e.left e.deriv a.deriv, by
        obtain ⟨_,_,_,_,_,hi,hc,hΓT,hΔC⟩ := Check.structRec?_sound found
        rw [ok.1,ok.2.1] at hi
        rw [ok.1,Nat.add_zero] at hΓT
        exact .structEta rfl hi hc hΓT hΔC ok.2.2.2 ok.2.2.1 de da⟩
    else none

/-! ## Literals and the kernel's arithmetic on them -/

/-- The equations of the history, as the checker reads them. -/
private def equationList (h : History) : List Equation := h.flatMap ProjAdmittedEntry.equations

private theorem equationList_allowed (h : History) :
    ∀ df ∈ equationList h, specEqsOfProjHistory h df := fun _ hdf => hdf

/-- Fuel for the checker's runs on literal constructor forms and on an operation's
defining equations. -/
private def literalFuel (extra : Nat) : Nat := 256 + 4 * extra

/-- `Nat` is the Prelude's inductive type, with `Nat.zero : Nat` and
`Nat.succ : Nat → Nat` (read from the environment's records). -/
private def natSetting (h : History) (u : Nat) (Γ : List Expr) :
    Option (PLift ((specEnvOfProjHistory h).lookup natName = some natInductInfo ∧
      Equal h u Γ NatLitArith.zeroE NatLitArith.zeroE NatLitArith.natE ∧
      Equal h u Γ NatLitArith.succC NatLitArith.succC
        (.forallE NatLitArith.natE NatLitArith.natE))) :=
  match (specEnvOfProjHistory h).lookup natName with
  | none => none
  | some ci =>
    if hc : Check.ConstInfo.eqB ci natInductInfo = true then
      match hz : Check.constJ (specEnvOfProjHistory h) u .safe natZeroName [] [] with
      | none => none
      | some tz =>
        match hs : Check.constJ (specEnvOfProjHistory h) u .safe natSuccName [] [] with
        | none => none
        | some ts =>
          if ok : tz = NatLitArith.natE ∧ ts = .forallE NatLitArith.natE NatLitArith.natE then
            some ⟨⟨congrArg some (Check.ConstInfo.eqB_iff.mp hc),
              ok.1 ▸ Check.constJ_sound hz, ok.2 ▸ Check.constJ_sound hs⟩⟩
          else none
    else none

/-- A declared `String` usable in safe definitions, and the constructor form of `s`
typed at it (decided by the checker). -/
private def strSetting (h : History) (u : Nat) (Γ : List Expr) (s : String) :
    Option (PLift ((∃ ci, (specEnvOfProjHistory h).lookup stringName = some ci ∧
        constAllowed .safe ci) ∧
      Equal h u Γ (strLitToConstructor s) (strLitToConstructor s) (.const stringName []))) :=
  match (specEnvOfProjHistory h).lookup stringName with
  | none => none
  | some ci =>
    if hc : constAllowed .safe ci then
      if ok : Check.check true .strictNeverZero (specEnvOfProjHistory h) (equationList h) [] u
          .safe (literalFuel s.length) (Γ.map LocalDecl.cdecl) (strLitToConstructor s)
          (strLitToConstructor s) (.const stringName []) = true then
        some ⟨⟨⟨ci, rfl, hc⟩,
          Check.check_sound (arithL := []) (equationList_allowed h) (fun _ hop => nomatch hop) ok⟩⟩
      else none
    else none

/-- The kernel's operations on literals that the Prelude defines by structural recursion,
by their packet spelling. -/
private def natOpOf : String → Option NatLitArith.NatOp
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "pow" => some .pow
  | "shiftLeft" => some .shiftLeft
  | "beq" => some .beq
  | "ble" => some .ble
  | _ => none

/-- The export derivation of an operation's literal instance. -/
private def natOpDeriv : NatLitArith.NatOp → Nat → Nat → ProjDeriv
  | .add, m, n => .natAddEq `Nat.add m n
  | .sub, m, n => .natSubEq `Nat.sub m n
  | .mul, m, n => .natMulEq `Nat.mul m n
  | .pow, m, n => .natPowEq `Nat.pow m n
  | .shiftLeft, m, n => .natShlEq `Nat.shiftLeft m n
  | .beq, m, n => .natBeqEq `Nat.beq `Bool `Bool.true `Bool.false m n
  | .ble, m, n => .natBleEq `Nat.ble `Bool `Bool.true `Bool.false m n

private def literalStep (h : History) (u : Nat) (Γ : List Expr)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    Step → Option (Entry h u Γ)
  | .natLit n => do
    let ⟨⟨hnat, hz, hs⟩⟩ ← natSetting h u Γ
    return ⟨.lit (.natVal n), .lit (.natVal n), NatLitArith.natE, .natLitRefl n,
      NatLitArith.lit_refl rfl hnat hz hs n⟩
  | .natExpand n => do
    let ⟨⟨hnat, hz, hs⟩⟩ ← natSetting h u Γ
    return ⟨.lit (.natVal n), natLitToConstructor n, NatLitArith.natE,
      (match n with | 0 => .natLitZero | k + 1 => .natLitSucc k),
      NatLitArith.lit_ctor rfl hnat hz hs n⟩
  | .strLit str => do
    let ⟨⟨declared, ctor⟩⟩ ← strSetting h u Γ str
    have e := TypedDefEq.strLitDF rfl declared ctor
    return ⟨.lit (.strVal str), .lit (.strVal str), .const stringName [], .strLitRefl str,
      .trans e (.symm e)⟩
  | .strExpand str => do
    let ⟨⟨declared, ctor⟩⟩ ← strSetting h u Γ str
    return ⟨.lit (.strVal str), strLitToConstructor str, .const stringName [],
      .strLitExpand str, TypedDefEq.strLitDF rfl declared ctor⟩
  | .natOp name args none => do
    let some op := natOpOf name | none
    let [m, n] := args | none
    if yes : LiteralAdmission.check (specEnvOfProjHistory h) (equationList h)
        (literalFuel 0) op = true then
      have valid := LiteralAdmission.checked closed (equationList_allowed h) yes
      return ⟨NatLitArith.app2 op.name (NatLitArith.litE m) (NatLitArith.litE n), op.eval m n,
        .const op.ty [], natOpDeriv op m n,
        LiteralAdmission.reuse valid u .safe (Γ.map LocalDecl.cdecl) m n⟩
    else none
  | _ => none

/-! ## Families of the well-founded operations

A family node proves one family theorem of `CompactNatOpsSemantics` from role nodes: the
literal family of an operation constant, or a Boolean helper the operations share. Each role
node is an ordinary derivation, read at the context the theorem's hypothesis fixes and
compared with that hypothesis exactly. The readers below are generated from the theorems'
own hypothesis text. Nothing is searched and no constant is trusted by its name: the
Prelude's `Nat` and the structural operations `Nat.add`, `Nat.sub`, `Nat.ble` and `Nat.beq`
are checked by their defining equations, as for the structural literal steps. -/

/-- Universe parameters, read at zero: a family does not depend on the declaration's. -/
private def zeros (u : Nat) : List VLevel := List.replicate u .zero

private theorem zeros_wf (u : Nat) : ∀ l ∈ zeros u, l.WF 0 := by
  intro l hl
  rw [zeros, List.mem_replicate] at hl
  rw [hl.2]
  trivial

private theorem cdecl_instL (us : List VLevel) (Δ : List Expr) :
    (Δ.map LocalDecl.cdecl).map (LocalDecl.instL us) =
      (Δ.map (Expr.instL us)).map LocalDecl.cdecl := by
  simp [List.map_map, Function.comp_def, LocalDecl.instL]

/-- The node a role names. -/
private def key (roles : List (String × Nat)) (k : String) : Read h u Nat :=
  match roles.lookup k with
  | some i => pure i
  | none => failure

/-- A role node read at `Δ`. Its judgment must not mention the declaration's universe
parameters; it is then a judgment at universe zero. -/
private def readRole (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (roles : List (String × Nat)) (k : String) (Δ : List Expr) :
    Read h u ((e : Entry h u Δ) ×' TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      (Δ.map LocalDecl.cdecl) e.left e.right e.type) := do
  let e ← child Δ (← key roles k)
  if ok : Δ.map (Expr.instL (zeros u)) = Δ ∧ e.left.instL (zeros u) = e.left ∧
      e.right.instL (zeros u) = e.right ∧ e.type.instL (zeros u) = e.type then
    return ⟨e, by
      have k := TypedDefEq.instL_strict (U' := 0) (zeros_wf u) e.valid
      rw [cdecl_instL, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2] at k
      exact k⟩
  else failure

/-- A typing role at the empty context: the auxiliary term it names, typed at `T`, with the
role node's derivation. -/
private structure TypingRole (h : History) (T : Expr) where
  term : Expr
  deriv : ProjDeriv
  ok : TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h) [] term term T

/-- An equation role, `Δ ⊢ a ≡ b : T`, with the role node's derivation. -/
private structure EquationRole (h : History) (Δ : List Expr) (a b T : Expr) where
  deriv : ProjDeriv
  ok : TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h) (Δ.map LocalDecl.cdecl) a b T

private def readTyping (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (roles : List (String × Nat)) (k : String) (T : Expr) : Read h u (TypingRole h T) := do
  let ⟨e, d⟩ ← readRole child roles k []
  if ok : e.right = e.left ∧ e.type = T then
    return ⟨e.left, e.deriv, by rw [ok.1, ok.2] at d; exact d⟩
  else failure

private def readEquation (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (roles : List (String × Nat)) (k : String) (Δ : List Expr) (a b T : Expr) :
    Read h u (EquationRole h Δ a b T) := do
  let ⟨e, d⟩ ← readRole child roles k Δ
  if ok : e.left = a ∧ e.right = b ∧ e.type = T then
    return ⟨e.deriv, by rw [ok.1, ok.2.1, ok.2.2] at d; exact d⟩
  else failure

/-- A constant's declared type at universe zero, decided by the checker. -/
private def constTyped (h : History) (c : Lean.Name) (T : Expr) :
    Option (PLift (TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h) []
      (.const c []) (.const c []) T)) :=
  match hc : Check.constJ (specEnvOfProjHistory h) 0 .safe c [] [] with
  | some A => if hA : A = T then some ⟨hA ▸ Check.constJ_sound hc⟩ else none
  | none => none

/-- The derivation a certificate records for a constant's typing. -/
private def constDeriv (c : Lean.Name) (T : Expr) : ProjDeriv := .constDF c 0 T [] []

/-- A structural operation whose defining equations hold, as for its literal step. -/
private def structural (h : History)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (op : NatLitArith.NatOp) :
    Option (PLift (LiteralAdmission.Valid (specEnvOfProjHistory h) (specEqsOfProjHistory h) op)) :=
  if yes : LiteralAdmission.check (specEnvOfProjHistory h) (equationList h)
      (literalFuel 0) op = true then
    some ⟨LiteralAdmission.checked closed (equationList_allowed h) yes⟩
  else none

private def addFamily (h : History)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    Option (PLift (IsNatAddFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) `Nat.add)) := do
  let ⟨valid⟩ ← structural h closed .add
  let ⟨ty⟩ ← constTyped h `Nat.add (binTy natE)
  return ⟨⟨ty, fun U Γ m n => LiteralAdmission.reuse valid U .safe Γ m n⟩⟩

private def subFamily (h : History)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    Option (PLift (IsNatSubFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) `Nat.sub)) := do
  let ⟨valid⟩ ← structural h closed .sub
  let ⟨ty⟩ ← constTyped h `Nat.sub (binTy natE)
  return ⟨⟨ty, fun U Γ m n => LiteralAdmission.reuse valid U .safe Γ m n⟩⟩

private def mulFamily (h : History)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    Option (PLift (IsNatMulFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) `Nat.mul)) := do
  let ⟨valid⟩ ← structural h closed .mul
  let ⟨ty⟩ ← constTyped h `Nat.mul (binTy natE)
  return ⟨⟨ty, fun U Γ m n => LiteralAdmission.reuse valid U .safe Γ m n⟩⟩

private def bleFamily (h : History)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    Option (PLift (IsNatBleFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      `Nat.ble `Bool `Bool.true `Bool.false)) := do
  let ⟨valid⟩ ← structural h closed .ble
  let ⟨ty⟩ ← constTyped h `Nat.ble (binTy (.const `Bool []))
  return ⟨⟨ty, fun U Γ m n => LiteralAdmission.reuse valid U .safe Γ m n⟩⟩

private def beqFamily (h : History)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    Option (PLift (IsNatBeqFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      `Nat.beq `Bool `Bool.true `Bool.false)) := do
  let ⟨valid⟩ ← structural h closed .beq
  let ⟨ty⟩ ← constTyped h `Nat.beq (binTy (.const `Bool []))
  return ⟨⟨ty, fun U Γ m n => LiteralAdmission.reuse valid U .safe Γ m n⟩⟩

/-- A structural family a well-founded one depends on: the family node under its key when
present, otherwise the replay's own check of the Prelude operation. -/
private structure Dep (P : Lean.Name → Prop) where
  name : Lean.Name
  key : FamKey
  ok : P name

private def addDep (h : History) (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep (IsNatAddFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h))) := do
  match roles.lookup "add" with
  | some i => let .add c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .add c, ok⟩
  | none => let some ⟨ok⟩ := addFamily h closed | failure
            return ⟨`Nat.add, .add `Nat.add, ok⟩

private def subDep (h : History) (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep (IsNatSubFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h))) := do
  match roles.lookup "sub" with
  | some i => let .sub c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .sub c, ok⟩
  | none => let some ⟨ok⟩ := subFamily h closed | failure
            return ⟨`Nat.sub, .sub `Nat.sub, ok⟩

private def mulDep (h : History) (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep (IsNatMulFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h))) := do
  match roles.lookup "mul" with
  | some i => let .mul c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .mul c, ok⟩
  | none => let some ⟨ok⟩ := mulFamily h closed | failure
            return ⟨`Nat.mul, .mul `Nat.mul, ok⟩

private def bleDep (h : History) (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep fun c => IsNatBleFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      c `Bool `Bool.true `Bool.false) := do
  match roles.lookup "ble" with
  | some i => let .ble c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .ble c, ok⟩
  | none => let some ⟨ok⟩ := bleFamily h closed | failure
            return ⟨`Nat.ble, .ble `Nat.ble, ok⟩

private def beqDep (h : History) (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep fun c => IsNatBeqFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      c `Bool `Bool.true `Bool.false) := do
  match roles.lookup "beq" with
  | some i => let .beq c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .beq c, ok⟩
  | none => let some ⟨ok⟩ := beqFamily h closed | failure
            return ⟨`Nat.beq, .beq `Nat.beq, ok⟩

/-- The typings of `Bool.true` and `Bool.false` a helper certificate records. -/
private def boolTypings : ProjDeriv × ProjDeriv :=
  (constDeriv `Bool.true (.const `Bool []), constDeriv `Bool.false (.const `Bool []))

/-- `branch`: `mkBoolBranch_family`. -/
private def readBranch (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let some ⟨hT⟩ := constTyped h `Bool.true (.const `Bool []) | failure
  let some ⟨hF⟩ := constTyped h `Bool.false (.const `Bool []) | failure
  let (dT, dF) := boolTypings
  let ⟨R, d_hRTy, hRTy⟩ ← readTyping child roles "R"
      ((.forallE (.const `Bool []) (.forallE (.sort .zero) (.sort .zero))))
  let ⟨br, d_hbrTy, hbrTy⟩ ← readTyping child roles "br"
      ((.forallE (.sort .zero) (.forallE (.const `Bool []) (.forallE (.app (.app R (.bvar 0)) (.bvar 1)) (.forallE (.forallE (.app (.app R (.const `Bool.true [])) (.bvar 2)) (.const natName [])) (.forallE (.forallE (.app (.app R (.const `Bool.false [])) (.bvar 3)) (.const natName [])) (.const natName [])))))))
  let ⟨d_hTrue, hTrue⟩ ← readEquation child roles "true"
      [(.forallE (.app (.app R (.const `Bool.false [])) (.bvar 2)) (.const natName [])), (.forallE (.app (.app R (.const `Bool.true [])) (.bvar 1)) (.const natName [])), (.app (.app R (.const `Bool.true [])) (.bvar 0)), (.sort .zero)]
      ((.app (.app (.app (.app (.app br (.bvar 3)) (.const `Bool.true [])) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.bvar 1) (.bvar 2)))
      ((.const natName []))
  let ⟨d_hFalse, hFalse⟩ ← readEquation child roles "false"
      [(.forallE (.app (.app R (.const `Bool.false [])) (.bvar 2)) (.const natName [])), (.forallE (.app (.app R (.const `Bool.true [])) (.bvar 1)) (.const natName [])), (.app (.app R (.const `Bool.false [])) (.bvar 0)), (.sort .zero)]
      ((.app (.app (.app (.app (.app br (.bvar 3)) (.const `Bool.false [])) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.bvar 0) (.bvar 2)))
      ((.const natName []))
  return .branch R br { key := .branch R br, extra := [R, br], opTy := d_hbrTy, roles := [dT, dF, d_hRTy, d_hTrue, d_hFalse] } ⟨mkBoolBranch_family closed hT hF hRTy hbrTy hTrue hFalse⟩

/-- `cond`: `mkBoolCond_family`. -/
private def readCond (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let some ⟨hT⟩ := constTyped h `Bool.true (.const `Bool []) | failure
  let some ⟨hF⟩ := constTyped h `Bool.false (.const `Bool []) | failure
  let (dT, dF) := boolTypings
  let ⟨condE, d_hc, hc⟩ ← readTyping child roles "cond"
      ((.forallE (.const `Bool []) (.forallE (.const natName []) (.forallE (.const natName []) (.const natName [])))))
  let ⟨d_hTrue, hTrue⟩ ← readEquation child roles "true"
      [(.const natName []), (.const natName [])]
      ((.app (.app (.app condE (.const `Bool.true [])) (.bvar 1)) (.bvar 0)))
      ((.bvar 1))
      ((.const natName []))
  let ⟨d_hFalse, hFalse⟩ ← readEquation child roles "false"
      [(.const natName []), (.const natName [])]
      ((.app (.app (.app condE (.const `Bool.false [])) (.bvar 1)) (.bvar 0)))
      ((.bvar 0))
      ((.const natName []))
  return .cond condE { key := .cond condE, extra := [condE], opTy := d_hc, roles := [dT, dF, d_hTrue, d_hFalse] } ⟨mkBoolCond_family closed hT hF hc hTrue hFalse⟩

/-- `eagerId`: `mkNatEagerId_family`. -/
private def readEagerId (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let ⟨eagerE, d_heTy, heTy⟩ ← readTyping child roles "eager"
      ((.forallE natE natE))
  let ⟨d_heEq, heEq⟩ ← readEquation child roles "eq"
      [natE]
      ((.app eagerE (.bvar 0)))
      ((.bvar 0))
      (natE)
  return .eager eagerE { key := .eager eagerE, extra := [eagerE], variant := 0, opTy := d_heTy, roles := [d_heEq] } ⟨mkNatEagerId_family closed heTy heEq⟩

/-- `eagerBeq`: `mkNatEagerBeq_family`. -/
private def readEagerBeq (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let ⟨beqN, kBeq, hbeq⟩ ← beqDep h closed famChild roles
  let .cond condE _ ⟨hcond⟩ ← famChild (← key roles "cond") | failure
  let ⟨eagerE, d_heTy, heTy⟩ ← readTyping child roles "eager"
      ((.forallE natE natE))
  let ⟨d_heEq, heEq⟩ ← readEquation child roles "eq"
      [natE]
      ((.app eagerE (.bvar 0)))
      ((.app (.app (.app condE (app2 beqN (.bvar 0) (.bvar 0))) (.bvar 0)) (.bvar 0)))
      (natE)
  return .eager eagerE { key := .eager eagerE, deps := [kBeq, .cond condE], extra := [eagerE], variant := 1, opTy := d_heTy, roles := [d_heEq] } ⟨mkNatEagerBeq_family closed hbeq hcond heTy heEq⟩

/-- `div`: `mkNatDiv_family`. -/
private def readDiv (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep h closed famChild roles
  let ⟨subN, kSub, hsub⟩ ← subDep h closed famChild roles
  let ⟨bleN, kBle, hble⟩ ← bleDep h closed famChild roles
  let some ⟨hdiv⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨leP, d_hleP, hleP⟩ ← readTyping child roles "leP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decLtR, d_hdecLtR, hdecLtR⟩ ← readTyping child roles "decLtR"
      ((.forallE natE (.app (.app R (app2 bleN (succE zeroE) (.bvar 0))) (.app (.app ltP zeroE) (.bvar 0)))))
  let ⟨decLeR, d_hdecLeR, hdecLeR⟩ ← readTyping child roles "decLeR"
      ((.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.app (.app ltP (.bvar 0)) (succE (.bvar 0)))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (succE (.bvar 1))) (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.app (.app ltP (app2 subN (.bvar 2) (.bvar 5))) (.bvar 3)))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (.bvar 0))) (app2 bleN (succE zeroE) (.bvar 0))) (.app decLtR (.bvar 0))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.app (.app (.app (.app (.app go (.bvar 1)) (.bvar 0)) (succE (.bvar 2))) (.bvar 2)) (.app ltSucc (.bvar 2))))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app ltP zeroE) (.bvar 0))) zeroE)))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 0)) (succE (.bvar 1))), natE, natE, (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))), natE]
      ((.app (.app (.app (.app (.app go (.bvar 4)) (.bvar 3)) (succE (.bvar 2))) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app leP (.bvar 4)) (.bvar 1))) (app2 bleN (.bvar 4) (.bvar 1))) (.app (.app decLeR (.bvar 4)) (.bvar 1))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (app2 addN (.app (.app (.app (.app (.app go (.bvar 5)) (.bvar 4)) (.bvar 3)) (app2 subN (.bvar 2) (.bvar 5))) (.app (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))) (succE zeroE)))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app leP (.bvar 4)) (.bvar 1))) zeroE)))
      (natE)
  return .div c { key := .div c, deps := [kAdd, kSub, kBle, .branch R br], extra := [R, br, ltP, leP, decLtR, decLeR, ltSucc, fuelStep, go], opTy := dOp, roles := [d_hltP, d_hleP, d_hdecLtR, d_hdecLeR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatDiv_family hnat closed hz hs hadd hsub hble hbr hltP hleP hdecLtR hdecLeR hltSucc hfuelStep hgo hdiv hTop hStep⟩

/-- `modCore`: `mkNatModCore_family`. -/
private def readModCore (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨subN, kSub, hsub⟩ ← subDep h closed famChild roles
  let ⟨bleN, kBle, hble⟩ ← bleDep h closed famChild roles
  let some ⟨hmod⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨leP, d_hleP, hleP⟩ ← readTyping child roles "leP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decLtR, d_hdecLtR, hdecLtR⟩ ← readTyping child roles "decLtR"
      ((.forallE natE (.app (.app R (app2 bleN (succE zeroE) (.bvar 0))) (.app (.app ltP zeroE) (.bvar 0)))))
  let ⟨decLeR, d_hdecLeR, hdecLeR⟩ ← readTyping child roles "decLeR"
      ((.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.app (.app ltP (.bvar 0)) (succE (.bvar 0)))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (succE (.bvar 1))) (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.app (.app ltP (app2 subN (.bvar 2) (.bvar 5))) (.bvar 3)))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (.bvar 0))) (app2 bleN (succE zeroE) (.bvar 0))) (.app decLtR (.bvar 0))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.app (.app (.app (.app (.app go (.bvar 1)) (.bvar 0)) (succE (.bvar 2))) (.bvar 2)) (.app ltSucc (.bvar 2))))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app ltP zeroE) (.bvar 0))) (.bvar 2))))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 0)) (succE (.bvar 1))), natE, natE, (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))), natE]
      ((.app (.app (.app (.app (.app go (.bvar 4)) (.bvar 3)) (succE (.bvar 2))) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app leP (.bvar 4)) (.bvar 1))) (app2 bleN (.bvar 4) (.bvar 1))) (.app (.app decLeR (.bvar 4)) (.bvar 1))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.app (.app (.app (.app (.app go (.bvar 5)) (.bvar 4)) (.bvar 3)) (app2 subN (.bvar 2) (.bvar 5))) (.app (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.bvar 2))))
      (natE)
  return .mod c { key := .mod c, deps := [kSub, kBle, .branch R br], extra := [R, br, ltP, leP, decLtR, decLeR, ltSucc, fuelStep, go], variant := 0, opTy := dOp, roles := [d_hltP, d_hleP, d_hdecLtR, d_hdecLeR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatModCore_family hnat closed hz hs hsub hble hbr hltP hleP hdecLtR hdecLeR hltSucc hfuelStep hgo hmod hTop hStep⟩

/-- `modWrap`: `mkNatModWrap_family`. -/
private def readModWrap (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨bleN, kBle, hble⟩ ← bleDep h closed famChild roles
  let some ⟨hmod⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let .mod coreC _ ⟨hcore⟩ ← famChild (← key roles "core") | failure
  let ⟨leP, d_hleP, hleP⟩ ← readTyping child roles "leP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decLeR, d_hdecLeR, hdecLeR⟩ ← readTyping child roles "decLeR"
      ((.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c zeroE (.bvar 0)))
      (zeroE)
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (succE (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app leP (.bvar 0)) (succE (.bvar 1)))) (app2 bleN (.bvar 0) (succE (.bvar 1)))) (.app (.app decLeR (.bvar 0)) (succE (.bvar 1)))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 0)) (succE (.bvar 1)))) (app2 coreC (succE (.bvar 2)) (.bvar 1)))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app leP (.bvar 0)) (succE (.bvar 1)))) (succE (.bvar 2)))))
      (natE)
  return .mod c { key := .mod c, deps := [kBle, .branch R br, .mod coreC], extra := [R, br, leP, decLeR], variant := 1, opTy := dOp, roles := [d_hleP, d_hdecLeR, d_h0, d_hS] } ⟨mkNatModWrap_family hnat closed hz hs hble hbr hcore hleP hdecLeR hmod h0 hS⟩

/-- `gcd`: `mkNatGcd_family`. -/
private def readGcd (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep h closed famChild roles
  let ⟨beqN, kBeq, hbeq⟩ ← beqDep h closed famChild roles
  let some ⟨hgcd⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .mod modC _ ⟨hmod⟩ ← famChild (← key roles "mod") | failure
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let .eager eagerE _ ⟨heager⟩ ← famChild (← key roles "eager") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨eqP, d_heqP, heqP⟩ ← readTyping child roles "eqP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decEqR, d_hdecEqR, hdecEqR⟩ ← readTyping child roles "decEqR"
      ((.forallE natE (.app (.app R (app2 beqN (.bvar 0) zeroE)) (.app (.app eqP (.bvar 0)) zeroE))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.forallE natE (.app (.app ltP (.bvar 1)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (succE (.bvar 2))) (.forallE (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app ltP (app2 modC (.bvar 2) (.bvar 3))) (.bvar 4))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE)))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.app go (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))) (.bvar 1)) (.bvar 0)) (.app (.app ltSucc (.bvar 1)) (.bvar 0))))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 1)) (succE (.bvar 2))), natE, natE, natE]
      ((.app (.app (.app (.app go (succE (.bvar 3))) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE)) (app2 beqN (.bvar 2) zeroE)) (.app decEqR (.bvar 2))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app eqP (.bvar 2)) zeroE)) (.bvar 2))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app (.app go (.bvar 4)) (app2 modC (.bvar 2) (.bvar 3))) (.bvar 3)) (.app (.app (.app (.app (.app fuelStep (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))
      (natE)
  return .gcd c { key := .gcd c, deps := [kAdd, .mod modC, kBeq, .branch R br, .eager eagerE], extra := [R, br, eagerE, ltP, eqP, decEqR, ltSucc, fuelStep, go], opTy := dOp, roles := [d_hltP, d_heqP, d_hdecEqR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatGcd_family hnat closed hz hs hadd hmod hbeq hbr heager hltP heqP hdecEqR hltSucc hfuelStep hgo hgcd hTop hStep⟩

/-- `log2`: `mkNatLog2_family`. -/
private def readLog2 (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨bleN, kBle, hble⟩ ← bleDep h closed famChild roles
  let some ⟨hlog2⟩ := constTyped h c (.forallE natE natE) | failure
  let dOp := constDeriv c (.forallE natE natE)
  let .div divC _ ⟨hdiv⟩ ← famChild (← key roles "div") | failure
  let .cond condE _ ⟨hcond⟩ ← famChild (← key roles "cond") | failure
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((binTy natE))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE]
      ((.app (.const c []) (.bvar 0)))
      ((.app (.app go (.bvar 0)) (.bvar 0)))
      (natE)
  let ⟨d_hBase, hBase⟩ ← readEquation child roles "base"
      [natE]
      ((.app (.app go zeroE) (.bvar 0)))
      (zeroE)
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [natE, natE]
      ((.app (.app go (succE (.bvar 1))) (.bvar 0)))
      ((.app (.app (.app condE (app2 bleN (succE (succE zeroE)) (.bvar 0))) (succE (.app (.app go (.bvar 1)) (app2 divC (.bvar 0) (succE (succE zeroE)))))) zeroE))
      (natE)
  return .log2 c { key := .log2 c, deps := [.div divC, kBle, .cond condE], extra := [condE, go], opTy := dOp, roles := [d_hgo, d_hTop, d_hBase, d_hStep] } ⟨mkNatLog2_family hnat closed hz hs hdiv hble hcond hgo hlog2 hTop hBase hStep⟩

/-- `bitwise`: `mkNatBitwise_family`. -/
private def readBitwise (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep h closed famChild roles
  let ⟨beqN, kBeq, hbeq⟩ ← beqDep h closed famChild roles
  let some bwTy := Check.constJ (specEnvOfProjHistory h) 0 .safe c [] [] | failure
  let dOp := constDeriv c bwTy
  let .div divC _ ⟨hdiv⟩ ← famChild (← key roles "div") | failure
  let .mod modC _ ⟨hmod⟩ ← famChild (← key roles "mod") | failure
  let .cond condE _ ⟨hcond⟩ ← famChild (← key roles "cond") | failure
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let .eager eagerE _ ⟨heager⟩ ← famChild (← key roles "eager") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨eqP, d_heqP, heqP⟩ ← readTyping child roles "eqP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decEqR, d_hdecEqR, hdecEqR⟩ ← readTyping child roles "decEqR"
      ((.forallE natE (.app (.app R (app2 beqN (.bvar 0) zeroE)) (.app (.app eqP (.bvar 0)) zeroE))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.forallE natE (.app (.app ltP (.bvar 1)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (succE (.bvar 2))) (.forallE (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app ltP (app2 divC (.bvar 3) (succE (succE zeroE)))) (.bvar 4))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE (.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool []))) (.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE))))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE, (.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool [])))]
      ((.app (.app (.app (.const c []) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app go (.bvar 2)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))) (.bvar 1)) (.bvar 0)) (.app (.app ltSucc (.bvar 1)) (.bvar 0))))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 1)) (succE (.bvar 2))), natE, natE, natE, (.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool [])))]
      ((.app (.app (.app (.app (.app go (.bvar 4)) (succE (.bvar 3))) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE)) (app2 beqN (.bvar 2) zeroE)) (.app decEqR (.bvar 2))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app condE (.app (.app (.bvar 5) (.const `Bool.false [])) (.const `Bool.true []))) (.bvar 2)) zeroE))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE)) (app2 beqN (.bvar 2) zeroE)) (.app decEqR (.bvar 2))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app condE (.app (.app (.bvar 6) (.const `Bool.true [])) (.const `Bool.false []))) (.bvar 4)) zeroE))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app condE (.app (.app (.bvar 6) (app2 beqN (app2 modC (.bvar 4) (succE (succE zeroE))) (succE zeroE))) (app2 beqN (app2 modC (.bvar 3) (succE (succE zeroE))) (succE zeroE)))) (app2 addN (app2 addN (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))) (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))) (succE zeroE))) (app2 addN (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))) (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))))))))))
      (natE)
  return .bitwise c { key := .bitwise c, deps := [kAdd, .div divC, .mod modC, kBeq, .cond condE, .branch R br, .eager eagerE], extra := [R, br, condE, eagerE, ltP, eqP, decEqR, ltSucc, fuelStep, go], opTy := dOp, roles := [d_hltP, d_heqP, d_hdecEqR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatBitwise_family hnat closed hz hs hadd hdiv hmod hbeq hcond hbr heager hltP heqP hdecEqR hltSucc hfuelStep hgo hTop hStep⟩

/-- `bitop`: `mkNatBitwiseOp_family`. -/
private def readBitop (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (op : BitOp) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨hopTy⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .bitwise bwC _ ⟨hbw⟩ ← famChild (← key roles "bitwise") | failure
  let ⟨g, d_hgTy, hgTy⟩ ← readTyping child roles "g"
      ((.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool []))))
  let ⟨d_hff, hff⟩ ← readEquation child roles "ff"
      []
      ((.app (.app g (.const `Bool.false [])) (.const `Bool.false [])))
      ((boolConst `Bool.true `Bool.false (op.fn false false)))
      ((.const `Bool []))
  let ⟨d_hft, hft⟩ ← readEquation child roles "ft"
      []
      ((.app (.app g (.const `Bool.false [])) (.const `Bool.true [])))
      ((boolConst `Bool.true `Bool.false (op.fn false true)))
      ((.const `Bool []))
  let ⟨d_htf, htf⟩ ← readEquation child roles "tf"
      []
      ((.app (.app g (.const `Bool.true [])) (.const `Bool.false [])))
      ((boolConst `Bool.true `Bool.false (op.fn true false)))
      ((.const `Bool []))
  let ⟨d_htt, htt⟩ ← readEquation child roles "tt"
      []
      ((.app (.app g (.const `Bool.true [])) (.const `Bool.true [])))
      ((boolConst `Bool.true `Bool.false (op.fn true true)))
      ((.const `Bool []))
  let ⟨d_hopEq, hopEq⟩ ← readEquation child roles "op"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.const bwC []) g) (.bvar 1)) (.bvar 0)))
      (natE)
  return .bitop op c { key := op.key c, deps := [.bitwise bwC], extra := [g], opTy := dOp, roles := [d_hgTy, d_hff, d_hft, d_htf, d_htt, d_hopEq] } ⟨(mkNatBitwiseOp_family closed hbw (fn := op.fn) (h00 := by cases op <;> rfl) hgTy hff hft htf htt hopTy hopEq).2⟩

/-- `shiftRight`: `mkNatShr_family`. -/
private def readShr (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let some ⟨hc⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .div divC _ ⟨hdiv⟩ ← famChild (← key roles "div") | failure
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 divC (app2 c (.bvar 1) (.bvar 0)) (succE (succE zeroE))))
      (natE)
  return .shr c { key := .shr c, deps := [.div divC], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatShr_family hnat closed hz hs hdiv hc h0 hS⟩

/-- `add`: `mkNatAdd_family`. -/
private def readAdd (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let some ⟨hc⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((succE (app2 c (.bvar 1) (.bvar 0))))
      (natE)
  return .add c { key := .add c, opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatAdd_family hnat closed hz hs hc h0 hS⟩

/-- `pred`: `mkNatPred_family`. -/
private def readPred (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let some ⟨hc⟩ := constTyped h c (.forallE natE natE) | failure
  let dOp := constDeriv c (.forallE natE natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      []
      ((.app (.const c []) zeroE))
      ((litE 0))
      (natE)
  let ⟨d_h1, h1⟩ ← readEquation child roles "succ"
      [natE]
      ((.app (.const c []) (succE (.bvar 0))))
      ((.bvar 0))
      (natE)
  return .pred c { key := .pred c, opTy := dOp, roles := [d_h0, d_h1] } ⟨mkNatPred_family hnat closed hz hs hc h0 h1⟩

/-- `sub`: `mkNatSub_family`. -/
private def readSub (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let .pred predN _ ⟨hpred⟩ ← famChild (← key roles "pred") | failure
  let some ⟨hc⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((.app (.const predN []) (app2 c (.bvar 1) (.bvar 0))))
      (natE)
  return .sub c { key := .sub c, deps := [.pred predN], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatSub_family hnat closed hz hs hpred hc h0 hS⟩

/-- `mul`: `mkNatMul_family`. -/
private def readMul (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep h closed famChild roles
  let some ⟨hc⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((litE 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 addN (app2 c (.bvar 1) (.bvar 0)) (.bvar 1)))
      (natE)
  return .mul c { key := .mul c, deps := [kAdd], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatMul_family hnat closed hz hs hadd hc h0 hS⟩

/-- `pow`: `mkNatPow_family`. -/
private def readPow (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨mulN, kMul, hmul⟩ ← mulDep h closed famChild roles
  let some ⟨hc⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((litE 1))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 mulN (app2 c (.bvar 1) (.bvar 0)) (.bvar 1)))
      (natE)
  return .pow c { key := .pow c, deps := [kMul], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatPow_family hnat closed hz hs hmul hc h0 hS⟩

/-- `shiftLeft`: `mkNatShl_family`. -/
private def readShl (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let ⟨mulN, kMul, hmul⟩ ← mulDep h closed famChild roles
  let some ⟨hc⟩ := constTyped h c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 c (app2 mulN (litE 2) (.bvar 1)) (.bvar 0)))
      (natE)
  return .shl c { key := .shl c, deps := [kMul], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatShl_family hnat closed hz hs hmul hc h0 hS⟩

/-- The keys a family of this kind names: required, then optional. -/
private def familyKeys : String → Option (List String × List String)
  | "branch" => some (["R", "br", "true", "false"], [])
  | "cond" => some (["cond", "true", "false"], [])
  | "eagerId" => some (["eager", "eq"], [])
  | "eagerBeq" => some (["cond", "eager", "eq"], ["beq"])
  | "div" => some (["branch", "ltP", "leP", "decLtR", "decLeR", "ltSucc", "fuelStep", "go", "top", "step"], ["add", "sub", "ble"])
  | "modCore" => some (["branch", "ltP", "leP", "decLtR", "decLeR", "ltSucc", "fuelStep", "go", "top", "step"], ["sub", "ble"])
  | "modWrap" => some (["branch", "core", "leP", "decLeR", "zero", "succ"], ["ble"])
  | "gcd" => some (["mod", "branch", "eager", "ltP", "eqP", "decEqR", "ltSucc", "fuelStep", "go", "top", "step"], ["add", "beq"])
  | "log2" => some (["div", "cond", "go", "top", "base", "step"], ["ble"])
  | "bitwise" => some (["div", "mod", "cond", "branch", "eager", "ltP", "eqP", "decEqR", "ltSucc", "fuelStep", "go", "top", "step"], ["add", "beq"])
  | "land" | "lor" | "xor" => some (["bitwise", "g", "ff", "ft", "tf", "tt", "op"], [])
  | "shiftRight" => some (["div", "zero", "succ"], [])
  | "add" => some (["zero", "succ"], [])
  | "pred" => some (["zero", "succ"], [])
  | "sub" => some (["pred", "zero", "succ"], [])
  | "mul" => some (["zero", "succ"], ["add"])
  | "pow" => some (["zero", "succ"], ["mul"])
  | "shiftLeft" => some (["zero", "succ"], ["mul"])
  | "beq" | "ble" => some (["zz", "zs", "sz", "ss"], [])
  | _ => none
/-- `beq`: `mkNatCmp_family` at `Nat.beq`. -/
private def readBeq (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let some ⟨hc⟩ := constTyped h c (binTy (.const `Bool [])) | failure
  let dOp := constDeriv c (binTy (.const `Bool []))
  let ⟨d_h00, h00⟩ ← readEquation child roles "zz"
      []
      ((app2 c zeroE zeroE))
      ((.const (if true then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h01, h01⟩ ← readEquation child roles "zs"
      [natE]
      ((app2 c zeroE (succE (.bvar 0))))
      ((.const (if false then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h10, h10⟩ ← readEquation child roles "sz"
      [natE]
      ((app2 c (succE (.bvar 0)) zeroE))
      ((.const (if false then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h11, h11⟩ ← readEquation child roles "ss"
      [natE, natE]
      ((app2 c (succE (.bvar 1)) (succE (.bvar 0))))
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.const `Bool []))
  let fam := mkNatCmp_family (p := Nat.beq) (b₀₀ := true) (b₀₁ := false) (b₁₀ := false)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hnat closed hz hs hc h00 h01 h10 h11
  return .beq c { key := .beq c, opTy := dOp, roles := [d_h00, d_h01, d_h10, d_h11] } ⟨⟨fam.1, fam.2⟩⟩

/-- `ble`: `mkNatCmp_family` at `Nat.ble`. -/
private def readBle (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting h 0 [] | failure
  let some ⟨hc⟩ := constTyped h c (binTy (.const `Bool [])) | failure
  let dOp := constDeriv c (binTy (.const `Bool []))
  let ⟨d_h00, h00⟩ ← readEquation child roles "zz"
      []
      ((app2 c zeroE zeroE))
      ((.const (if true then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h01, h01⟩ ← readEquation child roles "zs"
      [natE]
      ((app2 c zeroE (succE (.bvar 0))))
      ((.const (if true then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h10, h10⟩ ← readEquation child roles "sz"
      [natE]
      ((app2 c (succE (.bvar 0)) zeroE))
      ((.const (if false then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h11, h11⟩ ← readEquation child roles "ss"
      [natE, natE]
      ((app2 c (succE (.bvar 1)) (succE (.bvar 0))))
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.const `Bool []))
  let fam := mkNatCmp_family (p := Nat.ble) (b₀₀ := true) (b₀₁ := true) (b₁₀ := false)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hnat closed hz hs hc h00 h01 h10 h11
  return .ble c { key := .ble c, opTy := dOp, roles := [d_h00, d_h01, d_h10, d_h11] } ⟨⟨fam.1, fam.2⟩⟩


/-- Every required key exactly once, optional keys at most once, and no other key. -/
private def keysExactly (roles : List (String × Nat)) (req opt : List String) : Bool :=
  req.all (fun k => (roles.filter (·.1 == k)).length == 1) &&
  opt.all (fun k => (roles.filter (·.1 == k)).length ≤ 1) &&
  roles.all (fun (k, _) => req.contains k || opt.contains k)

private def readFamily (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h))
    (kind : String) (name : Option Lean.Name) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let some (req, opt) := familyKeys kind | failure
  unless keysExactly roles req opt do failure
  match kind, name with
  | "branch", none => readBranch h u closed child famChild roles
  | "cond", none => readCond h u closed child famChild roles
  | "eagerId", none => readEagerId h u closed child famChild roles
  | "eagerBeq", none => readEagerBeq h u closed child famChild roles
  | "div", some c => readDiv h u closed child famChild roles c
  | "modCore", some c => readModCore h u closed child famChild roles c
  | "modWrap", some c => readModWrap h u closed child famChild roles c
  | "gcd", some c => readGcd h u closed child famChild roles c
  | "log2", some c => readLog2 h u closed child famChild roles c
  | "bitwise", some c => readBitwise h u closed child famChild roles c
  | "land", some c => readBitop h u closed child famChild roles .land c
  | "lor", some c => readBitop h u closed child famChild roles .lor c
  | "xor", some c => readBitop h u closed child famChild roles .xor c
  | "shiftRight", some c => readShr h u closed child famChild roles c
  | "add", some c => readAdd h u closed child famChild roles c
  | "pred", some c => readPred h u closed child famChild roles c
  | "sub", some c => readSub h u closed child famChild roles c
  | "mul", some c => readMul h u closed child famChild roles c
  | "pow", some c => readPow h u closed child famChild roles c
  | "shiftLeft", some c => readShl h u closed child famChild roles c
  | "beq", some c => readBeq h u closed child famChild roles c
  | "ble", some c => readBle h u closed child famChild roles c
  | _, _ => failure

private theorem land_bitwise (m n : Nat) : Nat.land m n = Nat.bitwise BitOp.land.fn m n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_bitwise (f := BitOp.land.fn) rfl, Nat.land_eq, Nat.testBit_and]
    rfl

private theorem lor_bitwise (m n : Nat) : Nat.lor m n = Nat.bitwise BitOp.lor.fn m n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_bitwise (f := BitOp.lor.fn) rfl, Nat.lor_eq, Nat.testBit_or]
    rfl

private theorem xor_bitwise (m n : Nat) : Nat.xor m n = Nat.bitwise BitOp.xor.fn m n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_bitwise (f := BitOp.xor.fn) rfl, Nat.xor_eq, Nat.testBit_xor]
    rfl

/-- A well-founded operation on literals, licensed by the family node it names. The value
is computed here; the family gives its typed equality at every universe count and context. -/
private def familyStep (h : History) (u : Nat) (Γ : List Expr) :
    String → List Nat → Fam h → Option (Entry h u Γ)
  | "div", [m, n], .div c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m / n), natE, .natDivEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "mod", [m, n], .mod c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m % n), natE, .natModEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "gcd", [m, n], .gcd c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.gcd m n), natE, .natGcdEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "log2", [m], .log2 c _ ⟨ok⟩ =>
    some ⟨.app (.const c []) (litE m), litE (Nat.log2 m), natE, .natLog2Eq c m,
      ok.2 u (Γ.map LocalDecl.cdecl) m⟩
  | "land", [m, n], .bitop .land c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.land m n), natE, .natLandEq c m n,
      land_bitwise m n ▸ ok u (Γ.map LocalDecl.cdecl) m n⟩
  | "lor", [m, n], .bitop .lor c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.lor m n), natE, .natLorEq c m n,
      lor_bitwise m n ▸ ok u (Γ.map LocalDecl.cdecl) m n⟩
  | "xor", [m, n], .bitop .xor c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.xor m n), natE, .natXorEq c m n,
      xor_bitwise m n ▸ ok u (Γ.map LocalDecl.cdecl) m n⟩
  | "shiftRight", [m, n], .shr c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.shiftRight m n), natE, .natShrEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "add", [m, n], .add c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m + n), natE, .natAddEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "sub", [m, n], .sub c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m - n), natE, .natSubEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "mul", [m, n], .mul c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m * n), natE, .natMulEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "pow", [m, n], .pow c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.pow m n), natE, .natPowEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "shiftLeft", [m, n], .shl c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.shiftLeft m n), natE, .natShlEq c m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "beq", [m, n], .beq c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), .const (if Nat.beq m n then `Bool.true else `Bool.false) [],
      .const `Bool [], .natBeqEq c `Bool `Bool.true `Bool.false m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "ble", [m, n], .ble c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), .const (if Nat.ble m n then `Bool.true else `Bool.false) [],
      .const `Bool [], .natBleEq c `Bool `Bool.true `Bool.false m n,
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | _, _, _ => none

private def applyCtx (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) (Γ : List Expr)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (op : Step) :
    Read h u (Entry h u Γ) := do
  match op with
  | .core s => coreStep h u Γ child s
  | .field i st receiver refs =>
    let t ← child Γ st
    let v ← child Γ receiver
    let steps ← refs.mapM (child Γ)
    let some e := projectField i t v steps | failure
    return e
  | .project p v args =>
    let pe ← child Γ p
    let ve ← child Γ v
    let argProofs ← args.mapM (child Γ)
    let some e := projectCtor pe ve argProofs | failure
    return e
  | .expand t a =>
    let some e := expandStruct (← child Γ t) (← child Γ a) | failure
    return e
  | .natOp name args (some f) =>
    let some e := familyStep h u Γ name args (← famChild f) | failure
    return e
  | .family .. => failure
  | lit =>
    let some e := literalStep h u Γ closed lit | failure
    return e

/-- Ordinary nodes are read at a context; family nodes at none. -/
private def apply (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    (s : Slot) → ((t : Slot) → Nat → Read h u (Result h u t)) → Step → Read h u (Result h u s)
  | .ctx Γ, child, op =>
    (applyCtx h u closed Γ (fun Δ j => child (.ctx Δ) j) (child .family) op :
      Read h u (Entry h u Γ))
  | .family, child, .family kind name roles =>
    (readFamily h u closed (fun Δ j => child (.ctx Δ) j) (child .family) kind name roles :
      Read h u (Fam h))
  | .family, _, _ => failure

/-- The certificate data of every family node a graph verified. -/
private def famCerts (h : History) (u : Nat)
    (cache : Array (Option (Σ s : Slot, Result h u s))) : List FamilyCert :=
  cache.toList.filterMap fun
    | some ⟨.family, f⟩ => some (Fam.cert (f : Fam h))
    | _ => none

/-- The derivation, a proof of the exact source equality, and the certificate data of the
families the graph verified (a receipt cites them). -/
def readProofCerts (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (Γ : List Expr) (a b T : Expr) (dag : Array Step) :
    Option ({ _deriv : ProjDeriv // Equal h u Γ a b T } × List FamilyCert) := do
  let (d, cache) ← readGraphCache (Result h u) (apply h u closed) (.ctx Γ) dag
  let d : Entry h u Γ := d
  let some ⟨ok⟩ := d.expect a b T | none
  return (⟨d.deriv,ok⟩, famCerts h u cache)

/-- Only the derivation is needed for export. The result also carries a
proof of the exact source equality, independent of successful export. -/
def readProof (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h))
    (Γ : List Expr) (a b T : Expr) (dag : Array Step) :
    Option { _deriv : ProjDeriv // Equal h u Γ a b T } :=
  (readProofCerts h u closed Γ a b T dag).map (·.1)

theorem readProof_sound {a b T : Expr} {dag : Array Step}
    {closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)}
    (checked : (readProof h u closed Γ a b T dag).isSome) :
    TypedDefEq true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      u .safe (Γ.map LocalDecl.cdecl) a b T := by
  obtain ⟨d,_⟩ := Option.isSome_iff_exists.mp checked
  exact d.property

open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.LeanLogic.SpecTables (claimSortIdx)

/-! ## The `let` annotations of a declaration -/

/-- One proof per `let` annotation, in the reader's order. Each is read at the context
where its `let` occurs, by the same graph reader as the declaration's own claims. -/
def readLets {mode : LitMode} (h : History) (u : Nat)
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) :
    (obs : List (ProjLetObligationM mode)) → List (Array Step) →
      Option { _derivs : List ProjDeriv // ∀ ob ∈ obs, Equal h u ob.ctx ob.val ob.val ob.type }
  | [], [] => some ⟨[], fun _ hob => nomatch hob⟩
  | ob :: obs, dag :: dags => do
    let ⟨d, hd⟩ ← readProof h u closed ob.ctx ob.val ob.val ob.type dag
    let ⟨ds, hds⟩ ← readLets h u closed obs dags
    return ⟨d :: ds, fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hd
      · exact hds o ho⟩
  | _, _ => none

/-- **Joint soundness, theorems.** The formation, the value and every `let` annotation,
each replayed against the prefix, give the theorem as written: its type and value
translate to the reader's zeta-expansions with every `let` value typed at its
annotation, the type is a proposition, and the value has the type. -/
theorem theorem_asWritten {mode : LitMode} {h : History} (t : ArenaProjTheoremM mode)
    (formation : Equal h t.levelParams.length [] t.type t.type (.sort .zero))
    (value : Equal h t.levelParams.length [] t.value t.value t.type)
    (lets : ∀ ob ∈ (ArenaProjDeclM.thm t).letObligations,
      Equal h t.levelParams.length ob.ctx ob.val ob.val ob.type) :
    AsWritten.Tr (specEnvOfProjHistory h) (specEqsOfProjHistory h) t.levelParams.length []
        t.rawType.expr t.type ∧
      AsWritten.Tr (specEnvOfProjHistory h) (specEqsOfProjHistory h) t.levelParams.length []
        t.rawValue.expr t.value ∧
      TypedHasType true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        t.levelParams.length .safe [] t.type (.sort .zero) ∧
      TypedHasType true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        t.levelParams.length .safe [] t.value t.type :=
  ⟨AsWritten.tr_of_raw t.rawType fun ob hob => lets ob (List.mem_append_left _ hob),
   AsWritten.tr_of_raw t.rawValue fun ob hob => lets ob (List.mem_append_right _ hob),
   formation, value⟩

/-- **Joint soundness, definitions.** -/
theorem definition_asWritten {mode : LitMode} {h : History} (d : ArenaProjDefM mode)
    (value : Equal h d.levelParams.length [] d.value d.value d.type)
    (lets : ∀ ob ∈ (ArenaProjDeclM.defn d).letObligations,
      Equal h d.levelParams.length ob.ctx ob.val ob.val ob.type) :
    AsWritten.Tr (specEnvOfProjHistory h) (specEqsOfProjHistory h) d.levelParams.length []
        d.rawType.expr d.type ∧
      AsWritten.Tr (specEnvOfProjHistory h) (specEqsOfProjHistory h) d.levelParams.length []
        d.rawValue.expr d.value ∧
      TypedHasType true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        d.levelParams.length .safe [] d.value d.type :=
  ⟨AsWritten.tr_of_raw d.rawType fun ob hob => lets ob (List.mem_append_left _ hob),
   AsWritten.tr_of_raw d.rawValue fun ob hob => lets ob (List.mem_append_right _ hob),
   value⟩

/-- **Joint soundness, axioms.** -/
theorem axiom_asWritten {mode : LitMode} {h : History} (a : ArenaProjAxiomM mode) {l : VLevel}
    (formation : Equal h a.levelParams.length [] a.type a.type (.sort l))
    (lets : ∀ ob ∈ (ArenaProjDeclM.axm a).letObligations,
      Equal h a.levelParams.length ob.ctx ob.val ob.val ob.type) :
    AsWritten.Tr (specEnvOfProjHistory h) (specEqsOfProjHistory h) a.levelParams.length []
        a.rawType.expr a.type ∧
      TypedHasType true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        a.levelParams.length .safe [] a.type (.sort l) :=
  ⟨AsWritten.tr_of_raw a.rawType lets, formation⟩

/-! ## Scope and licenses at a declaration boundary -/

private def scopedAt (u : Nat) (e : Expr) := specClosedN 0 e && specLevelWF u e

private def infoScoped (ci : ConstInfo) : Bool :=
  scopedAt ci.uvars ci.type &&
    match ci.deltaValue? with
    | none => true
    | some v => scopedAt ci.uvars v

/-- Check each record when it enters the prefix, including the equations
of a generated recursor. Earlier entries retain their evidence. -/
def entryScoped (e : ProjAdmittedEntry) : Bool :=
  e.constInfos.all infoScoped && e.equations.all fun df =>
    scopedAt df.uvars df.lhs && scopedAt df.uvars df.rhs && scopedAt df.uvars df.type

/-- The name index covers all members of each earlier block. Structure facts
are read from the installed records, never supplied by a proof node. -/
structure Prefix where
  entries : History
  labels : List String
  names : Std.HashSet Lean.Name
  indexed : ∀ c, c ∈ names ↔ c ∈ (entries.flatMap ProjAdmittedEntry.constInfos).map ConstInfo.name
  unique : ((entries.flatMap ProjAdmittedEntry.constInfos).map ConstInfo.name).Nodup
  scope : ∀ e ∈ entries, entryScoped e = true
  structures : ∀ e ∈ entries, e.structInfos = extractStructInfos e.constInfos

def Prefix.empty : Prefix := ⟨[], [], {}, by simp, by simp, by simp, by simp⟩

/-- The blocks admitted so far, as the specification's declarations. A block over
lean4lean's terms reads as one through `specBlockMapOfV`. -/
abbrev Blocks := Lean.Name → Option InductDecl

private theorem extracted {mode : LitMode} {v : Blocks} {d : ArenaProjDeclM mode}
    {e : ProjAdmittedEntry}
    (found : Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.projAdmittedEntryOfDeclWithSpec v d = some e) :
    e.structInfos = extractStructInfos e.constInfos := by
  cases d <;> simp only [Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.projAdmittedEntryOfDeclWithSpec] at found
  · cases found; rfl
  · cases found; rfl
  · cases found; rfl
  · split at found <;> cases found
    rfl
  · cases found; rfl

/-- Extend the public history from one decoded declaration. The admission
check supplies the block map. The checks here concern indexing and scope. -/
def Prefix.extend {mode : LitMode} (p : Prefix) (v : Blocks) (d : ArenaProjDeclM mode)
    (labels : List String) :
    Option (ProjAdmittedEntry × Prefix) := do
  match found : Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.projAdmittedEntryOfDeclWithSpec v d with
  | none => none
  | some e =>
    if valid : entryScoped e = true ∧ e.names.Nodup ∧ ∀ c ∈ e.names, c ∉ p.names then
      return (e, {
        entries := p.entries ++ [e]
        labels := labels ++ p.labels
        names := p.names.insertMany e.names
        indexed := by
          intro c
          rw [Std.HashSet.mem_insertMany_list, p.indexed, List.flatMap_append]
          simp [ProjAdmittedEntry.names]
        unique := by
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.map_append]
          refine List.nodup_append.mpr ⟨p.unique, valid.2.1, ?_⟩
          rintro c hc _ hn rfl
          exact valid.2.2 c hn ((p.indexed c).mpr hc)
        scope := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact p.scope x h
          · exact List.mem_singleton.mp h ▸ valid.1
        structures := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact p.structures x h
          · obtain rfl := List.mem_singleton.mp h
            exact extracted found })
    else none

theorem Prefix.wellFormed (p : Prefix) :
    SpecEnvWF (specEnvOfProjHistory p.entries) (specEqsOfProjHistory p.entries) := by
  constructor
  · intro c ci found
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    have props := p.scope e he
    simp only [entryScoped, Bool.and_eq_true, List.all_eq_true] at props
    have h := props.1 ci hc
    simp only [infoScoped, scopedAt, Bool.and_eq_true, specClosedN_iff, specLevelWF_iff] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro val hv
    simpa [hv, scopedAt, specClosedN_iff, specLevelWF_iff] using h.2
  · intro df hd
    obtain ⟨e, he, hf⟩ := List.mem_flatMap.mp hd
    have props := p.scope e he
    simp only [entryScoped, Bool.and_eq_true, List.all_eq_true] at props
    have h := props.2 df hf
    simp only [scopedAt, Bool.and_eq_true, specClosedN_iff, specLevelWF_iff] at h
    obtain ⟨⟨⟨l, lu⟩, r, ru⟩, t, tu⟩ := h
    exact ⟨l, r, t, lu, ru, tu⟩

/-- The stored terms of a checked prefix are closed (the literal arithmetic's setting). -/
theorem Prefix.closed (p : Prefix) :
    EnvClosed (specEnvOfProjHistory p.entries) (specEqsOfProjHistory p.entries) :=
  have hwf := p.wellFormed
  { type_closed := fun h => (hwf.constants _ _ h).1
    value_closed := fun h hv => ((hwf.constants _ _ h).2.2 _ hv).1
    eqn_closed := fun h => let r := hwf.equations _ h; ⟨r.1, r.2.1, r.2.2.1⟩ }

private def isClaim (base : Nat) (f : Kernel.Preterm) : Bool :=
  decide (Kernel.Preterm.infer leanProjTheory.termSignature (pubCtx base) f =
    some ([], claimSortIdx))

/-- The original export fixes the term and type, including the separate
question whether a theorem type inhabits Prop. Check that the exact public
claim is their encoding over the allowed earlier facts. -/
def Prefix.checkStatement (p : Prefix) (u base : Nat) (hs : List Kernel.Preterm)
    (value type : Expr) (pt : Kernel.Preterm) : Bool :=
  specClosedN 0 value && specClosedN 0 type && checkProjDeclWorldFacts p.entries hs &&
    hs.all (isClaim base) && isClaim base pt &&
    decide (projJudgmentApart u value value type = some pt)

/-- A successful binary replay gives the same typing judgment as a successful
graph replay. The checked prefix supplies the environment hypotheses.
The result is relative to that prefix and its licensed assumptions. -/
theorem Prefix.mmb_sound (p : Prefix) {file : ByteArray} {expected : List Kernel.TheoremDecl}
    (verified : (FastVerify.readExportFast? leanProjTheory projRuleNames.size file expected).isSome)
    {u base : Nat} {hs : List Kernel.Preterm} {value type : Expr} {pt : Kernel.Preterm}
    (mem : (⟨pubCtx base, hs, pt⟩ : Kernel.TheoremDecl) ∈ expected)
    (claim : p.checkStatement u base hs value type pt = true) :
    Equal p.entries u [] value value type := by
  simp only [checkStatement, isClaim, Bool.and_eq_true, specClosedN_iff, List.all_eq_true,
    decide_eq_true_eq] at claim
  obtain ⟨⟨⟨⟨⟨hv, ht⟩, hl⟩, hh⟩, hc⟩, he⟩ := claim
  rw [FastVerify.readExportFast?_eq_readExport?] at verified
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp verified
  refine (shipped_mmb_replay_proj_trust_theorem p.unique ?_ p.wellFormed checked mem hl
    (fun f hf => Kernel.Preterm.infer_sound (hh f hf)) (Kernel.Preterm.infer_sound hc)
    hv hv ht he).2
  intro e h r hr
  exact extractStructInfos_sound (p.structures e h ▸ hr)

/-- A proof checked at the point of use stays valid after appending
future declarations. No later equation is needed by the original proof. -/
theorem Equal.append {h : History} {u : Nat} {Γ : List Expr} {a b T : Expr}
    (proof : Equal h u Γ a b T) (later : History) : Equal (h ++ later) u Γ a b T := by
  refine TypedDefEq.envMono ?_ ?_ proof
  · intro c ci found
    simp only [specEnvOfProjHistory, List.flatMap_append, List.find?_append] at found ⊢
    rw [found]
    rfl
  · intro df hd
    exact List.mem_flatMap.mpr (by
      obtain ⟨entry, he, hm⟩ := List.mem_flatMap.mp hd
      exact ⟨entry, List.mem_append_left _ he, hm⟩)

theorem Prefix.extend_entries {mode : LitMode} {p q : Prefix} {v : Blocks} {d : ArenaProjDeclM mode}
    {labels : List String} {e : ProjAdmittedEntry}
    (step : p.extend v d labels = some (e, q)) :
    q.entries = p.entries ++ [e] ∧ Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.projAdmittedEntryOfDeclWithSpec v d = some e := by
  unfold extend at step
  split at step
  · cases step
  · next entry he =>
    split at step
    · cases step; exact ⟨rfl, he⟩
    · cases step

theorem Prefix.persist {mode : LitMode} {p q : Prefix} {v : Blocks} {d : ArenaProjDeclM mode}
    {labels : List String} {e : ProjAdmittedEntry} {u : Nat} {Γ : List Expr} {a b T : Expr}
    (step : p.extend v d labels = some (e, q))
    (proof : Equal p.entries u Γ a b T) : Equal q.entries u Γ a b T := by
  rw [(extend_entries step).1]
  exact proof.append [e]

theorem Prefix.name_not_reused {mode : LitMode} {p q : Prefix} {v : Blocks} {d : ArenaProjDeclM mode}
    {labels : List String} {e : ProjAdmittedEntry}
    (step : p.extend v d labels = some (e, q)) (c : Lean.Name) (hc : c ∈ e.names) :
    c ∉ p.names := by
  intro old
  have fresh := q.unique
  rw [(extend_entries step).1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append] at fresh
  exact (List.nodup_append.mp fresh).2.2 c ((p.indexed c).mp old) c hc rfl

namespace Controls

def recordWith (e : Expr) : ProjAdmittedEntry :=
  ⟨[], [⟨1, .sort .zero, e, .sort (.succ .zero), false⟩], []⟩

/-- Scope alone checks variables. Admission must justify the equation. -/
theorem scoped_equation : entryScoped (recordWith (.sort .zero)) = true := by decide +kernel

theorem loose_equation : entryScoped (recordWith (.bvar 0)) = false := by decide +kernel

theorem escaping_level : entryScoped (recordWith (.sort (.param 1))) = false := by decide +kernel

end Controls

end Mettapedia.Validation.Lean.ProjectionReplay
