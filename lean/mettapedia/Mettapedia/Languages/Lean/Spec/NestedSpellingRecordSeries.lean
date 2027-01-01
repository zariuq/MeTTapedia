module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordProjection
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# A recursive function nested inside a series

Series has a nullary constructor and an item followed by another
series. The outer family Nested has one argument, a Series of
functions from Token to Nested. The two-level recursion introduces
a functional induction hypothesis and a recursive call under a
lambda. Every source variant here has exactly one copied family.
-/

@[expose] public section

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record.Series
open _root_.Lean (Name BinderInfo)
open Block
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Source := _root_.Lean.Expr

def type := Expr.sort (.succ .zero)
def tokenFamily : InductDecl :=
  ⟨0,[],[⟨`Token,type,[],.succ .zero,[⟨`Token.one,[],[],[]⟩],none⟩]⟩

def seriesFamily : InductDecl :=
  let u := Lean4Lean.VLevel.param 0
  let A := Expr.sort (.succ u)
  let tail := Expr.app (.const `Series [u]) (.bvar 1)
  let head := Expr.bvar 0
  ⟨1,[A],[⟨`Series,.forallE A A,[],.succ u,[
    ⟨`Series.empty,[A],[],[]⟩,
    ⟨`Series.item,[A],[
      ⟨head,head,.succ u,.nonrecursive⟩,
      ⟨tail,tail,.succ u,.recursive [] 0 []⟩],[]⟩],none⟩]⟩

def env : Env :=
  (blockInfos tokenFamily false ++ blockInfos seriesFamily false).foldl Check.extendN Env.empty

def laws : List Equation := blockEqns tokenFamily false ++ blockEqns seriesFamily false

def installed (n : Name) : Option (List Name × Source) :=
  let A : Source := .sort (.succ (.param `u))
  let S : Nat → Source := fun i => .app (.const `Series [.param `u]) (.bvar i)
  if nameEqB n `Series.empty then some ([`u],.forallE `α A (S 0) .implicit)
  else if nameEqB n `Series.item then some ([`u],.forallE `α A
    (.forallE `x (.bvar 0) (.forallE `tail (S 1) (S 2) .default) .default) .implicit)
  else none

def argument (name : Name) (kind : BinderInfo) (marked : Bool) : Source :=
  let fn : Source := .forallE name (.const `Token []) (.const `Nested []) kind
  if marked then .mdata {} fn else fn

def inputs (v : Revision) (a : Source) : Input :=
  let d : Source := .app (.const `Series [.zero]) a
  ⟨⟨v,.archive⟩,[],fun name => if nameEqB name `Nested.make then
    some (.forallE `f d (.const `Nested []) .default) else none,installed⟩

def domain : Expr := .app (.const `Series [.zero])
  (.forallE (.const `Token []) (.const `Nested []))

def src : InductDecl :=
  ⟨0,[],[⟨`Nested,type,[],.succ .zero,[⟨`Nested.make,[],
    [⟨domain,domain,.succ .zero,.nonrecursive⟩],[]⟩],none⟩]⟩

def row (v : Revision) (a : Source) := prepare (inputs v a) env src 16

def deployment (v : Revision) (a : Source) :=
  Spelling.check (inputs v a) env laws [tokenFamily,seriesFamily] src 16 48

def sites (arg : Term) : Sites :=
  let seq := Term.app (.const `Series [.zero]) arg
  { parameters := [], indices := fun _ => [], result := fun _ _ => [],
    fields := fun _ c =>
      if nameEqB c `Nested.make then [seq]
      else if nameEqB c `Series.item then [arg,seq] else [],
    hypotheses := fun _ c i =>
      if nameEqB c `Series.item && i == 0 then [.const `Token []] else [],
    targets := fun _ _ _ => [] }

def bare := argument `x .default false
def tagged := argument `x .default true
def renamed := argument `y .implicit false

inductive Form
  | plain
  | metadata
  | binder

def Form.source : Form → Source
  | .plain => bare
  | .metadata => tagged
  | .binder => renamed

def details (v : Revision) (f : Form) : Option (Expansion × Batch × Term) :=
  match deployment v f.source,row v f.source,read ⟨v,.archive⟩ [] 0 f.source with
  | .ok (.ok p),.ok b,some a => if checkSites (restore p) (sites a) then some (p,b,a) else none
  | _,_,_ => none

theorem present (v : Revision) (f : Form) : (details v f).isSome := by
  cases v <;> cases f <;> decide +kernel

def exampleAt (v : Revision) (f : Form) := (details v f).get (present v f)

def flags : Features := ⟨false,true,false,false,false⟩

def policy (v : Revision) (d : InductDecl) :=
  match v with
  | .v436 => Recursors.inferred d
  | .v438 => Recursors.declared flags

def model (v : Revision) (f : Form) :=
  let (p,b,a) := exampleAt v f
  Plan.nested p b.book (policy v (restore p)) (sites a)

variable {v : Revision} {f : Form} {p : Expansion} {b : Batch} {a : Term}

theorem details_ok (ok : details v f = some (p,b,a)) :
    deployment v f.source = .ok (.ok p) ∧ row v f.source = .ok b ∧
    read ⟨v,.archive⟩ [] 0 f.source = some a ∧ checkSites (restore p) (sites a) := by
  unfold details at ok
  split at ok
  · rename_i u r g accept opened readArg
    split at ok
    · rename_i compatible
      cases ok
      exact ⟨accept,opened,readArg,compatible⟩
    · contradiction
  · contradiction

def tokenLaws (e : Equation) := False ∨ e ∈ blockEqns tokenFamily false

def registered (e : Equation) := tokenLaws e ∨ e ∈ blockEqns seriesFamily false

theorem license (e : Equation) (used : e ∈ laws) : registered e :=
  (List.mem_append.mp used).elim (fun old => .inl (.inr old)) Or.inr

theorem foundation :
    TypedEnvExt true .strictNeverZero .standard (Env.empty,fun _ => False) (env,registered) := by
  have token : Check.checkDecl true .strictNeverZero .standard Env.empty [] [] 24
      (.inductDecl false tokenFamily) = true := by decide +kernel
  have first := Check.checkDecl_sound (eqs := fun _ => False) (eqL := []) (arithL := [])
    (fun _ m => nomatch m) (fun _ _ _ m => nomatch m) token (by decide +kernel)
  have series : Check.checkDecl true .strictNeverZero .standard
      ((blockInfos tokenFamily false).foldl Check.extendN Env.empty)
      [] [] 24 (.inductDecl false seriesFamily) = true := by decide +kernel
  rw [Check.extendN_eq] at series
  have second := Check.checkDecl_sound (eqs := tokenLaws) (eqL := []) (arithL := [])
    (fun _ m => nomatch m) (fun _ _ _ m => nomatch m) series (by decide +kernel)
  rw [env,List.foldl_append,Check.extendN_eq]
  exact .step (.step (.refl _) first) second

theorem admitted (v : Revision) (f : Form) :
    Certified env registered true .strictNeverZero src (exampleAt v f).1 ∧
    (model v f).Supplied := by
  have yes : details v f = some (exampleAt v f) := Option.some_get (present v f) |>.symm
  unfold model
  generalize exampleAt v f = tuple at yes ⊢
  obtain ⟨p,b,a⟩ := tuple
  obtain ⟨accepted,obtained,_,aligned⟩ := details_ok yes
  exact ⟨(Spelling.sound license accepted).1,
    supplied (prepared_row (Spelling.check_iff.mp accepted).1 obtained) aligned _⟩

theorem checked_history (v : Revision) (f : Form) :
    TypedEnvExt true .strictNeverZero .standard (Env.empty,fun _ => False)
      (published env (exampleAt v f).1.auxiliary,
        equations registered (exampleAt v f).1.auxiliary) :=
  .step foundation ((admitted v f).1.step _)

theorem count (v : Revision) (f : Form) :
    (exampleAt v f).1.copies.length = 1 ∧ (model v f).block.ntypes = 2 ∧
    (model v f).block.nminors = 3 ∧
    ((model v f).rules 0).length = 1 ∧ ((model v f).rules 1).length = 2 := by
  cases v <;> cases f <;> decide +kernel

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record.Series
