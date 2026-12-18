module

public import Mettapedia.GSLT.Compilation.Correctness.DependentCallerImages
public import Mettapedia.GSLT.Compilation.Correctness.OpenProgramTrace
public import Mettapedia.Validation.GSLT.DependentJudgments

/-!
# Receiving substitutions on open hypotheses

In the indexed example the caller supplies a successor and a value in
its fibre. Both the receiving sort and a supplied constant change names.
The higher-order example uses a derived operation for an assigned term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CallerImages

open Mettapedia.GSLT.Compilation.Correctness

section Indexed

open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Validation.GSLT.DependentJudgments (literal allowance supplied leaf report)

/-- Read the Data and Relocated theories and cite the second of two equal assumptions. -/
def check (tree : Atom) : Decode Nat := do
  let L ← read [] tree (some "Data")
  let K ← read [] tree (some "Relocated")
  let xyz := [Pattern.fvar "port0",.fvar "port1",.fvar "port2"]
  let stems := ["view","copied","section"]
  let heads := stems.map fun s => (s, Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Call.mk s xyz)
  let data : Direct.Data :=
    ⟨heads ++ [("scoped",⟨"scoped",[]⟩),("assumed",⟨"assumed",[]⟩)],
      [(2,xyz.take 1),(3,xyz),(4,xyz.take 2),(5,[]),(6,[])]⟩
  let rename := fun n : Lean.Name =>
    if n == `Nat then `Index else if n == `TagValue then `Payload else if n == `Zero then `Origin else n
  let some d := Direct.read L K data rename | throw "map did not parse"
  let some env := parameters L.entry
      [⟨"n",[],.name "Nat"⟩, ⟨"unused",[],.app (.name "TagValue") (.name "n")⟩,
       ⟨"base",[],.name "Nat"⟩]
    | throw "the caller did not form"
  let n := Pattern.fvar "n"
  let payload := Pattern.apply "Tag" [n]
  let some claim := readCall L.entry L.judgments env.names
      ⟨"view",[n,payload,.apply "Cert" [n,payload]]⟩
    | throw "the call did not resolve"
  let Γ : Context 1 := .snoc .nil (literal "Nat")
  let succ := fun x : Term 1 => .app (literal "Succ") x
  let tag := fun x : Term 1 => .app (literal "Tag") x
  let v := succ (.var 0)
  let point := fun x y : Term 1 =>
    (⟨L,env,claim,Templates.identity L.judgments,
      fun i => if i.val == 0 then literal "Zero" else if i.val == 1 then y else x⟩ : CallerPoint L 1)
  let p := point v (tag v)
  let bad := point v (tag (.var 0))
  let stale := point (.var 0) (tag (.var 0))
  let request := p.request Γ [p,p]
  let some ticket := suggest L (allowance L.entry)
      (.hypothesis Γ [p.call,p.call] ⟨1,by simp⟩)
    | throw "the repeated hypothesis did not form"
  let some src := propose L.entry (allowance L.entry) L.declarations
    | throw "missing source declarations"
  let some tgt := propose K.entry (allowance K.entry) K.declarations
    | throw "missing target declarations"
  let some log := d.transfer (allowance K.entry) request src tgt (leaf L ticket)
    | throw "the supplied hypothesis did not transfer"
  let q := p.push d.templates
  let Δ := Γ.mapConst d.templates.names
  let output := fun r : CallerPoint K 1 => r.request Δ [r,r]
  let other := stale.push d.templates
  let some alternative := suggest K (allowance K.entry)
      (.hypothesis Δ [other.call,other.call] ⟨1,by simp⟩)
    | throw "the alternative hypothesis did not form"
  let second := match log with
    | .enter t :: _ => match t.citation with
      | .hypothesis _ _ i => i.val == 1
      | _ => false
    | _ => false
  let fits := fun r : CallerPoint L 1 =>
    supplied L (slots (r.caller.context.mapConst r.route.names) Γ r.values)
  report "caller images" [
    ("original",supplied L (claim.requirements env.context)),
    ("explicit values",fits p),
    ("same call with mistyped unused value",decide (p.call = bad.call) && !fits bad),
    ("original arguments",forward p.values == [v,tag v,literal "Zero"]),
    ("mapped arguments",forward q.values == [v,tag v,literal "Origin"]),
    ("indexed conclusion",forward q.call.values ==
      [v,tag v,.app (.app (literal "Cert") v) (tag v)]),
    ("new telescope",decide (Δ = .snoc .nil (literal "Index"))),
    ("second citation",second),
    ("target replay",accept K (output q) tgt log),
    ("stale telescope",!accept K (q.request Γ [q,q]) tgt log),
    ("another valid assignment",fits stale && accept K (output other) tgt (leaf K alternative)),
    ("stale log",!accept K (output other) tgt log)]

end Indexed

namespace Derived

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding.ContextualFamily (generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ContextualPresentation (ofTheory Interpretation)
open TheoryMaps.Controls.Doubling

abbrev receiving : Frame tgt := ⟨{n : ℕ // n = 4}, fun _ => ([], ())⟩
abbrev A := ofTheory source single
abbrev B := ofTheory target receiving

def caller : A ⟶ A := { Interpretation.ident A with
  assign := fun _ => twiceP (generator single.arity ()) }

def x := generator receiving.arity ⟨4,rfl⟩

def expand : A ⟶ B :=
  ⟨doubleJ, fun i => IndCompilation.open_iff.mpr (IndCompilation.Doubling.realized i),
    fun _ => x⟩

def original : A.Fact := natP (generator single.arity ())

/-- The receiving proof uses two primitive steps. The one-step answer is
also derivable but is not the image of the supplied argument. -/
theorem double :
    (caller ≫ expand).judgment original = natQ (stepQ (stepQ x)) ∧
    ContextualPresentation.Open.Witness B [natQ x] ((caller ≫ expand).judgment original) ∧
    ContextualPresentation.Open.Witness B [natQ x] (natQ (stepQ x)) ∧
    (caller ≫ expand).judgment original ≠ natQ (stepQ x) := by
  have image : (caller ≫ expand).judgment original = expand.judgment (caller.judgment original) :=
    (Interpretation.judgment_comp caller expand original).symm
  rw [image]
  have first : IndCompilation.Under target
      (fun a => a ∈ ContextualPresentation.Open.inputs B [natQ x]) (natQ (stepQ x)) :=
    IndCompilation.Doubling.under_step (.hyp (List.Mem.head _))
  exact ⟨rfl, (ContextualPresentation.Open.witness_iff ..).mpr
    (IndCompilation.Doubling.under_step first),
    (ContextualPresentation.Open.witness_iff ..).mpr first, by intro h; cases h⟩

#print axioms double

end Derived
end Mettapedia.Validation.GSLT.CallerImages
