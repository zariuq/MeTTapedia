module

public import Mettapedia.Languages.MM0.LeanLogic.Instantiation
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch

/-!
# Translating the Lean hypothetical rules to MM0 proof applications

The input contains the actual ordered premises and assignments of the
source derivation. No search in an auxiliary calculus takes place.
A constant or equation must be available as a hypothesis of the target
statement. The target proof is untrusted until checked against that statement.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic

open Lean4Lean Kernel

open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.GSLT.Compilation.Correctness
open LeanHypothetical (LVal EnvOp formalE formal1 formalL hyps eqJ leanRows)
open Instantiation

abbrev Assignment := String → Option (Nat × LVal)
abbrev Tree (env : VEnv) (u : Nat) := JudgmentCalls.Tree (LeanHypothetical.leanJudgments env u)

def declaration (c : Lean.Name) (ci : VConstant) :=
  op .has [world,encodeName c,num ci.uvars,expr 0 ci.type]

def equation (df : VDefEq) :=
  op .equation [world,num df.uvars,expr 0 df.lhs,expr 0 df.rhs,expr 0 df.type]

variable {env : VEnv} {U : Nat}

def cite (hs : List Term) (j : Term) : Option Proof := do
  let i ← hs.idxOf? j
  return .hyp i

def ambient (U : Nat) (Γ : List VExpr) : List Term := [world,num U,context Γ]

def external (U : Nat) (Γ : List VExpr) (hs : List Term)
    (o : EnvOp) (x : o.Data) (ks : List Proof) : Option Proof := do
  let args := ambient U Γ
  match o,x with
  | .level, (a,b) => Universe.prove U a b
  | .const c k, (ci,ls,ms) =>
    let T := ci.type
    return fire .constEq (args ++ [encodeName c,num k,expr 0 T,expr 0 (T.instL ls),
      levels ls,levels ms]) [← cite hs (declaration c ci),← levelList U ls ms ks,
        expression ls 0 T]
  | .defeq k, (df,ls) =>
    let a := df.lhs
    let b := df.rhs
    let T := df.type
    return fire .extra (args ++ [num k,expr 0 a,expr 0 b,expr 0 T,expr 0 (a.instL ls),
      expr 0 (b.instL ls),expr 0 (T.instL ls),levels ls])
      [← cite hs (equation df),← levelList U ls ls ks,
       expression ls 0 a,expression ls 0 b,expression ls 0 T]

/-- Supply every MM0 argument, including the binding variable and
intermediate judgments that do not occur in the final statement. -/
def authored (U : Nat) (Γ : List VExpr) (label : String) (s : Assignment)
    (ks : List Proof) : Option Proof := do
  let args := ambient U Γ
  let d := Γ.length
  let x := fresh d
  let e := fun k => (formalE s k).map (expr d)
  let body := fun k => (formal1 s k).map (expr (d+1))
  let l := fun k => (formalL s k).map level
  match label with
  | "Var" => return fire .var ([← e "x"] ++ args ++ [← e "T"]) ks
  | "Symm" => return fire .symm (args ++ [← e "a",← e "b",← e "T"]) ks
  | "Trans" => return fire .trans (args ++ [← e "a",← e "b",← e "c",← e "T"]) ks
  | "SortEq" => return fire .sortEq (args ++ [← l "l",← l "m"]) ks
  | "Lam" => return fire .lamEq (x :: args ++
      [← e "A",← e "C",← body "b",← body "d",← body "B",← l "u"]) ks
  | "Pi" => return fire .piEq (x :: args ++
      [← e "A",← e "C",← body "b",← body "d",← l "u",← l "v"]) ks
  | "Conv" => return fire .conv (args ++ [← e "A",← e "B",← e "e",← e "f",← l "u"]) ks
  | "ProofIrrel" => return fire .proofIrrel (args ++ [← e "p",← e "h",← e "k"]) ks
  | "App" =>
    let a ← e "a"
    let (r,p) := opening x a (names (d+1)) (d+1) (← formal1 s "B")
    return fire .appEq (x :: args ++ [← e "f",← e "g",a,← e "c",← e "A",← body "B",r])
      (ks ++ [p])
  | "Beta" =>
    let a ← e "a"
    let (r,p) := opening x a (names (d+1)) (d+1) (← formal1 s "e")
    let (t,q) := opening x a (names (d+1)) (d+1) (← formal1 s "B")
    return fire .beta (x :: args ++ [← e "A",a,← body "e",← body "B",r,t]) (ks ++ [p,q])
  | "Eta" => return fire .eta (x :: args ++ [← e "A",← e "e",← body "B"]) ks
  | _ => none

def under (Γ : List VExpr) (label : String) (s : Assignment) (i : Nat) :
    Option (List VExpr) :=
  match label,i with
  | "Lam",1 | "Pi",1 | "Beta",0 => (formalE s "A").map (· :: Γ)
  | _,_ => some Γ

mutual
def compileTree (hs : List Term) (Γ : List VExpr) : Tree env U → Option Proof
  | .node p r children => do
    match r with
    | .inl _ =>
      let [.expr (.bvar i),_] := (p.concl.2 : List LVal) | none
      nameLookup Γ i
    | .inr ⟨.inl i,u⟩ =>
      let label := (leanRows.get i).name
      let ks ← compileList hs (under Γ label u.assign) 0 children
      authored U Γ label u.assign ks
    | .inr ⟨.inr o,u⟩ =>
      external U Γ hs o u.val (← compileList hs (fun _ => some Γ) 0 children)
termination_by structural tree => tree

def compileList (hs : List Term) (child : Nat → Option (List VExpr)) (i : Nat) :
    List (Tree env U) → Option (List Proof)
  | [] => some []
  | t :: ts => do
    let h ← compileTree hs (← child i) t
    return h :: (← compileList hs child (i+1) ts)
termination_by structural ts => ts
end

def compile (hs : List Term) {Γ : List VExpr} {a b T : VExpr}
    (d : LeanHypothetical.Derives env U ⟨Γ.length,hyps Γ,eqJ a b T⟩) : Option Proof :=
  compileTree hs Γ (JudgmentCalls.emit (LeanHypotheticalCalls.layout env U) d)

/-- For a concrete proof tree, keep the generated proof only if its
inferred conclusion agrees with the independent encoding of the root.
The source proof also fixes the environment and universe context. -/
def translateDerivation {Γ : List VExpr} {a b T : VExpr}
    (d : LeanHypothetical.Derives env U ⟨Γ.length,hyps Γ,eqJ a b T⟩)
    (hs : List Term) (sig : TermSignature) (rules : TheoremSignature) (ctx : Context) :
    Option {pf : Proof // env.IsDefEq U Γ a b T ∧
      ProofWitness.Checks sig (fun _ => none) rules ctx hs pf (judgment U Γ a b T)} := do
  let pf ← compile (Γ := Γ) hs d
  if hit : ProofWitness.check sig (fun _ => none) rules ctx hs pf (judgment U Γ a b T) then
    return ⟨pf,LeanHypothetical.sound d (Γ := Γ) rfl,
      (ProofWitness.check_iff _ _ _ _ _ _ _).mp hit⟩
  else none

/-- No alternative proof can replace the one supplied by the compiler. -/
theorem translated_witness {Γ : List VExpr} {a b T : VExpr}
    (d : LeanHypothetical.Derives env U ⟨Γ.length,hyps Γ,eqJ a b T⟩)
    (hs : List Term) (sig : TermSignature) (rules : TheoremSignature) (ctx : Context)
    (out) (ok : translateDerivation (Γ := Γ) d hs sig rules ctx = some out) :
    compile (Γ := Γ) hs d = some out.val ∧
      Kernel.Derives sig (fun _ => none) rules ctx hs (judgment U Γ a b T) := by
  refine ⟨?_,out.property.2.derives⟩
  unfold translateDerivation at ok
  cases h : compile (Γ := Γ) hs d with
  | none => simp [h] at ok
  | some p =>
    simp only [h,Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    · cases ok
      rfl
    · contradiction

#print axioms translated_witness

/-- Transport the rule index along the checked reading of LeanLogic.module. -/
def fromSource (hs : List Term) (Γ : List VExpr)
    (t : JudgmentCalls.Tree (LeanLogicSearch.callSignature env U LeanLogicSearch.sourceRules)) :
    Option Proof :=
  let same := Option.some.inj (LeanLogicSearch.selected.symm.trans LeanLogicSource.rules_read)
  compileTree (env := env) (U := U) hs Γ
    (Eq.mp (congrArg (fun rs => JudgmentCalls.Tree (LeanLogicSearch.callSignature env U rs))
      same) t)

/-- Candidates from the checked reading of LeanLogic.module. Failure is
inconclusive. No assumptions or extra rules are inserted on failure. -/
def candidates [DecidablePred env.defeqs] (closed : LeanCore.EnvClosed env) (U : Nat)
    (hints : LeanLogicSearch.Hints) (n : Nat) (hs : List Term)
    (Γ : List VExpr) (a b T : VExpr) : List Proof :=
  (LeanLogicSearch.trees closed U hints n ⟨Γ.length,hyps Γ,eqJ a b T⟩).filterMap
    (fromSource hs Γ)

/-- A compiler hit records the original source judgment, as well as an
MM0 proof of its independently encoded conclusion. The latter is relative
to the supplied MM0 declarations. This direction needs no reflection
hypothesis for those declarations. -/
def translate [DecidablePred env.defeqs] (closed : LeanCore.EnvClosed env) (U : Nat)
    (hints : LeanLogicSearch.Hints) (n : Nat) (hs : List Term)
    (Γ : List VExpr) (a b T : VExpr) (sig : TermSignature)
    (rules : TheoremSignature) (ctx : Context) :
    Option {pf : Proof // env.IsDefEq U Γ a b T ∧
      ProofWitness.Checks sig (fun _ => none) rules ctx hs pf (judgment U Γ a b T)} :=
  let check := fun pf => ProofWitness.check sig (fun _ => none) rules ctx hs pf
    (judgment U Γ a b T)
  match h : (candidates closed U hints n hs Γ a b T).find? check with
  | none => none
  | some pf =>
    have checked : check pf = true := List.find?_some h
    have target := (ProofWitness.check_iff sig (fun _ => none) rules ctx hs pf
      (judgment U Γ a b T)).mp checked
    have mem := List.mem_of_find?_eq_some h
    have source : LeanLogicSource.answers env U LeanLogicSource.source
        ⟨Γ.length,hyps Γ,eqJ a b T⟩ := by
      obtain ⟨t,ht,_⟩ := List.mem_filterMap.mp mem
      exact ⟨_,LeanLogicSearch.selected,t,LeanLogicSearch.tree_sound closed U hints ht⟩
    some ⟨pf,(LeanLogicSource.transform_iff env U closed Γ a b T).mp source,target⟩

#print axioms translate

end Mettapedia.Languages.MM0.LeanLogic
