module

public import Mettapedia.Languages.MM0.LeanLogic.Compiler
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresKernel

/-!
# Translating implicit Lean core derivations

The supplied contexts are the original citations in typed form. Their
canonical names are used when replaying the source graph. The producer
uses the already translated children to recover the MM0 arguments, once
per node, in order. It never searches for another proof of the goal.

Only successful source replay and independent MM0 checking issue a result.
The table for the source calculus is fixed by the environment. The target
environment facts are explicit hypotheses of the MM0 proof.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.Implicit

open Lean4Lean
open Mettapedia.Logic.TierZero (Kid)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.LogicalFramework (Frame Tm givenTm matcherOf IsGiven)
open Mettapedia.Logic.TierZero.ProofReconstruction (checkImplicit)
open LeanHypothetical (LVal)

abbrev Node := LeanCore.RuleName × List Kid

inductive Entry where
  | given (Γ : List VExpr)
  | lookup (Γ : List VExpr) (i : Nat) (type : VExpr) (pf : Proof)
  | level (a b : VLevel) (pf : Proof)
  | eq (Γ : List VExpr) (a b T : VExpr) (pf : Proof)

def arg (x : String) (e : VExpr) : String × Nat × LVal := (x,0,.expr e)
def body (x : String) (e : VExpr) : String × Nat × LVal := (x,1,.expr e)
def lvl (x : String) (l : VLevel) : String × Nat × LVal := (x,0,.level l)

def core (U : Nat) (Γ : List VExpr) (name : String) (xs : List (String × Nat × LVal))
    (ps : List Proof) (a b T : VExpr) : Option Entry := do
  return .eq Γ a b T (← authored U Γ name (LeanHypothetical.asg xs) ps)

def stepCore (U : Nat) : String → List Entry → Option Entry
  | "lean:lookup.here",[.given (A::Γ)] => do
    return .lookup (A::Γ) 0 A.lift (← Instantiation.nameLookup (A::Γ) 0)
  | "lean:lookup.there",[.lookup Γ i A h,.given (B::Δ)] => do
    let T ← Γ[i]?
    let pf := fire .there [names Γ.length i,fresh Γ.length,context Γ,
      domain (Γ.length-i-1) T,domain Γ.length B] [h]
    return .lookup (B::Δ) (i+1) A.lift pf
  | "lean:var",[.lookup Γ i A h] =>
    core U Γ "Var" [arg "x" (.bvar i),arg "T" A] [h] (.bvar i) (.bvar i) A
  | "lean:sort",[.given Γ,.level l m h] =>
    core U Γ "SortEq" [lvl "l" l,lvl "m" m] [h] (.sort l) (.sort m) (.sort (.succ l))
  | "lean:symm",[.eq Γ a b T h] =>
    core U Γ "Symm" [arg "a" a,arg "b" b,arg "T" T] [h] b a T
  | "lean:trans",[.eq Γ a b T h,.eq _ _ c _ k] =>
    core U Γ "Trans" [arg "a" a,arg "b" b,arg "c" c,arg "T" T] [h,k] a c T
  | "lean:app",[.eq Γ f g (.forallE A B) h,.eq _ a c _ k] =>
    core U Γ "App" [arg "f" f,arg "g" g,arg "a" a,arg "c" c,arg "A" A,body "B" B]
      [h,k] (.app f a) (.app g c) (B.inst a)
  | "lean:lam",[.eq Γ A C (.sort u) h,.eq _ b d B k] =>
    core U Γ "Lam" [arg "A" A,arg "C" C,lvl "u" u,body "b" b,body "d" d,body "B" B]
      [h,k] (.lam A b) (.lam C d) (.forallE A B)
  | "lean:pi",[.eq Γ A C (.sort u) h,.eq _ b d (.sort v) k] =>
    core U Γ "Pi" [arg "A" A,arg "C" C,lvl "u" u,lvl "v" v,body "b" b,body "d" d]
      [h,k] (.forallE A b) (.forallE C d) (.sort (.imax u v))
  | "lean:conv",[.eq Γ A B (.sort u) h,.eq _ a b _ k] =>
    core U Γ "Conv" [arg "A" A,arg "B" B,lvl "u" u,arg "e" a,arg "f" b]
      [h,k] a b B
  | "lean:beta",[.eq _ e _ B h,.eq Γ a _ A k] =>
    core U Γ "Beta" [arg "A" A,body "e" e,body "B" B,arg "a" a]
      [h,k] (.app (.lam A e) a) (e.inst a) (B.inst a)
  | "lean:eta",[.eq Γ e _ (.forallE A B) h] =>
    core U Γ "Eta" [arg "e" e,arg "A" A,body "B" B]
      [h] (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)
  | "lean:proof-irrel",[.eq Γ p _ _ h,.eq _ a _ _ k,.eq _ b _ _ j] =>
    core U Γ "ProofIrrel" [arg "p" p,arg "h" a,arg "k" b] [h,k,j] a b p
  | _,_ => none

def levels (children : List Entry) : Option (List VLevel × List VLevel × List Proof) := do
  let xs ← children.mapM fun
    | .level l m p => some (l,m,p)
    | _ => none
  return (xs.map Prod.fst,xs.map (·.2.1),xs.map (·.2.2))

def step (env : VEnv) (U : Nat) (hs : List Term) :
    LeanCore.RuleName → List Entry → Option Entry
  | .core name,cs => stepCore U name cs
  | .level a b,[] => do return .level a b (← Universe.prove U a b)
  | .const c,.given Γ::cs => do
    let ci ← env.constants c
    let (ls,ms,ks) ← levels cs
    return .eq Γ (.const c ls) (.const c ms) (ci.type.instL ls)
      (← external U Γ hs (.const c ci.uvars) (ci,ls,ms) ks)
  | .extra df,.given Γ::cs => do
    let (ls,_,ks) ← levels cs
    return .eq Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
      (← external U Γ hs (.defeq df.uvars) (df,ls) ks)
  | _,_ => none

def fetch (contexts : List (List VExpr)) (done : Array Entry) : Kid → Option Entry
  | .hyp i => contexts[i]?.map Entry.given
  | .node i => done[i]?

section
variable (env : VEnv) (U : Nat) (hs : List Term) (contexts : List (List VExpr))

def record : Array Entry → List Node → Option (Array Entry)
  | done, [] => some done
  | done, (r,refs) :: rest => do
    let children ← refs.mapM (fetch contexts done)
    let e ← step env U hs r children
    record (done.push e) rest

/-- Each reference names the position in the original prefix, including
the case where two different occurrences name the same earlier entry. -/
def resolves (prior : List Entry) : Kid → Entry → Prop
  | .hyp i, entry => contexts[i]?.map Entry.given = some entry
  | .node i, entry => prior[i]? = some entry

theorem ordered {refs : List Kid} {done : Array Entry} {children : List Entry}
    (read : refs.mapM (fetch contexts done) = some children) :
    List.Forall₂ (resolves contexts done.toList) refs children := by
  induction refs generalizing children with
  | nil => simp at read; subst children; exact .nil
  | cons k ks ih =>
    cases h : fetch contexts done k with
    | none => simp [List.mapM_cons,h] at read
    | some e =>
      cases h' : ks.mapM (fetch contexts done) with
      | none => simp [List.mapM_cons,h,h'] at read
      | some es =>
        simp [List.mapM_cons,h,h'] at read
        subst children
        exact .cons (by cases k <;> simpa [fetch,resolves] using h) (ih h')

/-- All translated nodes occupy the same slots as their source nodes.
An entry can use only its own prefix and supplied hypotheses. -/
inductive Recorded : List Entry → List Node → List Entry → Prop where
  | nil (prior : List Entry) : Recorded prior [] []
  | cons {prior : List Entry} {r : LeanCore.RuleName} {refs : List Kid} {children : List Entry}
      {entry : Entry} {rest : List Node} {tail : List Entry} :
      List.Forall₂ (resolves contexts prior) refs children →
      step env U hs r children = some entry →
      Recorded (prior ++ [entry]) rest tail →
      Recorded prior ((r,refs)::rest) (entry::tail)

theorem record_order {graph : List Node} {done final : Array Entry}
    (hit : record env U hs contexts done graph = some final) :
    ∃ entries, final.toList = done.toList ++ entries ∧
      entries.length = graph.length ∧ Recorded env U hs contexts done.toList graph entries := by
  induction graph generalizing done with
  | nil =>
    simp [record] at hit
    subst final
    exact ⟨[],by simp,rfl,.nil _⟩
  | cons head rest ih =>
    obtain ⟨r,refs⟩ := head
    cases read : refs.mapM (fetch contexts done) with
    | none => simp [record,read] at hit
    | some children =>
      cases made : step env U hs r children with
      | none => simp [record,read,made] at hit
      | some e =>
        simp [record,read,made] at hit
        obtain ⟨tail,shape,size,next⟩ := ih hit
        rw [Array.toList_push] at shape next
        exact ⟨e::tail,by simpa using shape,by simp [size],.cons (ordered _ read) made next⟩

theorem shared {prior : List Entry} {k : Kid} {e f : Entry}
    (first : resolves contexts prior k e) (second : resolves contexts prior k f) : e = f := by
  cases k <;> exact Option.some.inj (first.symm.trans second)

theorem earlier {prior : List Entry} {i : Nat} {e : Entry}
    (h : resolves contexts prior (.node i) e) : i < prior.length :=
  List.getElem?_eq_some_iff.mp h |>.choose

def visit (graph : List Node) (root : Kid) : Option Proof := do
  let done ← record env U hs contexts #[] graph
  let .eq _ _ _ _ pf ← fetch contexts done root | none
  return pf

theorem visit_order {graph : List Node} {root : Kid} {pf : Proof}
    (hit : visit env U hs contexts graph root = some pf) :
    ∃ entries Γ a b T, entries.length = graph.length ∧
      Recorded env U hs contexts [] graph entries ∧
      resolves contexts entries root (.eq Γ a b T pf) := by
  cases done : record env U hs contexts #[] graph with
  | none => simp [visit,done] at hit
  | some es =>
    obtain ⟨entries,shape,size,data⟩ := record_order _ _ _ _ done
    simp at shape
    subst entries
    cases read : fetch contexts es root with
    | none => simp [visit,done,read] at hit
    | some e =>
      cases e <;> simp [visit,done,read] at hit
      rename_i Γ a b T h
      subst pf
      refine ⟨es.toList,Γ,a,b,T,size,data,?_⟩
      cases root with
      | hyp i =>
        simp [fetch] at read
      | node i =>
        change es.toList[i]? = _
        rw [Array.getElem?_toList]
        exact read
end

#print axioms visit_order

def citation (Γ : List VExpr) : Tm :=
  givenTm (LeanCore.encCtx (LeanCore.levels Γ.length) Γ)

def translate {env : VEnv} [DecidablePred env.defeqs] (closed : LeanCore.EnvClosed env)
    (fr : Frame) (U : Nat) (contexts : List (List VExpr)) (graph : List Node) (root : Kid)
    (hs : List Term) (Γ : List VExpr) (a b T : VExpr) (sig : Kernel.TermSignature)
    (rules : Kernel.TheoremSignature) (ctx : Kernel.Context) :
    Option {pf : Proof // env.IsDefEq U Γ a b T ∧
      Kernel.ProofWitness.Checks sig (fun _ => none) rules ctx hs pf (judgment U Γ a b T)} := do
  let m := matcherOf (LeanCore.leanTable env U) fr (LeanCore.leanTable_determined env U)
  if source : checkImplicit m (contexts.map citation) graph root (LeanCore.encJ Γ a b T) then
    let pf ← visit env U hs contexts graph root
    if target : Kernel.ProofWitness.check sig (fun _ => none) rules ctx hs pf (judgment U Γ a b T) then
      have given : ∀ g ∈ contexts.map citation, IsGiven g := by
        intro g hg
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
        exact ⟨_,rfl⟩
      have logic := (LeanCore.accepts_iff_isDefEq closed fr
        (LeanCore.levels_nodup Γ.length) (LeanCore.levels_length Γ.length) a b T).mp
          ⟨_,given,graph,root,source⟩
      return ⟨pf,logic,(Kernel.ProofWitness.check_iff _ _ _ _ _ _ _).mp target⟩
    else none
  else none

#print axioms translate
end Mettapedia.Languages.MM0.LeanLogic.Implicit
