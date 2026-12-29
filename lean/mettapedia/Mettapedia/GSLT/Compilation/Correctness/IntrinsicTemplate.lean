module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
public import Mettapedia.OSLF.Syntax.AppliedPatternSignature

/-!
# Interpreting a template in the intrinsic pattern signature

A reader supplies a term indexed by the context at the use. Constructor
fields retain their order. A collection operation has as many fields
as the explicit members followed by the members of the supplied tail.
An explicit substitution acts by binding, eliminating one local.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IntrinsicTemplate

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Binding PatternPresentation Execution
open ScopedPatterns

variable {α : Type} {a d : ℕ}

abbrev At (ambient depth : ℕ) := Value (depth + ambient)
abbrev Read (α : Type) (ambient : ℕ) := (depth : ℕ) → α → Option (At ambient depth)

def localVar (ambient depth i : ℕ) : Option (At ambient depth) :=
  if h : i < depth + ambient then some (.var (varOfFin ⟨i,h⟩)) else none

def one (name : Option String) (b : At a (d+1)) : At a d :=
  Term.op (S := patSig) (.lamOp name)
    (.cons (castTermCtx (T := patSig) (congrArg ctxOf (Nat.add_right_comm d 1 a)) b) .nil)

def group (n : ℕ) (names : List String) (b : At a (d+n)) : At a d :=
  let along := (congrArg ctxOf (Nat.add_right_comm d n a)).trans (ctxOf_add (d+a) n)
  Term.op (S := patSig) (.multiLamOp n names)
    (.cons (castTermCtx (T := patSig) along b) .nil)

def plug (arg : At a d) (body : At a (d+1)) : At a d :=
  bind (extend arg) (castTermCtx (T := patSig) (congrArg ctxOf (Nat.add_right_comm d 1 a)) body)

def suffix (read : Read α a) (d : ℕ) (k : CollType) : Option α → Option (List (At a d))
  | none => some []
  | some slot => (read d slot).bind (project k)

mutual
def interpret (read : Read α a) (d : ℕ) : Template α → Option (At a d)
  | .unknown slot => read d slot
  | .bound i => localVar a d i
  | .node c fields => do
    let values ← interpretList read d fields
    return Term.op (S := patSig) (.applyOp c values.length) (pack values)
  | .bind name body => (interpret read (d+1) body).map (one name)
  | .bindMany n ns body => (interpret read (d+n) body).map (group n ns)
  | .openAt body arg => do
    let value ← interpret read d arg
    let under ← interpret read (d+1) body
    return plug value under
  | .carrier k fields last => do
    let vs ← interpretList read d fields
    let more ← suffix read d k last
    return Term.op (S := patSig) (.collOp k (vs ++ more).length none) (pack (vs ++ more))
termination_by structural code => code

def interpretList (read : Read α a) (d : ℕ) : List (Template α) → Option (List (At a d))
  | [] => some []
  | x :: xs => do
    let v ← interpret read d x
    let vs ← interpretList read d xs
    return v :: vs
termination_by structural codes => codes
end

@[simp] theorem erase_one (name : Option String) (b : At a (d+1)) :
    erase (one (d := d) (a := a) name b) = .lambda name (erase b) := by
  rw [one,erase,erase_castTermCtx]

@[simp] theorem erase_group (n : ℕ) (names : List String) (b : At a (d+n)) :
    erase (group (d := d) (a := a) n names b) = .multiLambda n names (erase b) := by
  simp only [group,erase,erase_castTermCtx]

@[simp] theorem erase_plug (arg : At a d) (b : At a (d+1)) :
    erase (plug (d := d) (a := a) arg b) = Substitution.instantiateBVar (erase arg) (erase b) := by
  rw [plug,erase_bind_extend,erase_castTermCtx]

variable (read : Read α a) (mark : Annotate α)

def view : Annotate (Option Pattern) :=
  fun x path d => (read d (mark x path d)).map erase

theorem suffix_exact (d : ℕ) (k : CollType) (path : List ℕ) (last : Option String) :
    (suffix read d k (last.map (fun x => mark x path d))).map
      (fun ts => (ts.map erase,(none : Option String))) =
    (useValues id).suffix k (last.map (fun x => view read mark x path d)) := by
  cases last with
  | none => rfl
  | some x =>
    simp only [Option.map_some,suffix,Writer.suffix,useValues,id_eq,view,Option.bind_eq_bind]
    cases read d (mark x path d) with
    | none => rfl
    | some t =>
      rw [Option.bind_some,Option.map_some,Option.bind_some]
      have h := congrArg (Option.map (fun ts => (ts,(none : Option String)))) (erase_project k t)
      rw [Option.map_map] at h
      rw [show (fun ts : List (At a d) => (ts.map erase,(none : Option String))) =
        (fun ts => (ts,(none : Option String))) ∘ List.map erase from rfl, h]
      cases erase t <;> try rfl
      rename_i actual vs rest
      cases rest <;> try rfl
      simp only [closedElements]
      split <;> rfl

mutual
theorem sound : ∀ (path : List ℕ) (d : ℕ) (p : Pattern), p.isWellScopedAt (d+a) →
    (interpret read d (lowerAt mark path d p)).map erase =
      build (useValues id) (lowerAt (view read mark) path d p)
  | path,d,.fvar x,_ => rfl
  | _,d,.bvar i,h => by
    have fits : i < d+a := of_decide_eq_true h
    simp [lowerAt,interpret,localVar,fits,erase,varIndex_varOfFin,build]
  | path,d,.apply label ps,h => by
    simp only [lowerAt,interpret,build,← list_sound path d 0 ps h]
    cases interpretList read d (lowerList mark path d 0 ps) <;>
      simp [erase,erase_pack]
  | path,d,.lambda name b,h => by
    rw [Pattern.isWellScopedAt,Nat.add_right_comm d a 1] at h
    simp only [lowerAt,interpret,build,← sound (path ++ [0]) (d+1) b h]
    cases interpret read (d+1) (lowerAt mark (path ++ [0]) (d+1) b) <;> simp
  | path,d,.multiLambda n names b,h => by
    rw [Pattern.isWellScopedAt,Nat.add_right_comm d a n] at h
    simp only [lowerAt,interpret,build,← sound (path ++ [0]) (d+n) b h]
    cases interpret read (d+n) (lowerAt mark (path ++ [0]) (d+n) b) <;> simp
  | path,d,.subst b v,h => by
    rw [Pattern.isWellScopedAt,Nat.add_right_comm d a 1,Bool.and_eq_true] at h
    simp only [lowerAt,interpret,build,← sound (path ++ [0]) (d+1) b h.1,
      ← sound (path ++ [1]) d v h.2]
    cases interpret read (d+1) (lowerAt mark (path ++ [0]) (d+1) b) <;>
      cases interpret read d (lowerAt mark (path ++ [1]) d v) <;> simp
  | path,d,.collection k items rest,h => by
    simp only [lowerAt,interpret,build,← list_sound path d 0 items h,
      ← suffix_exact read mark d k (path ++ [items.length]) rest]
    cases interpretList read d (lowerList mark path d 0 items) <;>
      cases suffix read d k (rest.map fun x => mark x (path ++ [items.length]) d) <;>
      simp [erase,erase_pack]
termination_by structural _ _ p _ => p

theorem list_sound : ∀ (path : List ℕ) (d i : ℕ) (ps : List Pattern), Pattern.isWellScopedListAt (d+a) ps →
    (interpretList read d (lowerList mark path d i ps)).map (List.map erase) =
      buildList (useValues id) (lowerList (view read mark) path d i ps)
  | _,_,_,[],_ => rfl
  | path,d,i,p::ps,h => by
    rw [Pattern.isWellScopedListAt,Bool.and_eq_true] at h
    simp only [lowerList,interpretList,buildList,← sound (path ++ [i]) d p h.1,
      ← list_sound path d (i+1) ps h.2]
    cases interpret read d (lowerAt mark (path ++ [i]) d p) <;>
      cases interpretList read d (lowerList mark path d (i+1) ps) <;> rfl
termination_by structural _ _ _ ps _ => ps
end

end Mettapedia.GSLT.Compilation.Correctness.IntrinsicTemplate
