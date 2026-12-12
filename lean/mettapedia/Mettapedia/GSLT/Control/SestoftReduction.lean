module

public import Mettapedia.OSLF.MeTTaIL.Substitution

/-! # Sestoft's seven trace-producing big-step reductions

The clauses follow sections 7.1--7.7 of Sestoft, *Demonstrating Lambda
Calculus Reduction* (2002). They first evaluate the operator under the
indicated subsidiary. Abstraction and neutral results have different
premises. The recorder can expose the contracted redex or its beta witness.
Open names, de Bruijn indices and the fixture's inert constant are included.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.Sestoft
open Mettapedia.OSLF.MeTTaIL Syntax Substitution
variable {E : Type}

inductive Reading where
  | byName | byValue | headSpine | applicative | normal | hybridNormal | hybridApplicative
  deriving DecidableEq, Repr

def Reading.key : Reading → String
  | .byName => "ByName" | .byValue => "ByValue" | .headSpine => "HeadSpine"
  | .applicative => "Applicative" | .normal => "Normal" | .hybridNormal => "HybridNormal"
  | .hybridApplicative => "HybridApplicative"

def Reading.subsidiary : Reading → Reading
  | .normal => .byName | .hybridNormal => .headSpine | .hybridApplicative => .byValue | m => m

def Reading.underBinder : Reading → Bool
  | .byName | .byValue => false | _ => true

def Reading.strictBeta : Reading → Bool
  | .byValue | .applicative | .hybridApplicative => true | _ => false

def Reading.finishHead : Reading → Bool
  | .normal | .hybridNormal | .hybridApplicative => true | _ => false

def Reading.finishArg : Reading → Bool
  | .byName | .headSpine => false | _ => true

def app (swapped : Bool) (f a : Pattern) := Pattern.apply "App" (if swapped then [a,f] else [f,a])
def lam (display : Option String) (b : Pattern) := Pattern.apply "Lam" [.lambda display b]

inductive Term (s : Bool) : Pattern → Prop where
  | free (x : String) : Term s (.fvar x)
  | bound (i : Nat) : Term s (.bvar i)
  | ok : Term s (.apply "Ok" [])
  | abs {b} (d : Option String) (body : Term s b) : Term s (lam d b)
  | apply {f a} (function : Term s f) (argument : Term s a) : Term s (app s f a)

theorem Term.lift {s t} (term : Term s t) (cut by_ : Nat) : Term s (liftBVars cut by_ t) := by
  induction term generalizing cut with
  | free => exact .free _
  | bound i =>
    rw [liftBVars]; split <;> exact .bound _
  | ok => exact .ok
  | abs d _ ih =>
    simpa [lam,liftBVars,liftBVarsList] using Term.abs d (ih (cut+1))
  | apply _ _ f a =>
    cases s <;> simpa [app,liftBVars,liftBVarsList] using Term.apply (f cut) (a cut)

theorem Term.substitute {s t u} (term : Term s t) (arg : Term s u) (cut : Nat) : Term s (instantiateBVarAt cut u t) := by
  induction term generalizing cut with
  | free x => simpa [instantiateBVarAt] using (Term.free (s := s) x)
  | bound i =>
    rw [instantiateBVarAt]; split
    · exact .bound _
    · split
      · exact arg.lift 0 cut
      · exact .bound _
  | ok => simpa [instantiateBVarAt] using (Term.ok (s := s))
  | abs d _ ih => simpa [lam,instantiateBVarAt] using Term.abs d (ih (cut+1))
  | apply _ _ f a => cases s <;> simpa [app,instantiateBVarAt] using Term.apply (f cut) (a cut)

inductive Neutral (s : Bool) : Pattern → Prop where
  | free (x : String) : Neutral s (.fvar x)
  | bound (i : Nat) : Neutral s (.bvar i)
  | ok : Neutral s (.apply "Ok" [])
  | apply {f} (head : Neutral s f) (a : Pattern) : Neutral s (app s f a)

def abs? : Pattern → Option (Option String × Pattern)
  | .apply "Lam" [.lambda label b] => some (label,b)
  | _ => none

theorem abs?_eq {t b d} : abs? t = some (d,b) ↔ t = lam d b := by
  constructor
  · intro h; unfold abs? at h; split at h <;> cases h; rfl
  · rintro rfl; rfl

theorem Neutral.noAbs {s t} (h : Neutral s t) : abs? t = none := by cases h <;> rfl

theorem Neutral.function {s f a} (h : Neutral s (app s f a)) : Neutral s f := by
  generalize eq : app s f a = t at h
  cases h <;> cases s <;> simp [app] at eq
  all_goals obtain ⟨rfl,rfl⟩ := eq; assumption

theorem Term.body {s d b} (h : Term s (lam d b)) : Term s b := by
  generalize eq : lam d b = t at h
  cases h <;> simp [lam,app] at eq
  obtain ⟨rfl,rfl⟩ := eq; assumption

abbrev Answer (E : Type) := Option (List E × Pattern)
abbrev Calls (E : Type) := Reading → Pattern → Answer E
abbrev Record (E : Type) := Option String → Pattern → Pattern → E

def inject (t : Pattern) : Answer E := some ([],t)

def resume (r : Answer E) (k : Pattern → Answer E) : Option (List E × Pattern) := do
  let (w,t) ← r
  let (z,v) ← k t
  return (w ++ z,v)

def optional (use : Bool) (call : Calls E) (m : Reading) (t : Pattern) := if use then call m t else inject t

def application (s : Bool) (event : Record E) (call : Calls E) (m : Reading) (f a : Pattern) : Answer E :=
  resume (call m.subsidiary f) fun v =>
    match abs? v with
    | some (display,b) =>
      resume (optional m.strictBeta call m a) fun u =>
        (call m (instantiateBVar u b)).map fun (w,z) => (event display b u :: w,z)
    | none =>
      resume (optional m.finishHead call m v) fun g =>
        (optional m.finishArg call m a).map fun (w,u) => (w,app s g u)

def equation (s : Bool) (event : Record E) (call : Calls E) (m : Reading) (t : Pattern) : Answer E :=
  match t with
  | .apply "Lam" [.lambda display b] =>
    if m.underBinder then (call m b).map (fun (w,v) => (w,lam display v)) else inject t
  | .apply "App" [x,y] => if s then application s event call m y x else application s event call m x y
  | _ => inject t

def evaluate (s : Bool) (event : Record E) : Nat → Calls E
  | 0,_,_ => none
  | n+1,m,t => equation s event (evaluate s event n) m t

/-- Finite big-step convergence; the index bounds nested invocations. -/
def Returns (s : Bool) (event : Record E) (m : Reading) (t : Pattern) (w : List E) (v : Pattern) :=
  ∃ n, evaluate s event n m t = some (w,v)

def HeadForm (s : Bool) (t : Pattern) := (∃ d b, t = lam d b) ∨ Neutral s t
def Admissible (s : Bool) (call : Calls E) := ∀ m t w v, Term s t → call m t = some (w,v) →
  Term s v ∧ HeadForm s v ∧ (Neutral s t → Neutral s v)

private theorem optional_result {s : Bool} {call : Calls E} (ok : Admissible s call) {use m t w v}
    (term : Term s t) (read : optional use call m t = some (w,v)) : Term s v ∧ (Neutral s t → Neutral s v) := by
  cases use with
  | false => cases read; exact ⟨term,id⟩
  | true =>
    obtain ⟨vTerm,_,pres⟩ := ok _ _ _ _ term read
    exact ⟨vTerm,pres⟩

private theorem application_result {s : Bool} (event : Record E) {call : Calls E} (ok : Admissible s call)
    {m f a w z} (ft : Term s f) (at_ : Term s a) (read : application s event call m f a = some (w,z)) :
    Term s z ∧ HeadForm s z ∧ (Neutral s (app s f a) → Neutral s z) := by
  unfold application resume at read
  obtain ⟨⟨wf,v⟩,first,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨vt,form_,preserve⟩ := ok _ _ _ _ ft first
  obtain ⟨⟨ws,u⟩,branch,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  cases view : abs? v with
  | some pair =>
    obtain ⟨display,b⟩ := pair
    simp only [view] at branch
    obtain rfl := abs?_eq.mp view
    obtain ⟨⟨_,arg⟩,argRun,more⟩ := Option.bind_eq_some_iff.mp branch
    obtain ⟨⟨_,_⟩,next,end_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,value⟩,answer,same⟩ := Option.map_eq_some_iff.mp next
    cases same
    cases end_
    obtain ⟨argType,_⟩ := optional_result ok at_ argRun
    obtain ⟨valueType,valueForm,_⟩ := ok _ _ _ _ (vt.body.substitute argType 0) answer
    exact ⟨valueType,valueForm,fun neu => by cases (preserve neu.function).noAbs⟩
  | none =>
    simp only [view] at branch
    have neutral : Neutral s v := form_.resolve_left (by rintro ⟨d,b,rfl⟩; cases view)
    obtain ⟨⟨_,g⟩,headRun,more⟩ := Option.bind_eq_some_iff.mp branch
    obtain ⟨⟨_,_⟩,next,end_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,val⟩,argRun,same⟩ := Option.map_eq_some_iff.mp next
    cases same
    cases end_
    obtain ⟨gt,gNeutral⟩ := optional_result ok vt headRun
    obtain ⟨argType,_⟩ := optional_result ok at_ argRun
    exact ⟨.apply gt argType,.inr (.apply (gNeutral neutral) _),fun _ => .apply (gNeutral neutral) _⟩

theorem equation_admissible (s : Bool) (event : Record E) (call : Calls E) (ok : Admissible s call) :
    Admissible s (equation s event call) := by
  intro m t w v type read
  cases type with
  | free | bound | ok =>
    cases read
    first | exact ⟨.free _,.inr (.free _),id⟩ | exact ⟨.bound _,.inr (.bound _),id⟩ | exact ⟨.ok,.inr .ok,id⟩
  | abs d body =>
    simp only [equation,lam] at read
    split at read
    · obtain ⟨⟨_,_⟩,h,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      exact ⟨.abs d (ok _ _ _ _ body h).1,.inl ⟨_,_,rfl⟩,fun neu => by cases neu.noAbs⟩
    · cases read; exact ⟨.abs d body,.inl ⟨_,_,rfl⟩,id⟩
  | apply ft at_ =>
    exact application_result event ok ft at_ (m := m) (by cases s <;> exact read)

theorem evaluate_admissible (s : Bool) (event : Record E) (n : Nat) : Admissible s (evaluate s event n) := by
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih => exact equation_admissible s event _ ih

end Mettapedia.GSLT.Control.Sestoft
