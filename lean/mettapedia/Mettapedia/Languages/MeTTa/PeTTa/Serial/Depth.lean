module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Cases
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameEntry

/-!
# Finite depth for recursive calls of a serial PeTTa program

A queue can grow during traversal. A successful evaluation still
has finite depth. Inversion through a continuation preserves an upper
bound on that depth, and entering the next equation decreases it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial.Depth

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Program matchValue matchBinding)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s t : State} {b : Subst} {i : Nat} {xs : List Atom} {out : Atom}

open Serial (Plan eval plan expressionPlan Invokes Finishes execute sequence FunctionAt)
open EagerDFS (Control)
open SpaceSemantics (Cases selectCase)
variable {c d : Control} {f : EagerDFS.Frame} {arg arg₂ arg₃ bodyAt pat headAt result : Atom}
    {headName : String} {input output : List Atom} {fuel : Nat}

def Within (p : Program) (fuel : Nat) (s : State) (c : Control) (t : State) (out : Atom) :=
  ∃ depth, depth ≤ fuel ∧ ∃ m, eval p depth m s c = .ok (t,[out])

abbrev GivesAt (p : Program) (fuel : Nat) (s : State) (b : Subst) (e : Atom) (t : State)
    (out : Atom) := Within p fuel s (.evaluate b e) t out

def Calls (p : Program) (fuel : Nat) (s : State) (name : String) (xs : List Atom)
    (t : State) (out : Atom) :=
  ∃ b i, Within p fuel s (.arguments b (.function name) [] xs i) t out

theorem Within.finished (run : Within p fuel s c t out) : Finishes p s c t [out] :=
  let ⟨depth,_,ok⟩ := run
  ⟨depth,ok⟩

theorem bounded (run : Invokes p s headName input t [out]) :
    ∃ fuel, Calls p fuel s headName input t out := by
  obtain ⟨b,i,depth,ok⟩ := run
  exact ⟨depth,b,i,depth,le_rfl,ok⟩

theorem Calls.positive (run : Calls p fuel s headName input t out) : 0 < fuel := by
  obtain ⟨_,_,_|k,le,_,ok⟩ := run
  · contradiction
  · omega

theorem Calls.step {args : List Atom}
    (run : Calls p (fuel+1) s headName input t out)
    (entry : Definition p headName args bodyAt)
    (bound : matchValue.matchValues [] args input = some b) :
    GivesAt p fuel s b bodyAt t out := by
  obtain ⟨env,i,_|k,le,m,ok⟩ := run
  · contradiction
  have dispatch : FunctionAt p headName input.length := Eval.matchValues_length bound ▸ entry.dispatch
  simp only [eval,plan,Serial.application,dite_eq_left dispatch.ordinary,
    dite_eq_right (Bool.eq_false_iff.mp dispatch.authored),dite_eq_left dispatch.saturated,
    execute] at ok
  rw [entry.select,bound] at ok
  exact ⟨k,by omega,m,ok⟩

theorem Within.jump (run : Within p fuel s c t out)
    (shape : ∃ edge, plan p s c = .jump d edge) : Within p fuel s d t out := by
  obtain ⟨_|k,le,m,ok⟩ := run
  · contradiction
  obtain ⟨_,eq⟩ := shape
  simp only [eval,eq,execute] at ok
  exact ⟨k,by omega,m,ok⟩

theorem Within.push (run : Within p fuel s c t out)
    (shape : ∃ edge, plan p s c = .push d f edge) :
    ∃ (u : State) (v : Atom) (tail : List Control), Finishes p s d u [v] ∧
      Serial.resumeOne u v f = some tail ∧
      ∃ depth, depth ≤ fuel ∧ ∃ m, Serial.sequence (eval p depth) m u tail = .ok (t,[out]) := by
  obtain ⟨_|k,le,m,ok⟩ := run
  · contradiction
  obtain ⟨_,eq⟩ := shape
  simp only [eval,eq,execute] at ok
  split at ok
  · contradiction
  rename_i u answers first
  rcases answers with _ | ⟨v,_ | ⟨_,_⟩⟩
  · simp [Serial.dispatch,Serial.resume,Serial.sequence] at ok
  · rw [Serial.dispatch,Serial.resume] at ok
    split at ok
    · exact ⟨u,v,_,⟨k,.argument,first⟩,by assumption,k,by omega,m,ok⟩
    · contradiction
  · contradiction

theorem binding (run : GivesAt p fuel s b (form "let" [pat,arg,bodyAt]) t out) :
    ∃ (u : State) (value : Atom) (env : Subst),
      Gives p s b arg u value ∧ matchBinding b pat value = some env ∧
      GivesAt p fuel u env bodyAt t out := by
  obtain ⟨u,v,cs,first,hand,k,le,m,next⟩ := run.push (d := .evaluate b arg)
    (f := .bind b pat bodyAt) (by exact ⟨_,rfl⟩)
  simp only [Serial.resumeOne,Option.some.injEq] at hand
  subst cs
  cases eq : matchBinding b pat v with
  | none => simp [eq,Serial.sequence] at next
  | some bound =>
    rw [eq] at next
    exact ⟨_,_,_,first,eq,k,le,m,next⟩

theorem casesOf {cases : Cases} {rs : List Atom}
    (run : GivesAt p fuel s b (form "case" [arg,.expression rs]) t out)
    (parsed : Eval.readCases rs = some cases) :
    ∃ (u : State) (value : Atom) (env : Subst) (body : Atom),
      Gives p s b arg u value ∧ selectCase b value cases = some (env,body) ∧
      GivesAt p fuel u env body t out := by
  have shape : ∃ edge, plan p s (.evaluate b (form "case" [arg,.expression rs])) =
      .push (.evaluate b arg) (.select b cases) edge := by
    have jump : Serial.Push p s (.evaluate b (form "case" [arg,.expression rs]))
        (.evaluate b arg) (.select b cases) := ⟨.case_enter rfl parsed,fun _ => .case_enter parsed⟩
    refine ⟨jump,?_⟩
    simp only [plan,form,expressionPlan]
    split <;> simp_all
  obtain ⟨u,v,cs,first,hand,k,le,m,next⟩ := run.push shape
  simp only [Serial.resumeOne,Option.some.injEq] at hand
  subst cs
  cases eq : selectCase b v cases with
  | none => simp [eq,Serial.sequence] at next
  | some pair =>
    obtain ⟨env,body⟩ := pair
    rw [eq] at next
    exact ⟨_,_,_,_,first,eq,k,le,m,next⟩

theorem lets {bs : List Atom}
    (run : GivesAt p fuel s b (form "let*" [.expression bs,bodyAt]) t out)
    (expansion : Eval.nestedLets bs bodyAt = some result) :
    GivesAt p fuel s b result t out := by
  apply run.jump
  have jump : Serial.Jump p s (.evaluate b (form "let*" [.expression bs,bodyAt]))
      (.evaluate b result) := ⟨.let_star rfl expansion,fun _ => .let_star expansion⟩
  refine ⟨jump,?_⟩
  simp only [plan,form,expressionPlan]
  split <;> simp_all

theorem Within.argStep
    (run : Within p fuel s (.arguments b (.function headName) (arg::input) xs i) t out)
    (strict : EagerDFS.rawArgument p (.function headName) i = false) :
    ∃ u value, Gives p s b arg u value ∧
      Within p fuel u (.arguments b (.function headName) input (xs++[value]) (i+1)) t out := by
  obtain ⟨_,_,_,first,hand,ok⟩ := run.push (d := .evaluate b arg)
    (f := .argument b (.function headName) input xs i)
    (by rw [plan,Serial.nextArgument,dite_eq_right (Bool.eq_false_iff.mp strict)];exact ⟨_,rfl⟩)
  cases hand
  exact ⟨_,_,first,ok⟩

theorem enter (entry : FunctionAt p headName input.length)
    (ordinary : DeclarativeSpec.controlForm (form headName input) = false)
    (run : GivesAt p fuel s b (form headName input) t out) :
    Within p fuel s (.arguments b (.function headName) input [] 0) t out := by
  apply run.jump
  have known : (Eval.ioHead headName || StdLib.known headName ||
      p.equations.any (·.head == headName)) = true := by rw [entry.present,Bool.or_true]
  have move : Jump p s (.evaluate b (form headName input))
      (.arguments b (.function headName) input [] 0) :=
    ⟨.call_enter rfl ordinary known, fun _ =>
      .call_enter ((control_agreement _).trans ordinary) known⟩
  refine ⟨move,?_⟩
  rw [plan]
  change expressionPlan p s b (.expression (.symbol headName :: input)) = _
  rw [expressionPlan]
  · unfold form at ordinary
    rw [headed,dite_eq_left ordinary,dite_eq_left known]
    rfl
  all_goals intros; subst headName; subst input; contradiction

theorem triple (entry : FunctionAt p headName 3)
    (ordinary : DeclarativeSpec.controlForm (form headName [arg,arg₂,arg₃]) = false)
    (run : GivesAt p fuel s b (form headName [arg,arg₂,arg₃]) t out) :
    ∃ (u : State) (x : Atom) (v : State) (y : Atom) (w : State) (z : Atom),
      Gives p s b arg u x ∧ Gives p u b arg₂ v y ∧ Gives p v b arg₃ w z ∧
      Calls p fuel w headName [x,y,z] t out := by
  have body := enter entry ordinary run
  obtain ⟨_,_,first,more⟩ := body.argStep (entry.eager 0 (by decide))
  obtain ⟨_,_,second,more⟩ := more.argStep (entry.eager 1 (by decide))
  obtain ⟨_,_,third,tail⟩ := more.argStep (entry.eager 2 (by decide))
  exact ⟨_,_,_,_,_,_,first,second,third,_,_,tail⟩


theorem inspectCases {cases : SpaceSemantics.Cases}
    (call : GivesAt p fuel s b (Serial.casesOn arg cases) t out) :
    ∃ (u : State) (value : Atom) (env : Subst) (body : Atom),
      Gives p s b arg u value ∧ SpaceSemantics.selectCase b value cases = some (env,body) ∧
      GivesAt p fuel u env body t out :=
  casesOf call (Eval.read_cases_encoded cases)

end Mettapedia.Languages.MeTTa.PeTTa.Serial.Depth
