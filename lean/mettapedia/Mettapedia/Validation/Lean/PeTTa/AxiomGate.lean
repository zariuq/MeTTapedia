module

public import Mettapedia.Validation.Lean.PeTTa.NamePath
public import Mettapedia.Languages.Lean.Spec.Env

/-!
# Which axiom can cross the publication boundary?

The caller selects the policy. At the final gate the checked declarations for a library axiom consist of its own constant, whereas another axiom also needs a row recording the additional assumption. Type formation and checking the canonical statement precede this decision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace AxiomGate

open _root_.Lean (Name)
open Mettapedia.Languages.Lean

inductive Profile
  | unrestricted
  | standard
  | sealed
  deriving DecidableEq

def Profile.name : Profile → Atom
  | .unrestricted => policyName "open"
  | .standard => policyName "standard"
  | .sealed => policyName "sealed"

def Profile.authority : Profile → Spec.AxiomPolicy
  | .unrestricted => {}
  | .standard => .standard
  | .sealed => { allowedAxioms := some [] }

theorem recognized {x : Atom} : Recognized x ↔ ∃ m : Profile, m.name = x := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.unrestricted,rfl⟩
    · exact ⟨.standard,rfl⟩
    · exact ⟨.sealed,rfl⟩
  · rintro ⟨m,rfl⟩
    cases m <;> simp [Profile.name,Recognized]

def constant (c ps ty : Atom) := form "Constant" [c,ps,ty]
def goal (c ps ty claims : Atom) := form "Axiom" [constant c ps ty,claims]
def barred (c : Atom) := form "Barred" [c]
def allow : Atom := .symbol "Allow"

def batch (c ps ty : Atom) (extra : Bool) : Atom :=
  .expression (constant c ps ty :: if extra then [assumption c] else [])

def answer (m : Profile) (c : Atom) (extra : Bool) :=
  match m with
  | .unrestricted => allow
  | .standard => if extra then barred c else allow
  | .sealed => barred c

def official : List Name := [Spec.propextName,Spec.choiceName,Spec.quotSoundName]

theorem permission (m : Profile) (n : Name) (c : Atom) (available : Spec.isQuotFamily n = false) :
    answer m c (decide (n ∉ official)) = allow ↔ Spec.axiomAllowed m.authority n false := by
  cases m with
  | unrestricted => simp [answer,Profile.authority,Spec.axiomAllowed,available]
  | sealed => simp [answer,Profile.authority,Spec.axiomAllowed,available,barred,allow,form]
  | standard =>
    simp [answer,Profile.authority,Spec.axiomAllowed,Spec.AxiomPolicy.standard,
      available,barred,allow,form,official,or_comm,or_left_comm]
    tauto

namespace Syntax

def roles := casesOn (.var "facts")
  [(singletonPattern (.var "_constant"),allow),
   (form "cons" [.var "_constant",singletonPattern (assumption (.var "c"))],barred (.var "c"))]

def rows : Cases :=
  [(policyName "open",allow),(policyName "sealed",barred (.var "c")),(policyName "standard",roles)]
def select := casesOn (.var "policy") rows
def shape := goal (.var "c") (.var "_ps") (.var "_t") (.var "_claims")
def body (wild : Atom) := casesOn (.var "goal") [(shape,select),(wild,allow)]
def args := [Atom.var "policy",.var "goal",.var "facts"]

def base (policy target facts : Atom) : Subst :=
  [("facts",facts),("goal",target),("policy",policy)]
def bound (c ps ty claims : Atom) (b : Subst) : Subst :=
  [("_claims",claims),("_t",ty),("_ps",ps),("c",c)] ++ b

end Syntax

structure Code (p : Program) : Prop where
  gate : ∃ wild, Definition p "kernel:permission" Syntax.args (Syntax.body wild)
  block : Serial.callable p "Barred" = false

variable {p : Program} {s t : State} {c ps ty claims response facts : Atom}
    {m : Profile} {extra : Bool}

open Syntax

theorem subject (policy facts c ps ty claims : Atom) :
    let b := base policy (goal c ps ty claims) facts
    matchValue b shape (goal c ps ty claims) = some (bound c ps ty claims b) := by
  intro b
  rw [shape,goal,goal,Serial.match_tuple (by decide)]
  simp only [matchValue.matchValues,constant,Serial.match_tuple (head := "Constant") (by decide),
    Serial.match_fresh (b := b) (name := "c") rfl,bind,Option.bind,
    Serial.match_fresh (b := ("c",c)::b) (name := "_ps") (by rfl),
    Serial.match_fresh (b := ("_ps",ps)::("c",c)::b) (name := "_t") (by rfl),
    Serial.match_fresh (b := ("_t",ty)::("_ps",ps)::("c",c)::b) (name := "_claims") (by rfl),
    bound,List.cons_append,List.nil_append]

theorem Code.target (code : Code p)
    (run : Invokes p s "kernel:permission" [m.name,goal c ps ty claims,facts] t [response]) :
    Gives p s (bound c ps ty claims (base m.name (goal c ps ty claims) facts))
      Syntax.select t response := by
  obtain ⟨wild,g⟩ := code.gate
  obtain ⟨_,_,env,action,input,chosen,step⟩ := Gives.casesOn
    (g.ternary_vars (by decide) (by decide) (by decide) run)
  obtain ⟨rfl,rfl⟩ := input.lookup (v := goal c ps ty claims) rfl
  change SpaceSemantics.selectCase (base m.name (goal c ps ty claims) facts) _ _ = _ at chosen
  rw [SpaceSemantics.selectCase,subject] at chosen
  cases chosen
  exact step


theorem entered {b : Subst} (code : Code p) (has : b.lookup "c" = some c)
    (action : Gives p s b (barred (.var "c")) t response) :
    t = s ∧ response = barred c := by
  obtain ⟨_,arg,result⟩ := Gives.unary rfl code.block action
  obtain ⟨rfl,rfl⟩ := arg.lookup has
  exact ⟨rfl,result⟩

theorem Code.standard {b : Subst} (code : Code p)
    (has : b.lookup "c" = some c) (unused : b.lookup "_constant" = none)
    (actual : b.lookup "facts" = some (batch c ps ty extra))
    (action : Gives p s b roles t response) :
    t = s ∧ response = answer .standard c extra := by
  obtain ⟨_,_,env,step,input,chosen,act⟩ := Gives.casesOn action
  obtain ⟨rfl,rfl⟩ := input.lookup actual
  cases extra with
  | false =>
    have hit : matchValue b (singletonPattern (.var "_constant")) (batch c ps ty false) =
        some (("_constant",constant c ps ty)::b) := by
      rw [batch,ite_eq_right (by decide),singletonPattern,Serial.match_cons_pair,
        Serial.match_fresh unused]
      with_unfolding_all rfl
    rcases Serial.select_cons chosen with ⟨_,rfl⟩ | ⟨miss,_⟩
    · exact act.symbol
    · cases miss.symm.trans hit
  | true =>
    rcases Serial.select_cons chosen with ⟨short,_⟩ | ⟨_,more⟩
    · obtain ⟨_,eq,_⟩ := Serial.singleton_match short
      cases eq
    obtain ⟨long,rfl⟩ := Serial.select_single more
    exact entered code (SpaceSemantics.matchValue_lookup_extends long _ _ has) act

theorem Code.answer (code : Code p)
    (run : Invokes p s "kernel:permission" [m.name,goal c ps ty claims,batch c ps ty extra] t [response]) :
    t = s ∧ response = AxiomGate.answer m c extra := by
  obtain ⟨_,_,env,step,input,chosen,act⟩ := Gives.casesOn (code.target run)
  obtain ⟨rfl,rfl⟩ := input.lookup (v := m.name) rfl
  cases m with
  | unrestricted =>
    have picked : (env,step) =
        (bound c ps ty claims (base Profile.unrestricted.name (goal c ps ty claims) (batch c ps ty extra)),allow) :=
      Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
    cases picked
    exact act.symbol
  | sealed =>
    have picked : (env,step) =
        (bound c ps ty claims (base Profile.sealed.name (goal c ps ty claims) (batch c ps ty extra)),barred (.var "c")) :=
      Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
    cases picked
    exact entered code rfl act
  | standard =>
    have picked : (env,step) =
        (bound c ps ty claims (base Profile.standard.name (goal c ps ty claims) (batch c ps ty extra)),roles) :=
      Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
    cases picked
    exact code.standard (ps := ps) (ty := ty) rfl rfl rfl act

theorem Code.agreement (code : Code p) (n : Name) (available : Spec.isQuotFamily n = false)
    (run : Invokes p s "kernel:permission" [m.name,goal c ps ty claims,
      batch c ps ty (decide (n ∉ official))] t [response]) :
    t = s ∧ (response = allow ↔ Spec.axiomAllowed m.authority n false) := by
  obtain ⟨rfl,rfl⟩ := code.answer run
  exact ⟨rfl,permission _ _ _ available⟩

end AxiomGate
end Mettapedia.Validation.Lean.PeTTa
