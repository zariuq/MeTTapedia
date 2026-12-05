import TCalcSpec.HigherOrder
open TCalcSpec TCalcSpec.HigherOrder

/-! The lemma K: (\x. T) C = T, T not mentioning x, cited at open and closed instances, in the executable
spec of the reference engine (tcalc/reference/lean, TCalcSpec.HigherOrder).

Until 2026-12-05 the spec gave the engine's verdicts, the false ones included: of the seven citations it
admitted the fourth with another atom than the instance asked for, refused the fifth (true), and admitted the
seventh (false). So the engine agreeing with its spec was no defence. After the repair all seven are as
required; `run.sh` prints them. Check it in tcalc/reference/lean with `lake env lean -M 8192`, never build there. -/
def k (s : String) : Term := .app s []
def ap (f x : Term) : Term := .app "app" [f, x]
def eqn (a b : Term) : Term := .app "eq" [a, b]
def thm (p : Term) : Term := .app "thm" [p]
def hole (t : Term) : Term := .app "@apply" [t]
def g := k "g"
def a := k "a"
def c := k "c"

def lemmaK : Term := thm (eqn (ap (.lam (hole (.loc 0))) (.loc 1)) (.loc 0))
def turnedK : Term := thm (eqn (.loc 0) (ap (.lam (hole (.loc 0))) (.loc 1)))

def m2Run (st : HOState) (f : HOFiring) : HOVerdict := hoStepDecideFuel 64 true false st f

def store (label : Term) : Option (HOState × Nat) :=
  match m2Run emptyHOState { base := { makes := [{ label := label, schemaLocals := 2 }] } } with
  | .admitted r => some (r.nextState, r.madeIds.headD 0)
  | _ => none

def cite (what : String) (label instanceTerm : Term) : String :=
  match store label with
  | none => what ++ ": lemma not stored"
  | some (st, occ) =>
      match m2Run st { base := { locals := 1, reads := [(.loc 0, occ)], tells := [(.loc 0, instanceTerm)],
                                 makes := [{ label := .loc 0 }] } } with
      | .admitted r =>
          let made := r.nextState.base.occs.filter (fun e => r.madeIds.contains e.id)
          what ++ ": admitted, made " ++ toString (repr (made.map (·.label)))
            ++ (if made.map (·.label) == [instanceTerm] then "   (the instance asked for)" else "   <-- NOT the instance asked for")
      | .refused r => what ++ ": refused " ++ toString (repr r)
      | .noVerdict => what ++ ": no verdict"
      | .budgetExhausted => what ++ ": budget"

#eval cite "(\\x. a) c = a        closed, true " lemmaK (thm (eqn (ap (.lam a) c) a))
#eval cite "a = (\\x. a) c        closed, true " turnedK (thm (eqn a (ap (.lam a) c)))
#eval cite "(\\x. g x) c = g c    closed, false" lemmaK (thm (eqn (ap (.lam (ap g (.bvar 0))) c) (ap g c)))
#eval cite "(\\x. g v) c = g v    open, true   " lemmaK (thm (eqn (ap (.lam (ap g (.bvar 1))) c) (ap g (.bvar 0))))
#eval cite "g v = (\\x. g v) c    open, true   " turnedK (thm (eqn (ap g (.bvar 0)) (ap (.lam (ap g (.bvar 1))) c)))
#eval cite "(\\x. g x) c = g v    open, false  " lemmaK (thm (eqn (ap (.lam (ap g (.bvar 0))) c) (ap g (.bvar 0))))
#eval cite "g v = (\\x. g x) c    open, false  " turnedK (thm (eqn (ap g (.bvar 0)) (ap (.lam (ap g (.bvar 0))) c)))
