module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedOperators
public import Mettapedia.GSLT.Coordination.CoalitionLogic.Semitopology3Valued

/-!
# The existing three-valued coalition calculus inside the finite-value language

This translation includes both crisp modalities, all six global and
local spatial operators, signed atoms, arbitrary nesting of least and
greatest fixed points, and open formulas. A named binder allocates the
last register. Its scope can hide an earlier binder of the same name.
The two informative thresholds recover the independent paired semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

namespace Coalitions

open Mettapedia.GSLT.Coordination
open CoalitionLogic (ArbitrarySemitopology ThreeVal)

inductive Region where
  | global
  | quorum
  | near
  deriving DecidableEq, Repr

variable {X : Type z} {Atom : Type u} {Name : Type v} {n : ℕ}

def frame (T : ArbitrarySemitopology X) : Frame Region X
  | .global,_ => {Set.univ}
  | .quorum,_ => {s | T.Quorum s}
  | .near,x => {s | T.Neighborhood x s}

abbrev Signed (Atom : Type u) (Name : Type v) := (Atom ⊕ Atom) ⊕ Name

/-- Reading a gate table only needs the finite truth order. -/
@[reducible] local instance (priority := 1200) finiteOrder : Preorder ThreeVal :=
  ThreeVal.instLinearOrder.toPartialOrder.toPreorder

def interpretation (val : Atom → X → ThreeVal) (free : Name → X → ThreeVal) :
    Signed Atom Name → X → ThreeVal
  | .inl (.inl a) => val a
  | .inl (.inr a) => CoalitionLogic.kNotVec (val a)
  | .inr x => free x

abbrev Code (Atom : Type u) (Name : Type v) := Term (Signed Atom Name) Region ThreeVal

def bind [DecidableEq Name] (r : Name → Option (Fin n)) (x y : Name) : Option (Fin (n+1)) :=
  if y = x then some (Fin.last n) else (r y).map Fin.castSucc

def variableAt (r : Name → Option (Fin n)) (x : Name) : Code Atom Name n :=
  match r x with
  | none => .atom (.inr x)
  | some i => .var i

variable [DecidableEq Name]

def lower : {n : ℕ} → (Name → Option (Fin n)) → CoalitionLogic.Formula Atom Name → Code Atom Name n
  | _,_,.const v => constant v
  | _,_,.atom a => .atom (.inl (.inl a))
  | _,_,.negAtom a => .atom (.inl (.inr a))
  | _,r,.var x => variableAt r x
  | _,r,.and p q => binary ThreeVal.kAnd ThreeVal.kAnd_mono (lower r p) (lower r q)
  | _,r,.or p q => binary ThreeVal.kOr ThreeVal.kOr_mono (lower r p) (lower r q)
  | _,r,.isTrue p => unary ThreeVal.T ThreeVal.T_monotone (lower r p)
  | _,r,.isValid p => unary ThreeVal.TB ThreeVal.TB_monotone (lower r p)
  | _,r,.boxAll p => .modal .someAll .global (lower r p)
  | _,r,.diaSome p => .modal .everySome .global (lower r p)
  | _,r,.existsQuorum p => .modal .someAll .quorum (lower r p)
  | _,r,.contraQuorum p => .modal .everySome .quorum (lower r p)
  | _,r,.localBox p => .modal .someAll .near (lower r p)
  | _,r,.localDia p => .modal .everySome .near (lower r p)
  | _,r,.mu x p => .block .least (0 : Fin 1) (fun _ => lower (bind r x) p)
  | _,r,.nu x p => .block .greatest (0 : Fin 1) (fun _ => lower (bind r x) p)

def Agrees (free : Name → X → ThreeVal) (r : Name → Option (Fin n)) (env : Env X ThreeVal n)
    (current : Name → X → ThreeVal) : Prop :=
  ∀ y, ((r y).map env).getD (free y) = current y

theorem Agrees.extend {free current : Name → X → ThreeVal} {r : Name → Option (Fin n)}
    {env : Env X ThreeVal n} (same : Agrees free r env current) (x : Name) (v : X → ThreeVal) :
    Agrees free (bind r x) (push env v) (Function.update current x v) := by
  intro y
  by_cases eq : y = x
  · subst y
    simp only [bind,↓reduceIte,Option.map_some,Option.getD_some,Function.update_self]
    exact new env (fun _ : Fin 1 => v) 0
  · rw [Function.update_of_ne eq,← same y,bind,ite_eq_right eq]
    cases r y with
    | none => rfl
    | some i => exact old env (fun _ : Fin 1 => v) i

variable (T : ArbitrarySemitopology X) (val : Atom → X → ThreeVal) (free : Name → X → ThreeVal)

private theorem all_worlds (f : X → ThreeVal) :
    aggregate .someAll (frame T .global) f = (fun _ : X => CoalitionLogic.all f) := by
  funext x
  rw [show frame T .global = (fun _ => ({Set.univ} : Set (Set X))) from rfl,one_group]
  simp [CoalitionLogic.all,iInf_subtype]

private theorem some_worlds (f : X → ThreeVal) :
    aggregate .everySome (frame T .global) f = (fun _ : X => CoalitionLogic.some f) := by
  funext x
  rw [show frame T .global = (fun _ => ({Set.univ} : Set (Set X))) from rfl,one_group_dual]
  simp [CoalitionLogic.some,iSup_subtype]

theorem lower_eval (p : CoalitionLogic.Formula Atom Name) {r : Name → Option (Fin n)}
    {env : Env X ThreeVal n} {current : Name → X → ThreeVal} (same : Agrees free r env current) :
    (valued (frame T) (interpretation val free)).eval (lower r p) env =
      CoalitionLogic.Formula.evalHom T val p current := by
  induction p generalizing n current with
  | const v => rw [lower,constant_eval,CoalitionLogic.Formula.evalHom]; rfl
  | atom a | negAtom a => rw [lower,Model.eval,CoalitionLogic.Formula.evalHom]; rfl
  | var x =>
    rw [lower,variableAt,CoalitionLogic.Formula.evalHom]
    have eq := same x
    cases h : r x <;> rw [h] at eq <;> rw [Model.eval] <;> exact eq
  | and p q ih jh | or p q ih jh =>
    rw [lower,binary_eval,ih same,jh same,CoalitionLogic.Formula.evalHom]
    rfl
  | isTrue p ih | isValid p ih =>
    rw [lower,unary_eval,ih same,CoalitionLogic.Formula.evalHom]
    rfl
  | boxAll p ih =>
    rw [lower,modal_eval,ih same,all_worlds,CoalitionLogic.Formula.evalHom]
    rfl
  | diaSome p ih =>
    rw [lower,modal_eval,ih same,some_worlds,CoalitionLogic.Formula.evalHom]
    rfl
  | existsQuorum p ih | contraQuorum p ih | localBox p ih | localDia p ih =>
    rw [lower,modal_eval,ih same,CoalitionLogic.Formula.evalHom]
    rfl
  | mu x p ih =>
    rw [lower,single_block,Fixpoint.solve,CoalitionLogic.Formula.evalHom]
    apply congrArg (fun F => OrderHom.lfp F)
    apply OrderHom.ext
    funext v
    exact ih (same.extend x v)
  | nu x p ih =>
    rw [lower,single_block,Fixpoint.solve,CoalitionLogic.Formula.evalHom]
    apply congrArg (fun F => OrderHom.gfp F)
    apply OrderHom.ext
    funext v
    exact ih (same.extend x v)

def compile (p : CoalitionLogic.Formula Atom Name) : Code Atom Name 0 :=
  lower (fun _ => none) p

theorem faithful (p : CoalitionLogic.Formula Atom Name) :
    (valued (frame T) (interpretation val free)).eval (compile p) Fin.elim0 =
      CoalitionLogic.Formula.eval T val free p :=
  lower_eval T val free p (fun _ => rfl)

def values : List ThreeVal := [.f,.b,.t]

theorem cover (v : ThreeVal) : v ∈ values := by cases v <;> simp [values]

noncomputable def translated (p : CoalitionLogic.Formula Atom Name) :=
  (logical (joins values) (frame T) (fun a x => cut (interpretation val free a x))).eval
    (translate (table values) (compile p)) (change cut Fin.elim0)

theorem translated_eq (p : CoalitionLogic.Formula Atom Name) :
    translated T val free p = cut ∘ CoalitionLogic.Formula.eval T val free p := by
  rw [translated,(table_translation cover _ _).eval,faithful]

theorem paired (p : CoalitionLogic.Formula Atom Name) :
    ((fun x => translated T val free p x .b),(fun x => translated T val free p x .t)) =
      CoalitionLogic.PairFormula2.evalPair2 T (CoalitionLogic.valPair val)
        (fun name => CoalitionLogic.pairEmbed (free name)) (CoalitionLogic.translatePair p) := by
  rw [← CoalitionLogic.pairEmbed_eval_eq_evalPair2,translated_eq]
  apply Prod.ext <;> funext x <;>
    cases h : CoalitionLogic.Formula.eval T val free p x <;>
    simp [CoalitionLogic.pairEmbed,ThreeVal.piB,ThreeVal.piT,cut,h] <;> decide

end Coalitions
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
