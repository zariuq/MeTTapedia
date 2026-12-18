module

public import Mettapedia.GSLT.Compilation.Correctness.ParametricVisits
public import Mettapedia.OSLF.Syntax.TermClone
public import Lean.Data.Json

/-!
# Observations of a checked sort-family site

The head selects a declaration. Its ordered sort arguments and typed
fields, including the scope of each field, belong to the occurrence.
Members have their own lexical slots. A request records the hypotheses
in force at that call and the types of its two endpoints.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FamilyRecord

open Lean (Json)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open ParametricSource (Environment At terms arity Condition)
open ParametricDecode (Declarations)

variable {H : Sorts} {V : Type} {d : Declarations H}

def array (xs : List Json) := Json.arr xs.toArray
def tag (s : String) (xs : List Json) := array (.str s :: xs)

def kind : CollType → String
  | .hashBag => "HashBag"
  | .hashSet => "HashSet"
  | .vec => "Vec"

mutual
def render (spell : V → String) (asTerm : Bool) : SortExpr V → Json
  | .param x => if asTerm then tag "var" [.str (spell x)] else .str ("$" ++ spell x)
  | .con c xs =>
    if asTerm then tag "op" (.str c :: renderArgs spell asTerm xs)
    else if xs.isEmpty then .str c else tag c (renderArgs spell asTerm xs)
  | .arrow a b => tag "arrow" [render spell asTerm a,render spell asTerm b]
  | .multiBinder a => tag "multiple" [render spell asTerm a]
  | .collection k a => tag (kind k) [render spell asTerm a]
termination_by structural t => t

def renderArgs (spell : V → String) (asTerm : Bool) : List (SortExpr V) → List Json
  | [] => []
  | t :: ts => render spell asTerm t :: renderArgs spell asTerm ts
termination_by structural ts => ts
end

abbrev sort (spell : V → String) (t : Ty H V) := render spell false t.expr

def abstraction (n : Nat) (v : Json) := Nat.repeat (fun a => tag "lam" [a]) n v

def slot (scope : List Bool) (n : Nat) : Json :=
  let member := scope[n]?.getD false
  let i := (scope.take n).count member
  tag (if member then "member" else "bound") [Lean.toJson i]

variable (spell : V → String) (E : Environment d V)

mutual
def term {Γ : List (Ty H V)} (scope : List Bool) : {s : Ty H V} → Term (terms E) Γ s → Json
  | _, .var v => slot scope (varIdx (S := terms E) v).val
  | _, .op (.inr op) xs =>
    let f := tag "var" [.str (E.context.get op.key).1]
    match arguments scope xs with
    | [] => f
    | args => tag "apply" (f :: args)
  | _, .op (.inl ⟨.declared ⟨.inl i,σ⟩,_⟩) xs =>
    let op := d.constructors.get i
    let params := op.names.attach.map fun x => render spell true (σ x).expr
    tag "op" (.str op.body.label :: (params ++ arguments scope xs))
  | _, .op (.inl ⟨.declared ⟨.inr p,_⟩,_⟩) xs =>
    let args := arguments scope xs
    tag "items" [.str (kind p.kind),array args.dropLast,args.getLast?.getD .null]
  | _, .op (.inl ⟨.collection k _ _,_⟩) xs =>
    tag "items" [.str (kind k),array (arguments scope xs),.null]
  | _, .op (.inl ⟨.lambda _ _,_⟩) (.cons b .nil) =>
    tag "lam" [term (false :: scope) b]
  | _, .op (.inl ⟨.multiLambda _ _ n,_⟩) (.cons b .nil) =>
    tag "block" [Lean.toJson n, term (List.replicate n false ++ scope) b]
  | _, .op (.inl ⟨.substitute _ _,_⟩) xs => tag "apply" (arguments scope xs)

def arguments {Γ : List (Ty H V)} (scope : List Bool) :
    {ps : List (MetaArity (terms E))} → Args (terms E) ps Γ → List Json
  | _, .nil => []
  | _, .cons (bs := bs) b more =>
    let inner := List.replicate bs.length false ++ scope
    abstraction bs.length (term inner b) :: arguments scope more
end

def relation {Γ} (scope : List Bool) (q : At E Γ) : Json :=
  let args := arguments spell E scope q.arguments
  match q.head with
  | ⟨.inl i,σ⟩ =>
    let op := (d.judgments.get i).body.form
    let fields := op.fields.map fun t => sort spell (t.body.subst σ)
    tag "relation" [.str op.label,array fields,array args]
  | ⟨.inr claim,σ⟩ =>
    let name := match claim with
      | .holds .step => "step"
      | .holds .equation => "equation"
      | .path => "path"
      | .apart => "apart"
    tag name (sort spell (σ ParametricSource.before) :: sort spell (σ ParametricSource.after) :: args)

/-- Ports are counted from the innermost binder. A member is distinct
from a bound variable of the same type at the same depth. -/
def obligation : {Γ : List (Ty H V)} → List Bool → ParametricSource.Obligation E Γ → Json
  | _,scope,.claim q =>
    let inner := List.replicate q.binders.length false ++ scope
    let call := relation spell E inner
    tag "call" [array (q.binders.map (sort spell)),array (q.hypotheses.map call),call q.judgment]
  | _,scope,.fresh Δ x t =>
    let inner := List.replicate Δ.length false ++ scope
    tag "fresh" [array (Δ.map (sort spell)),term spell E inner x.2,term spell E inner t.2]
  | _,scope,.literal Δ label t =>
    let inner := List.replicate Δ.length false ++ scope
    tag "fresh" [array (Δ.map (sort spell)),tag "literal" [.str label],term spell E inner t.2]
  | _,scope,.each Δ k a xs _ body =>
    let inner := List.replicate Δ.length false ++ scope
    let ps := List.ofFn fun i => obligation (true :: inner) (body i)
    tag "each" [array (Δ.map (sort spell)),sort spell (Ty.collection k a),term spell E inner xs,array ps]

def instruction (owner : String) (s : FamilyFormation.Site d) : String :=
  let r := d.rules.get s.position
  let spell := fun x : Parameter r.names => x.val
  let env := FamilyFormation.Scope d s.position s.arguments
  let ctx := env.context.map fun (name,t) => array [.str name, sort spell t]
  let calls := s.body.1.map (obligation spell env [])
  let head := relation spell env [] s.body.2
  (array [.str owner, Lean.toJson s.position.val, .str r.body.label, array ctx, head, array calls]).compress

end Mettapedia.Validation.GSLT.FamilyRecord
