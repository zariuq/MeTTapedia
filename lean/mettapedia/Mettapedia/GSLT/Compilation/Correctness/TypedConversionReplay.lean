module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionReceipt

/-! # Checking a finite record against compiled tests

Only the object judgment and conversion require a search level. All
other choices are present in the record. A single bound covers all
checks in a successful finite tree, including each member of each
quantified premise.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Typing Sites Context Demand compatible nested)
open TypedFirings (compile)
open EquationClosure (Theory)
open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known impossible)
open ResolvedEquations.Use (Check succeeds)
open Control.FairOccurrenceEnumeration (Enumerates)

abbrev Conversion (T : Theory) := ∀ x y, Test (T.r x y)

def inspectEquality {T : Theory} (give : ScopedSearch.Supply)
    (covers : ∀ t, Enumerates (fun n => give n t) (T.r t)) : Conversion T := fun x y =>
  ⟨fun n => decide (y ∈ give n x),fun n h => (covers x).sound n y (of_decide_eq_true h),
    fun ok => by
      obtain ⟨k,seen⟩ := (covers x).complete y ok
      exact ⟨k,fun n le => decide_eq_true (seen n le)⟩⟩

def conditional (env : RelationEnv) (lang : LanguageDef.Source) (hints : List Pattern) :
    Conversion (equivalentSetoid env lang) :=
  inspectEquality (ConditionalSearch.representatives hints env lang)
    (ConditionalSearch.representatives_exact hints env lang)

variable {I : Type} (P : Operations I) (policy : Columns)
  {judge : Typing} (inspect : Check judge) {T : Theory} (convert : Conversion T)

namespace Replay

def changed : ∀ xs ys, Test (List.Forall₂ T.r xs ys)
  | [],[] => known .nil
  | x :: xs,y :: ys =>
    ((convert x y).both (changed xs ys)).via List.forall₂_cons.symm
  | [],_:: _ | _:: _,[] => impossible (by intro h; cases h)

def arguments (Γ : List TypeExpr) (q : Query) (types : List TypeExpr) :
    Test (policy.checked judge Γ q types) := by
  let check xs := ModuleReplay.columns inspect Γ xs types
  cases policy with
  | instantiated => exact check q.filled
  | all => exact (check q.filled).both ((check q.use.result).both (check q.shown))

def query (Γ types before after name offer answer receive q) :
    Test (Query.accepts policy judge T Γ types before after name offer answer receive q) := by
  unfold Query.accepts
  exact (exactTest _).both ((exactTest _).both ((exactTest _).both
    ((changed convert _ _).both ((exactTest _).both ((exactTest _).both
      ((exactTest _).both (arguments policy inspect Γ q types)))))))

def passage (Γ a b p) : Test (Passage.accepts judge T Γ a b p) :=
  (inspect Γ p.input a).both ((convert p.input p.redex).both
    ((convert p.contractum p.output).both ((inspect Γ p.output b).both
      ((convert p.output p.shown).both (inspect Γ p.shown b)))))

def each (Γ Ω Λ before depth c x a body d children)
    (read : ∀ elems, Test (Members P policy judge T Γ (nested Ω Λ) Λ before x a body d elems children)) :
    Test (Action P policy judge T Γ Ω before (.each depth c x body) (.each Λ a d) (.each children)) := by
  rw [Action]
  cases found : before.lookup c with
  | none => exact impossible (by simp)
  | some t =>
    cases t with
    | collection k elems rest =>
      cases rest with
      | none =>
        have scope : Test (compatible Ω Λ depth) := by unfold compatible; exact exactTest _
        exact (scope.both (read elems)).via (by simp)
      | some => exact impossible (by simp)
    | _ => exact impossible (by simp)

mutual
def step (Γ : List TypeExpr) (a b : TypeExpr) (s t : Pattern) (w : Tree I) :
    Test (Step P policy judge T Γ a b s t w) :=
  match w with
  | .rule i initial gs => by
    let f := P.formation i
    rw [Step]
    exact (exactTest _).both ((exactTest _).both ((inspect Γ s f.input).both
      ((exactTest _).both ((ModuleReplay.bindings inspect Γ initial f.locals).both
        ((sequence Γ f.locals initial (P.tests i) f.premises gs).both
          ((exactTest _).both (inspect Γ t f.output)))))))
  | .fresh .. | .query .. | .call .. | .each .. => impossible id
termination_by structural w

def action (Γ Ω : List TypeExpr) (before : Bindings) (port : Port) (d : Demand) (w : Tree I) :
    Test (Action P policy judge T Γ Ω before port d w) :=
  match w with
  | .rule .. => by cases port <;> cases d <;> exact impossible id
  | .fresh final => by
    cases port <;> cases d <;> try exact impossible id
    rename_i read
    exact exactTest (final ∈ read before)
  | .query q final => by
    cases port <;> cases d <;> try exact impossible id
    rename_i j offer answer receive types
    exact query policy inspect convert (Ω ++ Γ) types before final j offer answer receive q
  | .call p w matched final => by
    cases port <;> cases d <;> try exact impossible id
    rename_i depth declared send receive merge Δ a b
    rw [Action]
    exact (ModuleReplay.scope Ω depth declared Δ a b).both ((exactTest _).both
      ((passage inspect convert (Δ ++ Γ) a b p).both
        ((step (Δ ++ Γ) a b p.redex p.contractum w).both ((exactTest _).both (exactTest _)))))
  | .each ws => by
    cases port <;> cases d <;> try exact impossible id
    rename_i depth c x port Λ a d
    exact each P policy Γ Ω Λ before depth c x a port d ws
      (fun elems => members Γ (nested Ω Λ) Λ before x a port d elems ws)
termination_by structural w

def members (Γ Ω Λ : List TypeExpr) (before : Bindings) (x : String) (a : TypeExpr)
    (body : Port) (d : Demand) (elems : List Pattern) (ws : List (Tree I)) :
    Test (Members P policy judge T Γ Ω Λ before x a body d elems ws) :=
  match elems,ws with
  | us,[] => exactTest (us.isEmpty = true)
  | u :: us,w :: rest =>
    (inspect (Λ ++ Γ) u a).both ((action Γ Ω (bindParameter before x u) body d w).both
      (members Γ Ω Λ before x a body d us rest))
  | [],_ :: _ => impossible id
termination_by structural ws

def sequence (Γ : List TypeExpr) (locals : Context) (before : Bindings)
    (ports : List Port) (ds : List Demand) (ws : List (Tree I)) :
    Test (Sequence P policy judge T Γ locals before ports ds ws) :=
  match ports,ds,ws with
  | ps,ds,[] => (exactTest (ps.isEmpty = true)).both
      ((exactTest (ds.isEmpty = true)).both (TypedOccurrences.residualTest inspect Γ before locals))
  | p :: ps,d :: rest,w :: tail =>
    let middle := Tree.returned before w
    (action Γ [] before p d w).both ((ModuleReplay.bindings inspect Γ middle locals).both
      (sequence Γ locals middle ps rest tail))
  | [],_,_:: _ | _:: _,[],_ :: _ => impossible id
termination_by structural ws
end

end Replay

variable {l : LanguageDef.Source} (env : RelationEnv) (S : Sites l)

theorem replay_iff (Γ a b s t w) :
    (∃ n, (Replay.step (machine (compile env S)) policy inspect convert Γ a b s t w).run n = true) ↔
      Step (source env S) policy judge T Γ a b s t w :=
  (succeeds _).trans (step_iff ..)

#print axioms conditional
#print axioms replay_iff

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
