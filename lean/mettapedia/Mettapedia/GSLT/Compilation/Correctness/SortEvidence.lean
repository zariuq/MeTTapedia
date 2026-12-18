module

public import Mettapedia.GSLT.Compilation.Correctness.ParametricSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

/-!
# Sort arguments at the occurrences of a rule or query

A witness supplies the ordered sort telescope. At a fixed system of
equations replay checks the assignment without calling unification.
For a directional transition the source first tests whether the two
endpoints are independently determined.
A fully determined problem has at most one accepted telescope.

The external observation groups arguments by operation use in source
preorder. The order is premises before conclusion, left side before right
side, head before fields. A call of a judgment is an occurrence too.
Binder positions and applications of contextual variables add no head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortEvidence

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ParametricDecode (Declarations)
open SortInference (Problem Use readUse assignment)
open Unification (Open Solves Assignment rigid)

variable {H : Sorts} {V : Type}

/-- An equation may mention only previously allocated variables. -/
def inBounds (n : Nat) (t : Open H V) : Bool :=
  t.expr.formed H (Sum.elim (fun _ => true) (fun i => decide (i < n)))

def bounded (p : Problem H V) : Bool :=
  p.constraints.all (fun e => inBounds p.next e.1 && inBounds p.next e.2)

/-- Direct verification of supplied choices. -/
def accepts [DecidableEq V] (p : Problem H V) (ts : List (Ty H V)) : Bool :=
  ts.length == p.next && bounded p && p.constraints.all (fun e =>
    Unification.apply (assignment ts) e.1 == Unification.apply (assignment ts) e.2)

theorem accepts_iff [DecidableEq V] (p : Problem H V) (ts : List (Ty H V)) :
    accepts p ts ↔ (ts.length = p.next ∧ bounded p) ∧ Solves (assignment ts) p.constraints := by
  simp [accepts,Solves,List.all_eq_true]

theorem unique [DecidableEq V] {p : Problem H V} {uses}
    (solved : p.resolve = .determined uses)
    {xs ys} (first : accepts p xs) (second : accepts p ys) : xs = ys := by
  obtain ⟨_,_,_,determined⟩ := SortInference.determined_arguments solved
  obtain ⟨⟨hx,_⟩,sx⟩ := (accepts_iff _ _).mp first
  obtain ⟨⟨hy,_⟩,sy⟩ := (accepts_iff _ _).mp second
  refine List.ext_getElem (hx.trans hy.symm) ?_
  intro i ix iy
  obtain ⟨t,fixes⟩ := determined i (ix.trans_eq hx)
  have both := (fixes _ sx).trans (fixes _ sy).symm
  have same : rigid xs[i] = rigid ys[i] := by simpa [assignment,ix,iy] using both
  have closed := (Unification.close?_iff _ _).mpr same
  have orig := (Unification.close?_iff (rigid xs[i]) xs[i]).mpr rfl
  exact Option.some.inj (orig.symm.trans closed)

theorem instantiate_bounded {σ τ : Assignment H V} {n : Nat}
    (agree : ∀ i < n, σ i = τ i) {t : Open H V} (valid : inBounds n t) :
    Unification.apply σ t = Unification.apply τ t := by
  apply Ty.ext
  obtain ⟨e,he⟩ := t
  unfold inBounds at valid
  simp only [Unification.apply,Ty.subst] at valid ⊢
  clear he
  induction e using SortExpr.structuralCases with
  | variableCase x =>
    cases x with
    | inl v => simp [SortExpr.subst]
    | inr i =>
      have lt : i < n := by simpa [SortExpr.formed] using valid
      simp [SortExpr.subst,agree i lt]
  | constructorCase c xs ih =>
    simp only [SortExpr.formed,SortExpr.formedArgs_all,Bool.and_eq_true,List.all_eq_true] at valid
    simp only [SortExpr.subst,SortExpr.substArgs_map,SortExpr.con.injEq,true_and]
    exact List.map_congr_left (fun x mem => ih x mem (valid.2 x mem))
  | _ => simp_all [SortExpr.subst,SortExpr.formed]

/-- Every fully determined, scoped problem has exactly one accepted
telescope. No choice of hidden type argument is made by the verifier. -/
theorem exists_unique [DecidableEq V] {p : Problem H V} {uses}
    (scope : bounded p) (solved : p.resolve = .determined uses) :
    ∃! xs, accepts p xs := by
  obtain ⟨σ,valid,_,determined⟩ := SortInference.determined_arguments solved
  choose witness fixes using fun i : Fin p.next => determined i i.isLt
  let xs := List.ofFn witness
  have eq : ∀ i < p.next, assignment xs i = σ i := by
    intro i hi
    simpa [assignment,xs,hi] using (fixes ⟨i,hi⟩ σ valid).symm
  have accepted : accepts p xs := by
    refine (accepts_iff _ _).mpr ⟨⟨List.length_ofFn,scope⟩, ?_⟩
    intro pair member
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp scope _ member)
    exact (instantiate_bounded eq both.1).trans
      ((valid pair member).trans (instantiate_bounded eq both.2).symm)
  exact ⟨xs,accepted,fun _ other => unique solved other accepted⟩

abbrev Group := String × List (SortExpr String)
abbrev Groups := List Group

/-- Omit the monomorphic occurrences when comparing to a format that
records only applications carrying explicit sort arguments. -/
def polymorphic (gs : Groups) : Groups := gs.filter (fun g => !g.2.isEmpty)

def project (spelling : V → String) (u : Use (Ty H V)) : Group :=
  (u.label, u.arguments.map (fun p => p.2.expr.subst (fun x => .param (spelling x))))

def groups [DecidableEq V] (spelling : V → String) (p : Problem H V)
    (ts : List (Ty H V)) : Except String Groups := do
  unless accepts p ts do throw "the supplied sorts do not satisfy the scope and type equations"
  let some uses := p.uses.reverse.mapM (readUse (assignment ts))
    | throw "unresolved sort arguments"
  return uses.map (project spelling)

/-- Replay at the original site after choosing its endpoint constraints. -/
def replayRule (d : Declarations H) (r : Scheme H ParametricDecode.Rule)
    (ts : List (Ty H (Parameter r.names))) : Except String Groups := do
  let p ← SortInference.constraints d r.body
  let gs ← groups Subtype.val p ts
  let _ ← ParametricSource.reconstruct d r.body ts
  return gs

/-- Infer and independently check the sort choices of one declaration. -/
def ruleGroups (d : Declarations H) (r : Scheme H ParametricDecode.Rule) :
    Except String Groups := do
  let p ← SortInference.constraints d r.body
  let ts ← ParametricSource.choices p
  let gs ← groups Subtype.val p ts
  let _ ← ParametricSource.reconstruct d r.body ts
  return gs

def callGroupsAt [DecidableEq V] (spelling : V → String) (d : Declarations H)
    (ctx : List (String × Ty H V)) (j : Judgments.Call) : Except String Groups := do
  let environment : SortInference.Context H V := { declarations := d, free := ctx.map (Prod.map id rigid) }
  let (_,p) ← (SortInference.call environment j).run {}
  let ts ← ParametricSource.choices p
  let gs ← groups spelling p ts
  let (_,more) ← (ParametricSource.call (d := d) ⟨ctx,j.args.flatMap (ParametricSource.uses []),[]⟩ [] j).run ⟨ts,none⟩
  unless more.isEmpty do throw "unused sort arguments at a judgment call"
  return gs

def callGroups (d : Declarations H) (j : Judgments.Call) : Except String Groups :=
  callGroupsAt (V := Empty) Empty.elim d [] j

def termGroupsAt [DecidableEq V] (spelling : V → String) (d : Declarations H)
    (ctx : List (String × Ty H V)) (t : Pattern)
    (expected : Option (Ty H V)) : Except String Groups := do
  let environment : SortInference.Context H V := { declarations := d, free := ctx.map (Prod.map id rigid) }
  let action : SortInference.Check H V Unit := do
    let s ← SortInference.term environment t
    if let some want := expected then SortInference.require s (rigid want)
  let (_,p) ← action.run {}
  let ts ← ParametricSource.choices p
  let gs ← groups spelling p ts
  let (result,more) ← (ParametricSource.body (d := d) ⟨ctx,ParametricSource.uses [] t,[]⟩ [] t).run ⟨ts,none⟩
  unless more.isEmpty do throw "unused sort arguments at a term"
  if let some want := expected then
    let _ ← ParametricSource.expect result want
  return gs

/-- The expected sort can determine arguments of nullary constructors. -/
def termGroups (d : Declarations H) (t : Pattern) (expected : Option (SortExpr Empty) := none) :
    Except String Groups := do
  termGroupsAt Empty.elim d [] t (← expected.mapM (ParametricDeclarations.confirm H))

end Mettapedia.GSLT.Compilation.Correctness.SortEvidence
