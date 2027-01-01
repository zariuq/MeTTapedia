module

public import Mettapedia.GSLT.Control.StructuralFieldLayout
public import Mettapedia.GSLT.Compilation.EvaluationStructuralSource

/-! # Transporting authored value patterns and focus clauses

Field names in a sequential declaration continue to denote the same
parameters. Positional marks in the value grammar and visual contexts
move to the destination layout. Both source and destination declarations
are checked by the ordinary structural reader.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
open Control.AuthoredEvaluation (Order)
open Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

def fields (head : String) (ps qs : List TermParam) : Except String (FieldIso ps qs) :=
  (inferFields ps qs).elim (.error s!"no unambiguous parameter-preserving field layout for {head}") .ok

def marks {α : Type} (src dst : LanguageDef.Source) (row : String × List α) : Except String (String × List α) := do
  let ps ← parameters src row.1
  let qs ← parameters dst row.1
  let f ← fields row.1 ps qs
  let moved ← (reorder f.slots row.2).elim (.error s!"field count does not match {row.1}") .ok
  return (row.1,moved)

theorem marks_iff {α : Type} {src dst : LanguageDef.Source} {h : String} {xs : List α} {out : String × List α} :
    marks src dst (h,xs) = .ok out ↔ ∃ (ps qs : List TermParam) (f : FieldIso ps qs),
      parameters src h = .ok ps ∧ parameters dst h = .ok qs ∧ inferFields ps qs = some f ∧
      out.1 = h ∧ xs.length = ps.length ∧ out.2.length = qs.length ∧
        ∀ i : Fin ps.length, out.2[(f.slots i).val]? = xs[i.val]? := by
  obtain ⟨k,ys⟩ := out
  cases a : parameters src h with
  | error msg => simp [marks,a,bind,Except.bind]
  | ok ps =>
    cases b : parameters dst h with
    | error msg => simp [marks,a,b,bind,Except.bind]
    | ok qs =>
      cases f : inferFields ps qs with
      | none => simp [marks,a,b,fields,f,Option.elim,bind,Except.bind]
      | some e =>
        cases r : reorder e.slots xs with
        | none =>
          have bad : ¬ (xs.length = ps.length ∧ ys.length = qs.length ∧
              ∀ i : Fin ps.length, ys[(e.slots i).val]? = xs[i.val]?) := by
            rw [← reorder_iff,r]; simp
          simp [marks,a,b,fields,f,r,Option.elim,bind,Except.bind,bad]
        | some zs =>
          have eq := reorder_iff e.slots xs ys
          rw [r,Option.some.injEq] at eq
          simp [marks,a,b,fields,f,r,Option.elim,bind,Except.bind,pure,Except.pure,← eq]
          exact fun _ => eq_comm

theorem marks_id {α : Type} {src : LanguageDef.Source} {h : String} {ps : List TermParam} (xs : List α)
    (read : parameters src h = .ok ps) (arity : xs.length = ps.length) :
    marks src src (h,xs) = .ok (h,xs) :=
  marks_iff.mpr ⟨ps,ps,FieldIso.id ps,read,read,inferFields_id _,rfl,arity,arity,fun _ => rfl⟩

theorem marks_comp {α : Type} {a b c : LanguageDef.Source} {h k m : String} {xs ys zs : List α}
    (first : marks a b (h,xs) = .ok (k,ys)) (second : marks b c (k,ys) = .ok (m,zs)) :
    marks a c (h,xs) = .ok (m,zs) := by
  obtain ⟨ps,qs,f,left,mid,one,rfl,n,_,forward⟩ := marks_iff.mp first
  obtain ⟨qs',rs,g,mid',last_,two,rfl,_,lastSize,next⟩ := marks_iff.mp second
  obtain rfl : qs' = qs := Except.ok.inj (mid'.symm.trans mid)
  obtain ⟨k,found,same⟩ := inferFields_comp one two
  exact marks_iff.mpr ⟨ps,rs,k,left,last_,found,rfl,n,lastSize,fun i => by
    rw [same]; exact (next (f.slots i)).trans (forward i)⟩

/-- At every corresponding field, the independent reader on each side
discovers exactly the same obligation to evaluate a child. -/
theorem required_iff {src dst : LanguageDef.Source} {h : String} {xs ys : List Bool} {a b : Order}
    (moved : marks src dst (h,xs) = .ok (h,ys)) (left : ValueRow src (h,xs) a) (right : ValueRow dst (h,ys) b) :
    ∃ (ps qs : List TermParam) (f : FieldIso ps qs), parameters src h = .ok ps ∧ parameters dst h = .ok qs ∧
      inferFields ps qs = some f ∧ ∀ i : Fin ps.length, (f.slots i).val ∈ b.positions ↔ i.val ∈ a.positions := by
  obtain ⟨ps,qs,f,one,two,found,_,_,_,slots⟩ := marks_iff.mp moved
  exact ⟨ps,qs,f,one,two,found,fun i => by rw [value_required right,value_required left,slots i]⟩

def checkNamed (src dst : LanguageDef.Source) (row : String × List String) : Except String Unit := do
  let ps ← parameters src row.1
  let qs ← parameters dst row.1
  let _ ← fields row.1 ps qs

def checked (target : String) (l : LanguageDef.Source) (b : StrategyBlock) : Except String Unit := do
  let code ← readCode target l b
  code.checkScope l
  code.checkOrders l

/-- Return a printable, module-local strategy for a changed signature. The
source and target guest rewrite tables are independently qualified on compilation. -/
def transportBlock (source target : String) (src dst : LanguageDef.Source) (block : StrategyBlock) : Except String StrategyBlock := do
  checked source src block
  let values ← block.patterns.mapM (marks src dst)
  let body ← match block.directives with
    | .questions _ => throw "a judgment strategy requires a map of judgment ports"
    | .seq rs => do
      rs.forM (checkNamed src dst)
      pure (Directives.seq rs)
    | .focus rs => Directives.focus <$> rs.mapM (marks src dst)
    | .words finish rows fallback =>
      pure (.words finish (Control.LocalStrategy.expandFallback src rows fallback))
  let result := StrategyBlock.ofPatterns block.label target values body
  checked target dst result
  return result

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
