module

public import Mettapedia.Languages.Lean.Spec.FieldAlignment
import Mettapedia.Languages.Lean.Spec.SubstitutionObservations

/-!
# Projection through a partly visible telescope

A record in Prop may have an earlier field in Type. This prevents
reading the earlier field. When the remaining type makes no use of
its binder, the constructor argument itself can supply that slot.
We keep separate dependency tests for the declared and displayed
telescopes, since conversion can erase an occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldVisibility

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Expr FieldGuard ProjectionWalk
open ProjectionFormation (Domains parameters)
open ProjectionBeta (arguments)
open ProjectionObligations (required)
open FieldAlignment (Aligned)
open FieldTransport (Reached)

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {k i n : Nat} {s t a b x y v z : Expr}
    {owner : Name} {r : Check.StructRec} {levels ls us : List VLevel}
    {params indices values : List Expr} {l u : VLevel}

def Covers (owner : Name) (x : Expr) (i n : Nat) (l : VLevel)
    (levels : List VLevel) (s : Expr) : Prop :=
  ∀ pos ∈ required owner x i (n-i) s, ∀ u, levels[pos.1-i]? = some u → Pointwise l u

theorem all (bound : ∀ u ∈ levels, Pointwise l u) :
    Covers owner x i n l levels s :=
  fun _ _ _ hit => bound _ (List.mem_of_getElem? hit)

theorem Covers.here (h : Covers owner x i i l (u :: levels) (.forallE a b)) :
    Pointwise l u := by
  apply h (i,a)
  · simp [required]
  · simp

theorem Covers.before (h : Covers owner x i n l (u :: levels) (.forallE a b))
    (lt : i < n) (used : b.hasLooseBVar 0 = true) : Pointwise l u := by
  apply h (i,a)
  · rw [show n-i = n-(i+1)+1 by omega,required,ite_eq_left used]
    exact List.mem_cons_self
  · simp

theorem Covers.rest (h : Covers owner x i n l (u :: levels) (.forallE a b)) (lt : i < n) :
    Covers owner x (i+1) n l levels (b.inst (.proj owner i x)) := by
  intro pos mem v hit
  apply h pos
  · rw [show n-i = n-(i+1)+1 by omega,required]
    split
    · exact List.mem_cons_of_mem _ mem
    · exact mem
  · have lower := (ProjectionObligations.ordered _ _ _ _ _).2 pos mem
    rw [show pos.1-i = pos.1-(i+1)+1 by omega]
    exact hit

/-- A field used on neither side may be supplied by an inhabitant
in place of its projection. The new suffixes agree literally with
those of the two projection walks. -/
theorem skip (closed : EnvClosed E eqs) (typed : Instances E eqs safety Γ v v a)
    (left : s.hasLooseBVar 0 = false) (right : t.hasLooseBVar 0 = false)
    (rest : Aligned E eqs safety (.cdecl a :: Γ) s t levels) (w : Expr) :
    Aligned E eqs safety Γ (s.inst w) (t.inst w) levels := by
  by_cases same : w = v
  · subst w
    exact rest.plug closed typed .zero
  · rw [(inst_eq_iff_unused same s 0).mpr left,(inst_eq_iff_unused same t 0).mpr right]
    exact rest.plug closed typed .zero

theorem inhabitant (closed : EnvClosed E eqs) (formed : Domains E eqs safety Γ s levels)
    (reach : Reached E eqs safety Γ s values i (.forallE a b))
    (inside : i < levels.length) (steps : Through (arguments E eqs safety Γ) k s values t)
    (hit : values[i]? = some v) : Instances E eqs safety Γ v v a := by
  obtain ⟨_,_,path,h⟩ := ProjectionBeta.argument steps hit
  obtain ⟨_,e⟩ := reach.agrees closed formed inside path
  exact fun U us wf => .defeqDF (e U us wf) (h U us wf)


variable {test : Expr → Prop}

/-- Only the union of the two lists of used domains needs to be
visible. The tail after an omitted field is still validated in a
typed environment using the value actually passed to the constructor. -/
theorem selection (closed : EnvClosed E eqs)
    (record : Check.structRec? E owner = some r)
    (permitted : ∀ ci, E.lookup r.ctorNm = some ci → constAllowed safety ci)
    (np : params.length = r.nP) (nf : values.length = r.nF) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (args : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) params s)
    (aligned : Aligned E eqs safety Γ s t levels) (size : levels.length = r.nF)
    (steps : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) (params ++ values)
      ((Expr.const owner ls).appN (params ++ indices)))
    (built : x = (Expr.const r.ctorNm ls).appN (params ++ values))
    (inside : n < r.nF)
    (first : Covers owner x 0 n (r.lT.inst ls) levels s)
    (second : Covers owner x 0 n (r.lT.inst ls) levels t)
    (read : Select test owner x 0 n t z) :
    ∃ a u, Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner x params n
      (r.ctorTy.instL ls) a ∧ Instances E eqs safety Γ a z (.sort u) := by
  let P := Allowed E eqs safety Γ (r.lT.inst ls)
  obtain ⟨mid,before,after⟩ := ProjectionWalk.split.mp steps
  rw [before.unique args] at after
  have access : ∀ i value type, values[i]? = some value →
      Select P owner x 0 i s type → Instances E eqs safety Γ (.proj owner i x) value type := by
    intro i value type pos sel
    subst x
    exact FieldTransport.compute closed record permitted np nf ni ti ci ctorScope typed args
      aligned.formed size steps pos ⟨s,parameters args,sel⟩
  have go : ∀ (i : Nat) (ws : List VLevel) (left right : Expr),
      Aligned E eqs safety Γ left right ws →
      Reached E eqs safety Γ s values i left →
      Covers owner x i n (r.lT.inst ls) ws left →
      Covers owner x i n (r.lT.inst ls) ws right →
      i + ws.length = r.nF →
      (∀ j a, Select P owner x i j left a → Select P owner x 0 j s a) →
      Select test owner x i n right z →
      ∃ a u, Reads P owner x params n (r.ctorTy.instL ls) a ∧
        Instances E eqs safety Γ a z (.sort u) := by
    intro i ws
    induction ws generalizing i with
    | nil =>
      intro left right _ _ _ _ len _ step
      have := step.le
      simp only [List.length_nil] at len
      omega
    | cons u ws ih =>
      intro left right rel reach lbound rbound len returnTo step
      cases rel with
      | @next _ a b a' b' _ _ eq tail =>
        have ok (bound : Pointwise (r.lT.inst ls) u) : P a := allowed_iff.mpr ⟨u,bound,
          fun U vs good => .trans (eq U vs good) (.symm (eq U vs good))⟩
        cases step with
        | here _ =>
          exact ⟨a,u,⟨_,parameters args,returnTo _ _ (.here (ok lbound.here))⟩,eq⟩
        | later _ rest =>
          have past := rest.le
          have lt : i < values.length := by omega
          have pos : values[i]? = some values[i] := List.getElem?_eq_getElem lt
          have available := fun h => ok (lbound.before past h)
          have compute := fun valid => access _ _ _ pos (returnTo _ _ (.here (ok valid)))
          have further := reach.further (owner := owner) (x := x) closed aligned.formed
            (by omega) after pos (fun h _ => compute (lbound.before past h))
          refine ih (i+1) _ _ ?_ further (lbound.rest past) (rbound.rest past)
            (by simp only [List.length_cons] at len; omega)
            (fun _ _ more => returnTo _ _ (.later available more)) rest
          by_cases used : a'.hasLooseBVar 0 = true ∨ b'.hasLooseBVar 0 = true
          · have pair := compute (used.elim (lbound.before past) (rbound.before past))
            exact tail.plug closed (fun U vs good =>
              .trans (pair U vs good) (.symm (pair U vs good))) .zero
          · have leftOff : a'.hasLooseBVar 0 = false := Bool.eq_false_iff.mpr (fun h => used (.inl h))
            have rightOff : b'.hasLooseBVar 0 = false := Bool.eq_false_iff.mpr (fun h => used (.inr h))
            exact skip closed (inhabitant closed aligned.formed reach (by omega) after pos)
              leftOff rightOff tail _
  exact go 0 levels _ _ aligned .start first second (by simpa) (fun _ _ p => p) read

/-- The selected domain of the presentation types the user's
projection and its computation. The intermediate domain is recovered
from the declared telescope, so the two need not coincide as terms. -/
theorem computes {values : List Expr}
    (closed : EnvClosed E eqs) (record : Check.structRec? E owner = some r)
    (np : params.length = r.nP) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (obj : Instances E eqs safety Γ x y ((Expr.const owner ls).appN (params ++ indices)))
    (args : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) params s)
    (same : Aligned E eqs safety Γ s t levels)
    (left : Covers owner x 0 n (r.lT.inst ls) levels s)
    (right : Covers owner x 0 n (r.lT.inst ls) levels t) (size : levels.length = r.nF)
    (read : Select test owner x 0 n t z)
    (permitted : ∀ ci, E.lookup r.ctorNm = some ci → constAllowed safety ci)
    (nf : values.length = r.nF)
    (app : x = (Expr.const r.ctorNm ls).appN (params ++ values))
    (steps : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) (params ++ values)
      ((Expr.const owner ls).appN (params ++ indices)))
    (hit : values[n]? = some v) :
    Instances E eqs safety Γ (.proj owner n x) (.proj owner n y) z ∧
    Instances E eqs safety Γ (.proj owner n x) v z := by
  have within : n < r.nF := nf ▸ (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨_,_,sel,conv⟩ := selection closed record permitted np nf ni ti ci ctorScope typed
    args same size steps app within left right read
  have congr := project record within np ni ti ci ctorScope typed obj sel
  subst x
  have result := FieldTransport.compute closed record permitted np nf ni ti ci ctorScope
    typed args same.formed size steps hit sel
  exact ⟨fun U vs good => .defeqDF (conv U vs good) (congr U vs good),
         fun U vs good => .defeqDF (conv U vs good) (result U vs good)⟩

end Mettapedia.Languages.Lean.Spec.FieldVisibility
