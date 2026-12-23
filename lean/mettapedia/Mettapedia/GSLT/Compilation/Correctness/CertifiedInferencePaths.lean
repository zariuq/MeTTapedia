module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInference

/-!
# Replay of paths at primitive inference premises

A link records the source sort and value, a step certificate, and
the receiving sort and value. The next link must meet the previous
one in both fields. The empty path is exactly reflexivity. Intermediate
sorts are independent of the endpoint sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Model)
open FormationLaws.Patterns (Guards model)

abbrev State := TypeExpr × Pattern
abbrev Link (E : Type) := State × E × State
abbrev Chain (E : Type) := List (Link E)
abbrev Check (E : Type) := State → E → State → Bool

variable {E : Type} (check : Check E)

def advance (acc : Bool × State) (e : Link E) : Bool × State :=
  (acc.1 && decide (acc.2 = e.1) && check e.1 e.2.1 e.2.2,e.2.2)

def replay (x : State) (es : Chain E) (y : State) : Bool :=
  let finish := es.foldl (advance check) (true,x)
  finish.1 && decide (finish.2 = y)

@[simp] theorem empty (x y : State) : replay check x [] y ↔ x = y := by
  simp only [replay,List.foldl_nil,Bool.true_and]
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

theorem snoc (x y : State) (es : Chain E) (e : Link E) :
    replay check x (es ++ [e]) y ↔
      replay check x es e.1 ∧ check e.1 e.2.1 e.2.2 ∧ e.2.2 = y := by
  simp [replay,List.foldl_append,advance,and_assoc]

theorem append (x y : State) (left right : Chain E) :
    replay check x (left ++ right) y ↔
      ∃ z, replay check x left z ∧ replay check z right y := by
  induction right using List.reverseRecOn generalizing y with
  | nil => simp
  | append_singleton rest e ih =>
    rw [← List.append_assoc,snoc,ih]
    simp only [snoc]
    rw [← exists_and_right]
    exact exists_congr fun _ => and_assoc

theorem at_link {x y : State} {es : Chain E} (ok : replay check x es y) :
    ∀ e ∈ es, check e.1 e.2.1 e.2.2 := by
  induction es using List.reverseRecOn generalizing y with
  | nil => simp
  | append_singleton rest last ih =>
    obtain ⟨visit,accepted,_⟩ := (snoc ..).mp ok
    intro e mem
    rcases List.mem_append.mp mem with prior | final
    · exact ih visit _ prior
    · exact List.mem_singleton.mp final ▸ accepted

variable (g : Guards)

/-- The semantics of a single supplied step. -/

def Exact : Prop :=
  ∀ x y : State, (∃ w, check x w y) ↔ g.holds .step x.1 y.1 x.2 y.2

variable {check g}

theorem sound (cert : Exact check g) {x y : State} {es : Chain E}
    (h : replay check x es y) : (model g).Path x.1 y.1 x.2 y.2 := by
  induction es using List.reverseRecOn generalizing y with
  | nil =>
    obtain rfl := (empty ..).mp h
    exact .refl _
  | append_singleton rest last ih =>
    obtain ⟨seen,step,rfl⟩ := (snoc ..).mp h
    exact .tail (ih seen) ((cert ..).mp ⟨_,step⟩)

theorem complete (cert : Exact check g) {A B : TypeExpr} {x y : (model g).Val}
    (h : (model g).Path A B x y) :
    ∃ es, replay check (A,x) es (B,y) := by
  induction h with
  | refl => exact ⟨[],(empty ..).mpr rfl⟩
  | @tail B C u v w prior step ih =>
    obtain ⟨path,yes⟩ := ih
    obtain ⟨label,valid⟩ := (cert (B,v) (C,w)).mpr step
    exact ⟨path ++ [(((B,v),label,(C,w)) : Link E)],(snoc ..).mpr ⟨yes,valid,rfl⟩⟩

theorem path_iff (cert : Exact check g) (A B : TypeExpr) (x y : Pattern) :
    (∃ es, replay check (A,x) es (B,y)) ↔ (model g).Path A B x y :=
  ⟨fun ⟨_,seen⟩ => sound cert seen,complete cert⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
