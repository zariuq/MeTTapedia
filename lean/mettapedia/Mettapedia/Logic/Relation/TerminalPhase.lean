module

public import Mettapedia.Logic.Relation.Normalization

/-! # Confluence when a program can change without rewriting its data
Each phase has its own data relation. Phase changes are available at
every data state and leave the data alone. If every phase can reach a
terminal one, confluence of the combined relation is characterized by
the terminal relation and the data steps that preceded it. There is no
fairness requirement and no claim that every run takes a phase change. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Logic.Relation.TerminalPhase
open _root_.Relation
variable {P A : Type*} (change : P → P → Prop) (work : P → A → A → Prop)

inductive Step : P × A → P × A → Prop where
  | edit {i j : P} {x : A} : change i j → Step (i,x) (j,x)
  | fire {i : P} {x y : A} : work i x y → Step (i,x) (i,y)

theorem edits {i j : P} (x : A) (path : ReflTransGen change i j) :
    ReflTransGen (Step change work) (i,x) (j,x) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.edit step)

theorem fires (i : P) {x y : A} (path : ReflTransGen (work i) x y) :
    ReflTransGen (Step change work) (i,x) (i,y) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.fire step)

variable {change work} {last : P}
private theorem final_step (closed : ∀ j, change last j → j=last) {s t : P × A}
    (at_ : s.1=last) (step : Step change work s t) :
    t.1=last ∧ ReflTransGen (work last) s.2 t.2 := by
  cases step with
  | edit edit => exact ⟨closed _ (at_ ▸ edit),.refl⟩
  | fire fire => exact ⟨at_,.single (at_ ▸ fire)⟩

theorem final_run (closed : ∀ j, change last j → j=last) {s t : P × A} (at_ : s.1=last)
    (path : ReflTransGen (Step change work) s t) :
    t.1=last ∧ ReflTransGen (work last) s.2 t.2 := by
  induction path with
  | refl => exact ⟨at_,.refl⟩
  | tail _ step ih =>
    obtain ⟨atEnd,tail⟩ := final_step closed ih.1 step
    exact ⟨atEnd,ih.2.trans tail⟩

private theorem project (conf : Confluent (work last))
    (safe : ∀ i x y, work i x y → Join (ReflTransGen (work last)) x y) {s t : P × A}
    (path : ReflTransGen (Step change work) s t) : EqvGen (work last) s.2 t.2 := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih =>
    cases step with
    | edit _ => exact ih
    | fire move => exact .trans _ _ _ ih (conf.eqvGen_iff_join.mpr (safe _ _ _ move))

theorem confluent_iff (toEnd : ∀ i, ReflTransGen change i last) (closed : ∀ j, change last j → j=last) :
    Confluent (Step change work) ↔ Confluent (work last) ∧
      ∀ i x y, work i x y → Join (ReflTransGen (work last)) x y := by
  constructor
  · intro conf
    constructor
    · intro s x y l r
      obtain ⟨z,left,right⟩ := conf _ _ _ (fires change work _ l) (fires change work _ r)
      exact ⟨z.2,(final_run closed rfl left).2,(final_run closed rfl right).2⟩
    · intro i x y step
      have defer_ := edits change work x (toEnd i)
      have early := (ReflTransGen.single (Step.fire (change:=change) step)).trans (edits change work y (toEnd i))
      obtain ⟨z,l,r⟩ := conf _ _ _ defer_ early
      exact ⟨z.2,(final_run closed rfl l).2,(final_run closed rfl r).2⟩
  · rintro ⟨conf,safe⟩ s x y l r
    have left := project conf safe l
    have right := project conf safe r
    obtain ⟨z,fromX,fromY⟩ := conf.eqvGen_iff_join.mp (.trans _ _ _ (.symm _ _ left) right)
    exact ⟨(last,z),(edits change work _ (toEnd x.1)).trans (fires change work _ fromX),
      (edits change work _ (toEnd y.1)).trans (fires change work _ fromY)⟩

end Mettapedia.Logic.Relation.TerminalPhase
