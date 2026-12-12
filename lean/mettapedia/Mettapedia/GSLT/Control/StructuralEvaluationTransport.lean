module

public import Mettapedia.GSLT.Control.StructuralValueMachine

/-! # Evaluation after reindexing the fields of constructors

A term correspondence visits the same named constructor on both sides.
At that constructor the two argument lists may use different positions.
Root contractions are the guest-specific obligation. The value judgment,
sibling evaluation, and the frame machine's finite returning runs then
transport through arbitrary nesting.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues.Layout
variable {V : TermView} {E F : Type}

abbrev Slots (V : TermView) := V.Con → Equiv.Perm Nat

def Args {α β : Type} (e : Equiv.Perm Nat) (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  ∀ i, Option.Rel R xs[i]? ys[e i]?

theorem Args.child {α β : Type} {e : Equiv.Perm Nat} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Args e R xs ys) {i x} (atSlot : xs[i]? = some x) :
    ∃ y, ys[e i]? = some y ∧ R x y := by
  have rel := h i
  rw [atSlot] at rel
  cases found : ys[e i]? with
  | none => simp [found] at rel
  | some y => exact ⟨y,rfl,by simpa [found] using rel⟩

theorem Args.set {α β : Type} {e : Equiv.Perm Nat} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Args e R xs ys) {i x y} (inside : i < xs.length) (other : e i < ys.length) (related : R x y) :
    Args e R (xs.set i x) (ys.set (e i) y) := by
  intro j
  by_cases same : i = j
  · subst j
    simpa [inside,other] using related
  · have ne := e.injective.ne same
    simpa [List.getElem?_set,same,Ne.symm same,ne,Ne.symm ne] using h j

/-- Aligned constructor trees, including all unused fields. Opaque leaves
retain their representation. A malformed arity may lack an aligned term. -/
inductive Related (p : Slots V) : V.Term → V.Term → Prop where
  | leaf {t} (opaqueTerm : V.view t = none) : Related p t t
  | node {c xs ys} (children : ∀ i, Option.Rel (Related p) xs[i]? ys[p c i]?) :
      Related p (V.build c xs) (V.build c ys)

theorem atNode {p : Slots V} {c xs t} (rel : Related p (V.build c xs) t) :
    ∃ ys, t = V.build c ys ∧ Args (p c) (Related p) xs ys := by
  generalize eq : V.build c xs = a at rel
  cases rel with
  | leaf opaqueTerm => rw [← eq,V.view_build] at opaqueTerm; contradiction
  | node children =>
    have same := congrArg V.view eq
    rw [V.view_build,V.view_build] at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact ⟨_,rfl,children⟩

theorem Related.inverse {p : Slots V} {t u} (rel : Related p t u) :
    Related (fun c => (p c).symm) u t := by
  cases rel with
  | leaf h => exact .leaf h
  | @node c xs ys children =>
    apply Related.node
    intro j
    have pair := children ((p c).symm j)
    rw [Equiv.apply_symm_apply] at pair
    cases a : xs[((p c).symm j)]? <;> cases b : ys[j]? <;> simp [a,b] at pair ⊢
    exact Related.inverse pair
termination_by V.size t
decreasing_by exact V.size_arg (V.view_build _ _) (List.mem_of_getElem? a)

theorem Related.functional {p : Slots V} {t u v} (left : Related p t u) (right : Related p t v) : u = v := by
  cases left with
  | leaf opaqueTerm =>
    cases right with
    | leaf => rfl
    | node => rw [V.view_build] at opaqueTerm; contradiction
  | @node c xs ys a =>
    obtain ⟨zs,rfl,b⟩ := atNode right
    apply congrArg (V.build c)
    apply List.ext_getElem?
    intro j
    let i := (p c).symm j
    have one := a i
    have two := b i
    simp only [i,Equiv.apply_symm_apply] at one two
    cases x : xs[i]? <;> cases y : ys[j]? <;> cases z : zs[j]? <;>
      simp [i] at x <;> simp [x,y,z] at one two ⊢
    exact Related.functional one two
termination_by V.size t
decreasing_by
  subst_vars
  exact V.size_arg (V.view_build _ _) (List.mem_of_getElem? x)

/-- Value grammars are transported as sets of required fields. Their
printed order can change when a compiler enumerates physical indices. -/
def ValueMap (p : Slots V) (r s : Rules V) : Prop :=
  ∀ c fs, r c = some fs → ∃ gs, s c = some gs ∧ ∀ j ∈ gs, (p c).symm j ∈ fs

theorem value {p : Slots V} {r s : Rules V} (rows : ValueMap p r s)
    {t u} (val : Value r t) (rel : Related p t u) : Value s u := by
  induction val generalizing u with
  | @intro c xs fs decl inside _ ih =>
    obtain ⟨ys,rfl,aligned⟩ := atNode rel
    obtain ⟨gs,found,back⟩ := rows c fs decl
    apply (value_build ..).mpr
    refine ⟨gs,found,fun j mem => ?_⟩
    have used := back j mem
    obtain ⟨child,slot,pair⟩ := aligned.child (List.getElem?_eq_getElem (inside _ used))
    exact ⟨child,by simpa using slot,ih _ used pair⟩

inductive Jobs (p : Slots V) : Job V → Job V → Prop where
  | term {t u} (pair : Related p t u) : Jobs p (.eval t) (.eval u)
  | fields {c xs ys rest} (pair : Args (p c) (Related p) xs ys) :
      Jobs p (.fields c xs rest) (.fields c ys (rest.map (p c)))

structure Maps (p : Slots V) (label : E → F) (s : Strategy V E) (d : Strategy V F) : Prop where
  data : ∀ c, (s.values c).isSome = (d.values c).isSome
  order : ∀ c, (s.demand c).map (p c) = d.demand c
  guest : ∀ {t u v e}, Related p t u → s.contract t e v →
    ∃ z, d.contract u (label e) z ∧ Related p v z

theorem evaluates {p : Slots V} {label : E → F} {s : Strategy V E} {d : Strategy V F}
    (law : Maps p label s d) {job other w v} (done_ : Evaluates s job w v) (start : Jobs p job other) :
    ∃ z, Evaluates d other (w.map label) z ∧ Related p v z := by
  induction done_ generalizing other with
  | @enter c xs w v _ ih =>
    cases start with
    | term pair =>
      obtain ⟨ys,rfl,aligned⟩ := atNode pair
      obtain ⟨z,done_,end_⟩ := ih (.fields aligned)
      exact ⟨z,.enter (law.order c ▸ done_),end_⟩
  | @data c xs fs decl =>
    cases start with
    | fields pair =>
      obtain ⟨gs,found⟩ := Option.isSome_iff_exists.mp (by simpa [decl] using (law.data c).symm)
      exact ⟨_,.data found,.node pair⟩
  | @rewrite c xs e t w v active fires _ ih =>
    cases start with
    | fields aligned =>
      obtain ⟨u,changed,pair⟩ := law.guest (.node aligned) fires
      obtain ⟨z,done_,end_⟩ := ih (.term pair)
      have inactive := law.data c
      simp only [active,Option.isSome_none,Bool.false_eq] at inactive
      exact ⟨z,.rewrite (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp inactive)) changed done_,end_⟩
  | @operand c xs i rest t w u z v atSlot _ _ left right =>
    cases start with
    | fields aligned =>
      obtain ⟨t',slot,pair⟩ := aligned.child atSlot
      obtain ⟨u',child,pair'⟩ := left (.term pair)
      have updated := aligned.set (List.getElem?_eq_some_iff.mp atSlot).choose
        (List.getElem?_eq_some_iff.mp slot).choose pair'
      obtain ⟨v',restDone,end_⟩ := right (.fields updated)
      exact ⟨v',by simpa using Evaluates.operand slot child restDone,end_⟩

theorem returning_runs {p : Slots V} {label : E → F} {s : Strategy V E} {d : Strategy V F}
    (law : Maps p label s d) {t u w v} (pair : Related p t u)
    (run : Runs s (.run (.eval t) []) w (.ret v [])) :
    ∃ z, Runs d (.run (.eval u) []) (w.map label) (.ret z []) ∧ Related p v z := by
  obtain ⟨z,done_,same⟩ := evaluates law (runs_iff.mp run) (.term pair)
  exact ⟨z,runs_iff.mpr done_,same⟩

/-- Two guest simulations suffice to preserve and reflect every finite
return, including its whole word of guest events. -/
theorem runs_iff_reindexed {p : Slots V} (label : E ≃ F) {s : Strategy V E} {d : Strategy V F}
    (forth : Maps p label s d) (back : Maps (fun c => (p c).symm) label.symm d s)
    {t u v z w} (start : Related p t u) (stop : Related p v z) :
    Runs s (.run (.eval t) []) w (.ret v []) ↔ Runs d (.run (.eval u) []) (w.map label) (.ret z []) := by
  constructor
  · intro run
    obtain ⟨z',target,pair⟩ := returning_runs forth start run
    exact pair.functional stop ▸ target
  · intro run
    obtain ⟨v',source,pair⟩ := returning_runs back start.inverse run
    simpa [List.map_map,Function.comp_def,pair.functional stop.inverse] using source

end Mettapedia.GSLT.Control.StructuralValues.Layout
