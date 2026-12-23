module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathComposition
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositionSorts
public import Mettapedia.GSLT.Compilation.Correctness.Observations.CollectionRetypes

/-!
# Composing paths at the sorts they visit

A chain of path answers is one path answer when, at each visited sort,
a value of one display of the sort is a value of every other display.
Nothing is asked at other sorts. A theory with bags has identity types
whose displays differ in their values, and yet its paths between
processes compose.

The first part needs no such condition: a provable step displays an
instance of a declared rule, or a step of a part, between conversions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Motion (observe Endpoint AtPoint Established InstanceAt Point)
open Motion.Display (Related)
open Observations.CollectionRetypes (RetypesOn)
open PathPremises (Shape)
open Relation (TransGen ReflTransGen EqvGen)

variable {P : Program} {s t x y z : P.State} {q r : P.Claim}

/-! ### Where a step comes from -/

/-- A step at its origin: an instance of a declared rule, or a step of a part. -/
def Original (x y : P.State) : Prop :=
  ∃ q : P.Claim, observe q.val = .step x.val y.val ∧
    (InstanceAt P.root (Established P) q.val ∨
      ∃ k inner, P.child k q.val = some inner.val ∧ P.closed inner)

theorem Original.framed (h : Original x y) : Framed x y := by
  obtain ⟨q,seen,used | ⟨k,inner,part,used⟩⟩ := h
  · exact .of_declared seen used
  · exact .of_child seen part used

/-- A step question is provable exactly when it displays a step that has
its origin between two conversions. -/
theorem closed_step_iff (seen : observe q.val = .step x.val y.val) :
    P.closed q ↔ ∃ (r : P.Claim) (s t u v : P.State), ReflTransGen Shows r q ∧
      observe r.val = .step s.val t.val ∧ P.sourceGraph.Equiv s u ∧ Original u v ∧
        P.sourceGraph.Equiv v t := by
  constructor
  · intro proof
    refine closed_induction (M := fun q => ∀ x y : P.State, observe q.val = .step x.val y.val →
      ∃ (r : P.Claim) (s t u v : P.State), ReflTransGen Shows r q ∧
        observe r.val = .step s.val t.val ∧ P.sourceGraph.Equiv s u ∧ Original u v ∧
          P.sourceGraph.Equiv v t) ?_ ?_ proof x y seen
    · intro p go x y shape
      have raw := Motion.advance_mono P.root
        (E := Established P) (fun _ ⟨ok,proof,_⟩ => ⟨ok,proof⟩) go
      rw [Motion.Advance,shape] at raw
      obtain ⟨u,v,left,⟨base,edge,used⟩,right⟩ := raw
      have arrow := Motion.observed_step.mp edge
      have ok := (Motion.opened_children P.root _ used).1
      obtain ⟨l,r⟩ := (Motion.step_points P.root arrow).mp ok
      exact ⟨p,x,y,⟨u,l⟩,⟨v,r⟩,.refl,shape,(local_equations left).2 x.property l,
        ⟨⟨base,ok⟩,arrow,.inl used⟩,(local_equations right).2 r y.property⟩
    · intro p use granted prior x y shape
      rcases use with ⟨key,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
      · obtain ⟨child,ends⟩ := Bool.and_eq_true_iff.mp granted
        have here := (prior inner (List.mem_append_right _ List.mem_cons_self)).1
        dsimp only at ends
        split at ends
        · obtain rfl := of_decide_eq_true ends
          exact ⟨p,x,y,x,y,.refl,shape,.refl _,
            ⟨p,shape,.inr ⟨key,inner,of_decide_eq_true child,here⟩⟩,.refl _⟩
        · have chain {zs : List P.Claim} (part : zs ⊆ before ++ inner :: after)
              {u v : Point P.root.judgments}
              (linked : PathPremises.follows (PathConversion.directed observe) u v
                (zs.map fun z => (z.val,false))) :
              EqvGen (PathConversion.equation observe (Established P)) u v := by
            refine (PathConversion.conversion_iff observe _ u v).mp ⟨_,linked,fun z mem => ?_⟩
            obtain ⟨z,found,rfl⟩ := List.mem_map.mp mem
            exact ⟨z.property,(prior z (part found)).1⟩
          unfold PathConversion.aligned at ends
          split at ends
          · rename_i _ _ a b outer middle
            obtain ⟨rfl,rfl⟩ := Shape.step.inj (shape.symm.trans (Motion.observed_step.mp outer))
            have original := Motion.observed_step.mp middle
            obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ends
            obtain ⟨l,r⟩ := (Motion.step_points P.root original).mp center.property
            exact ⟨p,x,y,⟨a,l⟩,⟨b,r⟩,.refl,shape,
              (local_equations (chain (List.subset_append_left _ _) first)).2 x.property l,
              ⟨center,original,.inr ⟨key,inner,of_decide_eq_true child,here⟩⟩,
              (local_equations (chain (fun _ h => List.mem_append_right _
                (List.mem_cons_of_mem _ h)) last)).2 r y.property⟩
          · contradiction
      · obtain ⟨_,_,_,wrong,_⟩ := (P.conversion_iff .modulo p law).mp granted
        rw [shape] at wrong
        contradiction
      · obtain ⟨s,_,bad⟩ := (P.provider_iff .modulo p i j ps).mp granted
        obtain ⟨⟨_,_,_,g⟩,_⟩ := p
        cases g <;> first | contradiction | simp [Service.supports,Service.picks] at bad
      · have ok := display_iff.mp granted
        obtain ⟨u,v,start⟩ := Motion.Display.shows_step ok shape
        obtain ⟨hu,hv⟩ := (Motion.step_points P.root start).mp r.property
        obtain ⟨e,s,t,a,b,shown,rest⟩ :=
          (prior r List.mem_cons_self).2 ⟨u,hu⟩ ⟨v,hv⟩ start
        exact ⟨e,s,t,a,b,shown.tail ⟨fuel,ok⟩,rest⟩
      · obtain ⟨_,_,bad⟩ := (P.congruence_iff .modulo p r i).mp granted
        obtain ⟨⟨_,_,_,g⟩,_⟩ := p
        cases g <;> contradiction
  · rintro ⟨r,s,t,u,v,shown,shape,before,act,after⟩
    have start : P.closed r := edge_closed shape (act.framed before after)
    exact shown.head_induction_on (motive := fun s _ => P.closed s → P.closed q) id
      (fun step _ ih proof => ih (closed_of_shows step proof)) start

/-! ### Two displays of a pair of states -/

/-- The assumptions are listed differently, and each sort and each value
is written as another term. -/
def Displays (s t x y : P.State) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs ks : List (Call P.root.judgments n)) (a b c d : Endpoint n),
    s.val = ⟨n,Γ,hs,a⟩ ∧ t.val = ⟨n,Γ,hs,b⟩ ∧ x.val = ⟨n,Γ,ks,c⟩ ∧ y.val = ⟨n,Γ,ks,d⟩ ∧
      (∀ q, q ∈ hs ↔ q ∈ ks) ∧ Alternatives P a c ∧ Alternatives P b d

variable {two : Point P.root.judgments → Point P.root.judgments → Shape (Point P.root.judgments)}

private theorem ends (kind : two = .step ∨ two = .path) (h : Shows r q)
    (seen : observe q.val = two x.val y.val) :
    ∃ s t : P.State, observe r.val = two s.val t.val ∧ Displays s t x y := by
  obtain ⟨fuel,shown⟩ := h
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := r
  obtain ⟨v,formed⟩ := q
  obtain ⟨h,ks,ps,rfl,facts,fields,all⟩ := Motion.Display.agrees_sound P.root shown
  rcases kind with rfl | rfl
  · cases h with
    | step c d =>
      cases g with
      | step a b =>
        cases fields
        obtain ⟨l,r⟩ := Shape.step.inj seen
        obtain ⟨one,other⟩ := (Motion.step_points P.root (q := ⟨_,Γ,hs,.step a b⟩) rfl).mp ok
        simp only [List.forall_mem_cons] at all
        exact ⟨⟨_,one⟩,⟨_,other⟩,rfl,_,_,_,_,_,_,_,_,rfl,rfl,l.symm,r.symm,facts,
          ⟨all.1,all.2.1⟩,⟨all.2.2.1,all.2.2.2.1⟩⟩
      | _ => contradiction
    | _ => contradiction
  · cases h with
    | path c d =>
      cases g with
      | path a b =>
        cases fields
        obtain ⟨l,r⟩ := Shape.path.inj seen
        obtain ⟨one,other⟩ := (Motion.path_points (T := P.root) (q := ⟨_,Γ,hs,.path a b⟩) rfl).mp ok
        simp only [List.forall_mem_cons] at all
        exact ⟨⟨_,one⟩,⟨_,other⟩,rfl,_,_,_,_,_,_,_,_,rfl,rfl,l.symm,r.symm,facts,
          ⟨all.1,all.2.1⟩,⟨all.2.2.1,all.2.2.2.1⟩⟩
      | _ => contradiction
    | _ => contradiction

private theorem along {E M : P.State → P.State → Prop} (kind : two = .step ∨ two = .path)
    (back : ∀ {s t x y : P.State}, Displays s t x y → E x y → E s t)
    (change : ∀ {s t x y : P.State}, Displays s t x y → E x y → M s t → M x y)
    (chain : ReflTransGen Shows r q) (first : observe r.val = two s.val t.val)
    (last : observe q.val = two x.val y.val) (here : E x y) (core : E s t → M s t) : M x y := by
  induction chain generalizing x y with
  | refl =>
    have same : s = x ∧ t = y := by
      have both := first.symm.trans last
      rcases kind with rfl | rfl
      · exact (Shape.step.inj both).imp Subtype.ext Subtype.ext
      · exact (Shape.path.inj both).imp Subtype.ext Subtype.ext
    obtain ⟨rfl,rfl⟩ := same
    exact core here
  | tail _ h ih =>
    obtain ⟨u,v,seen,same⟩ := ends kind h last
    exact change same here (ih seen (back same here))

/-- A chain of steps can start and end at other displays of its ends. -/
theorem Displays.moves (same : Displays s t x y) (go : TransGen P.LocalEdge s t) :
    TransGen P.LocalEdge x y := by
  obtain ⟨n,Γ,hs,ks,a,b,c,d,es,et,ex,ey,facts,left,right⟩ := same
  have hc : AtPoint P.root ⟨n,Γ,ks,c⟩ := ex ▸ x.property
  obtain rfl : x = ⟨_,hc⟩ := Subtype.ext ex
  have ha : AtPoint P.root ⟨n,Γ,hs,a⟩ := es ▸ s.property
  obtain rfl : s = ⟨_,ha⟩ := Subtype.ext es
  induction go generalizing b d y with
  | @single last edge =>
    have hb : AtPoint P.root ⟨n,Γ,hs,b⟩ := et ▸ last.property
    obtain rfl : last = ⟨_,hb⟩ := Subtype.ext et
    have hd : AtPoint P.root ⟨n,Γ,ks,d⟩ := ey ▸ y.property
    obtain rfl : y = ⟨_,hd⟩ := Subtype.ext ey
    exact .single (Alternatives.action facts left right edge)
  | @tail mid last _ edge ih =>
    obtain ⟨_,_,_,e,f,seen,atEnd⟩ := step_written edge
    cases et.symm.trans atEnd
    have hb : AtPoint P.root ⟨n,Γ,hs,b⟩ := et ▸ last.property
    obtain rfl : last = ⟨_,hb⟩ := Subtype.ext et
    have he : AtPoint P.root ⟨n,Γ,hs,e⟩ := seen ▸ mid.property
    obtain rfl : mid = ⟨_,he⟩ := Subtype.ext seen
    have hd : AtPoint P.root ⟨n,Γ,ks,d⟩ := ey ▸ y.property
    obtain rfl : y = ⟨_,hd⟩ := Subtype.ext ey
    exact .tail (ih (y := ⟨_,relist he hc⟩) e e rfl rfl (.refl e))
      (Alternatives.action facts (.refl e) right edge)

/-! ### A class of sorts -/

/-- The sort displays one of the class that is formed at the same assumptions. -/
def Among (P : Program) (S : ∀ {n : Nat}, Term n → Prop) {n : Nat} (Γ : Context n)
    (hs : List (Call P.root.judgments n)) (T : Term n) : Prop :=
  ∃ e : Endpoint n, AtPoint P.root ⟨n,Γ,hs,e⟩ ∧ Related P.root T e.type ∧ S e.type

/-- The sort of the state displays one of the class. -/
def AtSort (P : Program) (S : ∀ {n : Nat}, Term n → Prop) (x : P.State) : Prop :=
  P.Among S x.val.context x.val.assumptions x.val.endpoint.type

variable {S : ∀ {n : Nat}, Term n → Prop} {n : Nat} {Γ : Context n}
  {hs ks : List (Call P.root.judgments n)} {a b c d : Endpoint n} {T U : Term n}

theorem atSort_iff (seen : x.val = ⟨n,Γ,hs,a⟩) : P.AtSort S x ↔ P.Among S Γ hs a.type := by
  rw [AtSort,seen]

theorem atSort_of (h : S x.val.endpoint.type) : P.AtSort S x :=
  ⟨x.val.endpoint,x.property,.same _,h⟩

theorem Among.display (h : P.Among S Γ hs T) (same : Related P.root T U)
    (there : AtPoint P.root ⟨n,Γ,ks,b⟩) : P.Among S Γ ks U := by
  obtain ⟨e,formed,shown,mem⟩ := h
  exact ⟨e,relist formed there,.trans (.symm same) shown,mem⟩

/-- At a sort of the class a value of one display is a value of every other. -/
theorem Among.retype (sorts : RetypesOn P S) (here : P.Among S Γ hs a.type)
    (asks : Related P.root a.type b.type) (first : AtPoint P.root ⟨n,Γ,hs,a⟩)
    (last : AtPoint P.root ⟨n,Γ,ks,b⟩) : AtPoint P.root ⟨n,Γ,ks,⟨b.type,a.value⟩⟩ := by
  obtain ⟨e,formed,shown,mem⟩ := here
  obtain ⟨_,one⟩ := Motion.Display.related_iff.mp shown
  obtain ⟨_,other⟩ := Motion.Display.related_iff.mp (.trans (.symm shown) asks)
  exact sorts (a := ⟨e.type,a.value⟩) (.inl mem) (sorts (.inr mem) first formed one) last other

namespace Displays

theorem first (same : Displays s t x y) (h : P.AtSort S x) : P.AtSort S s := by
  obtain ⟨n,Γ,hs,ks,a,b,c,d,es,et,ex,ey,facts,left,right⟩ := same
  exact (atSort_iff es).mpr (((atSort_iff ex).mp h).display (.symm left.type) (es ▸ s.property))

theorem last (same : Displays s t x y) (h : P.AtSort S y) : P.AtSort S t := by
  obtain ⟨n,Γ,hs,ks,a,b,c,d,es,et,ex,ey,facts,left,right⟩ := same
  exact (atSort_iff et).mpr (((atSort_iff ey).mp h).display (.symm right.type) (et ▸ t.property))

theorem framed (sorts : RetypesOn P S) (same : Displays s t x y) (hx : P.AtSort S x)
    (hy : P.AtSort S y) (go : Framed s t) : Framed x y := by
  have hs' := same.first hx
  have ht' := same.last hy
  obtain ⟨n,Γ,hs,ks,a,b,c,d,es,et,ex,ey,facts,left,right⟩ := same
  have ha : AtPoint P.root ⟨n,Γ,hs,a⟩ := es ▸ s.property
  have hb : AtPoint P.root ⟨n,Γ,hs,b⟩ := et ▸ t.property
  have hc : AtPoint P.root ⟨n,Γ,ks,c⟩ := ex ▸ x.property
  have hd : AtPoint P.root ⟨n,Γ,ks,d⟩ := ey ▸ y.property
  obtain rfl : s = ⟨_,ha⟩ := Subtype.ext es
  obtain rfl : t = ⟨_,hb⟩ := Subtype.ext et
  obtain rfl : x = ⟨_,hc⟩ := Subtype.ext ex
  obtain rfl : y = ⟨_,hd⟩ := Subtype.ext ey
  rintro ⟨s,source⟩ ⟨t,target⟩ before after
  obtain ⟨u,eu⟩ := Level.of_conversion (.symm _ _ before)
  obtain ⟨v,ev⟩ := Level.of_conversion after
  change s = ⟨_,Γ,ks,⟨c.type,u⟩⟩ at eu
  change t = ⟨_,Γ,ks,⟨d.type,v⟩⟩ at ev
  subst s t
  have u' := Among.retype (a := ⟨c.type,u⟩) sorts hx left.symm.type source ha
  have v' := Among.retype (a := ⟨d.type,v⟩) sorts hy right.symm.type target hb
  have f : ∀ q, q ∈ ks ↔ q ∈ hs := fun q => (facts q).symm
  have l : P.sourceGraph.Equiv ⟨_,u'⟩ ⟨_,ha⟩ := Alternatives.equation (a := ⟨c.type,u⟩)
    (c := ⟨a.type,u⟩) f ⟨left.symm.type,.same _⟩ left.symm rfl rfl before
  have r : P.sourceGraph.Equiv ⟨_,hb⟩ ⟨_,v'⟩ := Alternatives.equation (b := ⟨d.type,v⟩)
    (d := ⟨b.type,v⟩) f right.symm ⟨right.symm.type,.same _⟩ rfl rfl after
  exact Alternatives.action (a := ⟨a.type,u⟩) (b := ⟨b.type,v⟩) facts
    ⟨left.type,.same _⟩ ⟨right.type,.same _⟩ (go l r)

theorem stationary (sorts : RetypesOn P S) (same : Displays s t x y) (hx : P.AtSort S x)
    (zero : Stationary s t) : Stationary x y := by
  obtain ⟨n,Γ,hs,ks,a,b,c,d,es,et,ex,ey,facts,left,right⟩ := same
  obtain ⟨types,law⟩ := (Stationary.at_ends es et).mp zero
  have hc : AtPoint P.root ⟨n,Γ,ks,c⟩ := ex ▸ x.property
  have hd : AtPoint P.root ⟨n,Γ,ks,d⟩ := ey ▸ y.property
  have all : Related P.root c.type d.type := .trans (.symm left.type) (.trans types right.type)
  have shown := (((atSort_iff ex).mp hx).display all hd).retype sorts (.symm all) hd hc
  obtain ⟨_,_,eq⟩ := Motion.Established.equation.mp law
  refine (Stationary.at_ends ex ey).mpr
    ⟨all,Motion.Established.equation.mpr ⟨hc,shown,?_⟩⟩
  exact Alternatives.equation (b := ⟨a.type,b.value⟩) (d := ⟨c.type,d.value⟩) facts left
    ⟨left.type,right.value⟩ rfl rfl eq

end Displays

/-- A step at sorts of the class admits conversions on either side. -/
theorem LocalEdge.framed_at (sorts : RetypesOn P S) (step : P.LocalEdge x y)
    (hx : P.AtSort S x) (hy : P.AtSort S y) : Framed x y := by
  obtain ⟨q,seen,done⟩ := step
  have shape := (P.view_step ..).mp seen
  obtain ⟨r,s,t,u,v,chain,start,before,act,after⟩ := (closed_step_iff shape).mp done
  exact along (E := fun x y => P.AtSort S x ∧ P.AtSort S y) (M := Framed) (.inl rfl)
    (fun same both => ⟨same.first both.1,same.last both.2⟩)
    (fun same both go => same.framed sorts both.1 both.2 go) chain start shape ⟨hx,hy⟩
    fun _ => act.framed.compatible before after

/-! ### Composition -/

/-- Paths compose at the sorts of the class: values can be retyped there,
and no step leaves the class. -/
structure PathSorts (P : Program) (S : ∀ {n : Nat}, Term n → Prop) : Prop where
  retypes : RetypesOn P S
  steps : ∀ {x y : P.State}, P.LocalEdge x y → P.AtSort S x → P.AtSort S y

namespace PathSorts

theorem moves (h : P.PathSorts S) (go : ReflTransGen P.LocalEdge x y) (hx : P.AtSort S x) :
    P.AtSort S y := by
  induction go with
  | refl => exact hx
  | tail _ edge ih => exact h.steps edge ih

theorem travel (h : P.PathSorts S) (go : Travel x y) (hx : P.AtSort S x) : P.AtSort S y := by
  rcases go with ⟨n,Γ,hs,a,b,ex,ey,types,_⟩ | steps
  · exact (atSort_iff ey).mpr (((atSort_iff ex).mp hx).display types (ey ▸ y.property))
  · exact h.moves steps.to_reflTransGen hx

private theorem quiet (h : P.PathSorts S) (hx : P.AtSort S x) (one : Stationary x y)
    (other : Stationary y z) : Stationary x z := by
  obtain ⟨n,Γ,hs,a,b,first,mid,types,law⟩ := one
  obtain ⟨_,_,_,_,d,mid',last,types',law'⟩ := other
  cases mid.symm.trans mid'
  have all := types.trans types'
  have l : AtPoint P.root ⟨n,Γ,hs,a⟩ := first ▸ x.property
  have r : AtPoint P.root ⟨n,Γ,hs,d⟩ := last ▸ z.property
  obtain ⟨_,_,eq⟩ := Motion.Established.equation.mp law
  obtain ⟨_,_,eq'⟩ := Motion.Established.equation.mp law'
  have r' := (((atSort_iff first).mp hx).display all r).retype h.retypes (.symm all) r l
  refine (Stationary.at_ends first last).mpr
    ⟨all,Motion.Established.equation.mpr ⟨l,r',.trans _ _ _ eq ?_⟩⟩
  exact Alternatives.equation (a := b) (b := ⟨b.type,d.value⟩) (c := ⟨a.type,b.value⟩)
    (d := ⟨a.type,d.value⟩) (fun _ => Iff.rfl)
    ⟨.symm types,.same _⟩ ⟨.symm types,.same _⟩ rfl rfl eq'

private theorem before (h : P.PathSorts S) (hy : P.AtSort S y) (zero : Stationary x y)
    (step : P.LocalEdge y z) : P.LocalEdge x z := by
  have go := step.framed_at h.retypes hy (h.steps step hy)
  obtain ⟨n,Γ,hs,a,b,ex,ey,types,law⟩ := zero
  obtain ⟨_,_,_,_,d,mid,last⟩ := step_written step
  cases ey.symm.trans mid
  have ha : AtPoint P.root ⟨n,Γ,hs,a⟩ := ex ▸ x.property
  have hb : AtPoint P.root ⟨n,Γ,hs,b⟩ := ey ▸ y.property
  have hd : AtPoint P.root ⟨n,Γ,hs,d⟩ := last ▸ z.property
  have alt := (((atSort_iff ey).mp hy).display (.symm types) ha).retype h.retypes types ha hb
  obtain rfl : x = ⟨_,ha⟩ := Subtype.ext ex
  obtain rfl : y = ⟨_,hb⟩ := Subtype.ext ey
  obtain rfl : z = ⟨_,hd⟩ := Subtype.ext last
  obtain ⟨_,_,eq⟩ := Motion.Established.equation.mp law
  have eq' : P.sourceGraph.Equiv ⟨_,alt⟩ ⟨_,hb⟩ := Alternatives.equation (a := a)
    (b := ⟨a.type,b.value⟩) (fun _ => Iff.rfl) ⟨types,.same _⟩ ⟨types,.same _⟩ rfl rfl eq
  exact Alternatives.action (a := ⟨b.type,a.value⟩) (ha := alt) (fun _ => Iff.rfl)
    ⟨.symm types,.same _⟩ (.refl d) (go eq' (.refl _))

private theorem after (h : P.PathSorts S) (hx : P.AtSort S x) (step : P.LocalEdge x y)
    (zero : Stationary y z) : P.LocalEdge x z := by
  have go := step.framed_at h.retypes hx (h.steps step hx)
  obtain ⟨n,Γ,hs,a,b,ey,ez,types,law⟩ := zero
  obtain ⟨_,_,_,c,_,start,mid⟩ := step_written step
  cases ey.symm.trans mid
  have hc : AtPoint P.root ⟨n,Γ,hs,c⟩ := start ▸ x.property
  have hb : AtPoint P.root ⟨n,Γ,hs,b⟩ := ez ▸ z.property
  obtain rfl : x = ⟨_,hc⟩ := Subtype.ext start
  obtain rfl : z = ⟨_,hb⟩ := Subtype.ext ez
  obtain ⟨ha,alt,eq⟩ := Motion.Established.equation.mp law
  obtain rfl : y = ⟨_,ha⟩ := Subtype.ext ey
  exact Alternatives.action (b := ⟨a.type,b.value⟩) (hb := alt) (fun _ => Iff.rfl)
    (.refl c) ⟨types,.same _⟩ (go (.refl _) eq)

theorem compose (h : P.PathSorts S) (hx : P.AtSort S x) (one : Travel x y)
    (other : Travel y z) : Travel x z := by
  have hy := h.travel one hx
  rcases one with zero | some <;> rcases other with zero' | go
  · exact .inl (h.quiet hx zero zero')
  · obtain ⟨u,step,rest⟩ := TransGen.head'_iff.mp go
    exact .inr (.head' (h.before hy zero step) rest)
  · obtain ⟨u,rest,step⟩ := TransGen.tail'_iff.mp some
    exact .inr (.tail' rest (h.after (h.moves rest hx) step zero'))
  · exact .inr (some.trans go)

theorem of_path (h : P.PathSorts S) (hx : P.AtSort S x)
    (asked : observe q.val = .path x.val y.val) (proved : P.closed q) : Travel x y := by
  obtain ⟨r,u,v,displays,seen,go⟩ := (closed_path_iff asked).mp proved
  refine along (E := fun x _ => P.AtSort S x) (M := Travel) (.inr rfl) Displays.first ?_
    displays seen asked hx fun _ => go.elim .of_steps fun eq => .inl (.of_equation eq)
  rintro s t x y same hx (zero | steps)
  · exact .inl (same.stationary h.retypes hx zero)
  · exact .inr (same.moves steps)

/-- From a state at a sort of the class, a chain of path answers is one
path answer. -/
theorem path_answer (h : P.PathSorts S) (hx : P.AtSort S x)
    (asked : observe q.val = .path x.val y.val) : P.Reaches x y ↔ P.closed q := by
  refine ⟨fun go => Travel.answer (x := x) (y := y) ?_ asked,Reaches.of_path asked⟩
  clear asked
  induction go with
  | refl => exact .inl (.refl _)
  | tail _ edge ih =>
    obtain ⟨p,seen,proof⟩ := edge
    exact h.compose hx ih (h.of_path (h.travel ih hx) seen proof)

end PathSorts

/-- Retyping everywhere is the case of the class of all sorts. -/
theorem Retypes.sorts (h : P.Retypes) : P.PathSorts fun _ => True :=
  ⟨fun _ one other same => h one other same,
    fun {_ y} _ _ => atSort_of (S := fun _ => True) (x := y) trivial⟩

/-! ### States from which paths compose -/

/-- Path answers that start at this state compose: its sort lies in a
class at which values can be retyped and which no step leaves. -/
def Composes (P : Program) (x : P.State) : Prop :=
  ∃ S : ∀ {n : Nat}, Term n → Prop, P.PathSorts S ∧ P.AtSort S x

/-- If the question is about a path, then path answers compose from the
state at which it starts. -/
def Composable (P : Program) (q : P.Claim) : Prop :=
  ∀ x y : P.State, observe q.val = .path x.val y.val → P.Composes x

theorem Retypes.composes (h : P.Retypes) (x : P.State) : P.Composes x :=
  ⟨fun _ => True,h.sorts,atSort_of (S := fun _ => True) trivial⟩

theorem Retypes.composable (h : P.Retypes) (q : P.Claim) : P.Composable q :=
  fun x _ _ => Retypes.composes h x

namespace Composes

theorem path_answer (h : P.Composes x) (asked : observe q.val = .path x.val y.val) :
    P.Reaches x y ↔ P.closed q :=
  have ⟨_,sorts,here⟩ := h
  sorts.path_answer here asked

theorem travel (h : P.Composes x) (go : Travel x y) : P.Composes y := by
  obtain ⟨S,sorts,here⟩ := h
  exact ⟨S,sorts,sorts.travel go here⟩

theorem reach (h : P.Composes x) (go : P.Reaches x y) : P.Composes y := by
  induction go with
  | refl => exact h
  | tail _ edge ih =>
    obtain ⟨S,sorts,here⟩ := ih
    obtain ⟨q,seen,proof⟩ := edge
    exact ⟨S,sorts,sorts.travel (sorts.of_path here seen proof) here⟩

theorem trans (h : P.Composes x) (one : Travel x y) (other : Travel y z) : Travel x z :=
  have ⟨_,sorts,here⟩ := h
  sorts.compose here one other

theorem displayed (h : P.Composes x) (same : Displays s t x y) : P.Composes s := by
  obtain ⟨S,sorts,here⟩ := h
  exact ⟨S,sorts,same.first here⟩

end Composes

/-- Another display of the question starts at a state of the same kind. -/
theorem Composable.displayed (h : P.Composable q) (shown : Shows r q) : P.Composable r := by
  intro s t first
  obtain ⟨u,v,last⟩ : ∃ u v : P.State, observe q.val = .path u.val v.val := by
    clear h
    obtain ⟨fuel,shown⟩ := shown
    obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := r
    obtain ⟨v,formed⟩ := q
    obtain ⟨goal,ks,ps,rfl,_,fields,_⟩ := Motion.Display.agrees_sound P.root shown
    cases g with
    | path a b =>
      cases goal with
      | path c d =>
        obtain ⟨one,other⟩ := (Motion.path_points (T := P.root) (q := ⟨_,Γ,ks,.path c d⟩) rfl).mp
          formed
        exact ⟨⟨_,one⟩,⟨_,other⟩,rfl⟩
      | _ => contradiction
    | _ => cases first
  obtain ⟨s',t',first',same⟩ := ends (.inr rfl) shown last
  obtain ⟨one,_⟩ := Shape.path.inj (first.symm.trans first')
  obtain rfl : s = s' := Subtype.ext one
  exact (h u v last).displayed same

/-! ### Steps that do not leave a class -/

/-- Two states in one context whose sorts display one another. -/
def Kindred (x y : P.State) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n)) (a b : Endpoint n),
    x.val = ⟨n,Γ,hs,a⟩ ∧ y.val = ⟨n,Γ,hs,b⟩ ∧ Related P.root a.type b.type

namespace Kindred

theorem of_level (h : Level x y) : Kindred x y := by
  obtain ⟨v,seen⟩ := h
  exact ⟨_,_,_,_,_,rfl,seen,.same _⟩

theorem trans (one : Kindred x y) (other : Kindred y z) : Kindred x z := by
  obtain ⟨_,_,_,_,_,ex,ey,h⟩ := one
  obtain ⟨_,_,_,_,_,ey',ez,k⟩ := other
  cases ey.symm.trans ey'
  exact ⟨_,_,_,_,_,ex,ez,.trans h k⟩

theorem atSort (h : Kindred x y) (hx : P.AtSort S x) : P.AtSort S y := by
  obtain ⟨_,_,_,_,_,ex,ey,types⟩ := h
  exact (atSort_iff ey).mpr (((atSort_iff ex).mp hx).display types (ey ▸ y.property))

end Kindred

/-- Each declared step ends at the sort where it starts, or all its
instances end at a sort of the class. -/
def KeepsSorts (P : Program) (S : ∀ {n : Nat}, Term n → Prop) : Prop :=
  ∀ (i : P.root.Index) (l r : Endpoint (P.root.atIndex i).size),
    (P.root.atIndex i).conclusion = .step l r → l.type = r.type ∨
      ∀ {n : Nat} (σ : Assignment (P.root.atIndex i).size n), S (subst σ r.type)

private theorem ends_of_step {ds : Signature} {q : Motion.Sequent ds}
    (h : ∃ a b, q.goal = .step a b) : ∃ x y, observe q = .step x y := by
  obtain ⟨n,Γ,hs,g⟩ := q
  obtain ⟨_,_,shape⟩ := h
  cases g with
  | step => exact ⟨_,_,rfl⟩
  | _ => cases shape

/-- If this holds of the declared steps, and each position has a fixed
result sort, then it holds of all steps. -/
theorem step_sorts (formed : P.root.Formed) (rules : P.KeepsSorts S)
    (places : FamilyReading.Receiving.fixedResults P) (go : P.LocalEdge x y) :
    Kindred x y ∨ P.AtSort S y := by
  obtain ⟨q,seen,done⟩ := go
  have shape := (P.view_step ..).mp seen
  obtain ⟨r,s,t,u,v,chain,start,before,⟨p,arrow,origin⟩,after⟩ := (closed_step_iff shape).mp done
  have core : Kindred u v ∨ P.AtSort S v := by
    rcases origin with ⟨i,n,Γ,hs,σ,result,_⟩ | ⟨k | k,inner,part,_⟩
    · rw [result] at arrow
      cases rule : (P.root.atIndex i).conclusion with
      | step l r =>
        simp only [Motion.applyAt,rule] at arrow
        obtain ⟨eu,ev⟩ := Shape.step.inj arrow
        rcases rules i l r rule with same | all
        · refine .inl ⟨_,_,_,_,_,eu.symm,ev.symm,?_⟩
          change Related P.root (subst σ l.type) (subst σ r.type)
          rw [same]
          exact .same _
        · refine .inr (atSort_of ?_)
          rw [← ev]
          exact all σ
      | _ => simp only [Motion.applyAt,rule] at arrow; cases arrow
    · have whole : ∃ X Y : P.State, observe inner.val = .step X.val Y.val := by
        obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := p
        obtain ⟨_,_,_,_,_,_,inside⟩ := P.at_position part
        cases g with
        | step a b =>
          obtain ⟨_,_,_,_,_,_,_,_,under⟩ := Port.child_step.mp inside
          obtain ⟨X,Y,shape⟩ := ends_of_step (under_step _ under)
          obtain ⟨one,other⟩ := (Motion.step_points P.root shape).mp inner.property
          exact ⟨⟨X,one⟩,⟨Y,other⟩,shape⟩
        | _ => cases arrow
      obtain ⟨X,Y,inside⟩ := whole
      obtain ⟨_,_,_,_,_,eu,ev,types⟩ :=
        FamilyReading.Receiving.one_sort formed places ⟨p.val,inner.val,arrow,inside,part⟩
      exact .inl ⟨_,_,_,_,_,eu,ev,.computation types⟩
    · obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := p
      cases g with
      | step a b =>
        obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp part
        simp [Service.child] at bad
      | _ => cases arrow
  have done : Kindred s t ∨ P.AtSort S t := core.imp
    (fun same => ((Kindred.of_level (.of_conversion before)).trans same).trans
      (.of_level (.of_conversion after)))
    (Kindred.of_level (.of_conversion after)).atSort
  refine along (E := fun _ _ => True) (M := fun x y => Kindred x y ∨ P.AtSort S y) (.inl rfl)
    (fun _ _ => trivial) ?_ chain start shape trivial fun _ => done
  rintro s t x y ⟨_,_,_,_,_,_,_,_,es,et,ex,ey,_,left,right⟩ _ (⟨_,_,_,_,_,es',et',types⟩ | there)
  · cases es.symm.trans es'
    cases et.symm.trans et'
    exact .inl ⟨_,_,_,_,_,ex,ey,.trans (.symm left.type) (.trans types right.type)⟩
  · exact .inr ((atSort_iff ey).mpr (((atSort_iff et).mp there).display right.type
      (ey ▸ y.property)))

/-- When no step leaves the class, retyping at the class is enough. -/
theorem PathSorts.of_rules (formed : P.root.Formed) (rules : P.KeepsSorts S)
    (places : FamilyReading.Receiving.fixedResults P) (sorts : RetypesOn P S) : P.PathSorts S :=
  ⟨sorts,fun go hx => (step_sorts formed rules places go).elim (·.atSort hx) id⟩

#print axioms closed_step_iff
#print axioms PathSorts.path_answer
#print axioms Composable.displayed
#print axioms step_sorts

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
