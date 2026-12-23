module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.TablePermissions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ColumnPermissions

/-!
# Placing a permission after reducing its operator image

A permutation of fields is often written as an application of an
abstraction. The receiver can use the position in its body as soon
as that application has reduced. The two computations supply equations
at the ends of the step. The action in the middle still has to be
licensed by the receiving declaration, even with open hypotheses.

Reordering two arguments changes the address of a step. An equation at
a passive field needs only the target signature.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives Shows)

variable {A B P : Program} {n m : Nat} {a : ActionOf A B}

/-- The receiving position may show an equation in a different
display, or a step surrounded by two conversions at fixed sorts. -/
inductive PositionFrame (P : Program) (center : P.Claim) : P.Claim → Prop where
  | exact : PositionFrame P center center
  | equation {r : P.Claim} {x y} (eq : observe center.val = .equation x y)
      (shown : Shows r center) : PositionFrame P center r
  | step {r : P.Claim} {x y u v : P.State}
      (outer : observe center.val = .step x.val y.val)
      (inner : observe r.val = .step u.val v.val)
      (left : P.sourceGraph.Equiv x u) (right : P.sourceGraph.Equiv v y) : PositionFrame P center r

namespace PositionFrame

open PathPremises (follows)
open PathConversion (directed aligned)

variable {D : Query P.root → Prop} {x center middle inner : P.Claim}
    {k : Program.Key} {before after : List P.Claim}

def cite (xs : List P.Claim) := xs.map fun z => (z.val,false)

private theorem add_last {X Q : Type} [DecidableEq X] (read : Q → PathPremises.Shape X)
    {x y z : X} {qs : List Q} {q : Q}
    (chain : follows read x y qs) (last : PathPremises.step read q = some (y,z)) :
    follows read x z (qs ++ [q]) := by
  induction qs generalizing x with
  | nil =>
    obtain rfl := of_decide_eq_true chain
    simp [follows,last]
  | cons p ps ih =>
    rw [follows] at chain
    split at chain
    · contradiction
    · rename_i u v seen
      obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp chain
      simpa only [List.cons_append,follows,seen,eq,Bool.true_and] using ih ok

theorem from_display (closed : P.Saturated D) (showing : Shows middle center)
    (given : D middle.val) : D center.val := by
  obtain ⟨fuel,agree⟩ := showing
  refine closed.2 center (.inr (.inr (.inl fuel,middle))) (Program.display_iff.mpr agree) ?_
  intro z mem
  obtain rfl := List.mem_singleton.mp mem
  exact given

/-- Attach the two endpoint conversions to any equation lists already
required by the source permission. The premise for the child remains
exactly the same claim. -/
theorem apply (change : PositionFrame P center middle) (closed : P.Saturated D)
    (part : P.child k middle.val = some inner.val)
    (shape : (if before.isEmpty && after.isEmpty then decide (x = center)
      else aligned observe x.val ⟨cite before,center.val,cite after⟩) = true)
    (each : ∀ q ∈ before ++ inner :: after, D q.val) : D x.val := by
  cases change with
  | exact =>
    exact closed.2 x (.inl (k,center,before,inner,after))
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true part,shape⟩) each
  | equation seen shown =>
    split at shape
    · obtain rfl := of_decide_eq_true shape
      apply from_display closed shown
      refine closed.2 middle (.inl (k,middle,[],inner,[])) ?_ ?_
      · simp [Program.grants,Program.allows,Program.permits,part]
      · intro p mem
        rw [List.mem_singleton.mp mem]
        exact each inner (by simp)
    · simp [aligned,PathPremises.step,seen] at shape
  | step outer inside left right =>
    have link : aligned observe x.val ⟨cite before,center.val,cite after⟩ := by
      split at shape
      · rename_i nils
        obtain rfl := of_decide_eq_true shape
        simp only [Bool.and_eq_true,List.isEmpty_iff] at nils
        obtain ⟨rfl,rfl⟩ := nils
        simp [cite,aligned,PathPremises.step,outer,follows]
      · exact shape
    obtain ⟨l,le,hl⟩ := Program.direct_law left
    obtain ⟨r,re,hr⟩ := Program.direct_law right
    refine closed.2 x (.inl (k,middle,before ++ [l],inner,r :: after)) ?_ ?_
    · change P.permits x (k,middle,before ++ [l],inner,r :: after) = true
      simp only [Program.permits,part,decide_true,Bool.true_and,List.isEmpty_cons,
        Bool.and_false,Bool.false_eq_true,ite_false]
      unfold aligned at link ⊢
      rw [Motion.observed_step.mpr outer] at link
      cases src : PathPremises.step observe x.val with
      | none => rw [src] at link; contradiction
      | some ab =>
        obtain ⟨a,b⟩ := ab
        rw [src] at link
        obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp link
        rw [Motion.observed_step.mpr inside]
        refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
        · rw [List.map_append,List.map_singleton]
          exact add_last _ pre (by simp [PathPremises.step,directed,le])
        · simp only [List.map_cons,follows,PathPremises.step,directed,re,Bool.false_eq_true,
            ite_false,decide_true,
            Bool.true_and]
          exact post
    · intro z mem
      simp only [Program.premises,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with (h | h) | h | h | h
      · exact each z (List.mem_append_left _ h)
      · subst z
        exact hl D (fun _ bad => by cases bad) closed.1 closed.2
      · subst z
        exact each inner (by simp)
      · subst z
        exact hr D (fun _ bad => by cases bad) closed.1 closed.2
      · exact each z (by simp [h])

end PositionFrame

/-! ### Active and passive slots -/

namespace Column

variable {i j : Nat} {c d : Column} {Γ : Context n} {hs : List (Call A.root.judgments n)}

private theorem opening_step (one : atPosition A i = some c) (two : atPosition B j = some d)
    (f : Placement a c d (body a c)) {v w : Endpoint n} {q : Query A.root}
    (V : AtPoint A.root ⟨n,Γ,hs,v⟩) (W : AtPoint A.root ⟨n,Γ,hs,w⟩)
    (part : A.child (.inl i) ⟨n,Γ,hs,.step v w⟩ = some q) :
    ∃ (s t : Endpoint n),
      AtPoint B.root ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,s⟩ ∧
      AtPoint B.root ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,t⟩ ∧
      (a.val.endpoint v).type = s.type ∧ (a.val.endpoint w).type = t.type ∧
      Alternatives B (a.val.endpoint v) s ∧ Alternatives B (a.val.endpoint w) t ∧
      B.child (.inl j) ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,.step s t⟩ =
        some (a.val.sequent q) := by
  obtain ⟨_,_,src,act,read,sw⟩ := located one
  obtain ⟨_,_,dst,rp,next,rw'⟩ := located two
  simp only [Program.child,src,act,bind,Option.bind_some] at part
  obtain ⟨_,_,σ,τ,col,l,r,off,inner⟩ := Port.child_step.mp part
  cases Option.some.inj (col.symm.trans read)
  rw [← Port.field_slot read] at off
  rw [sw] at inner
  refine ⟨_,_,formed a V l,formed a W r,rfl,rfl,displays a l,displays a r,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,dst,Option.bind_eq_some_iff.mpr ⟨_,rp,?_⟩⟩
  apply Port.child_step.mpr
  refine ⟨_,_,_,_,next,f.at_substitution σ,f.at_substitution τ,?_,?_⟩
  · rw [← Port.field_slot next]
    exact f.apart off
  · rw [rw']
    exact f.lift inner

private theorem fixed {hs : List (Call B.root.judgments n)} {x y : Endpoint n}
    (hx : AtPoint B.root ⟨n,Γ,hs,x⟩) (hy : AtPoint B.root ⟨n,Γ,hs,y⟩)
    (same : x.type = y.type) (h : Alternatives B x y) :
    B.sourceGraph.Equiv ⟨_,hx⟩ ⟨_,hy⟩ :=
  Alternatives.equation (ha := hx) (hb := hx) (fun _ => Iff.rfl) (.refl _) h rfl same (.refl _)

private theorem shows_law {hs : List (Call B.root.judgments n)} {x y u v : Endpoint n}
    {hq : Motion.Typed B.root ⟨n,Γ,hs,.equation u.type u.value v.value⟩}
    {hr : Motion.Typed B.root ⟨n,Γ,hs,.equation x.type x.value y.value⟩}
    (left : Alternatives B x u) (right : Alternatives B y v) :
    Shows (P := B) ⟨_,hq⟩ ⟨_,hr⟩ := by
  apply Motion.Display.agrees_complete B.root (fun _ => Iff.rfl)
    (ps := [(u.type,x.type),(u.value,x.value),(v.value,y.value)]) rfl
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨left.symm.type,left.symm.value,right.symm.value⟩

theorem framed (one : atPosition A i = some c) (two : atPosition B j = some d)
    (f : Placement a c d (body a c)) (x y : A.Claim)
    (part : A.child (.inl i) x.val = some y.val) :
    ∃ z, PositionFrame B (a.claim x) z ∧ B.child (.inl j) z.val = some (a.claim y).val := by
  obtain ⟨⟨n,Γ,hs,g⟩,typed⟩ := x
  cases g with
  | step v w =>
    obtain ⟨V,W⟩ := (Motion.step_points A.root (x := ⟨_,Γ,hs,v⟩) (y := ⟨_,Γ,hs,w⟩) rfl).mp typed
    obtain ⟨s,t,L,R,lt,rt,l,r,child⟩ := opening_step one two f V W part
    have ok : Motion.Typed B.root ⟨n,expandCtx a.val.symbols Γ,hs.map a.val.call,.step s t⟩ :=
      (Motion.step_points B.root rfl).mpr ⟨L,R⟩
    exact ⟨⟨_,ok⟩,.step rfl rfl (fixed (OpenAction.Typed.point a.property V) L lt l)
      (fixed R (OpenAction.Typed.point a.property W) rt.symm r.symm),child⟩
  | equation b u v =>
    obtain ⟨_,_,src,act,_,_⟩ := located one
    obtain ⟨_,_,dst,mark,_,_⟩ := located two
    simp only [Program.child,src,act,bind,Option.bind_some] at part
    obtain ⟨m,Δ,ks,p,q,next,same,inner⟩ := Port.child_equation.mp part
    obtain ⟨V,W⟩ := Motion.equation_points A.root (x := ⟨_,Γ,hs,⟨b,u⟩⟩) (y := ⟨_,Γ,hs,⟨b,v⟩⟩) rfl typed
    obtain ⟨s,t,L,R,lt,rt,l,r,child⟩ := opening_step one two f V W
      (q := ⟨_,Δ,ks,.step p q⟩) (by simpa only [Program.child,src,act,bind,Option.bind_some])
    have eq : s.type = t.type := lt.symm.trans rt
    obtain ⟨ok,_⟩ := Program.equation_question (P := B) (x := ⟨_,L⟩) (y := ⟨_,R⟩) rfl rfl eq
    refine ⟨⟨_,ok⟩,.equation rfl (shows_law l r),?_⟩
    simp only [Program.child,dst,mark,bind,Option.bind_some] at child ⊢
    apply Port.child_equation.mpr
    refine ⟨m,expandCtx a.val.symbols Δ,ks.map a.val.call,a.val.endpoint p,a.val.endpoint q,?_,
      congrArg (expand a.val.symbols) same,?_⟩
    · obtain ⟨st,xs⟩ := t
      obtain rfl : s.type = st := eq
      exact child
    · change a.val.sequent y.val = _
      rw [inner]
      rfl
  | _ =>
    obtain ⟨_,_,_,_,_,_,bad⟩ := A.at_position part
    simp [Port.child] at bad


/-- The receiving position has to be present in the appropriate list.
An unmarked field cannot substitute for a marked one. -/
def receives (a : ActionOf A B) (active : Bool) (c : Column) :=
  if active then
    (List.range B.source.sites.length).any fun j =>
      (atPosition B j).any fun d => fitsAt a c d (body a c)
  else
    (columns B.root).any fun d => fitsAt a c d (body a c)

theorem at_mark (ok : checkColumns A (receives a)) (x y : A.Claim)
    (part : A.child (.inl i) x.val = some y.val) :
    ∃ j z, PositionFrame B (a.claim x) z ∧ B.child (.inl j) z.val = some (a.claim y).val := by
  obtain ⟨len,active⟩ := Column.active part
  obtain ⟨u,first⟩ := Option.isSome_iff_exists.mp active
  have found := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr len)
  rw [first,Option.all_some] at found
  obtain ⟨j,_,last⟩ := List.any_eq_true.mp found
  obtain ⟨v,second,good⟩ := (Option.any_eq_true ..).mp last
  obtain ⟨f⟩ := fitsAt_iff.mp good
  exact ⟨j,framed first second f x y part⟩

private theorem from_field {D : Query P.root → Prop} (clear : distinct P.root)
    (closed : P.Saturated D) (x y : P.Claim) (atField : Inside P.root x.val y.val)
    (given : D y.val) : D x.val := by
  obtain ⟨j,width,g⟩ := permission clear atField
  refine closed.2 x _ ((P.congruence_iff .modulo x y j).mpr ⟨rfl,width,g⟩) ?_
  intro p mem
  rw [List.mem_singleton.mp mem]
  exact given

/-- An equation at a passive field can use its premise as a hypothesis.
In particular the argument need not have a closed proof. -/
theorem open_field {D : Query B.root → Prop} (closed : B.Saturated D)
    (clear : distinct B.root) (ok : checkColumns A (receives a)) {q r : Query A.root}
    (hq : Motion.Typed A.root q) (hr : Motion.Typed A.root r) (used : Inside A.root q r)
    (given : D (a.val.sequent r)) : D (a.val.sequent q) := by
  cases used with
  | @binder n Γ hs t b x y =>
    exact from_field clear closed (a.claim ⟨_,hq⟩) (a.claim ⟨_,hr⟩)
      (binder_image a Γ hs t b x y) given
  | @field n Γ hs t x y c mem σ τ l r off m Δ ks b u v opened =>
    obtain ⟨d,available,check⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 c mem)
    obtain ⟨f⟩ := fitsAt_iff.mp check
    obtain ⟨V,W⟩ := Motion.equation_points A.root (x := ⟨_,Γ,hs,⟨t,x⟩⟩) (y := ⟨_,Γ,hs,⟨t,y⟩⟩) rfl hq
    have left := formed a V l
    have right := formed a W r
    obtain ⟨ready,_⟩ := Program.equation_question (P := B) (x := ⟨_,left⟩) (y := ⟨_,right⟩) rfl rfl rfl
    refine PositionFrame.from_display (center := a.claim ⟨_,hq⟩) (middle := ⟨_,ready⟩)
      closed (shows_law (displays a l) (displays a r)) ?_
    refine from_field clear closed ⟨_,ready⟩ (a.claim ⟨_,hr⟩) ?_ given
    exact .field _ _ _ _ _ d available _ _ (f.at_substitution σ) (f.at_substitution τ)
      (f.apart off) _ _ _ _ _ (f.lift opened)

end Column

/-! ### Reading the permissions of a whole presentation -/

/-- The selected occurrences in a set or bag give the same inner
equation after a change of vocabulary. -/
theorem CollectionPermissions.member_grant (fixed : Motion.Display.FixedHeads a.val.symbols)
    (carriers : CollectionPermissions.sends a) {x y : A.Claim} {i j : Nat}
    (used : collectionArgument A.root i x.val = some (j,y.val)) :
    ∃ k, B.grants (a.claim x) (.inr (.inr (.inr k,a.claim y))) := by
  have moved := CollectionPermissions.member_forward fixed carriers x.property used
  obtain ⟨k,inner⟩ := equationContext_iff.mpr (.inr ⟨i,j,moved,rfl⟩)
  exact ⟨k,(B.congruence_iff ..).mpr ⟨rfl,0,inner⟩⟩

namespace PositionFrame

private theorem target (atSites : checkColumns A (Column.receives a))
    (services : ServiceMap.covered a) (k : Program.Key) (x y : A.Claim)
    (part : A.child k x.val = some y.val) :
    ∃ j z, PositionFrame B (a.claim x) z ∧ B.child j z.val = some (a.claim y).val := by
  cases k with
  | inl i =>
    obtain ⟨j,inside⟩ := Column.at_mark atSites x y part
    exact ⟨.inl j,inside⟩
  | inr i =>
    obtain ⟨s,here,used⟩ := Option.bind_eq_some_iff.mp part
    obtain ⟨k,t,found,same⟩ := ServiceMap.atIndex services here
    exact ⟨.inr k,_,.exact,Option.bind_eq_some_iff.mpr ⟨t,found,ServiceMap.use_child same used⟩⟩

def checked (a : ActionOf A B) :=
  portContexts a && keepsLaws a && ServiceMap.covered a &&
    CollectionPermissions.sends a && Column.distinct B.root && checkColumns A (Column.receives a)

theorem displays {h : Hop} (read : action h A B = some a.val) (yes : checked a) (x y : A.Claim)
    (proof : Shows y x) : Shows (a.claim y) (a.claim x) := by
  simp only [checked,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨⟨ports,laws⟩,_⟩,_⟩,_⟩,_⟩ := yes
  exact (display_action read ports).shows laws x y proof

theorem grant {h : Hop} (read : action h A B = some a.val) (yes : checked a) :
    GrantLifts a := by
  simp only [checked,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨⟨ports,laws⟩,services⟩,carriers⟩,clear⟩,sites⟩ := yes
  have display := display_action read ports
  intro D closed x use granted each
  rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · obtain ⟨j,z,change,child⟩ := target sites services k center inner (A.central granted)
    refine change.apply (before := before.map a.claim) (after := after.map a.claim)
      (x := a.claim x) (inner := a.claim inner) closed child ?_ ?_
    · obtain ⟨_,shape⟩ := Bool.and_eq_true_iff.mp granted
      simp only [List.isEmpty_map]
      dsimp only at shape
      split at shape
      · rename_i empty
        rw [ite_eq_left empty]
        obtain rfl := of_decide_eq_true shape
        exact decide_eq_true rfl
      · rename_i full
        rw [ite_eq_right full]
        have mapped := a.incidence.aligned_image shape
        simpa [cite,List.map_map,Function.comp_def,ActionOf.incidence,ActionOf.claim] using mapped
    · intro z member
      have inside : z ∈ (before ++ inner :: after).map a.claim := by simpa using member
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp inside
      exact each y mem
  · obtain ⟨_,s,t,first,last⟩ := (A.conversion_iff .modulo x law).mp granted
    refine closed.2 (a.claim x) (.inr (.inl (.inl (a.claim law)))) ?_ ?_
    · exact (B.conversion_iff ..).mpr ⟨rfl,a.val.point s,a.val.point t,
        by rw [ActionOf.shape,first]; rfl,by rw [ActionOf.shape,last]; rfl⟩
    · intro z mem
      rw [List.mem_singleton.mp mem]
      exact each law List.mem_cons_self
  · obtain ⟨l,m,qs,ok,origin⟩ := ServiceMap.rows read services x i j ps granted
    refine closed.2 (a.claim x) _ ok fun z mem => ?_
    obtain ⟨y,inPs,rfl⟩ := origin z mem
    exact each y inPs
  · exact from_display closed (display.shows laws x r ⟨fuel,Program.display_iff.mp granted⟩)
      (each r List.mem_cons_self)
  · obtain ⟨_,_,hit⟩ := (A.congruence_iff ..).mp granted
    rcases equationContext_iff.mp ⟨i,hit⟩ with ⟨_,field⟩ | ⟨_,_,atMember,_⟩
    · exact Column.open_field closed clear sites x.property r.property (Column.inside_column field)
        (each r List.mem_cons_self)
    · obtain ⟨_,ok⟩ := CollectionPermissions.member_grant (x := x) (y := r) display.fixed carriers atMember
      refine closed.2 (a.claim x) _ ok fun z mem => ?_
      rw [List.mem_singleton.mp mem]
      exact each r List.mem_cons_self

end PositionFrame

#print axioms PositionFrame.apply
#print axioms Column.at_mark
#print axioms Column.open_field
#print axioms PositionFrame.grant

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
