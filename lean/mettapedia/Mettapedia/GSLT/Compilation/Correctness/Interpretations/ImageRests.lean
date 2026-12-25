module

public import Mettapedia.GSLT.Compilation.Correctness.ApartTemplates
public import Mettapedia.GSLT.Compilation.Correctness.SettledNames
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ImageCorrespondence

/-!
# Unknown rests in images

Let an interpretation send each constant to a constant or to a template, so
that a value can be told apart by its image. If two terms differ for every
value of their unknown rests, then so do the terms that their images display.

A rest stays a rest in the image. A collection goes to a collection of the
same kind, with the image of its law, and its members go to the members of the
image. A template has no law. Its instances are no collections, and two of
them are apart as soon as two of the fields are.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Algebra.Collections.Unification (Word)
open ConstantExpansion (Bodies constantNames)
open ConstructorNames (collOf? collOf?_eq_some collOf_nil collOf_cons collNilName collConsName)
open Values (coherent_at settled_app same_iff)
open TemplateInstances

local notation "expand" => ConstantExpansion.expand

variable {b : Bodies Tower.Head} {T U : Theory} {n : Nat} {own : DeclName → Prop}

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

private theorem plain_const {c d : DeclName} (same : b c = .const d) :
    Plain b (.const c : Term n) := fun _ named => by
  obtain rfl := Option.some.inj named
  exact ⟨d,same⟩

/-! ### A constructor that goes to a template -/

theorem Templated.cell {c : DeclName} {p : Term (needs T.entry c)} (h : Templated b T c p)
    (fixed : FixedHeads b) : isCell c = false := by
  refine Bool.eq_false_iff.mpr fun cell => ?_
  rcases Bool.or_eq_true_iff.mp cell with cell | cell <;>
    obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp cell <;>
    obtain rfl := collOf?_eq_some found
  · exact h.2.1 _ (fixed k).1
  · exact h.2.1 _ (fixed k).2

section Keeps

variable (keeps : KeepsValues own b T U)
include keeps

theorem Templated.free {c : DeclName} {p : Term (needs T.entry c)} (h : Templated b T c p) :
    lawAt (laws T) c = none := by
  cases found : lawAt (laws T) c with
  | none => rfl
  | some o =>
    obtain ⟨mem,rfl⟩ := lawAt_some found
    obtain ⟨_,d,renamed⟩ := keeps.named o mem _ List.mem_cons_self
    exact absurd renamed.2 (h.2.1 d)

omit keeps in
/-- A term that is no instance of a template by its constructor. -/
private theorem instance_of {x t : Term n} (h : Sent b T U x t) (other : ¬ Plain b x) :
    ∃ (c : DeclName) (p : Term (needs T.entry c)) (σ s : Fin (needs T.entry c) → Term n),
      x = spine (.const c) (needs T.entry c) σ ∧ Templated b T c p ∧
        fits (laws U) p (fun i t => t = s i) t ∧ ∀ i, Sent b T U (σ i) (s i) := by
  cases h with
  | template form h seen each _ => exact ⟨_,_,_,_,form,h,seen,each⟩
  | app _ _ plain => exact absurd plain other
  | const h => exact absurd (plain_const h.2) other
  | _ => exact absurd (fun _ named => nomatch named) other

/-- An instance of a template has another head than the image of a term whose
constructor goes to a constant. -/
private theorem other_head {c : DeclName} {p : Term (needs T.entry c)}
    {s : Fin (needs T.entry c) → Term n} {y t u : Term n} (h : Templated b T c p)
    (seen : fits (laws U) p (fun i t => t = s i) t) (hy : Sent b T U y u) (plain : Plain b y) :
    headName? t ≠ headName? u := by
  obtain ⟨g,z,e,rfl,named,root,_⟩ := h.instance keeps seen
  intro same
  have head := (named.symm.trans same).trans (hy.head_name plain)
  obtain ⟨c',found,image⟩ := Option.map_eq_some_iff.mp head.symm
  obtain ⟨d,renamed⟩ := plain c' found
  rw [sentTo_eq renamed] at image
  subst image
  exact keeps.rooted _ _ c' d h ⟨hy.known found,renamed⟩ root

/-- The names in a law are own and go to constants. -/
private theorem law_name {p : CollectionLaw} (mem : p ∈ laws T) {c : DeclName}
    (here : c ∈ p.carrier :: (constantNames p.element ++ p.unit.toList)) :
    own c ∧ Renamed b T c (sentTo b c) := by
  obtain ⟨mine,d,h⟩ := keeps.named p mem c here
  rw [sentTo_eq h.2]
  exact ⟨mine,h⟩

omit keeps in
private theorem soft_cell {g : Term n} {c : DeclName} (cell : isCell c)
    (top : headName? g = some c) (e : DeclName) (h : headName? g = some e) :
    ¬ solid (laws U) e := by
  obtain rfl := Option.some.inj (top.symm.trans h)
  simp [solid,cell]

omit keeps in
private theorem soft_law {c : DeclName} {p : CollectionLaw} (law : lawAt (laws U) c = some p)
    (e : DeclName) (h : headName? (.const c : Term n) = some e) : ¬ solid (laws U) e := by
  obtain rfl := Option.some.inj h
  intro hard
  have none := solid.free hard
  rw [law] at none
  cases none

namespace Unknown

/-! ### Constructors that keep their place -/

omit keeps in
theorem stiff_template (keeps : KeepsValues own b T U) {W : Fin n → Bool} {c : DeclName}
    {p : Term (needs T.entry c)} (h : Templated b T c p) : stiff (laws T) W (.const c : Term n) := by
  simp only [stiff,h.free keeps,h.cell keeps.fixed,Option.isNone_none,Bool.not_false,Bool.and_self]

theorem stiff_sent {W : Fin n → Bool} {x t : Term n} (h : Sent b T U x t) :
    stiff (laws U) W t = stiff (laws T) W x := by
  induction h with
  | const h =>
    obtain ⟨empty,cell,law⟩ := keeps.role _ _ h
    simp only [stiff,isCell,empty,cell,law,Option.isNone_map]
  | app _ _ _ one _ => exact one
  | fst _ ih | snd _ ih => exact ih
  | template form h seen =>
    obtain ⟨g,y,e,rfl,named,_,hard⟩ := h.instance keeps seen
    rw [form,stiff_spine,stiff_template keeps h]
    exact stiff_named (t := .app g y) named hard
  | _ => rfl

theorem sure_sent {W : Fin n → Bool} {x t : Term n} (h : Sent b T U x t) :
    sure (laws U) W t = sure (laws T) W x := by
  cases h with
  | app one _ _ | fst one | snd one => exact stiff_sent keeps one
  | template form h seen each whole =>
    have same := stiff_sent keeps (W := W) (.template form h seen each whole)
    have hard : stiff (laws T) W x = true := by
      rw [form,stiff_spine,stiff_template keeps h]
    rw [stiff_sure hard,stiff_sure (same.trans hard)]
  | _ => rfl

/-! ### Variables -/

private theorem waits_sent {f g : Term n} (h : Sent b T U f g) (plain : Plain b f)
    (used : waits f) : waits g := by
  unfold waits at used
  split at used
  · obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp used
    obtain rfl := collOf?_eq_some found
    have cell := (keeps.fixed k).2
    obtain ⟨g,u,rfl,front,_⟩ := Sent.app_left (f := .app _ _) (plain_const cell) h
    obtain ⟨g,a,rfl,front,_⟩ := Sent.app_left (plain_const cell) front
    obtain rfl := Sent.const_left cell front
    simp only [waits,collOf_cons,Option.isSome_some]
  · cases used

/-- Each variable of a term occurs in what its image displays, and each rest
behind a member stays a rest behind a member. -/
theorem occurs_sent (rest : Bool) {W : Fin n → Bool} {x t : Term n} (h : Sent b T U x t)
    (used : occurs rest W x) : occurs rest W t := by
  have both {x y x' y' : Bool} (one : x → x') (two : y → y') (h : x || y) : x' || y' :=
    Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp one two)
  induction h with
  | var => exact used
  | head | const => cases used
  | pi _ _ one two | sigma _ _ one two | pair _ _ one two => exact both one two used
  | id _ _ _ one two three => exact both one (both two three) used
  | lam _ ih | fst _ ih | snd _ ih | refl _ ih => exact ih used
  | @app _ f x g y front last plain one two =>
    refine both (fun h => ?_) (both one two) used
    obtain ⟨h,here⟩ := parts h
    obtain ⟨mark,h⟩ := parts h
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨mark,waits_sent keeps front plain h⟩,?_⟩
    cases x with
    | var i =>
      cases last with
      | var => exact here
      | template form => cases (congrArg headName? form).trans (headName_spine _ _)
    | _ => cases here
  | template form h seen _ _ each =>
    rw [form] at used
    obtain ⟨i,used⟩ := occurs_spine rest (h.cell keeps.fixed) used
    exact occurs_visible rest ((keeps.shown _ _ h).2 i) seen fun a same => same ▸ each i used

omit keeps in
theorem occurs_free {x : Term n} {W : Fin n → Bool} :
    occurs false W x = true ↔ ∃ i, i ∈ x.freeVariables ∧ W i = true := by
  have binder {m : Nat} {W : Fin m → Bool} {S : Set (Fin (m+1))} :
      (∃ i, i ∈ S ∧ up W i = true) ↔ ∃ i, i.succ ∈ S ∧ W i = true := by
    rw [Fin.exists_fin_succ]
    simp [up]
  induction x with
  | var i => simp [occurs,Tm.freeVariables]
  | const | head => simp [occurs,Tm.freeVariables]
  | pi a b ha hb | sigma a b ha hb =>
    simp only [occurs,Bool.or_eq_true,ha,hb,binder,Tm.freeVariables,Set.mem_union,Set.mem_ofPred_eq,
      or_and_right,exists_or]
  | id a x y ha hx hy =>
    simp only [occurs,Bool.or_eq_true,ha,hx,hy,Tm.freeVariables,Set.mem_union,or_and_right,
      exists_or,or_assoc]
  | lam b hb => simp only [occurs,hb,binder,Tm.freeVariables,Set.mem_ofPred_eq]
  | app f x hf hx =>
    simp only [occurs,Bool.false_and,Bool.false_or,Bool.or_eq_true,hf,hx,Tm.freeVariables,
      Set.mem_union,or_and_right,exists_or]
  | pair x y hx hy =>
    simp only [occurs,Bool.or_eq_true,hx,hy,Tm.freeVariables,Set.mem_union,or_and_right,exists_or]
  | fst p ih | snd p ih | refl p ih => exact ih

/-- The same variables occur on both sides. -/
theorem occurs_eq (values : hasValues U) {W : Fin n → Bool} {x t : Term n} (h : Sent b T U x t)
    (calm : settled (laws U) t) : occurs false W t = occurs false W x := by
  refine Bool.eq_iff_iff.mpr ⟨fun used => ?_,occurs_sent keeps false h⟩
  obtain ⟨i,inside,here⟩ := occurs_free.mp used
  refine occurs_free.mpr ⟨i,?_,here⟩
  by_contra gone
  have still := (absent_iff i x).mpr gone
  refine (absent_iff i t).mp (absent_settled values calm h.related ?_) inside
  simp only [absent,decide_eq_true_iff] at still ⊢
  rw [← ConstantExpansion.expand_rename,← ConstantExpansion.expand_rename,still]

/-! ### Collections and other terms -/

/-- Both terms are settled, and the image of the first one displays the second
one. If the mark holds, all constants of the first one are own. -/
structure SettledImage (own : DeclName → Prop) (b : Bodies Tower.Head) (T U : Theory)
    (mine : Prop) (x t : Term n) : Prop where
  sent : Sent b T U x t
  source : settled (laws T) x
  target : settled (laws U) t
  within : mine → Within own x

variable {mine : Prop}

/-- Collections go to collections of the same kind, and nothing else does. -/
theorem corresponds_sent {i : CollType} {o : Option CollectionLaw}
    (mem : ∀ p, o = some p → p ∈ laws T) :
    Corresponds i o (o.map (CollectionLaw.mapConst (sentTo b)))
      (SettledImage (n := n) own b T U mine) where
  cell := by
    rintro a u r t ⟨sent,cx,ct,w⟩
    have cell := (keeps.fixed i).2
    obtain ⟨g,r',rfl,front,last⟩ := Sent.app_left (f := .app (.app _ _) _) (plain_const cell) sent
    obtain ⟨g,u',rfl,front,middle⟩ := Sent.app_left (f := .app _ _) (plain_const cell) front
    obtain ⟨g,a',rfl,front,_⟩ := Sent.app_left (plain_const cell) front
    obtain rfl := Sent.const_left cell front
    obtain ⟨cf,cr,_⟩ := settled_app cx
    obtain ⟨cg,cr',_⟩ := settled_app ct
    exact ⟨a',u',r',rfl,⟨middle,(settled_app cf).2.1,(settled_app cg).2.1,fun h => (w h).1.2⟩,
      ⟨last,cr,cr',fun h => (w h).2⟩⟩
  cell_only := by
    rintro x a u r ⟨sent,_⟩
    obtain ⟨f,r',rfl,front,_⟩ := Sent.app_right keeps (soft_cell (isCell_cons i) rfl) sent
    obtain ⟨f,u',rfl,front,_⟩ := Sent.app_right keeps (soft_cell (isCell_cons i) rfl) front
    obtain ⟨f,a',rfl,front,_⟩ := Sent.app_right keeps (soft_cell (isCell_cons i) rfl) front
    obtain ⟨c,rfl,named⟩ := Sent.const_right keeps front
    have role := (keeps.role _ _ named).2.1
    rw [collOf_cons] at role
    exact ⟨a',u',r',by rw [collOf?_eq_some role.symm]⟩
  empty := by
    rintro a t ⟨sent,_⟩
    have cell := (keeps.fixed i).1
    obtain ⟨g,a',rfl,front,_⟩ := Sent.app_left (plain_const cell) sent
    obtain rfl := Sent.const_left cell front
    exact ⟨a',rfl⟩
  empty_only := by
    rintro x a ⟨sent,_⟩
    obtain ⟨f,a',rfl,front,_⟩ := Sent.app_right keeps (soft_cell (isCell_nil i) rfl) sent
    obtain ⟨c,rfl,named⟩ := Sent.const_right keeps front
    have role := (keeps.role _ _ named).1
    rw [collOf_nil] at role
    exact ⟨a',by rw [collOf?_eq_some role.symm]⟩
  law := Option.isSome_map.symm
  carrier := by
    rintro p p' s t rfl same ⟨sent,cx,ct,w⟩
    cases same
    have named := (law_name keeps (mem p rfl) List.mem_cons_self).2
    obtain ⟨g,s',rfl,front,last⟩ := Sent.app_left (plain_const named.2) sent
    obtain rfl := Sent.const_left named.2 front
    exact ⟨s',rfl,last,(settled_app cx).2.1,(settled_app ct).2.1,fun h => (w h).2⟩
  carrier_only := by
    rintro p p' x s rfl same ⟨sent,_⟩
    cases same
    obtain ⟨here,named⟩ := law_name keeps (mem p rfl) List.mem_cons_self
    have image : lawAt (laws U) (sentTo b p.carrier) = some (p.mapConst (sentTo b)) := by
      rw [(keeps.role _ _ named).2.2,(coherent_at keeps.source.2 (mem p rfl)).1]
      rfl
    obtain ⟨f,s',rfl,front,_⟩ := Sent.app_right keeps (soft_law image) sent
    obtain ⟨c,rfl,other⟩ := Sent.const_right keeps front
    exact ⟨s',by rw [keeps.injective _ _ _ here other named]⟩
  unit := by
    rintro p p' u t rfl same named ⟨sent,_⟩
    cases same
    have image := (law_name keeps (mem p rfl) (c := u) (by simp [named])).2
    exact ⟨sentTo b u,by simp only [CollectionLaw.mapConst,named,Option.map_some],
      Sent.const_left image.2 sent⟩
  unit_only := by
    rintro p p' u x rfl same named ⟨sent,_⟩
    cases same
    obtain ⟨u',unit,rfl⟩ := Option.map_eq_some_iff.mp named
    obtain ⟨here,image⟩ := law_name keeps (mem p rfl) (c := u') (by simp [unit])
    obtain ⟨c,rfl,other⟩ := Sent.const_right keeps sent
    exact ⟨u',unit,by rw [keeps.injective _ _ _ here other image]⟩

/-- A term and what its image displays are read alike. -/
theorem reading_sent {x t : Term n} (h : SettledImage own b T U mine x t) :
    reading (laws U) t =
      (reading (laws T) x).map fun p => (p.1,p.2.map (CollectionLaw.mapConst (sentTo b))) := by
  have literal (i : CollType) := corresponds_sent (n := n) (mine := mine) keeps (i := i)
    (o := none) (fun _ h => nomatch h)
  cases found : reading (laws T) x with
  | some p =>
    obtain ⟨i,o⟩ := p
    rcases reading_iff.mp found with ⟨rfl,⟨a,u,r,rfl⟩ | ⟨a,rfl⟩⟩ | ⟨p,s,rfl,rfl,rfl,law,flat,empty⟩
    · obtain ⟨_,_,_,rfl,_⟩ := (literal i).cell h
      exact reading_iff.mpr (.inl ⟨rfl,.inl ⟨_,_,_,rfl⟩⟩)
    · obtain ⟨_,rfl⟩ := (literal i).empty h
      exact reading_iff.mpr (.inl ⟨rfl,.inr ⟨_,rfl⟩⟩)
    · have mem := (lawAt_some law).1
      obtain ⟨nil,_,image⟩ := keeps.role _ _ (law_name keeps mem List.mem_cons_self).2
      obtain ⟨s',rfl,_⟩ := (corresponds_sent keeps (i := p.kind) (o := some p) fun q same => by
        cases same; exact mem).carrier rfl rfl h
      exact reading_iff.mpr (.inr ⟨_,s',rfl,rfl,rfl,by
        rw [show (p.mapConst (sentTo b)).carrier = sentTo b p.carrier from rfl,image,law]
        rfl,flat,nil.trans empty⟩)
  | none =>
    cases seen : reading (laws U) t with
    | none => rfl
    | some p =>
      obtain ⟨i,o⟩ := p
      rcases reading_iff.mp seen with ⟨rfl,⟨a,u,r,rfl⟩ | ⟨a,rfl⟩⟩ | ⟨p,s,rfl,rfl,rfl,law,flat,empty⟩
      · obtain ⟨_,_,_,rfl⟩ := (literal i).cell_only h
        rw [reading_iff.mpr (.inl ⟨rfl,.inl ⟨_,_,_,rfl⟩⟩)] at found
        cases found
      · obtain ⟨_,rfl⟩ := (literal i).empty_only h
        rw [reading_iff.mpr (.inl ⟨rfl,.inr ⟨_,rfl⟩⟩)] at found
        cases found
      · obtain ⟨f,s',rfl,front,_⟩ := Sent.app_right keeps (soft_law law) h.sent
        obtain ⟨c,rfl,named⟩ := Sent.const_right keeps front
        obtain ⟨nil,_,same⟩ := keeps.role _ _ named
        rw [law] at same
        obtain ⟨q,law',rfl⟩ := Option.map_eq_some_iff.mp same.symm
        obtain ⟨_,rfl⟩ := lawAt_some law'
        rw [reading_iff.mpr (.inr ⟨q,s',rfl,rfl,rfl,law',flat,nil.symm.trans empty⟩)] at found
        cases found

/-- Equal values have equal images, and only equal values do. -/
theorem same_sent {px py : Prop} (either : px ∨ py) {x y t u : Term n}
    (hx : SettledImage own b T U px x t) (hy : SettledImage own b T U py y u) :
    same x y = same t u := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_,fun h => ?_⟩
  · refine same_of_related keeps.target.1 keeps.target.2 hx.target hy.target ?_
    exact hx.sent.related.symm.trans
      (((same_related h).sent keeps.kept keeps.fixed).trans hy.sent.related)
  · have equal := (same_iff hx.target hy.target).mp h
    refine same_of_related keeps.source.1 keeps.source.2 hx.source hy.source ?_
    rcases either with here | here
    · exact (Sent.injective keeps _ (Nat.lt_succ_self _) (hx.within here) hy.sent hx.sent hy.source
        hx.source hy.target hx.target equal.symm).symm
    · exact Sent.injective keeps _ (Nat.lt_succ_self _) (hy.within here) hx.sent hy.sent hx.source
        hy.source hx.target hy.target equal

private theorem alike_sent {px py : Prop} (either : px ∨ py) {P Q : Term n → Term n → Prop}
    (hp : ∀ {x t}, P x t → SettledImage own b T U px x t)
    (hq : ∀ {x t}, Q x t → SettledImage own b T U py x t) {x y t u : Term n ⊕ (Bool × Term n)}
    (hx : Sum.LiftRel P (fun p q => p.1 = q.1 ∧ SettledImage own b T U px p.2 q.2) x t)
    (hy : Sum.LiftRel Q (fun p q => p.1 = q.1 ∧ SettledImage own b T U py p.2 q.2) y u) :
    alike x y = alike t u := by
  cases hx with
  | inl one =>
    cases hy with
    | inl two => exact same_sent keeps either (hp one) (hq two)
    | inr => rfl
  | inr one =>
    cases hy with
    | inl => rfl
    | inr two => simp only [alike,one.1,two.1,same_sent keeps either one.2 two.2]

omit keeps in
private theorem joined {j : Nat} {xs ts : List (Term j)} (all : List.Forall₂ (Sent b T U) xs ts) :
    (∀ x ∈ xs, settled (laws T) x) → (∀ t ∈ ts, settled (laws U) t) →
      (mine → ∀ x ∈ xs, Within own x) → List.Forall₂ (SettledImage own b T U mine) xs ts := by
  induction all with
  | nil => exact fun _ _ _ => .nil
  | cons one _ ih =>
    intro cx ct w
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp cx
    obtain ⟨first',rest'⟩ := List.forall_mem_cons.mp ct
    exact .cons ⟨one,first,first',fun h => w h _ List.mem_cons_self⟩
      (ih rest rest' fun h x mem => w h x (List.mem_cons_of_mem _ mem))

omit keeps in
/-- A constructor that goes to a constant keeps its place and its parts. -/
theorem below_sent {x t : Term n} (h : SettledImage own b T U mine x t) (plain : Plain b x) :
    top t = top x ∧ List.Forall₂ (SettledImage own b T U mine) (below x).1 (below t).1 ∧
      List.Forall₂ (SettledImage own b T U mine) (below x).2 (below t).2 := by
  obtain ⟨sent,cx,ct,w⟩ := h
  have all : top t = top x ∧ List.Forall₂ (Sent b T U) (below x).1 (below t).1 ∧
      List.Forall₂ (Sent b T U) (below x).2 (below t).2 := by
    cases sent with
    | template form h =>
      obtain ⟨d,same⟩ := plain _ ((congrArg headName? form).trans (headName_spine _ _))
      exact absurd same (h.2.1 d)
    | var | head | const => exact ⟨rfl,.nil,.nil⟩
    | pi one two | sigma one two => exact ⟨rfl,.cons one .nil,.cons two .nil⟩
    | id one two three => exact ⟨rfl,.cons one (.cons two (.cons three .nil)),.nil⟩
    | lam one => exact ⟨rfl,.nil,.cons one .nil⟩
    | app one two _ | pair one two => exact ⟨rfl,.cons one (.cons two .nil),.nil⟩
    | fst one | snd one | refl one => exact ⟨rfl,.cons one .nil,.nil⟩
  exact ⟨all.1,joined all.2.1 (below_settled cx).1 (below_settled ct).1
      fun h => (within_below (w h)).1,
    joined all.2.2 (below_settled cx).2 (below_settled ct).2 fun h => (within_below (w h)).2⟩

/-! ### Terms that are apart -/

omit keeps in
private theorem paired {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop} {xs : List α}
    {xs' : List α'} {ys : List β} {ys' : List β'} (hx : List.Forall₂ R xs xs')
    (hy : List.Forall₂ S ys ys') :
    ∀ p ∈ xs.zip ys, ∃ q ∈ xs'.zip ys', R p.1 q.1 ∧ S p.2 q.2 := by
  induction hx generalizing ys ys' with
  | nil => exact fun _ h => nomatch h
  | cons one _ ih =>
    cases hy with
    | nil => exact fun _ h => nomatch h
    | cons two rest =>
      refine List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self,one,two⟩,fun p mem => ?_⟩
      obtain ⟨q,here,h⟩ := ih rest p mem
      exact ⟨q,List.mem_cons_of_mem _ here,h⟩

omit keeps in
private theorem members {α α' ι ι' : Type} {R : α → α' → Prop} {S : ι → ι' → Prop}
    {xs : Word α ι} {ts : Word α' ι'} (h : List.Forall₂ (Sum.LiftRel R S) xs ts) :
    List.Forall₂ (Sum.LiftRel (fun a a' => R a a' ∧ .inl a' ∈ ts) S) xs ts := by
  obtain ⟨size,each⟩ := List.forall₂_iff_zip.mp h
  refine List.forall₂_iff_zip.mpr ⟨size,fun {x t} mem => ?_⟩
  have here := (List.of_mem_zip mem).2
  cases each mem with
  | inl one => exact .inl ⟨one,here⟩
  | inr one => exact .inr one

theorem apartAt_sent (values : hasValues U) (k : Nat) : ∀ {n : Nat} {W : Fin n → Bool}
    {px py : Prop} {x y t u : Term n}, px ∨ py → SettledImage own b T U px x t →
      SettledImage own b T U py y u → apartAt (laws T) k W x y →
        ∀ j, height t + height u < j → apartAt (laws U) j W t u := by
  have read := keeps.target.1
  have ok := keeps.target.2
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n W px py x y t u either hx hy far j enough
    have ox := occurs_eq keeps values (W := W) hx.sent hx.target
    have oy := occurs_eq keeps values (W := W) hy.sent hy.target
    by_cases used : (occurs false W x || occurs false W y) = true
    · have image : (occurs false W t || occurs false W u) = true := by
        rw [ox,oy]
        exact used
      obtain _ | k := k
      · simp only [apartAt,used,Bool.not_true,Bool.false_and,Bool.false_eq_true] at far
      obtain _ | j := j
      · omega
      have whole := far
      simp only [apartAt,used,ite_true] at far
      cases seen : (reading (laws T) x).or (reading (laws T) y) with
      | some p =>
        obtain ⟨i,o⟩ := p
        have mem (p : CollectionLaw) (same : o = some p) : p ∈ laws T := by
          subst same
          rcases Option.or_eq_some_iff.mp seen with h | ⟨_,h⟩ <;> exact (reading_law h).1
        have lists : (reading (laws U) t).or (reading (laws U) u) =
            some (i,o.map (CollectionLaw.mapConst (sentTo b))) := by
          rw [reading_sent keeps hx,reading_sent keeps hy]
          rcases Option.or_eq_some_iff.mp seen with h | ⟨h,h'⟩
          · rw [h]; rfl
          · rw [h,h']; rfl
        have known {mine : Prop} {x t : Term n} (h : SettledImage own b T U mine x t) :
            plain (laws T) W x = plain (laws U) W t := by
          rw [plain,plain,occurs_eq keeps values h.sent h.target,sure_sent keeps h.sent]
        have low {t a : Term n} (here : .inl a ∈ spread (plain (laws U) W) i
            (o.map (CollectionLaw.mapConst (sentTo b))) o.isNone t) : height a ≤ height t := by
          cases o with
          | none => exact ((spread_height _ _ _ (Nat.lt_succ_self _)).1 here).le
          | some => exact (spread_height _ _ _ (Nat.lt_succ_self _)).2 here
        have lower {t a : Term n} (h : reading (laws U) t =
            some (i,o.map (CollectionLaw.mapConst (sentTo b)))) (here : .inl a ∈
              spread (plain (laws U) W) i (o.map (CollectionLaw.mapConst (sentTo b))) o.isNone t) :
            height a < height t :=
          reading_height _ _ h (by rw [Option.isNone_map]; exact here)
        rw [seen] at far
        simp only [apartAt,image,ite_true,lists,Option.isNone_map]
        refine wordsApart_rel
          (members (spread_rel (corresponds_sent keeps mem) known _ (Nat.lt_succ_self _) hx _))
          (members (spread_rel (corresponds_sent keeps mem) known _ (Nat.lt_succ_self _) hy _))
          (fun _ _ _ _ => alike_sent keeps either And.left And.left) (fun a a' b b' one two far =>
            ih k (Nat.lt_succ_self k) either one.1 two.1 far j ?_) far
        rcases Option.or_eq_some_iff.mp lists with h | ⟨_,h⟩
        · have := lower h one.2
          have := low two.2
          omega
        · have := low one.2
          have := lower h two.2
          omega
      | none =>
        rw [seen] at far
        obtain ⟨front,far⟩ := parts far
        obtain ⟨sx,sy⟩ := parts front
        have st := (sure_sent keeps (W := W) hx.sent).trans sx
        have su := (sure_sent keeps (W := W) hy.sent).trans sy
        by_cases plain : Plain b x
        · by_cases plain' : Plain b y
          · obtain ⟨tx,bx,dx⟩ := below_sent hx plain
            obtain ⟨ty,cy,dy⟩ := below_sent hy plain'
            refine apartAt_step read ok hx.target hy.target st su ?_
            rcases Bool.or_eq_true_iff.mp far with far | far
            · exact .inl (by rw [tx,ty]; exact bne_iff_ne.mp far)
            rcases Bool.or_eq_true_iff.mp far with far | far <;>
              obtain ⟨p,here,far⟩ := List.any_eq_true.mp far
            · obtain ⟨q,there,one,two⟩ := paired bx cy p here
              have inside := List.of_mem_zip there
              have := (below_height t).1 _ inside.1
              have := (below_height u).1 _ inside.2
              exact .inr (.inl ⟨q,there,ih k (Nat.lt_succ_self k) either one two far j (by omega)⟩)
            · obtain ⟨q,there,one,two⟩ := paired dx dy p here
              have inside := List.of_mem_zip there
              have := (below_height t).2 _ inside.1
              have := (below_height u).2 _ inside.2
              exact .inr (.inr ⟨q,there,ih k (Nat.lt_succ_self k) either one two far j (by omega)⟩)
          · obtain ⟨c,p,σ,s,rfl,h,shown,each⟩ := instance_of hy.sent plain'
            exact apartAt_heads read ok hx.target hy.target st su
              (other_head keeps h shown hx.sent plain).symm _ enough
        · obtain ⟨c,p,σ,s,rfl,h,shown,each⟩ := instance_of hx.sent plain
          by_cases plain' : Plain b y
          · exact apartAt_heads read ok hx.target hy.target st su
              (other_head keeps h shown hy.sent plain') _ enough
          · obtain ⟨c',p',σ',s',rfl,h',shown',each'⟩ := instance_of hy.sent plain'
            by_cases equal : c = c'
            · subst equal
              obtain rfl := Option.some.inj (h.2.2.symm.trans h'.2.2)
              obtain ⟨i,d,le,far⟩ := apartAt_spine (stiff_template keeps h) hx.source hy.source whole
              refine visible_apart read ok ((keeps.shown _ _ h).2 i) shown shown' hx.target
                hy.target (fun a b one two ca cb j enough => ?_) _ enough
              subst one two
              exact ih d (by omega) either
                ⟨each i,(settled_spine hx.source).2 i,ca,fun m => (within_spine.mp (hx.within m)).2 i⟩
                ⟨each' i,(settled_spine hy.source).2 i,cb,fun m => (within_spine.mp (hy.within m)).2 i⟩
                far j enough
            · exact clash_apart read ok (keeps.separate _ _ _ _ h h' equal) shown shown' hx.target
                hy.target _ enough
    · have gone := Bool.eq_false_iff.mpr used
      rw [apartAt_closed gone,same_sent keeps either hx hy] at far
      rw [apartAt_closed (by rw [ox,oy]; exact gone)]
      exact far

/-- If two terms differ for every value of their rests, then so do the terms
that their images display. One of the two terms has own constants only. -/
theorem apart_sent (values : hasValues U) {W : Fin n → Bool} {px py : Prop} {x y t u : Term n}
    (either : px ∨ py) (hx : SettledImage own b T U px x t) (hy : SettledImage own b T U py y u)
    (far : apart (laws T) W x y) : apart (laws U) W t u :=
  apartAt_sent keeps values _ either hx hy far _ (Nat.lt_succ_self _)

end Unknown

end Keeps

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
