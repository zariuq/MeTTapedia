module

public import Mettapedia.GSLT.Compilation.Correctness.ConstructorTemplates
public import Mettapedia.GSLT.Compilation.Correctness.TypedValues
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawPreservation

/-!
# Settled terms and their images

Let an interpretation send each constant to a constant or to a template. A
constant that goes to a constant keeps its law. A constructor that goes to a
template has no law, and each of its fields stands at a place of the
template that no computation reaches. Its image differs from that of every
other constant at such a place.

Several constants, for example two sorts, can still go to the same one. A
constant that shares its image with no other is called own here.

Then a settled term with own constants can be read back from its image. The
proof relates each settled term to the settled terms that its image
displays. A template hides some of its parts, so that a term has many such
partners. If partners of two terms are the same value, and one of the terms
has own constants only, then the terms display each other. The relation is
also kept when a law is used on both sides.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstantExpansion (Bodies constantNames)
open ConstructorNames (collLit collOf? collOf?_eq_some collOf_nil collOf_cons collNilName
  collConsName unfoldCollLit unfoldCollLit_eq)
open Values (canon coherent_at unfold_literal literal_injective canon_literal literal_of_canon
  settled_app settled_literal same_iff inert_cell)
open TemplateInstances

local notation "expand" => ConstantExpansion.expand

variable {b : Bodies Tower.Head} {T U : Theory} {n : Nat}

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

/-! ### What the interpretation does with the constants -/

def declaredNames (e : Entry) : List DeclName := (program e).profiles.map Prod.fst

/-- The constant to which a constant goes. -/
def sentTo (b : Bodies Tower.Head) (c : DeclName) : DeclName :=
  match b c with | .const d => d | _ => c

theorem sentTo_eq {c d : DeclName} (h : b c = .const d) : sentTo b c = d := by
  simp only [sentTo,h]

/-- The constant is declared, or literal collections are built with it. -/
def Known (e : Entry) (c : DeclName) : Prop := c ∈ declaredNames e ∨ isCell c

def Renamed (b : Bodies Tower.Head) (T : Theory) (c d : DeclName) : Prop :=
  Known T.entry c ∧ b c = .const d

/-- The constant goes to a template with a hole for each of its fields. -/
def Templated (b : Bodies Tower.Head) (T : Theory) (c : DeclName)
    (p : Term (needs T.entry c)) : Prop :=
  Known T.entry c ∧ (∀ d, b c ≠ .const d) ∧ opened (needs T.entry c) (b c) = some p

/-- The conditions under which a value can be told apart by its image from
every other value. The constants in `own` share their image with no other
constant. All constants of the value are among them. -/
structure KeepsValues (own : DeclName → Prop) (b : Bodies Tower.Head) (T U : Theory) : Prop where
  source : lawsRead T ∧ coherent (laws T)
  target : lawsRead U ∧ coherent (laws U)
  types : typedLaws T ∧ typedLaws U
  kept : lawsSent b T U
  fixed : FixedHeads b
  total : ∀ c, Known T.entry c → (∃ d, b c = .const d) ∨ ∃ p, Templated b T c p
  named : ∀ o ∈ laws T, ∀ c ∈ o.carrier :: (constantNames o.element ++ o.unit.toList),
    own c ∧ ∃ d, Renamed b T c d
  sets : ∀ o ∈ laws T, o.flatten → o.kind = .hashSet → ∀ c, Known T.entry c → own c
  role : ∀ c d, Renamed b T c d → collOf? collNilName d = collOf? collNilName c ∧
    collOf? collConsName d = collOf? collConsName c ∧
    lawAt (laws U) d = (lawAt (laws T) c).map (.mapConst (sentTo b))
  injective : ∀ c c' d, own c' → Renamed b T c d → Renamed b T c' d → c = c'
  ends : ∀ c p, Templated b T c p → ∃ A s, (rules T.entry).constantType c = some A ∧
    final A = some (.constant s)
  shown : ∀ c p, Templated b T c p → firm (laws U) p ∧ ∀ i, visible (laws U) p i
  rooted : ∀ c p c' d, Templated b T c p → Renamed b T c' d → headName? p ≠ some d
  separate : ∀ c p c' p', Templated b T c p → Templated b T c' p' → c ≠ c' → clash (laws U) p p'

/-- The head of the term is no constant that goes to a template. -/
def Plain (b : Bodies Tower.Head) (f : Term n) : Prop :=
  ∀ c, headName? f = some c → ∃ d, b c = .const d

/-- The image of the first term displays the second one, part by part
except in the hidden parts of templates. -/
inductive Sent (b : Bodies Tower.Head) (T U : Theory) : {n : Nat} → Term n → Term n → Prop
  | var {n : Nat} (i : Fin n) : Sent b T U (.var i) (.var i)
  | head {n : Nat} (u : Tower.Head) : Sent b T U (n := n) (.head u) (.head u)
  | pi {n : Nat} {x u : Term n} {y v : Term (n+1)} (one : Sent b T U x u) (two : Sent b T U y v) :
      Sent b T U (.pi x y) (.pi u v)
  | sigma {n : Nat} {x u : Term n} {y v : Term (n+1)} (one : Sent b T U x u)
      (two : Sent b T U y v) : Sent b T U (.sigma x y) (.sigma u v)
  | id {n : Nat} {x y z u v w : Term n} (one : Sent b T U x u) (two : Sent b T U y v)
      (three : Sent b T U z w) : Sent b T U (.id x y z) (.id u v w)
  | lam {n : Nat} {x u : Term (n+1)} (one : Sent b T U x u) : Sent b T U (.lam x) (.lam u)
  | pair {n : Nat} {x y u v : Term n} (one : Sent b T U x u) (two : Sent b T U y v) :
      Sent b T U (.pair x y) (.pair u v)
  | fst {n : Nat} {x u : Term n} (one : Sent b T U x u) : Sent b T U (.fst x) (.fst u)
  | snd {n : Nat} {x u : Term n} (one : Sent b T U x u) : Sent b T U (.snd x) (.snd u)
  | refl {n : Nat} {x u : Term n} (one : Sent b T U x u) : Sent b T U (.refl x) (.refl u)
  | const {n : Nat} {c d : DeclName} (h : Renamed b T c d) :
      Sent b T U (n := n) (.const c) (.const d)
  | app {n : Nat} {f x g y : Term n} (one : Sent b T U f g) (two : Sent b T U x y)
      (plain : Plain b f) : Sent b T U (.app f x) (.app g y)
  | template {n : Nat} {v t : Term n} {c : DeclName} {p : Term (needs T.entry c)}
      {σ s : Fin (needs T.entry c) → Term n} (form : v = spine (.const c) (needs T.entry c) σ)
      (h : Templated b T c p) (seen : fits (laws U) p (fun i t => t = s i) t)
      (each : ∀ i, Sent b T U (σ i) (s i)) (whole : Related U (expand b v) t) : Sent b T U v t

namespace Sent

variable {v w t u : Term n}

theorem related (h : Sent b T U v t) : Related U (expand b v) t := by
  induction h with
  | var | head => exact .same _
  | pi _ _ one two => exact .pi one two
  | sigma _ _ one two => exact .sigma one two
  | id _ _ _ one two three => exact .id one two three
  | lam _ one => exact .lam one
  | pair _ _ one two => exact .pair one two
  | fst _ one => exact .fst one
  | snd _ one => exact .snd one
  | refl _ one => exact .refl one
  | @const n c d h =>
    change Related U (liftClosed (b c)) (.const d)
    rw [h.2]
    exact .same _
  | app _ _ _ one two => exact .app one two
  | template _ _ _ _ whole => exact whole

/-- The constant at the head of the term is known. -/
theorem known (h : Sent b T U v t) {c : DeclName} (named : headName? v = some c) :
    Known T.entry c := by
  induction h with
  | const h =>
    obtain rfl := Option.some.inj named
    exact h.1
  | app _ _ _ ih _ => exact ih named
  | template form h =>
    rw [form,headName_spine] at named
    obtain rfl := Option.some.inj named
    exact h.1
  | _ => cases named

/-- All constants of the term are known. -/
theorem within (h : Sent b T U v t) : Within (Known T.entry) v := by
  induction h with
  | var | head => trivial
  | pi _ _ one two | sigma _ _ one two | pair _ _ one two | app _ _ _ one two => exact ⟨one,two⟩
  | id _ _ _ one two three => exact ⟨one,two,three⟩
  | lam _ one | fst _ one | snd _ one | refl _ one => exact one
  | const h => exact h.1
  | template form h _ _ _ each =>
    rw [form]
    exact within_spine.mpr ⟨h.1,each⟩

theorem head_name (h : Sent b T U v t) (plain : Plain b v) :
    headName? t = (headName? v).map (sentTo b) := by
  induction h with
  | const h => exact congrArg some (sentTo_eq h.2).symm
  | app _ _ plain ih _ => exact ih plain
  | template form h =>
    obtain ⟨d,same⟩ := plain _ ((congrArg headName? form).trans (headName_spine _ _))
    exact absurd same (h.2.1 d)
  | _ => rfl

end Sent

/-! ### Instances of templates -/

private theorem applied_template {L : List CollectionLaw} : ∀ {k : Nat} {t : Term 0} {p : Term k},
    opened k t = some p → firm L p → (∀ i, visible L p i) → (∀ d, t ≠ .const d) →
      ∃ f x, p = .app f x
  | 0, t, p, h, hard, _, other => by
    obtain rfl : t = p := Option.some.inj h
    cases t with
    | const d => exact absurd rfl (other d)
    | app f x => exact ⟨f,x,rfl⟩
    | _ => cases hard
  | k+1, _, p, _, hard, all, _ => by
    cases p with
    | const d => cases all 0
    | app f x => exact ⟨f,x,rfl⟩
    | _ => cases hard

section Keeps

variable {own : DeclName → Prop} (keeps : KeepsValues own b T U)

include keeps

theorem Templated.instance {c : DeclName} {p : Term (needs T.entry c)} (h : Templated b T c p)
    {S : Fin (needs T.entry c) → Term n → Prop} {t : Term n} (seen : fits (laws U) p S t) :
    ∃ g y e, t = .app g y ∧ headName? g = some e ∧ headName? p = some e ∧ solid (laws U) e := by
  obtain ⟨hard,all⟩ := keeps.shown c p h
  obtain ⟨f,x,form⟩ := applied_template h.2.2 hard all h.2.1
  obtain ⟨e,named,here⟩ := firm.head hard
  have top := (fits_head hard seen).trans named
  rw [form] at seen hard
  obtain ⟨g,y,rfl,_⟩ := seen hard
  exact ⟨g,y,e,rfl,top,named,here⟩

namespace Sent

variable {v w t u : Term n}

omit keeps in
theorem const_left {c d : DeclName} (same : b c = .const d) (h : Sent b T U (.const c : Term n) t) :
    t = .const d := by
  cases h with
  | const h => rw [Tm.const.inj (same.symm.trans h.2)]
  | template form h =>
    have named := (congrArg headName? form).trans (headName_spine _ _)
    obtain rfl := Option.some.inj named
    exact absurd same (h.2.1 d)

omit keeps in
theorem app_left {f x : Term n} (plain : Plain b f) (h : Sent b T U (.app f x) t) :
    ∃ g y, t = .app g y ∧ Sent b T U f g ∧ Sent b T U x y := by
  cases h with
  | app one two _ => exact ⟨_,_,rfl,one,two⟩
  | template form h =>
    obtain ⟨d,same⟩ := plain _ ((congrArg headName? form).trans (headName_spine _ _))
    exact absurd same (h.2.1 d)

theorem const_right {d : DeclName} (h : Sent b T U v (.const d)) :
    ∃ c, v = .const c ∧ Renamed b T c d := by
  cases h with
  | const h => exact ⟨_,rfl,h⟩
  | template form h seen =>
    obtain ⟨_,_,_,impossible,_⟩ := h.instance keeps seen
    cases impossible

theorem app_right {g y : Term n} (soft : ∀ e, headName? g = some e → ¬ solid (laws U) e)
    (h : Sent b T U v (.app g y)) : ∃ f x, v = .app f x ∧ Sent b T U f g ∧ Sent b T U x y := by
  cases h with
  | app one two _ => exact ⟨_,_,rfl,one,two⟩
  | template form h seen =>
    obtain ⟨_,_,e,same,named,_,hard⟩ := h.instance keeps seen
    obtain ⟨rfl,rfl⟩ := Tm.app.inj same
    exact absurd hard (soft e named)

/-! ### Literal collections -/

omit keeps in
private theorem plain_of {f : Term n} {c d : DeclName} (named : headName? f = some c)
    (same : b c = .const d) : Plain b f := fun e h => by
  obtain rfl := Option.some.inj (named.symm.trans h)
  exact ⟨d,same⟩

omit keeps in
/-- All members of a settled literal have its element type. -/
private theorem same_element {L : List CollectionLaw} {k : CollType} {a a' y : Term n}
    {ts : List (Term n)}
    (calm : settled L (.app (.app (.app (.const (collConsName k)) a) y) (collLit k a' ts))) :
    a' = a := by
  have still := (settled_app calm).2.2
  rw [inert_cell,restOf,unfold_literal] at still
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp still).2

theorem literal_left {k : CollType} {a : Term n} {xs : List (Term n)} :
    ∀ {t : Term n}, settled (laws U) t → Sent b T U (collLit k a xs) t →
      ∃ a' ts, t = collLit k a' ts ∧ Sent b T U a a' ∧ List.Forall₂ (Sent b T U) xs ts := by
  obtain ⟨empty,cell⟩ := keeps.fixed k
  induction xs with
  | nil =>
    intro t _ h
    obtain ⟨g,y,rfl,one,two⟩ := app_left (plain_of rfl empty) h
    obtain rfl := const_left empty one
    exact ⟨y,[],rfl,two,.nil⟩
  | cons x xs ih =>
    intro t calm h
    obtain ⟨g,r,rfl,front,rest⟩ := app_left (plain_of rfl cell) h
    obtain ⟨g,y,rfl,front,first⟩ := app_left (plain_of rfl cell) front
    obtain ⟨g,e,rfl,front,_⟩ := app_left (plain_of rfl cell) front
    obtain rfl := const_left cell front
    obtain ⟨a',ts,rfl,sort,all⟩ := ih (settled_app calm).2.1 rest
    obtain rfl := same_element calm
    exact ⟨a',y :: ts,rfl,sort,.cons first all⟩

theorem literal_right {k : CollType} {a' : Term n} {ts : List (Term n)} :
    ∀ {v : Term n}, settled (laws T) v → Sent b T U v (collLit k a' ts) →
      ∃ a xs, v = collLit k a xs ∧ Sent b T U a a' ∧ List.Forall₂ (Sent b T U) xs ts := by
  have soft {g : Term n} {c : DeclName} (cell : isCell c) (top : headName? g = some c)
      (e : DeclName) (h : headName? g = some e) : ¬ solid (laws U) e := by
    obtain rfl := Option.some.inj (top.symm.trans h)
    simp [solid,cell]
  induction ts with
  | nil =>
    intro v _ h
    obtain ⟨g,y,rfl,one,two⟩ := app_right keeps (soft (isCell_nil k) rfl) h
    obtain ⟨c,rfl,named⟩ := const_right keeps one
    have role := (keeps.role _ _ named).1
    rw [collOf_nil] at role
    obtain rfl := collOf?_eq_some role.symm
    exact ⟨y,[],rfl,two,.nil⟩
  | cons s ts ih =>
    intro v calm h
    obtain ⟨g,r,rfl,front,rest⟩ := app_right keeps (soft (isCell_cons k) rfl) h
    obtain ⟨g,x,rfl,front,first⟩ := app_right keeps (soft (isCell_cons k) rfl) front
    obtain ⟨g,e,rfl,front,_⟩ := app_right keeps (soft (isCell_cons k) rfl) front
    obtain ⟨c,rfl,named⟩ := const_right keeps front
    have role := (keeps.role _ _ named).2.1
    rw [collOf_cons] at role
    obtain rfl := collOf?_eq_some role.symm
    obtain ⟨a,xs,rfl,sort,all⟩ := ih (settled_app calm).2.1 rest
    obtain rfl := same_element calm
    exact ⟨a,x :: xs,rfl,sort,.cons first all⟩

theorem literal {k : CollType} {a a' : Term n} (sort : Sent b T U a a') {xs ts : List (Term n)}
    (all : List.Forall₂ (Sent b T U) xs ts) : Sent b T U (collLit k a xs) (collLit k a' ts) := by
  obtain ⟨empty,cell⟩ := keeps.fixed k
  induction all with
  | nil => exact .app (.const ⟨.inr (isCell_nil k),empty⟩) sort (plain_of rfl empty)
  | cons first _ ih =>
    exact .app (.app (.app (.const ⟨.inr (isCell_cons k),cell⟩) sort (plain_of rfl cell)) first
      (plain_of rfl cell)) ih (plain_of rfl cell)

/-! ### Terms with the same image -/

/-- The value of the image. -/
private noncomputable def imageValue (b : Bodies Tower.Head) (U : Theory) (v : Term n) : Term n :=
  (Values.run (laws U) n (expand b v) []).getD v

private theorem imageValue_eq (h : Sent b T U v t) (calm : settled (laws U) t) :
    imageValue b U v = canon t := by
  rw [imageValue,Values.related_run keeps.target.1 keeps.target.2 h.related [],
    Values.settled_run keeps.target.2 calm,Option.getD_some]

private theorem imageValues {xs ts : List (Term n)} (all : List.Forall₂ (Sent b T U) xs ts)
    (calm : ∀ t ∈ ts, settled (laws U) t) : xs.map (imageValue b U) = ts.map canon := by
  induction all with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp calm
    rw [List.map_cons,List.map_cons,imageValue_eq keeps one first,ih rest]

omit keeps in
private theorem partner {R : Term n → Term n → Prop} {xs ts : List (Term n)}
    (all : List.Forall₂ R xs ts) : ∀ x ∈ xs, ∃ t ∈ ts, R x t := by
  induction all with
  | nil => exact fun _ mem => nomatch mem
  | cons one _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self,one⟩,
      fun x mem => (ih x mem).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩⟩

omit keeps in
private theorem element_smaller (k : CollType) (a : Term n) (xs : List (Term n)) :
    sizeOf a < sizeOf (collLit k a xs) := by
  induction xs with
  | nil =>
    change sizeOf a < sizeOf (Tm.app (.const (collNilName k)) a)
    simp only [Tm.app.sizeOf_spec]
    omega
  | cons x xs ih =>
    change sizeOf a < sizeOf (Tm.app (.app (.app (.const (collConsName k)) a) x) (collLit k a xs))
    simp only [Tm.app.sizeOf_spec]
    omega

open Classical in
/-- Collections with the same image have the same members, if this is so for
the members. -/
private theorem same_literals {k : CollType} {a a₂ : Term n} (sort : Related T a a₂)
    {xs ys ts us : List (Term n)} (left : List.Forall₂ (Sent b T U) xs ts)
    (right : List.Forall₂ (Sent b T U) ys us) (ct : ∀ t ∈ ts, settled (laws U) t)
    (cu : ∀ u ∈ us, settled (laws U) u)
    (each : ∀ x ∈ xs, ∀ y ∈ ys, ∀ t ∈ ts, ∀ u ∈ us, Sent b T U x t → Sent b T U y u →
      canon t = canon u → Related T x y)
    (same : Alike k (ts.map canon) (us.map canon)) :
    Related T (collLit k a xs) (collLit k a₂ ys) := by
  let eq (x y : Term n) : Bool := decide (x ∈ xs ∧ y ∈ ys ∧ imageValue b U x = imageValue b U y)
  have sound (x y : Term n) (h : eq x y = true) : Related T x y := by
    obtain ⟨hx,hy,equal⟩ := of_decide_eq_true h
    obtain ⟨t,ht,one⟩ := partner left x hx
    obtain ⟨u,hu,two⟩ := partner right y hy
    rw [imageValue_eq keeps one (ct t ht),imageValue_eq keeps two (cu u hu)] at equal
    exact each x hx y hy t ht u hu one two equal
  refine sort.members sound ((Values.sameMembers_iff (f := imageValue b U) (g := imageValue b U)
    fun x hx y hy => ?_).mpr ?_)
  · simp only [eq,hx,hy,true_and,decide_eq_true_eq]
  · rw [imageValues keeps left ct,imageValues keeps right cu]
    exact same

omit keeps in
private theorem related_spine {f : Term n} : ∀ {k : Nat} {σ τ : Fin k → Term n},
    (∀ i, Related T (σ i) (τ i)) → Related T (spine f k σ) (spine f k τ)
  | 0, _, _, _ => .same _
  | _+1, _, _, each => .app (related_spine fun i => each i.succ) (each 0)

/-- The outermost constructor of a term. -/
private def tag : {n : Nat} → Term n → Nat
  | _, .var _ => 0 | _, .const _ => 1 | _, .head _ => 2 | _, .pi _ _ => 3 | _, .sigma _ _ => 4
  | _, .id _ _ _ => 5 | _, .lam _ => 6 | _, .app _ _ => 7 | _, .pair _ _ => 8 | _, .fst _ => 9
  | _, .snd _ => 10 | _, .refl _ => 11

omit keeps in
private theorem tag_canon (t : Term n) : tag (canon t) = tag t := by
  cases t with
  | app f x =>
    obtain ⟨g,y,form⟩ := Values.join_app (canon f) (canon x)
    change tag (Values.join (canon f) (canon x)) = _
    rw [form]
    rfl
  | _ => rfl

/-- The second term is an instance of the template to which the head of the
first one goes. -/
private def Instance (b : Bodies Tower.Head) (T U : Theory) (v t : Term n) : Prop :=
  ∃ (c : DeclName) (p : Term (needs T.entry c)) (σ s : Fin (needs T.entry c) → Term n),
    v = spine (.const c) (needs T.entry c) σ ∧ Templated b T c p ∧
    fits (laws U) p (fun i t => t = s i) t ∧ ∀ i, Sent b T U (σ i) (s i)

/-- An instance of a template is no image of another constructor. -/
private theorem instance_other (one : Instance b T U v t) (two : Sent b T U w u)
    (other : ¬ Instance b T U w u) (same : canon t = canon u) : False := by
  obtain ⟨c,p,σ,s,rfl,h,seen,_⟩ := one
  obtain ⟨g,y,e,rfl,named,root,_⟩ := h.instance keeps seen
  have tags := congrArg tag same
  rw [tag_canon,tag_canon] at tags
  cases two with
  | app front _ plain =>
    have heads := congrArg headName? same
    rw [headName_canon,headName_canon] at heads
    have head := (named.symm.trans heads).trans (front.head_name plain)
    obtain ⟨c',found,image⟩ := Option.map_eq_some_iff.mp head.symm
    obtain ⟨d,renamed⟩ := plain c' found
    rw [sentTo_eq renamed] at image
    subst image
    exact keeps.rooted c p c' d h ⟨front.known found,renamed⟩ root
  | template form h seen each whole => exact other ⟨_,_,_,_,form,h,seen,each⟩
  | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)

/-- Settled terms display each other if settled terms that their images
display are the same value. -/
theorem injective (size : Nat) : ∀ {n : Nat} {v w t u : Term n}, sizeOf v < size →
    Within own w → Sent b T U v t → Sent b T U w u → settled (laws T) v → settled (laws T) w →
    settled (laws U) t → settled (laws U) u → canon t = canon u → Related T v w := by
  induction size with
  | zero => intro _ _ _ _ _ small; omega
  | succ size ih =>
    intro n v w t u small mine ht hu cv cw ct cu same
    cases literal : unfoldCollLit t with
    | some z =>
      obtain ⟨k,a',ts⟩ := z
      obtain rfl := unfoldCollLit_eq literal
      rw [canon_literal] at same
      obtain ⟨a₂',us,rfl,sorts,lists⟩ := literal_of_canon cu same.symm
      obtain ⟨a,xs,rfl,sort,left⟩ := literal_right keeps cv ht
      obtain ⟨a₂,ys,rfl,sort₂,right⟩ := literal_right keeps cw hu
      obtain ⟨ca,cts⟩ := settled_literal ct
      obtain ⟨ca₂,cus⟩ := settled_literal cu
      obtain ⟨va,vxs⟩ := settled_literal cv
      obtain ⟨wa,wys⟩ := settled_literal cw
      obtain ⟨ma,mys⟩ := within_literal mine
      refine same_literals keeps (ih ?_ ma sort sort₂ va wa ca ca₂ sorts.symm) left right cts cus
        (fun x hx y hy t ht u hu one two equal => ih ?_ (mys y hy) one two (vxs x hx) (wys y hy)
          (cts t ht) (cus u hu) equal) (arrange_eq_iff.mp lists)
      · have := element_smaller k a xs
        omega
      · have := CollectionLaw.smaller k a x hx
        omega
    | none =>
      have literal' : unfoldCollLit u = none := by
        cases found : unfoldCollLit u with
        | none => rfl
        | some z =>
          obtain ⟨k,a,us⟩ := z
          obtain rfl := unfoldCollLit_eq found
          rw [canon_literal] at same
          obtain ⟨_,_,rfl,_⟩ := literal_of_canon ct same
          rw [unfold_literal] at literal
          cases literal
      by_cases one : Instance b T U v t
      · by_cases two : Instance b T U w u
        · obtain ⟨c,p,σ,s,rfl,h,seen,each⟩ := one
          obtain ⟨c',p',σ',s',rfl,h',seen',each'⟩ := two
          by_cases equal : c = c'
          · subst equal
            obtain rfl := Option.some.inj (h.2.2.symm.trans h'.2.2)
            refine related_spine fun i => ?_
            obtain ⟨_,_,rfl,rfl,cs,cs',one⟩ :=
              visible_canon ((keeps.shown c p h).2 i) seen seen' ct cu same
            have below := spine_smaller (f := (.const c : Term n)) σ i
            exact ih (by omega) ((within_spine.mp mine).2 i) (each i) (each' i)
              ((settled_spine cv).2 i) ((settled_spine cw).2 i) cs cs' one
          · exact absurd same (clash_canon (keeps.separate c p c' p' h h' equal) seen seen')
        · exact (instance_other keeps one hu two same).elim
      · by_cases two : Instance b T U w u
        · exact (instance_other keeps two ht one same.symm).elim
        · have tags := congrArg tag same
          rw [tag_canon,tag_canon] at tags
          cases ht with
          | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ one
          | app f x plain =>
            cases hu with
            | app g y _ =>
              rw [Values.canon_app ct literal,Values.canon_app cu literal'] at same
              obtain ⟨left,right⟩ := Tm.app.inj same
              obtain ⟨cf,cx,_⟩ := settled_app cv
              obtain ⟨cg,cy,_⟩ := settled_app cw
              obtain ⟨tf,tx,_⟩ := settled_app ct
              obtain ⟨tg,ty,_⟩ := settled_app cu
              simp only [Tm.app.sizeOf_spec] at small
              exact .app (ih (by omega) mine.1 f g cf cg tf tg left)
                (ih (by omega) mine.2 x y cx cy tx ty right)
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | var i =>
            cases hu with
            | var j =>
              obtain rfl : i = j := Tm.var.inj same
              exact .same _
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | const h =>
            cases hu with
            | const h' =>
              obtain rfl := Tm.const.inj same
              rw [keeps.injective _ _ _ mine h h']
              exact .same _
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | head i =>
            cases hu with
            | head j =>
              exact .step (.head ((level_iff i j).mp ((leveled_iff i j).mp (Tm.head.inj same))))
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | pi f x =>
            cases hu with
            | pi g y =>
              obtain ⟨left,right⟩ := Tm.pi.inj same
              simp only [Tm.pi.sizeOf_spec] at small
              exact .pi
                (ih (by omega) mine.1 f g (parts cv).1 (parts cw).1 (parts ct).1 (parts cu).1 left)
                (ih (by omega) mine.2 x y (parts cv).2 (parts cw).2 (parts ct).2 (parts cu).2 right)
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | sigma f x =>
            cases hu with
            | sigma g y =>
              obtain ⟨left,right⟩ := Tm.sigma.inj same
              simp only [Tm.sigma.sizeOf_spec] at small
              exact .sigma
                (ih (by omega) mine.1 f g (parts cv).1 (parts cw).1 (parts ct).1 (parts cu).1 left)
                (ih (by omega) mine.2 x y (parts cv).2 (parts cw).2 (parts ct).2 (parts cu).2 right)
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | pair f x =>
            cases hu with
            | pair g y =>
              obtain ⟨left,right⟩ := Tm.pair.inj same
              simp only [Tm.pair.sizeOf_spec] at small
              exact .pair
                (ih (by omega) mine.1 f g (parts cv).1 (parts cw).1 (parts ct).1 (parts cu).1 left)
                (ih (by omega) mine.2 x y (parts cv).2 (parts cw).2 (parts ct).2 (parts cu).2 right)
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | id f x p =>
            cases hu with
            | id g y q =>
              obtain ⟨first,second,third⟩ := Tm.id.inj same
              simp only [Tm.id.sizeOf_spec] at small
              obtain ⟨⟨v₁,v₂⟩,v₃⟩ := And.imp_left parts (parts cv)
              obtain ⟨⟨w₁,w₂⟩,w₃⟩ := And.imp_left parts (parts cw)
              obtain ⟨⟨t₁,t₂⟩,t₃⟩ := And.imp_left parts (parts ct)
              obtain ⟨⟨u₁,u₂⟩,u₃⟩ := And.imp_left parts (parts cu)
              exact .id (ih (by omega) mine.1 f g v₁ w₁ t₁ u₁ first)
                (ih (by omega) mine.2.1 x y v₂ w₂ t₂ u₂ second)
                (ih (by omega) mine.2.2 p q v₃ w₃ t₃ u₃ third)
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | lam f =>
            cases hu with
            | lam g =>
              simp only [Tm.lam.sizeOf_spec] at small
              exact .lam (ih (by omega) mine f g cv cw ct cu (Tm.lam.inj same))
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | refl f =>
            cases hu with
            | refl g =>
              simp only [Tm.refl.sizeOf_spec] at small
              exact .refl (ih (by omega) mine f g cv cw ct cu (Tm.refl.inj same))
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | fst f =>
            cases hu with
            | fst g =>
              simp only [Tm.fst.sizeOf_spec] at small
              exact .fst (ih (by omega) mine f g (parts cv).2 (parts cw).2 (parts ct).2 (parts cu).2
                (Tm.fst.inj same))
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)
          | snd f =>
            cases hu with
            | snd g =>
              simp only [Tm.snd.sizeOf_spec] at small
              exact .snd (ih (by omega) mine f g (parts cv).2 (parts cw).2 (parts ct).2 (parts cu).2
                (Tm.snd.inj same))
            | template form h seen each whole => exact absurd ⟨_,_,_,_,form,h,seen,each⟩ two
            | _ => exact absurd tags (Nat.ne_of_beq_eq_false rfl)

/-! ### Laws on both sides -/

omit keeps in
private theorem filtered {R : Term n → Term n → Prop} {p q : Term n → Bool} {xs ts : List (Term n)}
    (all : List.Forall₂ R xs ts) (same : ∀ x t, R x t → p x = q t) :
    List.Forall₂ R (xs.filter p) (ts.filter q) := by
  induction all with
  | nil => exact .nil
  | @cons x t _ _ one _ ih =>
    rw [List.filter_cons,List.filter_cons,same x t one]
    split
    · exact .cons one ih
    · exact ih

section Law

variable {o : CollectionLaw} (mem : o ∈ laws T)

include mem

private theorem law_names : Renamed b T o.carrier (sentTo b o.carrier) ∧
    (∃ s, o.element = .const s ∧ Renamed b T s (sentTo b s)) ∧
    ∀ u, o.unit = some u → Renamed b T u (sentTo b u) := by
  have each {c : DeclName} (here : c ∈ o.carrier :: (constantNames o.element ++ o.unit.toList)) :
      Renamed b T c (sentTo b c) := by
    obtain ⟨_,d,h⟩ := keeps.named o mem c here
    rw [sentTo_eq h.2]
    exact h
  obtain ⟨_,_,_,_,s,elem,_⟩ := coherent_at keeps.source.2 mem
  refine ⟨each List.mem_cons_self,⟨s,elem,each ?_⟩,fun u named => each ?_⟩
  · rw [elem]
    simp [constantNames]
  · simp [named]

private theorem law_own : own o.carrier ∧ (∀ s, o.element = .const s → own s) ∧
    ∀ u, o.unit = some u → own u := by
  have each {c : DeclName} (here : c ∈ o.carrier :: (constantNames o.element ++ o.unit.toList)) :
      own c := (keeps.named o mem c here).1
  refine ⟨each List.mem_cons_self,fun s elem => each ?_,fun u named => each ?_⟩
  · rw [elem]
    simp [constantNames]
  · simp [named]

private theorem law_image :
    lawAt (laws U) (sentTo b o.carrier) = some (o.mapConst (sentTo b)) := by
  rw [(keeps.role _ _ (law_names keeps mem).1).2.2,(coherent_at keeps.source.2 mem).1]
  rfl

private theorem element_left (h : Sent b T U (liftClosed o.element) t) :
    t = liftClosed (o.mapConst (sentTo b)).element := by
  obtain ⟨_,⟨s,elem,renamed⟩,_⟩ := law_names keeps mem
  change t = liftClosed (o.element.mapConst (sentTo b))
  rw [elem] at h ⊢
  exact const_left renamed.2 h

private theorem element_right (h : Sent b T U v (liftClosed (o.mapConst (sentTo b)).element)) :
    v = liftClosed o.element := by
  obtain ⟨_,⟨s,elem,renamed⟩,_⟩ := law_names keeps mem
  change Sent b T U v (liftClosed (o.element.mapConst (sentTo b))) at h
  rw [elem] at h ⊢
  obtain ⟨c,rfl,other⟩ := const_right keeps h
  rw [keeps.injective _ _ _ ((law_own keeps mem).2.1 s elem) other renamed]
  rfl

private theorem element : Sent b T U (liftClosed o.element : Term n)
    (liftClosed (o.mapConst (sentTo b)).element) := by
  obtain ⟨_,⟨s,elem,renamed⟩,_⟩ := law_names keeps mem
  change Sent b T U _ (liftClosed (o.element.mapConst (sentTo b)))
  rw [elem]
  exact .const renamed

theorem collection_left {xs : List (Term n)} (calm : settled (laws U) t)
    (h : Sent b T U (o.collection xs) t) :
    ∃ ts, t = (o.mapConst (sentTo b)).collection ts ∧ List.Forall₂ (Sent b T U) xs ts := by
  have carrier := (law_names keeps mem).1
  obtain ⟨g,y,rfl,one,two⟩ := app_left (plain_of rfl carrier.2) h
  obtain rfl := const_left carrier.2 one
  obtain ⟨a',ts,rfl,sort,all⟩ := literal_left keeps (settled_app calm).2.1 two
  obtain rfl := element_left keeps mem sort
  exact ⟨ts,rfl,all⟩

theorem collection_right {ts : List (Term n)} (calm : settled (laws T) v)
    (h : Sent b T U v ((o.mapConst (sentTo b)).collection ts)) :
    ∃ xs, v = o.collection xs ∧ List.Forall₂ (Sent b T U) xs ts := by
  have carrier := (law_names keeps mem).1
  have soft (e : DeclName) (named : headName? (.const (sentTo b o.carrier) : Term n) = some e) :
      ¬ solid (laws U) e := by
    obtain rfl := Option.some.inj named
    intro hard
    have none := solid.free hard
    rw [law_image keeps mem] at none
    cases none
  obtain ⟨g,x,rfl,one,two⟩ := app_right keeps soft h
  obtain ⟨c,rfl,named⟩ := const_right keeps one
  obtain rfl := keeps.injective _ _ _ (law_own keeps mem).1 named carrier
  obtain ⟨a,xs,rfl,sort,all⟩ := literal_right keeps (settled_app calm).2.1 two
  obtain rfl := element_right keeps mem sort
  exact ⟨xs,rfl,all⟩

theorem collection {xs ts : List (Term n)} (all : List.Forall₂ (Sent b T U) xs ts) :
    Sent b T U (o.collection xs) ((o.mapConst (sentTo b)).collection ts) :=
  have carrier := (law_names keeps mem).1
  .app (.const carrier) (literal keeps (element keeps mem) all) (plain_of rfl carrier.2)

private theorem members (cv : settled (laws T) v) (ct : settled (laws U) t) (h : Sent b T U v t) :
    (∃ ys us, o.members? v = some ys ∧ (o.mapConst (sentTo b)).members? t = some us ∧
      List.Forall₂ (Sent b T U) ys us) ∨
    o.members? v = none ∧ (o.mapConst (sentTo b)).members? t = none := by
  cases found : o.members? v with
  | some ys =>
    obtain rfl := CollectionLaw.members_iff.mp found
    obtain ⟨us,rfl,all⟩ := collection_left keeps mem ct h
    exact .inl ⟨ys,us,rfl,CollectionLaw.members_iff.mpr rfl,all⟩
  | none =>
    cases image : (o.mapConst (sentTo b)).members? t with
    | none => exact .inr ⟨rfl,rfl⟩
    | some us =>
      obtain rfl := CollectionLaw.members_iff.mp image
      obtain ⟨xs,rfl,_⟩ := collection_right keeps mem cv h
      rw [CollectionLaw.members_iff.mpr rfl] at found
      cases found

private theorem neutral (h : Sent b T U v t) :
    (o.neutral != some v) = ((o.mapConst (sentTo b)).neutral != some t) := by
  refine congrArg not (Bool.eq_iff_iff.mpr ?_)
  simp only [beq_iff_eq,CollectionLaw.neutral,CollectionLaw.mapConst]
  cases named : o.unit with
  | none => simp
  | some u =>
    have renamed := (law_names keeps mem).2.2 u named
    simp only [Option.map_some,Option.some.injEq]
    constructor
    · rintro rfl
      exact (const_left renamed.2 h).symm
    · rintro rfl
      obtain ⟨c,rfl,other⟩ := const_right keeps h
      rw [keeps.injective _ _ _ ((law_own keeps mem).2.2 u named) other renamed]

private theorem core {xs ts : List (Term n)} (all : List.Forall₂ (Sent b T U) xs ts)
    (cx : ∀ x ∈ xs, settled (laws T) x) (ct : ∀ t ∈ ts, settled (laws U) t) :
    List.Forall₂ (Sent b T U) (o.core xs) ((o.mapConst (sentTo b)).core ts) := by
  induction all with
  | nil => exact .nil
  | @cons x t xs ts one _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp cx
    obtain ⟨first',rest'⟩ := List.forall_mem_cons.mp ct
    rw [CollectionLaw.core_cons,CollectionLaw.core_cons]
    refine List.rel_append (filtered ?_ fun x t h => neutral keeps mem h) (ih rest rest')
    unfold CollectionLaw.expose
    change List.Forall₂ _ (if o.flatten then _ else _) (if o.flatten then _ else _)
    split
    · rcases members keeps mem first first' one with ⟨ys,us,left,right,inner⟩ | ⟨left,right⟩
      · rw [left,right]
        exact inner
      · rw [left,right]
        exact .cons one .nil
    · exact .cons one .nil

omit mem in
private theorem same_iff_same (all : ∀ c, Known T.entry c → own c) {v w t u : Term n}
    (hv : Sent b T U v t) (hw : Sent b T U w u)
    (cv : settled (laws T) v) (cw : settled (laws T) w) (ct : settled (laws U) t)
    (cu : settled (laws U) u) : same v w = same t u := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_,fun h => ?_⟩
  · refine same_of_related keeps.target.1 keeps.target.2 ct cu ?_
    exact hv.related.symm.trans (((same_related h).sent keeps.kept keeps.fixed).trans hw.related)
  · exact same_of_related keeps.source.1 keeps.source.2 cv cw
      (injective keeps _ (Nat.lt_succ_self _)
        (within_iff.mpr fun c inside => all c (within_iff.mp hw.within c inside))
        hv hw cv cw ct cu ((same_iff ct cu).mp h))

omit mem in
private theorem alone_iff {k : CollType} (sets : k = .hashSet → ∀ c, Known T.entry c → own c)
    {xs ts : List (Term n)} (all : List.Forall₂ (Sent b T U) xs ts)
    (cx : ∀ x ∈ xs, settled (laws T) x) (ct : ∀ t ∈ ts, settled (laws U) t) :
    alone k xs = alone k ts := by
  cases all with
  | nil => cases k <;> rfl
  | @cons x t xs ts one rest =>
    obtain ⟨first,others⟩ := List.forall_mem_cons.mp cx
    obtain ⟨first',others'⟩ := List.forall_mem_cons.mp ct
    have members (every : ∀ c, Known T.entry c → own c) :
        xs.all (same x) = ts.all (same t) := by
      clear cx ct
      induction rest with
      | nil => rfl
      | cons two _ ih =>
        obtain ⟨second,others⟩ := List.forall_mem_cons.mp others
        obtain ⟨second',others'⟩ := List.forall_mem_cons.mp others'
        rw [List.all_cons,List.all_cons,
          same_iff_same keeps every one two first second first' second',ih others others']
    cases k with
    | hashSet => exact members (sets rfl)
    | _ => cases rest <;> rfl

/-- One use of the law on both sides. -/
theorem reduct {xs ts : List (Term n)} (all : List.Forall₂ (Sent b T U) xs ts)
    (cx : ∀ x ∈ xs, settled (laws T) x) (ct : ∀ t ∈ ts, settled (laws U) t) :
    Sent b T U (o.reduct xs) ((o.mapConst (sentTo b)).reduct ts) := by
  have inner := core keeps mem all cx ct
  have left := fun y (here : y ∈ o.core xs) =>
    (core_settled (coherent_at keeps.source.2 mem).1 cx here).1
  have right := fun y (here : y ∈ (o.mapConst (sentTo b)).core ts) =>
    (core_settled (law_image keeps mem) ct here).1
  unfold CollectionLaw.reduct
  generalize o.core xs = as at inner left
  generalize (o.mapConst (sentTo b)).core ts = bs at inner right
  cases inner with
  | nil =>
    cases named : o.unit with
    | none =>
      simp only [CollectionLaw.neutral,CollectionLaw.mapConst,named,Option.map_none,
        Option.getD_none]
      exact collection keeps mem .nil
    | some u =>
      simp only [CollectionLaw.neutral,CollectionLaw.mapConst,named,Option.map_some,
        Option.getD_some]
      exact .const ((law_names keeps mem).2.2 u named)
  | cons one rest =>
    change Sent b T U (if o.flatten && alone o.kind _ then _ else _)
      (if o.flatten && alone o.kind _ then _ else _)
    cases flat : o.flatten with
    | false => exact collection keeps mem (.cons one rest)
    | true =>
      rw [alone_iff keeps (keeps.sets o mem flat) (.cons one rest) left right]
      split
      · exact one
      · exact collection keeps mem (.cons one rest)

end Law

/-- A law is used on both sides or on neither. -/
theorem useLaw {f x g y : Term n} (one : Sent b T U f g) (two : Sent b T U x y) (plain : Plain b f)
    (cx : settled (laws T) x) (cy : settled (laws U) y) :
    Sent b T U (Display.useLaw (laws T) f x) (Display.useLaw (laws U) g y) := by
  rcases useLaw_cases (L := laws T) f x with ⟨left,free⟩ | ⟨o,xs,found,rfl,rfl,left⟩
  · rcases useLaw_cases (L := laws U) g y with ⟨right,_⟩ | ⟨p,ts,found,rfl,rfl,_⟩
    · rw [left,right]
      exact .app one two plain
    · obtain ⟨c,rfl,named⟩ := const_right keeps one
      rw [(keeps.role _ _ named).2.2] at found
      obtain ⟨o,law,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨mem,rfl⟩ := lawAt_some law
      obtain ⟨a,xs,rfl,sort,_⟩ := literal_right keeps cx two
      obtain rfl := element_right keeps mem sort
      exact absurd rfl (free o xs law rfl)
  · obtain ⟨mem,_⟩ := lawAt_some found
    obtain rfl := const_left (law_names keeps mem).1.2 one
    obtain ⟨a',ts,rfl,sort,all⟩ := literal_left keeps cy two
    obtain rfl := element_left keeps mem sort
    have right : Display.useLaw (laws U) (.const (sentTo b o.carrier))
        (collLit o.kind (liftClosed (o.mapConst (sentTo b)).element) ts) =
          (o.mapConst (sentTo b)).reduct ts :=
      useLaw_collection (o := o.mapConst (sentTo b)) (law_image keeps mem) ts
    rw [left,right]
    exact reduct keeps mem all (settled_literal cx).2 (settled_literal cy).2

end Sent

end Keeps

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
