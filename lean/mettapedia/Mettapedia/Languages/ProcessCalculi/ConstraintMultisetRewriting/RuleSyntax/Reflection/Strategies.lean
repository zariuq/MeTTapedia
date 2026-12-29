module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.HigherOrder

/-!
# Framing a firing and selecting suspended transforms

For a fixed choice of occurrences the additional rows must respect the
fresh identities of the result. With infinitely many names, a new choice
of output identities always exists. The information, the opening and all
input identities are unchanged. This is the direction of
`Representation.presented_iff_frameClosed` needed for the obstruction,
here proved directly for scoped firings and acting transforms.

An ordered release uses a positive signal produced by the earlier
firing. Failure of that firing supplies no such signal. Negative priority
would have to recognize that every earlier choice is disabled.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.Strategy

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

universe u v w e i
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {O : Type i} {E : Extensions.{u,w,e} Hom}
  {P : Program Tm} {L : Language X} {s : State Tm O}

/-- These checks are preserved on adding occurrences. -/
inductive PositiveCheck {T : Type v} : Check T → Prop where
  | equal (x y : T) : PositiveCheck (.equal x y)
  | existsMatch (x : T) : PositiveCheck (.predicate .any x)

/-- A positive transform may take, read, tell, test equality, ask for a
witness and make. A count, a negative query or a complete collection of
matches could change on adding a row. -/
structure Positive (r : Rule Tm) : Prop where
  checks : ∀ c ∈ r.body.checks, PositiveCheck c
  noCollect : r.collect = []

theorem Positive.stored {t : Transform X} (h : Positive t.rule) : Positive t.stored := by
  cases mode : t.mode <;> simp only [Transform.stored, mode] <;> exact ⟨h.checks,h.noCollect⟩

section Framing

variable [DecidableEq O] (s : State Tm O) (extra : Finset O)

/-- Occurrences have names. The labelling already assigns a value to
each name, including those outside the present space. -/
def beside : State Tm O := {s with present := s.present ∪ extra}

variable {s extra} (f : Firing O E P s.frame)

theorem fresh_beside (fresh : f.Fresh X s)
    (closed : ∀ o ∈ extra, Constant X (s.label o)) :
    f.Fresh X (beside s extra) := by
  intro b g h
  obtain ⟨σ,old,localTerms⟩ := fresh b g h
  refine ⟨σ, ?_, localTerms⟩
  rintro t (first | second | ⟨o,mem,rfl⟩)
  · exact old _ (.inl first)
  · exact old _ (.inr (.inl second))
  rcases Finset.mem_union.mp mem with present | added
  · exact old _ (.inr (.inr ⟨o,present,rfl⟩))
  · have same := closed o added (X.comp σ (E.weaken f.ext)) g
    rw [X.act_comp] at same
    exact same

/-- All input choices stay the same. Only output identifiers may be
changed to avoid clashes with the frame. -/
def outputs (os : List O) : Firing O E P s.frame :=
  {f with selection := {f.selection with made := os}}

theorem admit_beside (pos : Positive f.rule) (ad : f.Admits X s)
    (fresh : f.Fresh X (beside s extra)) (os : List O)
    (length : os.length = f.selection.made.length) (distinct : os.Nodup)
    (unused : ∀ o ∈ os, o ∉ (beside s extra).present) :
    (outputs f os).Admits X (beside s extra) := by
  obtain ⟨⟨_,takes,_,nt,nr,nm,nc⟩,enabled,solution,guards⟩ := ad
  refine ⟨⟨fresh,takes,distinct,nt,nr,nm.trans length.symm,nc⟩,?_,solution,?_⟩
  · obtain ⟨take,read,apart,_⟩ := (Pair.enabled_iff _ _).mp enabled
    exact (Pair.enabled_iff _ _).mpr ⟨fun o h => Finset.mem_union_left _ (take o h),
      fun o h => Finset.mem_union_left _ (read o h), apart, unused⟩
  · intro b σ solved
    constructor
    · intro c mem
      have holds := (guards b σ solved).1 c mem
      obtain ⟨check,member,rfl⟩ := List.mem_map.mp mem
      cases pos.checks check member with
      | equal => exact holds
      | existsMatch => exact Quantifier.holds_any_mono (Finset.subset_union_left) holds
    · intro q h
      simp only [Firing.collectOpened,outputs,pos.noCollect,List.map_nil,List.zip_nil_left] at h
      exact nomatch h

/-- At fixed output names a disjoint additional frame occurs unchanged
in the result. In particular no positive guard can withdraw this step. -/
theorem frame (pos : Positive f.rule) (ad : f.Admits X s)
    (fresh : f.Fresh X (beside s extra)) (apart : Disjoint extra s.present)
    (unused : ∀ o ∈ f.selection.made, o ∉ extra) :
    f.Admits X (beside s extra) ∧
      f.result X (beside s extra) = beside (f.result X s) extra := by
  constructor
  · exact admit_beside f pos ad fresh _ rfl ad.1.2.2.1 fun o m h =>
      (Finset.mem_union.mp h).elim (((Pair.enabled_iff _ _).mp ad.2.1).2.2.2 o m) (unused o m)
  · have same : (f.result X (beside s extra)).present = (beside (f.result X s) extra).present := by
      ext o
      simp only [Firing.result, beside, mem_fire, Finset.mem_union]
      have safe : o ∈ extra → o ∉ (f.selection.commit (T := Unit)).taken :=
        fun added taken => Finset.disjoint_left.mp apart added (ad.2.1.taken_subset taken)
      tauto
    exact congrArg (fun p => {f.result X (beside s extra) with present := p}) same

private theorem reserve [Infinite O] (avoid : Finset O) (n : Nat) :
    ∃ os : List O, os.length = n ∧ os.Nodup ∧ ∀ o ∈ os, o ∉ avoid := by
  induction n with
  | zero => exact ⟨[],rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | succ n ih =>
    obtain ⟨os,length,distinct,free⟩ := ih
    obtain ⟨x,h⟩ := Infinite.exists_notMem_finset (avoid ∪ os.toFinset)
    simp only [Finset.mem_union,List.mem_toFinset,not_or] at h
    exact ⟨x :: os, by simp [length], List.nodup_cons.mpr ⟨h.2,distinct⟩,
      fun y mem => (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ h.1) (free y)⟩

variable [Infinite O]

theorem remains_possible (pos : Positive f.rule) (ad : f.Admits X s)
    (fresh : f.Fresh X (beside s extra)) :
    ∃ os, (outputs f os).Admits X (beside s extra) := by
  obtain ⟨os,length,distinct,free⟩ := reserve (beside s extra).present f.selection.made.length
  exact ⟨os,admit_beside f pos ad fresh os length distinct free⟩

/-- Adding even more acting transforms cannot prevent an enabled
positive transform. A new copy can compete for the same resources. -/
theorem acting_frame {t : Transform X} (pos : Positive t.rule)
    (closed : ∀ o ∈ extra, Constant X (s.label o)) {s' : State Tm O}
    (started : t.Fires E s s') :
    ∃ w, t.Fires E (beside s extra) w := by
  obtain ⟨d,known,ad,_⟩ := started
  obtain ⟨os,more⟩ := remains_possible d.firing pos.stored ad (fresh_beside d.firing ad.1.1 closed)
  let c : t.Choice O E s.frame := {d with selection := {d.selection with made := os}}
  have eq : c.firing = outputs d.firing os := by
    cases h : t.mode <;> simp [c,outputs,Transform.Choice.firing,Transform.Choice.withOwn,h]
  rw [← eq] at more
  exact ⟨_,c,known,more,rfl⟩

theorem step_frame {cache : Set (Transform X)} (fixed : ∀ r ∈ P, Positive r)
    (stored : ∀ t ∈ cache, Positive t.rule) (closed : ∀ o ∈ extra, Constant X (s.label o))
    {s' : State Tm O} (h : Step E P cache s s') :
    ∃ w, Step E P cache (beside s extra) w := by
  rcases h with ⟨f,ad,_⟩ | ⟨t,read,fired⟩
  · have actual : f.Admits X s := ad
    obtain ⟨os,more⟩ := remains_possible f (fixed f.rule f.member) actual
      (fresh_beside f actual.1.1 closed)
    exact ⟨_,.inl ⟨outputs f os,more,rfl⟩⟩
  · obtain ⟨w,acts⟩ := acting_frame (stored t read) closed fired
    exact ⟨w,.inr ⟨t,read,acts⟩⟩

/-- Consider the observable branch B of an ordered choice. If adding a
closed frame enables A, this branch must disappear. No positive program
on the same space, including positive acting atoms, offers exactly that
branch. The observation here is one firing, without auxiliary steps. -/
theorem no_negative_priority (E : Extensions.{u,w,e} Hom)
    (A B : State Tm O → Prop) (closed : ∀ o ∈ extra, Constant X (s.label o))
    (alone : B s) (disabled : ¬ A s) (enabled : A (beside s extra))
    (P : Program Tm) (cache : Set (Transform X)) (fixed : ∀ r ∈ P, Positive r)
    (stored : ∀ t ∈ cache, Positive t.rule) :
    ¬ ∀ input : State Tm O, (∃ w, Step E P cache input w) ↔ B input ∧ ¬ A input := by
  intro implements
  obtain ⟨_,h⟩ := (implements s).mpr ⟨alone,disabled⟩
  exact ((implements _).mp (step_frame fixed stored closed h)).2 enabled

end Framing

/-- A closed resource label, stable at all extension frames. -/
structure Resource (X : Frames Tm Hom) where
  label : (a : Obj) → Tm a
  closed : ∀ {a b : Obj} (σ : Hom a b), X.act σ (label a) = label b

namespace Resource

variable (r : Resource X) [DecidableEq O] {t : Transform X}

def Absent (s : State Tm O) :=
  ∀ o ∈ s.present, ∀ b σ, X.Models (b := b) σ s.knowledge →
    ¬ X.E (r.label b) (X.act σ (s.label o))

/-- The occurrence at `i` is the only one that can supply this
resource. This also excludes an unresolved alternative supply. -/
structure Sole (s : State Tm O) (i : O) : Prop where
  present : i ∈ s.present
  holds : X.Entails s.knowledge fun b σ => X.E (r.label b) (X.act σ (s.label i))
  unique : ∀ j ∈ s.present, j ≠ i → ∀ b τ, X.Models (b := b) τ s.knowledge →
    ¬ X.E (r.label b) (X.act τ (s.label j))

def NoReplacement (rule : Rule Tm) :=
  ∀ x ∈ rule.body.produce, ∀ b (σ : Hom rule.locals b), ¬ X.E (r.label b) (X.act σ x)

theorem spent {i : O} (one : r.Sole s i) (f : Firing O E P s.frame) (ad : f.Admits X s)
    (take : i ∈ f.selection.taken) (no : r.NoReplacement f.rule) :
    r.Absent (f.result X s) := by
  intro o present b σ solved
  rcases mem_fire.mp present with old | new
  · have other : o ≠ i := fun same => old.2 (List.mem_toFinset.mpr (same.symm ▸ take))
    have kept : o ∉ f.selection.made := fun h =>
      Finset.disjoint_left.mp ad.2.1.fresh (List.mem_toFinset.mpr h) old.1
    rw [f.result_label_other (X := X) kept]
    have lost := one.unique o old.1 other b _ (f.knowledge_solved solved)
    erw [X.act_comp] at lost
    exact lost
  · have len : f.selection.made.length = (f.opened X).produce.length := by
      simp only [Firing.opened,RuleInstance.map,List.length_map]
      exact ad.1.2.2.2.2.2.1.symm
    have inside : o ∈ (f.selection.made.zip (f.opened X).produce).map Prod.fst := by
      rw [List.map_fst_zip len.le]
      exact List.mem_toFinset.mp new
    obtain ⟨⟨o',x⟩,pair,eq⟩ := List.mem_map.mp inside
    obtain rfl : o' = o := eq
    rw [f.result_label_made (s := s) ad.1 pair]
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp (List.of_mem_zip pair).2
    have cannot := no y mem b (X.comp σ f.opening)
    erw [X.act_comp] at cannot
    exact cannot

theorem taken (needs : r.label t.rule.locals ∈ t.rule.body.take)
    (d : t.Choice O E s.frame) (ad : d.firing.Admits X s) :
    ∃ o ∈ s.present, o ∈ d.firing.selection.taken ∧
      ∃ b σ, X.Models (b := b) σ s.knowledge ∧ X.E (r.label b) (X.act σ (s.label o)) := by
  let f := d.firing
  have need : r.label f.rule.locals ∈ f.rule.body.take := by
    cases h : t.mode <;> simp only [f,Transform.Choice.firing,Transform.stored,h]
    · exact List.mem_cons_of_mem _ needs
    · exact needs
  have len : (f.opened X).take.length = f.selection.taken.length := by
    simp only [Firing.opened,RuleInstance.map,List.length_map]
    exact ad.1.2.2.2.1
  have inside : X.act f.opening (r.label f.rule.locals) ∈
      ((f.opened X).take.zip f.selection.taken).map Prod.fst := by
    rw [List.map_fst_zip len.le]
    exact List.mem_map_of_mem need
  obtain ⟨⟨x,o⟩,pair,eq⟩ := List.mem_map.mp inside
  obtain rfl : x = X.act f.opening (r.label f.rule.locals) := eq
  obtain ⟨b,σ,solved⟩ := ad.2.2.1
  have matched := f.take_solved (s := s) solved pair
  erw [r.closed,r.closed] at matched
  have picked := (List.of_mem_zip pair).2
  refine ⟨o,((Pair.enabled_iff _ _).mp ad.2.1).1 _ picked,picked,b,_,f.knowledge_solved solved,?_⟩
  erw [X.act_comp]
  exact matched

theorem missing (absent : r.Absent s) (needs : r.label t.rule.locals ∈ t.rule.body.take)
    (s' : State Tm O) : ¬ t.Fires E s s' := by
  rintro ⟨d,_,ad,_⟩
  obtain ⟨o,here,_,b,σ,solved,match'⟩ := r.taken needs d ad
  exact absent o here b σ solved match'

theorem used {i : O} (one : r.Sole s i) (needs : r.label t.rule.locals ∈ t.rule.body.take)
    (d : t.Choice O E s.frame) (ad : d.firing.Admits X s) : i ∈ d.firing.selection.taken := by
  obtain ⟨o,here,picked,b,σ,solved,match'⟩ := r.taken needs d ad
  by_cases same : o = i
  · exact same ▸ picked
  exact absurd match' (one.unique o here same b σ solved)

/-- Already a single closed token suffices to separate absence from
all positive programs over the same space. -/
theorem absence_not_positive [Infinite O] (E : Extensions.{u,w,e} Hom)
    (a : Obj) (o : O) (P : Program Tm) (cache : Set (Transform X))
    (fixed : ∀ t ∈ P, Positive t) (stored : ∀ t ∈ cache, Positive t.rule) :
    ¬ ∀ input : State Tm O, (∃ w, Step E P cache input w) ↔ r.Absent input := by
  intro implements
  let empty : State Tm O := ⟨a,[],∅,fun _ => r.label a⟩
  have clean : r.Absent empty := fun x h => absurd h (Finset.notMem_empty x)
  have closed : ∀ x ∈ ({o} : Finset O), Constant X (empty.label x) := by
    intro x _ b σ τ
    change X.E (X.act σ (r.label a)) (X.act τ (r.label a))
    rw [r.closed,r.closed]
    exact (X.equivalence _).refl _
  obtain ⟨w,step⟩ := (implements empty).mpr clean
  have impossible := (implements _).mp (step_frame fixed stored closed step)
  exact impossible o (by simp [beside]) a (X.id a) (Frames.models_nil _) (by
    change X.E (r.label a) (X.act (X.id a) (r.label a))
    rw [X.act_id]
    exact (X.equivalence _).refl _)

end Resource

#print axioms frame
#print axioms no_negative_priority
#print axioms Resource.absence_not_positive

/-! ## A typed selector

One local receives a name at the chosen contextual arity. The selector
takes `go q` and `q` together, and makes `* q`. The two left occurrences
share the same variable. The language can inspect, move or copy the name
beforehand, and no separate table of runnable transforms is needed.
-/

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface.Frames (Frame)
open Contextual (Terms declarations)

abbrev Scoped {S : Signature} (Γ : Ctx S) (k : S.Srt) (a : Frame S) :=
  Term (signature S a.arity) Γ k

abbrev Ren (S : Signature) (a b : Frame S) := Assignment a.arity b.arity

/-- Only the request needs an injective head. `activate` merely respects
equality, and must undo quoting even after contextual substitution. -/
structure Protocol (S : Signature) (Γ : Ctx S) (k : S.Srt) where
  action : Frames (Terms S) (Ren S)
  subst : ∀ {a b} (σ : Ren S a b) x, action.act σ x = instantiateObservation σ x
  language : Language action
  go : ∀ {a}, Scoped Γ k a → Scoped Γ k a
  quote : ∀ {a}, Scoped Γ k a → Scoped Γ k a
  activate : ∀ {a}, Scoped Γ k a → Scoped Γ k a
  go_subst : ∀ {a b} (σ : Ren S a b) x, instantiate σ (go x) = go (instantiate σ x)
  quote_subst : ∀ {a b} (σ : Ren S a b) x, instantiate σ (quote x) = quote (instantiate σ x)
  activate_subst : ∀ {a b} (σ : Ren S a b) x, instantiate σ (activate x) = activate (instantiate σ x)
  injective : ∀ {a} {x y : Scoped Γ k a},
    action.E (observe (go x)) (observe (go y)) → action.E (observe x) (observe y)
  congr : ∀ {a} {x y : Scoped Γ k a},
    action.E (observe x) (observe y) → action.E (observe (activate x)) (observe (activate y))
  cancel : ∀ {a} (x : Scoped Γ k a), action.E (observe (activate (quote x))) (observe x)

namespace Protocol

variable {S : Signature} {Γ : Ctx S} {k : S.Srt} {O : Type}
  (D : Protocol S Γ k) {a b : Frame S}

/-- A description read by the language. There is no restriction on
its own local frame, binders, selection, tells or guards. -/
structure Offer (D : Protocol S Γ k) where
  tree : Term S Γ k
  op : Transform D.action
  read : op ∈ D.language.reads
  denotes : ∀ a, op.atom a = observe (Rigid.includeTerm a.arity tree)

def Offer.name {D : Protocol S Γ k} (p : D.Offer) (a : Frame S) :=
  D.quote (Rigid.includeTerm a.arity p.tree)

def Offer.ticket {D : Protocol S Γ k} (p : D.Offer) (a : Frame S) :=
  observe (D.go (p.name a))

def Offer.held {D : Protocol S Γ k} (p : D.Offer) (a : Frame S) :=
  observe (p.name a)

theorem Offer.name_at {D : Protocol S Γ k} (p : D.Offer) (σ : Ren S a b) :
    instantiate σ (p.name a) = p.name b := by
  rw [name,D.quote_subst,Rigid.instantiate_include]
  rfl

theorem Offer.ticket_at {D : Protocol S Γ k} (p : D.Offer) (σ : Ren S a b) :
    D.action.act σ (p.ticket a) = p.ticket b := by
  rw [D.subst]
  change observe (instantiate σ (D.go (p.name a))) = _
  rw [D.go_subst,p.name_at]
  rfl

theorem Offer.held_at {D : Protocol S Γ k} (p : D.Offer) (σ : Ren S a b) :
    D.action.act σ (p.held a) = p.held b := by
  rw [D.subst]
  exact congrArg observe (p.name_at σ)

theorem Offer.opens {D : Protocol S Γ k} (p : D.Offer) (a : Frame S) :
    D.action.E (observe (D.activate (p.name a))) (p.op.atom a) := by
  rw [p.denotes]
  exact D.cancel _

theorem Offer.same {D : Protocol S Γ k} (p q : D.Offer)
    (same : D.action.E (p.held a) (q.held a)) : p.op = q.op :=
  D.language.unique p.read q.read ((D.action.equivalence _).trans
    ((D.action.equivalence _).symm (p.opens a))
    ((D.action.equivalence _).trans (D.congr same) (q.opens a)))

/-- An observation already fixed by the present knowledge. -/
def Carries (s : State (Terms S) O) (o : O) (row : (a : Frame S) → Terms S a) : Prop :=
  D.action.Entails s.knowledge fun b σ => D.action.E (row b) (D.action.act σ (s.label o))

variable {D} {s w : State (Terms S) O} {p q : D.Offer} {i j l : O}

theorem Offer.held_literal (p : D.Offer) (h : s.label i = p.held s.frame) :
    D.Carries s i p.held := by
  intro b σ _
  rw [h,p.held_at]
  exact (D.action.equivalence _).refl _

theorem Offer.ticket_literal (p : D.Offer) (h : s.label i = p.ticket s.frame) :
    D.Carries s i p.ticket := by
  intro b σ _
  rw [h,p.ticket_at]
  exact (D.action.equivalence _).refl _

abbrev port (Γ : Ctx S) (k : S.Srt) : Frame S := ⟨Unit,fun _ => (Γ,k)⟩

def hole (Γ : Ctx S) (k : S.Srt) : Scoped Γ k (port Γ k) :=
  generator (port Γ k).arity ()

def selector (D : Protocol S Γ k) : Rule (Terms S) :=
  let x := hole Γ k
  Rule.mk (port Γ k) ⟨[observe (D.go x), observe x],[],[],[],[observe (D.activate x)]⟩ []

theorem positive (D : Protocol S Γ k) : Positive D.selector :=
  ⟨(fun _ h => nomatch h),rfl⟩

abbrev program (D : Protocol S Γ k) : Program (Terms S) := {D.selector}

private theorem outside (D : Protocol S Γ k) {n : Frame S}
    (g : Ren S a b) (h : Ren S n b) (x : Terms S a) :
    D.action.act (Contextual.copair S g h)
      (D.action.act (Contextual.weakenNames S a n) x) = D.action.act g x := by
  erw [D.subst,D.subst,D.subst,Contextual.copair_weaken]

private theorem localPart (D : Protocol S Γ k) {n : Frame S}
    (g : Ren S a b) (h : Ren S n b) (x : Terms S n) :
    D.action.act (Contextual.copair S g h)
      (D.action.act (Contextual.canonicalOpening S a n) x) = D.action.act h x := by
  erw [D.subst,D.subst,D.subst,Contextual.copair_opening]

def fireAt (D : Protocol S Γ k) (s : State (Terms S) O) (i j l : O)
    (N : Frame S) (opening : Ren S (port Γ k) (Contextual.extend S s.frame N)) :
    Firing O (declarations S) D.program s.frame :=
  ⟨D.selector,Program.singletonOccurrence _,N,opening,⟨[i,j],[],[l]⟩,[]⟩

variable [DecidableEq O]

abbrev Move (D : Protocol S Γ k) := Step (O := O) (declarations S) D.program D.language.reads

/-- The selected request, the corresponding held name, and a fresh
identity for the activated copy. -/
structure Ready (s : State (Terms S) O) (i j l : O) : Prop where
  request : i ∈ s.present
  suspended : j ∈ s.present
  apart : i ≠ j
  fresh : l ∉ s.present

omit [DecidableEq O] in
theorem canonical_fresh (D : Protocol S Γ k) (s : State (Terms S) O)
    {P : Program (Terms S)} (r : Rule (Terms S)) (site : P.Occurrences r)
    (sel : Selection O) (seen : List (Finset O)) :
    (Contextual.canonical (F := s.frame) r site sel seen).Fresh D.action s := by
  intro b g h
  refine ⟨Contextual.copair S g h, ?_, ?_⟩
  · intro x _
    erw [outside D (n := r.locals) g h x]
    exact (D.action.equivalence _).refl _
  · intro x _
    erw [localPart D (n := r.locals) g h x]
    exact (D.action.equivalence _).refl _

/-- Canonical scoped openings even tolerate extra open occurrences,
since the two families of declarations remain independent. -/
theorem canonical_frame [Infinite O] {P : Program (Terms S)}
    {r : Rule (Terms S)} (site : P.Occurrences r) (sel : Selection O)
    (seen : List (Finset O)) (pos : Positive r)
    (ad : (Contextual.canonical (F := s.frame) r site sel seen).Admits D.action s)
    (extra : Finset O) :
    ∃ os, (Contextual.canonical (F := s.frame) r site {sel with made := os} seen).Admits
      D.action (beside s extra) := by
  exact remains_possible _ pos ad (D.canonical_fresh (beside s extra) r site sel seen)

/-- One step really can launch the indicated transform. The local
assignment is chosen from the held object, independently of all
assignments already solving the space. -/
theorem launch (ready : Ready s i j l) (consistent : D.action.Solvable s.knowledge)
    (request : D.Carries s i p.ticket) (held : D.Carries s j p.held) :
    (D.fireAt s i j l (port Γ k) (Contextual.canonicalOpening S s.frame (port Γ k))).Admits
      D.action s := by
  obtain ⟨b,g,solved⟩ := consistent
  let h : Ren S (port Γ k) b := fun _ => p.name b
  let joint := Contextual.copair S g h
  refine ⟨⟨D.canonical_fresh s D.selector (Program.singletonOccurrence _) ⟨[i,j],[],[l]⟩ [],
      List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩,
      List.nodup_singleton _,rfl,rfl,rfl,rfl⟩,?_,⟨b,joint,?_⟩,?_⟩
  · simpa using ready.apart
  · apply (Pair.enabled_iff _ _).mpr
    simp [fireAt,ready.request,ready.suspended,ready.fresh]
  · have old : D.action.Models joint (D.action.applyStore
        (Contextual.weakenNames S s.frame (port Γ k)) s.knowledge) := by
      intro e mem
      obtain ⟨⟨x,y⟩,member,rfl⟩ := List.mem_map.mp mem
      specialize solved (x,y) member
      unfold Frames.Solves at *
      simp only [D.subst] at solved ⊢
      erw [Contextual.copair_weaken,Contextual.copair_weaken]
      exact solved
    let left := Contextual.weakenNames S s.frame (port Γ k)
    let right := Contextual.canonicalOpening S s.frame (port Γ k)
    let conditions : EquationStore (Terms S (Contextual.extend S s.frame (port Γ k))) :=
      D.action.applyStore left s.knowledge ++
      [(D.action.act right (observe (D.go (hole Γ k))),D.action.act left (s.label i)),
        (D.action.act right (observe (hole Γ k)),D.action.act left (s.label j))] ++ [] ++ []
    change D.action.Models joint conditions
    unfold conditions
    rw [List.append_nil, List.append_nil]
    intro e mem
    rcases List.mem_append.mp mem with prior | more
    · exact old _ prior
    rcases List.mem_cons.mp more with rfl | last
    · have eq := request b g solved
      unfold Frames.Solves
      erw [localPart D g h,outside D g h,D.subst h]
      change D.action.E (observe (instantiate h (D.go (hole Γ k)))) _
      rw [D.go_subst,hole,instantiate_generator]
      exact eq
    · obtain rfl := List.mem_singleton.mp last
      have eq := held b g solved
      unfold Frames.Solves
      erw [localPart D g h,outside D g h,D.subst h]
      change D.action.E (observe (instantiate h (hole Γ k))) _
      rw [hole,instantiate_generator]
      exact eq
  · intro _ _ _
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- The selector has exactly two takes and one output. No particular
opening or identity allocation is privileged. -/
def Select (D : Protocol S Γ k) (s : State (Terms S) O) (i j l : O)
    (w : State (Terms S) O) : Prop :=
  ∃ (N : Frame S) (ρ : Ren S (port Γ k) (Contextual.extend S s.frame N)),
    (D.fireAt s i j l N ρ).Admits D.action s ∧ (D.fireAt s i j l N ρ).result D.action s = w

theorem Select.move (h : D.Select s i j l w) : D.Move s w := by
  obtain ⟨N,ρ,ad,rfl⟩ := h
  exact .inl ⟨D.fireAt s i j l N ρ,ad,rfl⟩

theorem selector_iff :
    Transition D.action O (declarations S) D.program s w ↔ ∃ i j l, D.Select s i j l w := by
  constructor
  · rintro ⟨⟨r,site,N,ρ,⟨take,read,made⟩,seen⟩,ad,result⟩
    obtain rfl : D.selector = r := site.2
    have counts : 2 = take.length ∧ 0 = read.length ∧ 1 = made.length ∧ 0 = seen.length :=
      (show Firing.Admits D.action s _ from ad).1.2.2.2
    obtain rfl : read = [] := List.length_eq_zero_iff.mp counts.2.1.symm
    obtain rfl : seen = [] := List.length_eq_zero_iff.mp counts.2.2.2.symm
    obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp counts.1.symm
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp counts.2.2.1.symm
    exact ⟨i,j,l,N,ρ,ad,result⟩
  · rintro ⟨i,j,l,N,ρ,ad,rfl⟩
    exact ⟨D.fireAt s i j l N ρ,ad,rfl⟩

theorem Select.ready (h : D.Select s i j l w) : Ready s i j l := by
  obtain ⟨N,ρ,ad,_⟩ := h
  have taken : ([i,j] : List O).Nodup := ad.1.2.1
  obtain ⟨take,_,_,fresh⟩ := (Pair.enabled_iff _ _).mp ad.2.1
  exact ⟨take i (by simp [fireAt]), take j (by simp [fireAt]), by simpa using taken,
    fresh l (by simp [fireAt])⟩

theorem Select.present (h : D.Select s i j l w) :
    w.present = insert l ((s.present.erase i).erase j) := by
  obtain ⟨N,ρ,_,rfl⟩ := h
  ext o
  simp only [Firing.result,mem_fire,fireAt,Selection.commit,List.mem_toFinset,List.mem_cons,
    List.not_mem_nil,Finset.mem_insert,Finset.mem_erase]
  tauto

theorem Select.consistent (h : D.Select s i j l w) : D.action.Solvable w.knowledge :=
  h.move.consistent

/-- The two inputs constrain the very same contextual variable. Its
activation is exactly what the new occurrence carries at every solution. -/
theorem Select.invert (h : D.Select s i j l w) (σ : Ren S w.frame b)
    (solved : D.action.Models σ w.knowledge) :
    ∃ (τ : Ren S s.frame b) (x : Scoped Γ k b), D.action.Models τ s.knowledge ∧
      D.action.E (observe (D.go x)) (D.action.act τ (s.label i)) ∧
      D.action.E (observe x) (D.action.act τ (s.label j)) ∧
      D.action.E (observe (D.activate x)) (D.action.act σ (w.label l)) := by
  obtain ⟨N,ρ,ad,rfl⟩ := h
  let f := D.fireAt s i j l N ρ
  let outer := D.action.comp σ (Contextual.weakenNames S s.frame N)
  let inner := D.action.comp σ ρ
  let x := hole Γ k
  refine ⟨outer,instantiate inner x,f.knowledge_solved (s := s) solved,?_,?_,?_⟩
  · have eq := f.take_solved (s := s) (X := D.action) solved
      (p := D.action.act ρ (observe (D.go x))) (o := i) List.mem_cons_self
    change D.action.E (D.action.act σ (D.action.act ρ (observe (D.go x))))
      (D.action.act σ (D.action.act (Contextual.weakenNames S s.frame N) (s.label i))) at eq
    erw [← D.action.act_comp,← D.action.act_comp,D.subst inner] at eq
    rw [← D.go_subst]
    exact eq
  · have eq := f.take_solved (s := s) (X := D.action) solved
      (p := D.action.act ρ (observe x)) (o := j) (List.mem_cons_of_mem _ List.mem_cons_self)
    change D.action.E (D.action.act σ (D.action.act ρ (observe x)))
      (D.action.act σ (D.action.act (Contextual.weakenNames S s.frame N) (s.label j))) at eq
    erw [← D.action.act_comp,← D.action.act_comp,D.subst inner] at eq
    exact eq
  · have made := f.result_label_made (X := D.action) (s := s) ad.1
      (t := D.action.act ρ (observe (D.activate x))) (o := l) List.mem_cons_self
    erw [made,← D.action.act_comp,D.subst inner,← D.activate_subst]
    exact (D.action.equivalence _).refl _

/-- A directed request cannot take the other quoted transform. -/
theorem wrong_twin (request : D.Carries s i p.ticket) (held : D.Carries s j q.held)
    (different : p.op ≠ q.op) : ¬ D.Select s i j l w := by
  intro chosen
  obtain ⟨b,σ,solved⟩ := chosen.consistent
  obtain ⟨τ,x,prior,cmd,body,_⟩ := chosen.invert σ solved
  have eq := D.injective ((D.action.equivalence _).trans (request b τ prior)
    ((D.action.equivalence _).symm cmd))
  exact different (p.same q ((D.action.equivalence _).trans eq
    ((D.action.equivalence _).trans body ((D.action.equivalence _).symm (held b τ prior)))))

theorem Select.activated (h : D.Select s i j l w) (request : D.Carries s i p.ticket) :
    p.op.Known w l := by
  intro b σ solved
  obtain ⟨τ,x,prior,cmd,_,exposed⟩ := h.invert σ solved
  have eq := D.injective ((D.action.equivalence _).trans (request b τ prior)
    ((D.action.equivalence _).symm cmd))
  exact (D.action.equivalence _).trans ((D.action.equivalence _).symm (p.opens b))
    ((D.action.equivalence _).trans (D.congr eq) exposed)

theorem release (ready : Ready s i j l) (consistent : D.action.Solvable s.knowledge)
    (request : D.Carries s i p.ticket) (held : D.Carries s j p.held) :
    ∃ w, D.Select s i j l w ∧ D.Move s w ∧ l ∈ w.present ∧ p.op.Known w l := by
  have ad := launch ready consistent request held
  have select : D.Select s i j l _ := ⟨_,_,ad,rfl⟩
  exact ⟨_,select,select.move,by rw [select.present]; exact Finset.mem_insert_self _ _,
    select.activated request⟩


/-- A property of an occurrence at every solution. -/
def At (D : Protocol S Γ k) (s : State (Terms S) O) (i : O)
    (test : (a : Frame S) → Terms S a → Prop) : Prop :=
  ∀ b σ, D.action.Models (b := b) σ s.knowledge → test b (D.action.act σ (s.label i))

theorem At.kept {test : (a : Frame S) → Terms S a → Prop} (h : D.At s i test)
    {P : Program (Terms S)} (f : Firing O (declarations S) P s.frame)
    (other : i ∉ f.selection.made) : D.At (f.result D.action s) i test := by
  intro b σ solution
  have prior := h b (D.action.comp σ ((declarations S).weaken f.ext)) (f.knowledge_solved solution)
  rw [f.result_label_other (X := D.action) other]
  erw [D.action.act_comp] at prior
  exact prior

def Inert (D : Protocol S Γ k) (s : State (Terms S) O) (i : O) :=
  D.At s i fun b y => ∀ t ∈ D.language.reads, ¬ D.action.E (t.atom b) y

def Quiet (D : Protocol S Γ k) (s : State (Terms S) O) (i : O) :=
  D.At s i fun _ y => ∀ x, ¬ D.action.E (observe (D.go x)) y

def Separate (p : D.Offer) :=
  ∀ b (x : Scoped Γ k b), ¬ D.action.E (observe (D.go x)) (p.op.atom b)

omit [DecidableEq O] in
theorem Inert.prevents (h : D.Inert s i) {t : Transform D.action} (read : t ∈ D.language.reads)
    (consistent : D.action.Solvable s.knowledge) : ¬ t.Known s i := by
  obtain ⟨b,σ,solution⟩ := consistent
  exact fun known => h b σ solution t read (known b σ solution)

theorem Select.not_quiet (h : D.Select s i j l w) : ¬ D.Quiet s i := by
  obtain ⟨b,σ,solution⟩ := h.consistent
  obtain ⟨τ,x,prior,cmd,_⟩ := h.invert σ solution
  exact fun quiet => quiet b τ prior x cmd

theorem Select.kept (h : D.Select s i j l w) {o : O} (other : o ≠ l)
    {test : (a : Frame S) → Terms S a → Prop} (old : D.At s o test) :
    D.At w o test := by
  obtain ⟨N,ρ,_,rfl⟩ := h
  exact old.kept _ (by simp [fireAt,other])

/-- No implementation of the priority test is smuggled into the
conditions. They only distinguish the single request, the quoted names
and the other data of this space. -/
structure Pending (s : State (Terms S) O) (p : D.Offer) (i : O) : Prop where
  command : D.Carries s i p.ticket
  alone : ∀ o ∈ s.present, o ≠ i → D.Quiet s o
  held : ∀ o ∈ s.present, D.Inert s o

/-- After selection just one occurrence is active. Its own input
requirements may or may not be satisfied. -/
structure Released (w : State (Terms S) O) (p : D.Offer) (l : O) : Prop where
  present : l ∈ w.present
  active : p.op.Known w l
  alone : ∀ o ∈ w.present, o ≠ l → D.Inert w o
  quiet : ∀ o ∈ w.present, D.Quiet w o

theorem Pending.first (before : Pending s p i) (h : D.Move s w) :
    ∃ j l, D.Select s i j l w := by
  rcases h with fixed | ⟨t,read,d,known,ad,_⟩
  · obtain ⟨o,j,l,select⟩ := selector_iff.mp fixed
    obtain rfl : o = i := by
      by_contra other
      exact select.not_quiet (before.alone o select.ready.request other)
    exact ⟨j,l,select⟩
  · obtain ⟨_,σ,solution⟩ := ad.2.2.1
    exact absurd known ((before.held _ (d.present ad)).prevents read
      ⟨_,_,d.firing.knowledge_solved (s := s) solution⟩)

theorem Pending.released (before : Pending s p i) (distinct : Separate p)
    (h : D.Select s i j l w) : Released w p l := by
  have active := h.activated before.command
  refine ⟨by rw [h.present]; exact Finset.mem_insert_self _ _, active, ?_, ?_⟩
  · intro o present other
    rw [h.present] at present
    have old := (Finset.mem_erase.mp (Finset.mem_erase.mp
      ((Finset.mem_insert.mp present).resolve_left other)).2).2
    exact h.kept other (before.held o old)
  · intro o present
    rw [h.present] at present
    rcases Finset.mem_insert.mp present with rfl | both
    · intro b σ solution x same
      exact distinct b x ((D.action.equivalence _).trans same
        ((D.action.equivalence _).symm (active b σ solution)))
    · have old := Finset.mem_erase.mp (Finset.mem_erase.mp both).2
      have other : o ≠ l := fun eq => h.ready.fresh (eq ▸ old.2)
      exact h.kept other (before.alone o old.2 old.1)

/-- This is an ordered policy. A stuck selected transform leaves the
space stuck, even if an unselected transform could use the resource. -/
theorem Released.next_iff (after : Released w p l) (u : State (Terms S) O) :
    D.Move w u ↔ p.op.Fires (declarations S) w u := by
  refine ⟨?_,fun h => .inr ⟨p.op,p.read,h⟩⟩
  rintro (fixed | ⟨t,read,fired⟩)
  · obtain ⟨i,j,k',select⟩ := selector_iff.mp fixed
    exact absurd (after.quiet i select.ready.request) select.not_quiet
  · obtain ⟨d,known,ad,result⟩ := fired
    obtain ⟨_,_,solution⟩ := ad.2.2.1
    have consistent : D.action.Solvable w.knowledge :=
      ⟨_,_,d.firing.knowledge_solved (s := w) solution⟩
    have own : d.own = l := by
      by_contra other
      exact (after.alone d.own (d.present ad) other).prevents read consistent known
    have same := reading_unique (L := D.language) consistent read p.read known (own.symm ▸ after.active)
    rw [← same]
    exact ⟨d,known,ad,result⟩

/-- Regardless of the order of the stored occurrences, every first move
activates the selected transform, leaves its different twin suspended,
and the next move must be a successful firing of the selected one. -/
theorem ordered (before : Pending s p i) (separate : Separate p)
    (different : p.op ≠ q.op) {o : O} (held : D.Carries s o q.held)
    (present : o ∈ s.present) (other : o ≠ i) (h : D.Move s w) :
    (∃ l, Released w p l) ∧ o ∈ w.present ∧ D.Carries w o q.held ∧
    ∀ u, D.Move w u ↔ p.op.Fires (declarations S) w u := by
  obtain ⟨j,l,select⟩ := before.first h
  have after := before.released separate select
  have spared : o ≠ j := by
    rintro rfl
    exact wrong_twin before.command held different select
  have old : o ≠ l := fun eq => select.ready.fresh (eq ▸ present)
  exact ⟨⟨l,after⟩,by simp [select.present,present,spared,other],
    select.kept old (test := fun b y => D.action.E (q.held b) y) held, after.next_iff⟩

/-- A genuine make in the selected transform. Both its identity and
its value come from the firing's ordinary output list. -/
theorem issues (d : p.op.Choice O (declarations S) s.frame)
    (ad : d.firing.Admits D.action s)
    (emits : (i,q.ticket p.op.rule.locals) ∈ d.selection.made.zip p.op.rule.body.produce) :
    i ∈ (d.firing.result D.action s).present ∧
      D.Carries (d.firing.result D.action s) i q.ticket := by
  have made : d.firing.selection.made = d.selection.made := by
    cases h : p.op.mode <;> simp [Transform.Choice.firing,Transform.Choice.withOwn,h]
  have produced : (d.firing.opened D.action).produce =
      p.op.rule.body.produce.map (D.action.act d.opening) := by
    cases h : p.op.mode <;>
      simp [Firing.opened,RuleInstance.map,Transform.Choice.firing,Transform.stored,h]
  have pair : (i,D.action.act d.opening (q.ticket p.op.rule.locals)) ∈
      d.firing.selection.made.zip (d.firing.opened D.action).produce := by
    erw [made,produced,List.zip_map_right]
    exact List.mem_map.mpr ⟨_,emits,rfl⟩
  constructor
  · exact mem_fire.mpr (.inr (List.mem_toFinset.mpr (List.of_mem_zip pair).1))
  · intro b σ _
    erw [d.firing.result_label_made (s := s) ad.1 pair,q.ticket_at,q.ticket_at]
    exact (D.action.equivalence _).refl _

/-- Only after the successful firing issues the next request can this
signal be used. The policy does not need to detect failed matches. -/
theorem release_after [Infinite O] (d : p.op.Choice O (declarations S) s.frame)
    (known : p.op.Known s d.own) (ad : d.firing.Admits D.action s)
    (emits : (i,q.ticket p.op.rule.locals) ∈ d.selection.made.zip p.op.rule.body.produce)
    (held : D.Carries s j q.held) (present : j ∈ s.present) (spared : j ∉ d.firing.selection.taken) :
    let middle := d.firing.result D.action s
    D.Move s middle ∧ ∃ l u, D.Select middle i j l u ∧ D.Move middle u ∧
      l ∈ u.present ∧ q.op.Known u l := by
  intro middle
  obtain ⟨made,request⟩ := issues d ad emits
  obtain ⟨l,fresh⟩ := Infinite.exists_notMem_finset middle.present
  have old : j ∉ d.firing.selection.made := fun h =>
    Finset.disjoint_left.mp ad.2.1.fresh (List.mem_toFinset.mpr h) present
  have available : j ∈ middle.present :=
    mem_fire.mpr (.inl ⟨present,fun h => spared (List.mem_toFinset.mp h)⟩)
  have different : i ≠ j := by
    rintro rfl
    have mem := (List.of_mem_zip emits).1
    cases h : p.op.mode <;>
      simp [Transform.Choice.firing,Transform.Choice.withOwn,h,mem] at old
  have holds : D.At s j (fun b y => D.action.E (q.held b) y) := held
  exact ⟨.inr ⟨p.op,p.read,d,known,ad,rfl⟩,l,
    release ⟨made,available,different,fresh⟩ ad.2.2.1 request (holds.kept _ old)⟩


/-- Releasing the second transform does not put back the shared input.
The only fresh occurrence carries the second transform itself. -/
theorem Select.still_absent (h : D.Select s i j l w) (request : D.Carries s i q.ticket)
    (r : Resource D.action) (absent : r.Absent s)
    (different : ∀ b, ¬ D.action.E (r.label b) (q.op.atom b)) : r.Absent w := by
  intro o visible
  rw [h.present] at visible
  rcases Finset.mem_insert.mp visible with rfl | both
  · intro b σ solved same
    exact different b ((D.action.equivalence _).trans same
      ((D.action.equivalence _).symm (h.activated request b σ solved)))
  · have old := (Finset.mem_erase.mp (Finset.mem_erase.mp both).2).2
    exact h.kept (fun eq => h.ready.fresh (eq ▸ old))
      (test := fun b y => ¬ D.action.E (r.label b) y) (absent o old)

/-- Two transforms need the same sole resource. For every admitted
first firing that emits the second request and leaves its name in
place, there is a release of the second. Every such release leaves the
second unable to fire if the first did not make a replacement. -/
theorem ordered_competition [Infinite O] (r : Resource D.action) {resource : O}
    (unique : r.Sole s resource)
    (first : r.label p.op.rule.locals ∈ p.op.rule.body.take)
    (second : r.label q.op.rule.locals ∈ q.op.rule.body.take)
    (apart : ∀ b, ¬ D.action.E (r.label b) (q.op.atom b))
    (d : p.op.Choice O (declarations S) s.frame)
    (known : p.op.Known s d.own) (ad : d.firing.Admits D.action s)
    (no : r.NoReplacement p.op.rule)
    (emits : (i,q.ticket p.op.rule.locals) ∈ d.selection.made.zip p.op.rule.body.produce)
    (held : D.Carries s j q.held) (present : j ∈ s.present) (spared : j ∉ d.firing.selection.taken) :
    let middle := d.firing.result D.action s
    D.Move s middle ∧ r.Absent middle ∧
    (∃ l u, D.Select middle i j l u ∧ D.Move middle u ∧ l ∈ u.present ∧ q.op.Known u l) ∧
    ∀ l u, D.Select middle i j l u → ∀ v, ¬ q.op.Fires (declarations S) u v := by
  intro middle
  obtain ⟨moves,can⟩ := release_after d known ad emits held present spared
  have none : r.NoReplacement d.firing.rule := by
    cases h : p.op.mode <;> simp only [Transform.Choice.firing,Transform.stored,h] <;> exact no
  have spent := r.spent unique d.firing ad (r.used unique first d ad) none
  refine ⟨moves,spent,can,?_⟩
  intro l u h
  exact r.missing (h.still_absent (issues d ad emits).2 r spent apart) second

#print axioms ordered
#print axioms wrong_twin
#print axioms ordered_competition

end Protocol

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.Strategy
