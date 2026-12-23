module

public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionStages
public import Mettapedia.GSLT.Compilation.Correctness.Observations.EqualEnds

/-!
# Families whose squares commute up to an equation

Two routes of a declared square may carry a statement to two different texts
with equal ends. A statement on which the squares agree in this sense, also
after it has been carried further, has one meaning at every stage that it
reaches. Such statements up to equal ends form a diagram over the presented
index. Search finds exactly what holds in its limit.

The search is the same as for a family whose squares commute as texts. Only the
equations of the index are used to join routes.

A finite list decides whether the squares agree on one statement. It contains
the statement and all its images. The list ends if no arrow of the index
produces new texts for ever.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (positive positive_image)
open InferenceTheory (ambient inject)

variable {J : Type} [SmallCategory J] [DecidableEq J]

/-- The arrows of a presentation, before any square is declared to commute. -/
def arrowsOnly (P : Presentation J) : Presentation J := ⟨P.arrows,fun _ => none⟩

variable {P : Presentation J}

theorem arrows_free (free : P.Free) : (arrowsOnly P).Free := ⟨free.generated,free.unique⟩

namespace Family

variable (F : Family (arrowsOnly P)) (free : P.Free)

/-- The declared squares send the statement to statements with equal ends,
also after it has been carried to a later stage. -/
def Coherent (i : J) (q : (F.input i).program.Claim) : Prop :=
  ∀ ⦃j k : J⦄ (w : i ⟶ j) (u v : j ⟶ k), P.relation u v →
    Program.Alike ((F.action u).claim ((F.action w).claim q))
      ((F.action v).claim ((F.action w).claim q))

section Coherence

variable {F} {i j : J} {q r : (F.input i).program.Claim}

theorem Coherent.later (ok : F.Coherent i q) (u : i ⟶ j) : F.Coherent j ((F.action u).claim q) := by
  intro k l w s t square
  have here := ok (u ≫ w) s t square
  rwa [F.compose u w] at here

include free in
theorem alike_later (h : Program.Alike q r) (u : i ⟶ j) :
    Program.Alike ((F.action u).claim q) ((F.action u).claim r) :=
  h.image (F.preserves (arrows_free free) u)

include free in
theorem Coherent.alike (ok : F.Coherent i q) (h : Program.Alike q r) : F.Coherent i r := by
  intro j k w u v square
  have moved := alike_later free h w
  exact ((alike_later free moved u).symm.trans (ok w u v square)).trans (alike_later free moved v)

/-- If the squares commute as texts, they agree on every statement. -/
theorem coherent_of_same (agree : ∀ {i j : J} (u v : i ⟶ j), P.relation u v →
    ∀ q, (F.action u).claim q = (F.action v).claim q) (i : J) (q : (F.input i).program.Claim) :
    F.Coherent i q := by
  intro j k w u v square
  rw [agree u v square]
  exact .same _

end Coherence

/-! ### The limit -/

/-- Statements of a stage up to equal ends. -/
def equalEnds (i : J) : Setoid {q : (F.input i).program.Claim // F.Coherent i q} where
  r x y := Program.Alike x.val y.val
  iseqv := ⟨fun _ => .same _,.symm,.trans⟩

/-- The true statements of a stage, up to equal ends. -/
def answered (i : J) : InferenceTheory.{0} where
  Judgment := _root_.Quotient (F.equalEnds i)
  rule c ps := ps = [] ∧ ∃ q, Quotient.mk (F.equalEnds i) q = c ∧ answers (F.input i).program q.val

/-- The class of a statement on which the squares agree. -/
def classOf (i : J) (q : (F.input i).program.Claim) (ok : F.Coherent i q) :
    (F.answered i).Judgment := Quotient.mk (F.equalEnds i) ⟨q,ok⟩

theorem class_iff {i : J} {q : (F.input i).program.Claim} (ok : F.Coherent i q) :
    (F.answered i).Holds (F.classOf i q ok) ↔ answers (F.input i).program q := by
  constructor
  · intro proof
    generalize named : F.classOf i q ok = c at proof
    cases proof with
    | hyp none => exact none.elim
    | infer rule _ =>
      obtain ⟨_,r,same,known⟩ := rule
      exact (Program.Alike.answers (Quotient.exact (same.trans named.symm))).mp known
  · exact fun known => .infer (S := F.answered i) (ps := []) ⟨rfl,⟨q,ok⟩,rfl,known⟩ (by simp)

/-- The action of an arrow on classes. -/
def onClasses {i j : J} (u : i ⟶ j) : (F.answered i).Judgment → (F.answered j).Judgment :=
  Quotient.map (sa := F.equalEnds i) (sb := F.equalEnds j)
    (fun q => ⟨(F.action u).claim q.val,q.property.later u⟩) fun _ _ h => alike_later free h u

/-- What is shown for the class of each statement holds for every class. -/
theorem class_ind {i : J} {M : (F.answered i).Judgment → Prop}
    (each : ∀ q ok, M (F.classOf i q ok)) (c : (F.answered i).Judgment) : M c :=
  Quotient.ind (s := F.equalEnds i) (motive := M) (fun q => each q.val q.property) c

theorem class_eq {i : J} {q r : (F.input i).program.Claim} (first : F.Coherent i q)
    (second : F.Coherent i r) (h : Program.Alike q r) : F.classOf i q first = F.classOf i r second :=
  Quotient.sound (s := F.equalEnds i) h

/-- The squares need not commute as texts for this to be a diagram. -/
def classes : J ⥤ InferenceTheory.{0} where
  obj := F.answered
  map {_ j} u :=
    { map := F.onClasses free u
      realize := by
        rintro c ps ⟨_,q,rfl,known⟩ D _
        exact .infer (S := F.answered j) (ps := [])
          ⟨rfl,⟨_,q.property.later u⟩,rfl,F.carry (arrows_free free) u _ known⟩ (by simp) }
  map_id i := InferenceTheory.Translation.ext (funext (F.class_ind fun q ok =>
    F.class_eq _ _ (by rw [F.unit]; exact .same _)))
  map_comp u v := InferenceTheory.Translation.ext (funext (F.class_ind fun q ok =>
    F.class_eq _ _ (by rw [F.compose]; exact .same _)))

theorem classes_respect : P.Respects (F.classes free) := by
  intro i j u v square
  refine InferenceTheory.Translation.ext (funext (F.class_ind fun q ok => F.class_eq _ _ ?_))
  have here := ok (𝟙 i) u v square
  rwa [F.unit] at here

include free in
/-- Routes that are equal in the presented index carry a statement to
statements with equal ends. -/
theorem same_route {i j : J} {u v : i ⟶ j} (equal : P.project.map u = P.project.map v)
    {q : (F.input i).program.Claim} (ok : F.Coherent i q) :
    Program.Alike ((F.action u).claim q) ((F.action v).claim q) := by
  have maps := congrArg (_root_.CategoryTheory.Quotient.lift P.relation (F.classes free)
    (F.classes_respect free)).map equal
  exact Quotient.exact (s := F.equalEnds j)
    (congrFun (congrArg InferenceTheory.Translation.map maps) (F.classOf i q ok))

section Limit

variable (support : P.Supported)

/-- The limit of the statements up to equal ends. -/
noncomputable abbrev classLimit := (P.diagram free support (F.classes free) (F.classes_respect free)).F

/-- The squares agree on the statement, and its class holds in the limit. -/
def ClassHolds (i : J) (q : (F.input i).program.Claim) : Prop :=
  ∃ ok : F.Coherent i q, (ambient (F.classLimit free support)).Holds
    (inject (F.classLimit free support) (P.project.obj i) (F.classOf i q ok))

variable {F free support}

theorem ClassHolds.alike {i : J} {q r : (F.input i).program.Claim} (h : F.ClassHolds free support i q)
    (equal : Program.Alike q r) : F.ClassHolds free support i r := by
  obtain ⟨ok,holds⟩ := h
  exact ⟨ok.alike free equal,F.class_eq ok (ok.alike free equal) equal ▸ holds⟩

theorem classHolds_later {i j : J} (u : i ⟶ j) {q : (F.input i).program.Claim}
    (ok : F.Coherent i q) :
    F.ClassHolds free support j ((F.action u).claim q) ↔ F.ClassHolds free support i q := by
  have place := InferenceTheory.along (F.classLimit free support) (P.project.map u)
    (F.classOf i q ok)
  exact ⟨fun ⟨_,holds⟩ => ⟨ok,place ▸ holds⟩,fun ⟨_,holds⟩ => ⟨ok.later u,place.symm ▸ holds⟩⟩

/-- A statement holds in the limit if the squares agree on it and it is true at
some later stage. -/
theorem classHolds_iff {i : J} {q : (F.input i).program.Claim} :
    F.ClassHolds free support i q ↔ F.Coherent i q ∧
      ∃ (j : J) (u : i ⟶ j), answers (F.input j).program ((F.action u).claim q) := by
  constructor
  · rintro ⟨ok,holds⟩
    obtain ⟨⟨j⟩,f,proof⟩ := (InferenceTheory.holds_iff (F.classLimit free support) _).mp holds
    obtain ⟨u,rfl⟩ := P.project.map_surjective (X := i) (Y := j) f
    exact ⟨ok,j,u,(F.class_iff (ok.later u)).mp proof⟩
  · rintro ⟨ok,j,u,known⟩
    exact ⟨ok,(InferenceTheory.holds_iff (F.classLimit free support) _).mpr
      ⟨P.project.obj j,P.project.map u,(F.class_iff (ok.later u)).mpr known⟩⟩

/-- A family whose squares commute as texts, with its squares left open. -/
def loosen (t : Family P) : Family (arrowsOnly P) where
  input := t.input
  action := t.action
  unit := t.unit
  compose := t.compose
  agree := by
    rintro _ _ _ _ ⟨_,_,_,none,_⟩
    cases none
  localImages := t.localImages

/-- If the squares commute as texts, nothing changes. The statement holds in
the limit of the positive facts. -/
theorem loosen_holds (t : Family P) {i : J} (q : (t.input i).program.Claim) :
    t.loosen.ClassHolds free support i q ↔
      (ambient (t.whole free support).F).Holds
        (inject (t.whole free support).F (P.project.obj i) q) :=
  classHolds_iff.trans ((and_iff_right (coherent_of_same (F := t.loosen) t.agree i q)).trans
    (facts_iff free support q).symm)

end Limit

/-! ### Search -/

section Search

variable {m : Nat} (sites : List J) (nonempty : sites ≠ []) (links : List Nat)
    (src : Fin m → sites.toFinset) (q : ∀ i, (F.input (src i).val).program.Claim)

attribute [local instance] statementEq claimEq

/-- The search of a family whose squares commute as texts. Nothing is asked
about the squares of the languages. -/
def searchClasses (rank : Nat) : Bool :=
  Diagrams.search P (F.stages (arrows_free free)) (fun j => code (F.input j).program)
    sites nonempty links src q (fun _ : Fin m => []) id rank

/-- Search succeeds at some rank exactly if all statements are true at one
stage that certified routes reach. -/
theorem found_iff (inside : P.Inside sites.toFinset links) :
    (∃ n, F.searchClasses free sites nonempty links src q n) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧ ∀ i,
        answers (F.input k).program ((F.action (legs _ (src i).property)).claim (q i)) := by
  unfold searchClasses Diagrams.search
  rw [P.search_iff,and_iff_right inside]
  refine exists_congr fun k => exists_congr fun word => exists_congr fun legs =>
    and_congr_right fun _ => ((code (F.input k).program).all_iff _).trans (forall_congr' fun i => ?_)
  exact (PathStages.from_empty _ _).trans (statements_iff _ _)

variable (support : P.Supported)

/-- Search finds a batch exactly if it holds in the limit of the statements up
to equal ends. The squares have to agree on the batch in this sense. -/
theorem compile_classes (inside : P.Inside sites.toFinset links)
    (ok : ∀ i, F.Coherent (src i).val (q i)) :
    (∃ n, F.searchClasses free sites nonempty links src q n) ↔
      ∀ i, F.ClassHolds free support (src i).val (q i) := by
  have joint := FilteredSequents.simultaneous P free support (F.classLimit free support) inside src
    (fun i => F.classOf _ (q i) (ok i)) (fun _ : Fin m => []) id
  rw [F.found_iff free sites nonempty links src q inside]
  refine Iff.trans ?_ (joint.symm.trans (forall_congr' fun i => (PathStages.from_empty _ _).trans
    ⟨fun holds => ⟨ok i,holds⟩,fun ⟨_,holds⟩ => holds⟩))
  refine exists_congr fun k => exists_congr fun word => exists_congr fun legs =>
    and_congr_right fun _ => forall_congr' fun i => ?_
  exact (F.class_iff ((ok i).later (legs _ (src i).property))).symm.trans
    (PathStages.from_empty _ _).symm

include nonempty in
/-- The answer is one run at one stage. -/
theorem execute_classes {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) (inside : P.Inside sites.toFinset links)
    (ok : ∀ i, F.Coherent (src i).val (q i))
    (visible : ∀ i, positive (F.input (src i).val).program (q i)) :
    (∀ i, F.ClassHolds free support (src i).val (q i)) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧ (F.input k).Witnessed ∧
        (F.input k).program.executePlans X a prior
          (fun i => (F.action (legs _ (src i).property)).claim (q i)) := by
  rw [← F.compile_classes free sites nonempty links src q support inside ok,
    F.found_iff free sites nonempty links src q inside]
  refine exists_congr fun k => exists_congr fun word => exists_congr fun legs =>
    and_congr_right fun _ => ?_
  rw [and_iff_right (F.input k).witnessed,Program.executePlans_iff]
  exact forall_congr' fun i => and_iff_right ((positive_image _ _).trans (visible i))

end Search

/-! ### Testing one statement -/

/-- A statement at a stage. -/
abbrev Placed := Σ j, (F.input j).program.Claim

/-- The images of a statement under the listed arrows from its stage. -/
def sent (links : List Nat) (x : F.Placed) : List F.Placed :=
  links.filterMap fun n => (P.arrows n).bind fun d =>
    if here : x.1 = d.source then some ⟨d.target,(F.action d.arrow).claim (here ▸ x.2)⟩ else none

theorem mem_sent {links : List Nat} {i j : J} {n : Nat} {u : i ⟶ j} (mem : n ∈ links)
    (arrow : P.arrows n = some ⟨i,j,u⟩) (q : (F.input i).program.Claim) :
    ⟨j,(F.action u).claim q⟩ ∈ F.sent links ⟨i,q⟩ :=
  List.mem_filterMap.mpr ⟨n,mem,by simp [arrow]⟩

/-- The declared squares that start at the stage of a statement send it to
alike ones. -/
def meets (laws : List Nat) (k : Nat) (x : F.Placed) : Bool :=
  laws.all fun n => (P.equations n).all fun e =>
    if here : x.1 = e.source then
      TypedDiagram.compareWords P e.source e.target e.left e.right fun u v =>
        (F.input e.target).program.like k ((F.action u).claim (here ▸ x.2))
          ((F.action v).claim (here ▸ x.2))
    else true

/-- A list that contains the images of its statements under all arrows, and on
which the declared squares agree. -/
def settled (links laws : List Nat) (k : Nat) (xs : List F.Placed) : Bool :=
  xs.all fun x => (F.sent links x).all (fun y => decide (y ∈ xs)) && F.meets laws k x

/-- The statements that are reached in the given number of rounds, or earlier
if a round finds nothing new. -/
def orbit (links : List Nat) : Nat → List F.Placed → List F.Placed
  | 0,xs => xs
  | k+1,xs =>
    match ((xs.flatMap (F.sent links)).filter (· ∉ xs)).eraseDups with
    | [] => xs
    | new => orbit links k (xs ++ new)

theorem mem_orbit {links : List Nat} {x : F.Placed} (k : Nat) :
    ∀ {xs : List F.Placed}, x ∈ xs → x ∈ F.orbit links k xs := by
  induction k with
  | zero => exact id
  | succ k ih =>
    intro xs mem
    unfold orbit
    split
    · exact mem
    · exact ih (List.mem_append_left _ mem)

section Settled

variable {F} {links laws : List Nat} {k : Nat} {xs : List F.Placed}

/-- A settled list contains every image of its statements. -/
theorem settled_sent (free : P.Free) (all : ∀ n d, P.arrows n = some d → n ∈ links)
    (ok : F.settled links laws k xs) {i j : J} (u : i ⟶ j) {q : (F.input i).program.Claim}
    (mem : ⟨i,q⟩ ∈ xs) : (⟨j,(F.action u).claim q⟩ : F.Placed) ∈ xs := by
  have one {i j : J} (u : i ⟶ j) (given : listed P.arrows u) (q : (F.input i).program.Claim)
      (mem : ⟨i,q⟩ ∈ xs) : (⟨j,(F.action u).claim q⟩ : F.Placed) ∈ xs := by
    obtain ⟨n,arrow⟩ := given
    have here := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).1
    exact of_decide_eq_true (List.all_eq_true.mp here _ (F.mem_sent (all n _ arrow) arrow q))
  induction free.generated u with
  | of u given => exact one u given q mem
  | id => rwa [F.unit]
  | comp_of u v _ given ih =>
    rw [F.compose]
    exact one v given _ (ih mem)

/-- The declared squares agree on every statement of a settled list. -/
theorem settled_coherent (free : P.Free) (formed : ∀ j, (F.input j).program.root.Formed)
    (all : ∀ n d, P.arrows n = some d → n ∈ links)
    (full : ∀ n e, P.equations n = some e → n ∈ laws) (ok : F.settled links laws k xs)
    {i : J} {q : (F.input i).program.Claim} (mem : ⟨i,q⟩ ∈ xs) : F.Coherent i q := by
  rintro j l w u v ⟨n,left,right,declared,first,second⟩
  have here := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ok _ (settled_sent free all ok w mem))).2
  have square := (Option.all_eq_true _ _).mp
    (List.all_eq_true.mp here n (full n _ declared)) _ declared
  simp only [↓reduceDIte] at square
  obtain ⟨u',v',read,read',alike⟩ := TypedDiagram.compared square
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (first.symm.trans read))).2
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (second.symm.trans read'))).2
  exact ((F.input l).program.like_iff (formed l)).mp ⟨k,alike⟩

/-- Finitely many tests succeed together if each succeeds at some rank and
none is lost at a later one. -/
private theorem together {α : Type} {f : Nat → α → Bool}
    (mono : ∀ {k l : Nat} {x : α}, k ≤ l → f k x → f l x) :
    ∀ {ys : List α}, (∀ y ∈ ys, ∃ k, f k y) → ∃ k, ys.all (f k)
  | [],_ => ⟨0,rfl⟩
  | y :: ys,each => by
    obtain ⟨k,first⟩ := each y List.mem_cons_self
    obtain ⟨l,rest⟩ := together (f := f) mono fun z mem => each z (List.mem_cons_of_mem _ mem)
    refine ⟨max k l,List.all_eq_true.mpr fun z mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact mono (le_max_left _ _) first
    · exact mono (le_max_right _ _) (List.all_eq_true.mp rest z mem)

/-- One declared square of `meets`. -/
private theorem meets_iff {n : Nat} {x : F.Placed} : F.meets [n] k x ↔ ∀ e, P.equations n = some e →
    ∀ here : x.1 = e.source, ∃ u v : e.source ⟶ e.target,
      P.read e.source e.left = some ⟨_,u⟩ ∧ P.read e.source e.right = some ⟨_,v⟩ ∧
      (F.input e.target).program.like k ((F.action u).claim (here ▸ x.2))
        ((F.action v).claim (here ▸ x.2)) := by
  simp only [meets,List.all_cons,List.all_nil,Bool.and_true,Option.all_eq_true]
  refine forall₂_congr fun e _ => ⟨fun ok here => ?_,fun ok => ?_⟩
  · rw [dite_eq_left here] at ok
    exact TypedDiagram.compared ok
  · split
    · rename_i here
      obtain ⟨u,v,left,right,alike⟩ := ok here
      simpa only [TypedDiagram.compareWords,TypedDiagram.route_iff.mpr left,
        TypedDiagram.route_iff.mpr right] using alike
    · rfl

/-- The test is complete. It succeeds for every finite list that contains the
images of its statements and on which the squares agree. -/
theorem settled_complete (formed : ∀ j, (F.input j).program.root.Formed)
    (words : ∀ n e, P.equations n = some e → ∃ u v : e.source ⟶ e.target,
      P.read e.source e.left = some ⟨_,u⟩ ∧ P.read e.source e.right = some ⟨_,v⟩)
    (closed : ∀ x ∈ xs, ∀ y ∈ F.sent links x, y ∈ xs) (ok : ∀ x ∈ xs, F.Coherent x.1 x.2) :
    ∃ k, F.settled links laws k xs := by
  have single (x : F.Placed) (mem : x ∈ xs) (n : Nat) : ∃ k, F.meets [n] k x := by
    cases law : P.equations n with
    | none => exact ⟨0,meets_iff.mpr fun e read => by cases law.symm.trans read⟩
    | some e =>
      by_cases here : x.1 = e.source
      · obtain ⟨u,v,left,right⟩ := words n e law
        have alike := ok x mem
        obtain ⟨i,q⟩ := x
        dsimp only at here alike
        subst here
        have both := alike (𝟙 _) u v ⟨n,_,_,law,left,right⟩
        rw [F.unit] at both
        obtain ⟨k,found⟩ := ((F.input _).program.like_iff (formed _)).mpr both
        refine ⟨k,meets_iff.mpr fun e' read here => ?_⟩
        cases Option.some.inj (law.symm.trans read)
        exact ⟨u,v,left,right,found⟩
      · refine ⟨0,meets_iff.mpr fun e' read here' => ?_⟩
        cases Option.some.inj (law.symm.trans read)
        exact (here here').elim
  have later {k l : Nat} {x : F.Placed} {n : Nat} (le : k ≤ l) (ok : F.meets [n] k x) :
      F.meets [n] l x := by
    refine meets_iff.mpr fun e read here => ?_
    obtain ⟨u,v,left,right,alike⟩ := meets_iff.mp ok e read here
    exact ⟨u,v,left,right,(F.input _).program.like_mono le alike⟩
  have split (k : Nat) (x : F.Placed) : F.meets laws k x = laws.all fun n => F.meets [n] k x := by
    simp only [meets,List.all_cons,List.all_nil,Bool.and_true]
  have every : ∃ k, xs.all fun x => F.meets laws k x := by
    refine together (fun {k l x} le met => ?_) fun x mem => ?_
    · rw [split] at met ⊢
      exact List.all_eq_true.mpr fun n mem => later le (List.all_eq_true.mp met n mem)
    · obtain ⟨k,all⟩ := together (f := fun k n => F.meets [n] k x) later (ys := laws)
        fun n _ => single x mem n
      exact ⟨k,(split k x).trans all⟩
  obtain ⟨k,all⟩ := every
  exact ⟨k,List.all_eq_true.mpr fun x mem => Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun y sent => decide_eq_true (closed x mem y sent),
      List.all_eq_true.mp all x mem⟩⟩

end Settled

#print axioms compile_classes
#print axioms execute_classes
#print axioms same_route
#print axioms settled_coherent
#print axioms settled_complete

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
