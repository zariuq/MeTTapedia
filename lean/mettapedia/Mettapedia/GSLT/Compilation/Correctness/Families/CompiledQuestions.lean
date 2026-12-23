module

public import Mettapedia.GSLT.Compilation.Correctness.CompiledRules
public import Mettapedia.GSLT.Compilation.Correctness.Families.FixedQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveQuestions

/-!
# One rule program for the questions of a family

The program answers a claim at a stage with the compiled rules of this
stage. It has three more rules:

* A statement is read as the family reads it. A step asks for a path, so
  a list of steps and paths that fit together answers it.
* Two states of one stage are joined by such a list.
* A batch of questions is received at one stage. The values of this rule
  are the images of the source stages, the receiving stage, the maps to
  it, and the equations that make the finite diagram commute. Its
  premises are the images of the questions at the receiving stage.

A run starts from the batch alone. The images, the stage and every proof
are found by the rules, in one breadth-first run that returns to every
open choice, so a branch that never ends cannot hide an answer. A batch
holds exactly when some number of steps answers it. No such number is
known in advance, and a run without an answer so far decides nothing.

The rules can be written out for each stage. Their number is known when
there are finitely many stages. A family with any number of stages also
has a program with four rules, because a claim names its stage. The rule
for claims then compiles that stage and tries one of the rules it gets.
Both programs have the same instances and give the same answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (positive)
open RuleSearch (Rule)

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K} (t : Family Q)

/-- Questions about finitely many source stages. Their images are
offered by an effective supply. The receiving stage has to lie after the
given stages, and the given arrows have to commute there. -/
structure Support where
  size : Nat
  stage : Fin size → Submission
  pos : 0 < size
  offered : ∀ i, Nat → List (t.Offer (stage i))
  links : List (Link stage)
  extra : List K
  edges : List Nat
  inside : Q.Inside extra.toFinset edges

structure Batch extends t.Support where
  asks : List (Ask stage)

/-- What a run can ask. -/
inductive Goal where
  | closed (j : K) (q : (t.input j).program.Claim)
  | shown (j : K) (q : (t.input j).program.Claim)
  | joined (j : K) (x y : (t.input j).program.State)
  | batch (b : t.Batch)

section Rules

variable {t}

/-- A rule of one stage, for the requests at this stage. -/
def atStage (j : K) (r : Rule (t.input j).program.Claim) : Rule t.Goal where
  Vars := r.Vars
  values := r.values
  complete := r.complete
  read g a := match g with
    | .closed i x =>
      if h : i = j then (r.read (h ▸ x) a).map (List.map (.closed j)) else none
    | _ => none

theorem atStage_iff {j : K} {r : Rule (t.input j).program.Claim} {g : t.Goal}
    {a : r.Vars} {ps : List t.Goal} :
    (atStage j r).read g a = some ps ↔ ∃ x qs, g = .closed j x ∧ ps = qs.map (.closed j) ∧
      r.read x a = some qs := by
  constructor
  · intro reads
    cases g with
    | closed i x =>
      simp only [atStage] at reads
      split at reads
      · rename_i same
        subst same
        obtain ⟨qs,known,rfl⟩ := Option.map_eq_some_iff.mp reads
        exact ⟨x,qs,rfl,rfl,known⟩
      · contradiction
    | _ => cases reads
  · rintro ⟨x,qs,rfl,rfl,known⟩
    simp [atStage,known]

/-- The claims that a plan needs at a stage, for a statement or for a
path between two states. -/
def Plan : t.Goal → Type
  | .shown j _ | .joined j _ _ => List (t.input j).program.Claim
  | _ => Empty

def plans : ∀ g : t.Goal, Nat → Option (Plan g)
  | .shown j _ => (t.input j).program.premiseLists.atRank
  | .joined j _ _ => (t.input j).program.premiseLists.atRank
  | .closed .. | .batch _ => fun _ => none

theorem plans_complete : ∀ (g : t.Goal) (v : Plan g), ∃ n, plans g n = some v
  | .shown j _,v => (t.input j).program.premiseLists.reaches v
  | .joined j _ _,v => (t.input j).program.premiseLists.reaches v
  | .closed ..,v | .batch _,v => v.elim

def showPlan : ∀ g : t.Goal, Plan g → Option (List t.Goal)
  | .shown j q,qs =>
    if positive (t.input j).program q ∧ (t.input j).program.acceptsPlan q qs then
      some (qs.map (.closed j)) else none
  | .joined ..,_ | .closed ..,_ | .batch _,_ => none

def joinPlan : ∀ g : t.Goal, Plan g → Option (List t.Goal)
  | .joined j x y,qs =>
    if (t.input j).program.linked y.val x.val qs then some (qs.map (.closed j)) else none
  | .shown ..,_ | .closed ..,_ | .batch _,_ => none

/-- A statement holds when the claims of a plan for it are derivable. -/
def showing : Rule t.Goal := .dependent plans showPlan

/-- Two states are joined when the claims of a path between them are
derivable. -/
def joining : Rule t.Goal := .dependent plans joinPlan

namespace Support

variable (b : t.Support)

abbrev Choice := ∀ i, t.Offer (b.stage i)

/-- Maps from all images and all given stages to one stage. -/
abbrev Candidate (a : b.Choice) :=
  Σ k : K, ∀ i ∈ ((t.supply b.offered).origins b.extra a).toFinset, i ⟶ k

abbrev Candidate.maps {b : t.Support} {a : b.Choice} (c : b.Candidate a) (i : Fin b.size) :
    (a i).landing ⟶ c.1 :=
  c.2 _ ((t.supply b.offered).landed b.extra a i)

/-- A choice of images, a stage after them, and maps to this stage for
which the finite diagram and all squares commute. -/
structure Reception where
  images : b.Choice
  offered : ∀ i, ∃ n, images i ∈ b.offered i n
  stage : K
  words : K → List Nat
  legs : ∀ i ∈ ((t.supply b.offered).origins b.extra images).toFinset, i ⟶ stage
  certified : Q.Certified ((t.supply b.offered).origins b.extra images).toFinset b.edges
    stage words legs
  squares : ∀ l ∈ b.links, t.Commutes images l stage
    fun i => legs _ ((t.supply b.offered).landed b.extra images i)

abbrev Reception.maps {b : t.Support} (v : b.Reception) (i : Fin b.size) :
    (v.images i).landing ⟶ v.stage :=
  v.legs _ ((t.supply b.offered).landed b.extra v.images i)

section Select

variable {X : Type} (send : (a : b.Choice) → b.Candidate a → Option X)

/-- Check every square before using the chosen representatives. -/
def receive (a : b.Choice) (c : b.Candidate a) : Option X :=
  if b.links.all fun l => t.compared a l c.1 c.maps then send a c else none

/-- Try one choice of images and one common receiver. The continuation
specifies how the questions are assembled there. -/
def select (n : Nat) : Option X :=
  ((t.supply b.offered).pick n.unpair.1).bind fun a =>
    (Q.visit ((t.supply b.offered).origins b.extra a) ((t.supply b.offered).nonempty b.pos b.extra a)
      b.edges n.unpair.2).bind (b.receive send a)

theorem receive_iff {a : b.Choice} {c : b.Candidate a} {x : X} :
    b.receive send a c = some x ↔
      (∀ l ∈ b.links, t.Commutes a l c.1 c.maps) ∧ send a c = some x := by
  have same : (b.links.all fun l => t.compared a l c.1 c.maps) ↔
      ∀ l ∈ b.links, t.Commutes a l c.1 c.maps :=
    List.all_eq_true.trans (forall_congr' fun l => imp_congr_right fun _ => t.compared_iff a l _ _)
  unfold receive
  split
  · rename_i ok
    exact (and_iff_right (same.mp ok)).symm
  · rename_i bad
    exact ⟨nofun,fun h => (bad (same.mpr h.1)).elim⟩

theorem select_iff (x : X) :
    (∃ n, b.select send n = some x) ↔
      ∃ v : b.Reception, send v.images ⟨v.stage,v.legs⟩ = some x := by
  constructor
  · rintro ⟨n,found⟩
    obtain ⟨a,chosen,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨k,legs⟩,visited,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨squares,accepted⟩ := (b.receive_iff send).mp found
    obtain ⟨_,words,certified⟩ := (Q.visit_iff _ _ _ _ _).mp ⟨_,visited⟩
    exact ⟨⟨a,(t.supply b.offered).pick_iff.mp ⟨_,chosen⟩,k,words,legs,certified,squares⟩,accepted⟩
  · rintro ⟨⟨a,offered,k,words,legs,certified,squares⟩,accepted⟩
    obtain ⟨m,chosen⟩ := (t.supply b.offered).pick_iff.mpr offered
    have more {x : K} (mem : x ∈ b.extra.toFinset) :
        x ∈ ((t.supply b.offered).origins b.extra a).toFinset :=
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp mem))
    obtain ⟨n,visited⟩ := (Q.visit_iff _ ((t.supply b.offered).nonempty b.pos b.extra a)
      _ k legs).mpr ⟨fun e mem => by
        obtain ⟨d,named,first,last⟩ := b.inside e mem
        exact ⟨d,named,more first,more last⟩,words,certified⟩
    refine ⟨Nat.pair m n,Option.bind_eq_some_iff.mpr ⟨a,by rw [Nat.unpair_pair]; exact chosen,
      Option.bind_eq_some_iff.mpr ⟨⟨k,legs⟩,by rw [Nat.unpair_pair]; exact visited,?_⟩⟩⟩
    exact (b.receive_iff send).mpr ⟨squares,accepted⟩

end Select
end Support

namespace Batch

variable (b : t.Batch)

/-- The question at a receiving stage. -/
def image (a : b.toSupport.Choice) (k : K) (r : ∀ i, (a i).landing ⟶ k) : Ask b.stage → t.Goal
  | .sequent i q => .shown k ((t.action (r i)).claim ((a i).leg.claim q))
  | .between i j x y => .joined k ((t.action (r i)).state ((a i).leg.state x))
      ((t.action (r j)).state ((a j).leg.state y))

def attempt : Nat → Option (List t.Goal) :=
  b.toSupport.select fun a c => some (b.asks.map (b.image a c.1 c.maps))

/-- The attempts find exactly the receptions of the batch. -/
theorem attempt_iff (ps : List t.Goal) :
    (∃ n, b.attempt n = some ps) ↔
      ∃ v : b.toSupport.Reception, ps = b.asks.map (b.image v.images v.stage v.maps) := by
  unfold attempt
  rw [Support.select_iff]
  exact exists_congr fun _ => ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

end Batch

/-- A batch holds when its images hold together at one stage. -/
def receiving : Rule t.Goal where
  Vars := Nat
  values := some
  complete n := ⟨n,rfl⟩
  read
    | .batch b,n => b.attempt n
    | .shown ..,_ | .joined ..,_ | .closed ..,_ => none

end Rules

/-! ### What the requests ask -/

/-- The premises that answer a request. A claim at a stage is answered
by the rules of this stage. -/
def reads : t.Goal → List t.Goal → Prop
  | .closed j q,ps => ∃ qs, (t.input j).program.system.rule q qs ∧ ps = qs.map (.closed j)
  | .shown j q,ps => ∃ qs, (positive (t.input j).program q ∧ (t.input j).program.acceptsPlan q qs) ∧
      ps = qs.map (.closed j)
  | .joined j x y,ps => ∃ qs, (t.input j).program.linked y.val x.val qs ∧ ps = qs.map (.closed j)
  | .batch b,ps => ∃ v : b.toSupport.Reception, ps = b.asks.map (b.image v.images v.stage v.maps)

/-- The request can be derived from these premises. -/
abbrev Derives (g : t.Goal) : Prop := (InferenceTheory.mk t.Goal t.reads).Holds g

theorem derives_iff (g : t.Goal) : t.Derives g ↔ ∃ ps, t.reads g ps ∧ ∀ p ∈ ps, t.Derives p :=
  RuleSearch.holds_step (InferenceTheory.mk t.Goal t.reads) g

section Meaning

variable {t}

theorem closed_iff (j : K) (q : (t.input j).program.Claim) :
    t.Derives (.closed j q) ↔ (t.input j).program.closed q := by
  refine Iff.trans ?_ ((t.input j).program.closed_iff q).symm
  constructor
  · suffices ∀ g : (InferenceTheory.mk t.Goal t.reads).Judgment, t.Derives g →
        ∀ j (q : (t.input j).program.Claim), g = .closed j q →
          (t.input j).program.system.Holds q from fun proof => this _ proof j q rfl
    intro g proof
    induction proof with
    | hyp none => exact none.elim
    | infer rule _ ih =>
      rintro j q rfl
      obtain ⟨qs,known,rfl⟩ := rule
      exact .infer known fun p mem => ih _ (List.mem_map_of_mem mem) j p rfl
  · suffices ∀ q : (t.input j).program.system.Judgment, (t.input j).program.system.Holds q →
        t.Derives (.closed j q) from this q
    intro q proof
    induction proof with
    | hyp none => exact none.elim
    | @infer x ps rule _ ih =>
      refine .infer (ps := ps.map (.closed j)) ⟨ps,rule,rfl⟩ fun p mem => ?_
      obtain ⟨y,inside,rfl⟩ := List.mem_map.mp mem
      exact ih y inside

/-- A statement is answered when it holds as the family reads it. -/
theorem shown_iff (j : K) (q : (t.input j).program.Claim) :
    t.Derives (.shown j q) ↔ answers (t.input j).program q := by
  rw [derives_iff]
  unfold answers
  rw [Contextual.Program.reads_iff_plan]
  constructor
  · rintro ⟨_,⟨qs,⟨visible,plan⟩,rfl⟩,done⟩
    exact ⟨visible,qs,plan,fun p mem => (closed_iff j p).mp (done _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨visible,qs,plan,done⟩
    refine ⟨_,⟨qs,⟨visible,plan⟩,rfl⟩,fun g mem => ?_⟩
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    exact (closed_iff j p).mpr (done p inside)

theorem joined_iff (j : K) (x y : (t.input j).program.State) :
    t.Derives (.joined j x y) ↔ (t.input j).program.Reaches x y := by
  rw [derives_iff,Contextual.Program.reaches_iff]
  constructor
  · rintro ⟨_,⟨qs,linked,rfl⟩,done⟩
    exact ⟨qs,linked,fun p mem => (closed_iff j p).mp (done _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨qs,linked,done⟩
    refine ⟨_,⟨qs,linked,rfl⟩,fun g mem => ?_⟩
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    exact (closed_iff j p).mpr (done p inside)

theorem image_iff {b : t.Batch} (a : b.toSupport.Choice) (k : K) (r : ∀ i, (a i).landing ⟶ k)
    (q : Ask b.stage) : t.Derives (b.image a k r q) ↔ t.Answered a q k r := by
  cases q with
  | sequent => exact shown_iff ..
  | between => exact joined_iff ..

/-- A batch is answered when its questions hold at one stage that
receives them. -/
theorem batch_iff (b : t.Batch) :
    t.Derives (.batch b) ↔ ∃ v : b.toSupport.Reception, ∀ q ∈ b.asks, t.Answered v.images q v.stage v.maps := by
  rw [derives_iff]
  constructor
  · rintro ⟨_,⟨v,rfl⟩,done⟩
    exact ⟨v,fun q mem => (image_iff ..).mp (done _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨v,done⟩
    refine ⟨_,⟨v,rfl⟩,fun g mem => ?_⟩
    obtain ⟨q,inside,rfl⟩ := List.mem_map.mp mem
    exact (image_iff ..).mpr (done q inside)

end Meaning

/-! ### Programs for these requests -/

/-- The instances of the rules are the premises above. It does not
matter how they are divided into rules, or how the values are listed. -/
def ReadBy (P : RuleSearch.Program t.Goal) : Prop := ∀ g ps, P.system.rule g ps ↔ t.reads g ps

section Rules

variable {t}

private theorem planned {p : Prop} [Decidable p] {α : Type} {x y : α} :
    (if p then some x else none) = some y ↔ p ∧ y = x := by
  by_cases ok : p <;> simp [ok,eq_comm]

private theorem silent {C : Type} {V : C → Type} {values : ∀ x, Nat → Option (V x)}
    {read : ∀ x, V x → Option (List C)} {x : C} {ps : List C}
    (found : ∃ n, (Rule.dependent values read).read x n = some ps) (none : ∀ v, read x v = .none) :
    False := by
  obtain ⟨n,found⟩ := found
  obtain ⟨v,_,found⟩ := Option.bind_eq_some_iff.mp found
  exact nomatch (none v).symm.trans found

theorem showing_iff (g : t.Goal) (ps : List t.Goal) :
    (∃ n, showing.read g n = some ps) ↔ ∃ j q, g = .shown j q ∧ t.reads g ps := by
  cases g with
  | shown j q =>
    refine (RuleSearch.Rule.dependent_iff (plans_complete _)).trans ?_
    simp only [showPlan,planned]
    exact ⟨fun h => ⟨j,q,rfl,h⟩,fun ⟨_,_,_,h⟩ => h⟩
  | _ => exact ⟨fun h => (silent h fun _ => rfl).elim,nofun⟩

theorem joining_iff (g : t.Goal) (ps : List t.Goal) :
    (∃ n, joining.read g n = some ps) ↔ ∃ j x y, g = .joined j x y ∧ t.reads g ps := by
  cases g with
  | joined j x y =>
    refine (RuleSearch.Rule.dependent_iff (plans_complete _)).trans ?_
    simp only [joinPlan,planned]
    exact ⟨fun h => ⟨j,x,y,rfl,h⟩,fun ⟨_,_,_,_,h⟩ => h⟩
  | _ => exact ⟨fun h => (silent h fun _ => rfl).elim,nofun⟩

theorem receiving_iff (g : t.Goal) (ps : List t.Goal) :
    (∃ n, receiving.read g n = some ps) ↔ ∃ b, g = .batch b ∧ t.reads g ps := by
  cases g with
  | batch b => exact (b.attempt_iff ps).trans ⟨fun h => ⟨b,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩
  | _ => exact ⟨nofun,nofun⟩

end Rules

section Stages

variable (stages : Nat → Option K) (all : ∀ j, ∃ n, stages n = some j)

/-- A rule of a stage, or one of the three rules of the family. -/
abbrev Site := (Σ j : K, Fin (t.input j).program.compile.length) ⊕ Fin 3

def siteAt : Nat → Option t.Site
  | 0 => some (.inr 0)
  | 1 => some (.inr 1)
  | 2 => some (.inr 2)
  | n + 3 => (stages n.unpair.1).bind fun j =>
    if h : n.unpair.2 < (t.input j).program.compile.length then some (.inl ⟨j,⟨_,h⟩⟩) else none

/-- The compiled rules of all stages, and the three rules of the family. -/
def rules : RuleSearch.Program t.Goal where
  Site := t.Site
  sites := t.siteAt stages
  covers
    | .inr 0 => ⟨0,rfl⟩
    | .inr 1 => ⟨1,rfl⟩
    | .inr 2 => ⟨2,rfl⟩
    | .inl ⟨j,i⟩ => by
      obtain ⟨n,here⟩ := all j
      exact ⟨Nat.pair n i.val + 3,by simp [siteAt,here]⟩
  rule
    | .inl ⟨j,i⟩ => atStage j ((t.input j).program.compile.get i)
    | .inr 0 => showing
    | .inr 1 => joining
    | .inr 2 => receiving

instance [Finite K] : Finite (t.rules stages all).Site := inferInstanceAs (Finite t.Site)

/-- The size of the program of a family with finitely many stages. -/
theorem rules_card [Fintype K] : Fintype.card t.Site =
    (∑ j, ((t.input j).program.source.sites.length + 2 * (t.input j).program.services.length + 7)) + 3 := by
  simp [Fintype.card_sum,Fintype.card_sigma,Contextual.Program.compile_length]

theorem rules_read : t.ReadBy (t.rules stages all) := by
  intro g ps
  constructor
  · rintro ⟨⟨j,site⟩ | three,a,reads⟩
    · obtain ⟨x,qs,rfl,rfl,known⟩ := atStage_iff.mp reads
      exact ⟨qs,((t.input j).program.presents x qs).mpr
        (((t.input j).program.compile_reads x qs).mp ⟨_,List.get_mem _ site,a,known⟩),rfl⟩
    · match three with
      | 0 => exact ((showing_iff g ps).mp ⟨a,reads⟩).choose_spec.choose_spec.2
      | 1 => exact ((joining_iff g ps).mp ⟨a,reads⟩).choose_spec.choose_spec.choose_spec.2
      | 2 => exact ((receiving_iff g ps).mp ⟨a,reads⟩).choose_spec.2
  · intro known
    cases g with
    | closed j q =>
      obtain ⟨qs,rule,rfl⟩ := known
      obtain ⟨r,mem,a,reads⟩ := ((t.input j).program.compile_reads q qs).mpr
        (((t.input j).program.presents q qs).mp rule)
      obtain ⟨site,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨.inl ⟨j,site⟩,a,atStage_iff.mpr ⟨q,qs,rfl,rfl,reads⟩⟩
    | shown j q =>
      obtain ⟨n,reads⟩ := (showing_iff _ ps).mpr ⟨j,q,rfl,known⟩
      exact ⟨.inr 0,n,reads⟩
    | joined j x y =>
      obtain ⟨n,reads⟩ := (joining_iff _ ps).mpr ⟨j,x,y,rfl,known⟩
      exact ⟨.inr 1,n,reads⟩
    | batch b =>
      obtain ⟨n,reads⟩ := (receiving_iff _ ps).mpr ⟨b,rfl,known⟩
      exact ⟨.inr 2,n,reads⟩

end Stages

/-- One rule for the claims at all stages. It compiles the stage that the
claim names. The value selects one of the compiled rules and the values
of its variables. -/
def claiming : Rule t.Goal where
  Vars := Nat
  values := some
  complete n := ⟨n,rfl⟩
  read
    | .closed j q,n => ((t.input j).program.compiled.attempt q n).map (List.map (.closed j))
    | .shown ..,_ | .joined ..,_ | .batch _,_ => none

/-- The program with four rules. The family may have infinitely many
stages. -/
def fourRules : RuleSearch.Program t.Goal := .ofList [t.claiming,showing,joining,receiving]

instance : Finite t.fourRules.Site := inferInstanceAs (Finite (RuleSearch.Program.ofList _).Site)

theorem claiming_iff (g : t.Goal) (ps : List t.Goal) :
    (∃ n, t.claiming.read g n = some ps) ↔ ∃ j q, g = .closed j q ∧ t.reads g ps := by
  cases g with
  | closed j q =>
    have here (qs) := ((t.input j).program.compiled.attempt_iff q qs).trans
      ((t.input j).program.compiled_iff (x := q) (ps := qs))
    constructor
    · rintro ⟨n,read⟩
      obtain ⟨qs,found,rfl⟩ := Option.map_eq_some_iff.mp read
      exact ⟨j,q,rfl,qs,(here qs).mp ⟨n,found⟩,rfl⟩
    · rintro ⟨_,_,_,qs,known,rfl⟩
      obtain ⟨n,found⟩ := (here qs).mpr known
      exact ⟨n,Option.map_eq_some_iff.mpr ⟨qs,found,rfl⟩⟩
  | _ => exact ⟨nofun,nofun⟩

theorem fourRules_read : t.ReadBy t.fourRules := by
  intro (g : t.Goal) (ps : List t.Goal)
  have rules := RuleSearch.Program.ofList_rule [t.claiming,showing,joining,receiving] g ps
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left] at rules
  refine rules.trans ((or_congr (t.claiming_iff g ps) (or_congr (showing_iff g ps)
    (or_congr (joining_iff g ps) (receiving_iff g ps)))).trans ?_)
  constructor
  · rintro (⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,_,h⟩ | ⟨_,_,h⟩) <;> exact h
  · intro h
    cases g with
    | closed j q => exact .inl ⟨j,q,rfl,h⟩
    | shown j q => exact .inr (.inl ⟨j,q,rfl,h⟩)
    | joined j x y => exact .inr (.inr (.inl ⟨j,x,y,rfl,h⟩))
    | batch b => exact .inr (.inr (.inr ⟨b,rfl,h⟩))

/-! ### Runs of a program -/

section Runs

variable {t}
variable {P : RuleSearch.Program t.Goal} (same : t.ReadBy P) (free : Q.Free) (b : t.Batch)

include same

theorem batch_search : (∃ n, P.search (.batch b) n) ↔
    ∃ n, t.offeredSearch free b.offered b.pos b.extra b.edges b.links b.asks n = true := by
  refine (P.search_theory same _).trans ((batch_iff b).trans ?_)
  rw [t.offered_receiver free b.offered b.pos b.extra b.edges b.links b.asks b.inside]
  constructor
  · rintro ⟨⟨a,offered,k,words,legs,certified,squares⟩,done⟩
    exact ⟨a,offered,k,words,legs,certified,squares,done⟩
  · rintro ⟨a,offered,k,words,legs,certified,squares,done⟩
    exact ⟨⟨a,offered,k,words,legs,certified,squares⟩,done⟩

/-- The program answers a batch after some number of steps exactly when
some offered images make every square commute eventually and all the
questions hold in the limit of the family. -/
theorem batch_compile (certs : Q.Supported) :
    (∃ n, P.search (.batch b) n) ↔
      ∃ a : b.toSupport.Choice, (∀ i, ∃ n, a i ∈ b.offered i n) ∧
        (∀ l ∈ b.links, ∃ k r, t.Commutes a l k r) ∧
        ∀ q ∈ b.asks, t.Meaning free certs a q := by
  rw [batch_search same free b,t.offered_iff free b.offered b.pos b.extra b.edges
    b.links b.asks certs b.inside]
  exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun q => imp_congr_right fun _ => t.meaning_iff free certs a q

omit same in
/-- The same program runs on the higher-order Transform machine, in any
frame, and answers the same batches there. -/
theorem batch_executes (P : RuleSearch.Program t.Goal) (b : t.Batch)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    CallFirings.Live.Answers P.entry X o prior (.batch b) () ↔ ∃ n, P.search (.batch b) n :=
  (P.executes X o prior (.batch b)).symm

end Runs

/-! ### Questions about the stages of the family itself -/

section Own

/-- Every stage is an image of itself. -/
def itself (j : K) : t.Offer (t.input j) :=
  ⟨j,⟨_,TypedDiagram.identity_typed (t.input j)⟩,.stay _ rfl⟩

theorem itself_claim (j : K) (q : (t.input j).program.Claim) : (t.itself j).leg.claim q = q :=
  Subtype.ext (OpenAction.identity_sequent q.val)

theorem itself_meaning (free : Q.Free) (certs : Q.Supported) (j : K)
    (q : (t.input j).program.Claim) :
    t.Meaning free certs (stage := fun _ : Fin 1 => t.input j) (fun _ => t.itself j)
        (.sequent 0 q) ↔
      (InferenceTheory.ambient (t.whole free certs).F).Holds
        (InferenceTheory.inject (t.whole free certs).F (Q.project.obj j) q) :=
  iff_of_eq (congrArg (fun c => (InferenceTheory.ambient (t.whole free certs).F).Holds
    (InferenceTheory.inject (t.whole free certs).F (Q.project.obj j) c)) (t.itself_claim j q))

/-- Statements at one stage. They may hold at any later stage, but all
of them at the same one. -/
def statementsAt (j : K) (extra : List K) (edges : List Nat) (inside : Q.Inside extra.toFinset edges)
    (qs : List (t.input j).program.Claim) : t.Batch where
  size := 1
  stage _ := t.input j
  pos := one_pos
  offered _ _ := [t.itself j]
  links := []
  extra := extra
  edges := edges
  inside := inside
  asks := qs.map (.sequent 0)

theorem statementsAt_compile {P : RuleSearch.Program t.Goal} (same : t.ReadBy P)
    (free : Q.Free) (certs : Q.Supported) (j : K) (extra : List K)
    (edges : List Nat) (inside : Q.Inside extra.toFinset edges)
    (qs : List (t.input j).program.Claim) :
    (∃ n, P.search (.batch (t.statementsAt j extra edges inside qs)) n) ↔
      ∀ q ∈ qs, (InferenceTheory.ambient (t.whole free certs).F).Holds
        (InferenceTheory.inject (t.whole free certs).F (Q.project.obj j) q) := by
  rw [batch_compile same free _ certs]
  constructor
  · rintro ⟨a,offered,_,known⟩ q mem
    obtain rfl : a = fun _ => t.itself j :=
      funext fun i => List.mem_singleton.mp (offered i).choose_spec
    exact (t.itself_meaning free certs j q).mp (known _ (List.mem_map_of_mem mem))
  · intro known
    refine ⟨fun _ => t.itself j,fun _ => ⟨0,List.mem_cons_self⟩,nofun,fun q mem => ?_⟩
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    exact (t.itself_meaning free certs j p).mpr (known p inside)

end Own

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family

/-! ### The questions of a file -/

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

variable {n : Nat} {E : Type} (D : Scheme n E)

/-- The stages of a finite diagram, in the order in which they are written. -/
def stages (i : Nat) : Option D.graph.Index := D.objects[i]?

theorem stages_all (j : D.graph.Index) : ∃ i, D.stages i = some j :=
  List.getElem?_of_mem (List.mem_toFinset.mp (D.member j))

instance : Finite D.graph.Index :=
  .of_surjective D.graph.point fun j => ⟨D.graph.name j,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual

namespace Problem

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
  (p : Problem r lookup q)

/-- The family that a question with finitely many stages is about. -/
abbrev family {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    Positive.Family p.plan.square.shape.index :=
  p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)

/-- One finite program for a question with finitely many stages. -/
def program {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    RuleSearch.Program (p.family ok yes).Goal :=
  (p.family ok yes).rules p.plan.square.shape.stages p.plan.square.shape.stages_all

instance {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    Finite (p.program ok yes).Site :=
  inferInstanceAs (Finite ((p.family ok yes).rules _ _).Site)

/-- What the program is asked. -/
def asked {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    (p.family ok yes).Goal :=
  .batch ((p.family ok yes).statementsAt p.site.val p.plan.square.shape.objects
    p.plan.square.shape.edges p.plan.square.shape.inside (qs.map Subtype.val))

/-- The compiled program answers the questions of the file exactly when
they hold in the limit of the family. -/
theorem program_compile {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    let d := p.plan.square
    let s := p.family ok yes
    let F := (d.shape.index.diagram d.shape.graph.free (d.supported p.diagram.source.cone)
      (s.stages d.shape.graph.free) (s.respects d.shape.graph.free)).F
    (∃ n, (p.program ok yes).search (p.asked ok yes) n) ↔
      ∀ i : Fin qs.length, (InferenceTheory.ambient F).Holds
        (InferenceTheory.inject F (d.shape.index.project.obj p.site.val) (qs.get i).val) := by
  refine ((p.family ok yes).statementsAt_compile ((p.family ok yes).rules_read _ _)
    p.plan.square.shape.graph.free
    (p.plan.square.supported p.diagram.source.cone) _ _ _ _ _).trans ?_
  constructor
  · exact fun all i => all _ (List.mem_map_of_mem (List.get_mem qs i))
  · intro all c mem
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp inside
    exact all i

end Problem

namespace Receiver

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {R : Receiver r lookup}

/-- The stages and required squares, before any questions are assembled. -/
def Sources.support (p : R.Sources) : R.family.Support where
  size := p.size + 1
  stage i := (p.stage i).input
  pos := p.size.succ_pos
  offered i := R.offered p.supply (p.address i) (p.stage i)
  links := p.arrows.map Positive.Arrow.toLink
  extra := p.extra
  edges := p.edges
  inside := p.inside

namespace Problem

variable (p : R.Problem)

/-- The question as one batch for the program of the receiving family. -/
def batch : R.family.Batch where
  toSupport := p.toSources.support
  asks := p.asks

theorem batch_search {P : RuleSearch.Program R.family.Goal} (same : R.family.ReadBy P) :
    (∃ n, P.search (.batch p.batch) n) ↔ ∃ n, p.search n = true :=
  Positive.Family.batch_search same R.free p.batch

end Problem
end Receiver

end Mettapedia.GSLT.FamilyInterpretation

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}

namespace Accepted

variable {file family request : String} {p : Posed r lookup file family request} {c : Component}
  (a : Accepted p c)

/-- The program of the receiving family. It has four rules, also when
the family has infinitely many stages. -/
def program : RuleSearch.Program a.diagram.receiver.family.Goal :=
  a.diagram.receiver.family.fourRules

instance : Finite a.program.Site :=
  inferInstanceAs (Finite a.diagram.receiver.family.fourRules.Site)

/-- The program answers the question of the file after some number of
steps exactly when it holds. -/
theorem program_compile : (∃ n, a.program.search (.batch a.problem.batch) n) ↔ a.Holds :=
  (a.problem.batch_search a.diagram.receiver.family.fourRules_read).trans a.compile

end Accepted

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading

section Audit

open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading

#print axioms Positive.Family.rules_card
#print axioms Positive.Family.rules_read
#print axioms Positive.Family.fourRules_read
#print axioms Positive.Family.closed_iff
#print axioms Positive.Family.batch_iff
#print axioms Positive.Family.batch_compile
#print axioms Positive.Family.batch_executes
#print axioms Positive.Family.statementsAt_compile
#print axioms Problem.program_compile
#print axioms Accepted.program_compile

end Audit
