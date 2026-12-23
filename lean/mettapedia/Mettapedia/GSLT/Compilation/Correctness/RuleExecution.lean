module

public import Mettapedia.GSLT.Compilation.Correctness.LiveEntryExecution
public import Mettapedia.GSLT.Compilation.Correctness.MixedPresented
public import Mettapedia.GSLT.Core.StepsFromJudgments
public import Mettapedia.Computability.CodedDerivations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallQueue

/-!
# Running an open rule theory on higher-order Transform

A port splits a judgment into a question and a possible reply. A site
offers either an assumption of this caller or a single rule instance.
The task makes the ordered calls, retaining the continuation at each
one, and publishes the selected reply only after all of them succeed.

The site relation can be infinite. It mentions only the local rule,
never the derivability of its premises. An effective implementation
also needs a way to enumerate or read those sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleExecution

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Hosting.Premises CallReturn
open CallFirings (Entry)
open _root_.CategoryTheory

variable (S : InferenceTheory.{0}) {Q V : Type} [DecidableEq V]
  (label : Q × V → Option S.Judgment)

/-- Decoding may fail, for example when a dependent reply belongs to
a different input. A site must be formed at the conclusion and at
every premise. An empty premise list still denotes a rule use. -/
def site (hs : List S.Judgment) (x : Q × V) (inputs : Option (List (Q × V))) :=
  ∃ j, label x = some j ∧ match inputs with
    | none => j ∈ hs
    | some ps => ∃ js, List.Forall₂ (fun p y => label p = some y) ps js ∧ S.rule j js

/-- The caller's hypotheses are arguments, shared by every child of
this instance. They need no modification of the stored program. -/
def entries (inputs : Option (List (Q × V))) :
    Entry (List S.Judgment × Q) V (V × Option (List (Q × V))) where
  Param := {data : List S.Judgment × (Q × V) // site S label data.1 data.2 inputs}
  request p := (p.val.1,p.val.2.1)
  name p := (p.val.2.2,inputs)
  body p := require (.yield p.val.2.2) ((inputs.getD []).map fun a =>
    .reply (p.val.1,a.1) a.2)

abbrev program := Entry.calls (entries S label)

variable (Γ : List S.Judgment) (q : Q) (v : V)

private theorem replies (ps : List (Q × V)) (w : V)
    (answers : Answers (List S.Judgment × Q) V) :
    Body.holdsIn (@Empty.elim Prop) answers (withoutFresh (require (.yield w)
      (ps.map fun x => .reply (Γ,x.1) x.2))) v ↔
      (∀ x ∈ ps, answers (Γ,x.1) x.2) ∧ w = v := by
  induction ps with
  | nil => simp [require,withoutFresh,Body.holdsIn]
  | cons x ps ih =>
    simp only [List.map_cons,require,requireOne,withoutFresh,Body.holdsIn,List.forall_mem_cons]
    constructor
    · rintro ⟨y,hy,rest⟩
      split at rest
      · subst y
        obtain ⟨tail,eq⟩ := ih.mp rest
        exact ⟨⟨hy,tail⟩,eq⟩
      · simp [withoutFresh,Body.holdsIn] at rest
    · rintro ⟨⟨yes,tail⟩,eq⟩
      exact ⟨x.2,yes,by simpa using ih.mpr ⟨tail,eq⟩⟩

theorem one (answers : Answers (List S.Judgment × Q) V) :
    (program S label).consequence answers (Γ,q) v ↔
      ∃ slot, site S label Γ (q,v) slot ∧
        ∀ x ∈ slot.getD [], answers (Γ,x.1) x.2 := by
  constructor
  · rintro ⟨_,_,⟨port,⟨⟨hs,u,w⟩,allowed⟩,same,rfl,rfl⟩,ok⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (hs,u) = (Γ,q) from same)
    obtain ⟨done,eq⟩ := (replies S hs v (port.getD []) w answers).mp ok
    subst w
    exact ⟨port,allowed,done⟩
  · rintro ⟨p,hp,all⟩
    refine ⟨_,_,⟨p,⟨(Γ,q,v),hp⟩,rfl,rfl,rfl⟩,?_⟩
    exact (replies S Γ v (p.getD []) v answers).mpr ⟨all,rfl⟩

theorem sound (h : (program S label).leastModel (Γ,q) v) :
    ∃ j, label (q,v) = some j ∧ S.Derives (· ∈ Γ) j := by
  let R : Answers (List S.Judgment × Q) V :=
    fun a y => ∃ j, label (a.2,y) = some j ∧ S.Derives (· ∈ a.1) j
  suffices (program S label).consequence R ≤ R from
    (program S label).leastModel_le this _ _ h
  rintro ⟨hs,u⟩ w accepted
  obtain ⟨slot,⟨j,hj,allowed⟩,kids⟩ := (one S label hs u w R).mp accepted
  refine ⟨j,hj,?_⟩
  cases slot with
  | none => exact .hyp allowed
  | some ps =>
    obtain ⟨js,pairs,r⟩ := allowed
    refine .infer r ?_
    intro x mem
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
    have length := pairs.length_eq
    let i : Fin ps.length := ⟨k,by rw [length]; exact k.isLt⟩
    obtain ⟨y,read,done⟩ := kids _ (List.get_mem ps i)
    exact Option.some.inj (read.symm.trans (pairs.get i.isLt k.isLt)) ▸ done

theorem complete (covers : ∀ j, ∃ x, label x = some j)
    {j : S.Judgment} (decoded : label (q,v) = some j) (h : S.Derives (· ∈ Γ) j) :
    (program S label).leastModel (Γ,q) v := by
  let P := program S label
  have fixpoint (x : Q × V) :
      P.leastModel (Γ,x.1) x.2 ↔ P.consequence P.leastModel (Γ,x.1) x.2 :=
    by rw [P.consequence_leastModel]
  suffices ∀ z, S.Derives (· ∈ Γ) z →
      ∀ x : Q × V, label x = some z → P.leastModel (Γ,x.1) x.2 from
    this _ h (q,v) decoded
  intro z d
  induction d with
  | hyp h =>
    intro x read
    exact (fixpoint x).mpr ((one ..).mpr ⟨none,⟨_,read,h⟩,by simp⟩)
  | @infer z ps use _ ih =>
    intro x read
    choose port right using covers
    have aligned : List.Forall₂ (fun p y => label p = some y) (ps.map port) ps := by
      apply List.forall₂_map_left_iff.mpr
      exact List.forall₂_iff_get.mpr ⟨rfl,fun _ _ _ => right _⟩
    refine (fixpoint x).mpr ((one ..).mpr ⟨some (ps.map port),⟨_,read,ps,aligned,use⟩,?_⟩)
    intro p mem
    obtain ⟨z,inside,rfl⟩ := List.mem_map.mp mem
    exact ih z inside (port z) (right z)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem correct (covers : ∀ j, ∃ x, label x = some j) :
    CallFirings.Live.Answers (entries S label) X a prior (Γ,q) v ↔
      ∃ j, label (q,v) = some j ∧ S.Derives (· ∈ Γ) j := by
  rw [CallFirings.Live.derivable_iff, ← Program.leastModel_iff_derivable]
  exact ⟨sound S label Γ q v,fun ⟨_,dec,ok⟩ => complete S label Γ q v covers dec ok⟩

/-- For a fully instantiated assertion the request already contains
the whole judgment. Success is observed by the return of the call. -/
def proves (hs : List S.Judgment) (x : S.Judgment) :=
  CallFirings.Live.Answers (entries S (fun x : S.Judgment × Unit => some x.1))
    X a prior (hs,x) ()

theorem proves_iff (hs : List S.Judgment) (x : S.Judgment) :
    proves S X a prior hs x ↔ S.Derives (· ∈ hs) x := by
  simpa [proves] using
    correct S (fun z : S.Judgment × Unit => some z.1) hs x () X a prior (fun y => ⟨(y,()),rfl⟩)

theorem closed (x : S.Judgment) :
    proves S X a prior [] x ↔ S.Holds x := by
  simp [proves_iff,InferenceTheory.Holds]

section Maps

theorem generators (T : InferenceTheory.{0}) (f : S.Judgment → T.Judgment) :
    (∃ h : S ⟶ T, h.map = f) ↔
      ∀ x ps, S.rule x ps → T.Derives (· ∈ ps.map f) (f x) := by
  constructor
  · rintro ⟨h,rfl⟩ x ps rule
    exact h.realize rule (fun y mem => .hyp (List.mem_map_of_mem mem))
  · intro run
    exact ⟨InferenceTheory.Translation.ofRules f (fun {x ps} r => run x ps r),rfl⟩

/-- It suffices to realize each local rule as an open computation.
This is also necessary if all programs with assumptions are to carry.
Nothing here prescribes an image for a past execution. -/
theorem translates (T : InferenceTheory.{0}) (f : S.Judgment → T.Judgment) :
    (∃ h : S ⟶ T, h.map = f) ↔
      ∀ x ps, S.rule x ps → proves T X a prior (ps.map f) (f x) := by
  simp only [proves_iff,generators]

theorem carries (T : InferenceTheory.{0}) (f : S.Judgment → T.Judgment) :
    (∃ h : S ⟶ T, h.map = f) ↔
      ∀ Γ x, proves S X a prior Γ x → proves T X a prior (Γ.map f) (f x) := by
  simp only [proves_iff]
  constructor
  · rintro ⟨h,rfl⟩ hs x seen
    exact h.derives (fun y mem => .hyp (List.mem_map_of_mem mem)) seen
  · intro submit
    exact ⟨InferenceTheory.Translation.ofRules f (fun {x ps} r =>
      submit ps x (.infer r (fun _ m => .hyp m))),rfl⟩

end Maps

section Reading

open Mettapedia.Computability

variable {L : Type} [DecidableEq S.Judgment] (read : Rules S.Judgment L)

/-- A missing label cites a caller hypothesis. A declared rule with
no premises has its own label, even when it proves the same fact. -/
def localRules (hs : List S.Judgment) : Rules S.Judgment (Option L)
  | j, none => if j ∈ hs then some [] else none
  | j, some l => read j l

/-- A reader is responsible only for individual rule instances. -/
def Presents := ∀ j ps, S.rule j ps ↔ ∃ ℓ, read j ℓ = some ps

theorem local_iff (p : Presents S read) (hs : List S.Judgment) (j : S.Judgment) :
    Derivable (localRules S read hs) j ↔ S.Derives (· ∈ hs) j := by
  constructor
  · intro h
    induction h with
    | @rule x label ps step _ ih =>
      cases label with
      | none =>
        have mem : x ∈ hs := by
          by_contra absent
          simp [localRules,absent] at step
        exact .hyp mem
      | some ℓ => exact .infer ((p x ps).mpr ⟨ℓ,step⟩) ih
  · intro h
    induction h with
    | hyp mem =>
      exact .rule (label := none) (premises := []) (by simp [localRules,mem]) (by simp)
    | @infer x ps step _ ih =>
      obtain ⟨ℓ,hℓ⟩ := (p x ps).mp step
      exact .rule (label := some ℓ) hℓ ih

/-- The generic enumerator ignores unsuccessful proposals. For a
submitted certificate require every line to have succeeded. -/
def accepts (hs : List S.Judgment) (goal : S.Judgment)
    (lines : List (S.Judgment × Option L)) : Bool :=
  let facts := established (localRules S read hs) lines
  facts == lines.map Prod.fst && facts.contains goal

private theorem trim {C K : Type} [DecidableEq C] (rules : Rules C K)
    (lines : List (C × K)) (seen : List C) :
    ∃ ys : List (C × K), ys.foldl (acceptLine rules) seen = seen ++ ys.map Prod.fst ∧
      ys.foldl (acceptLine rules) seen = lines.foldl (acceptLine rules) seen := by
  induction lines generalizing seen with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons l ls ih =>
    obtain ⟨ys,all,eq⟩ := ih (acceptLine rules seen l)
    have step : acceptLine rules seen l = seen ∨ acceptLine rules seen l = seen ++ [l.1] := by
      unfold acceptLine
      split
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inl rfl
    rcases step with skip|keep
    · rw [skip] at all eq
      exact ⟨ys,all,by rw [List.foldl_cons,skip]; exact eq⟩
    · exact ⟨l::ys,by rw [List.foldl_cons,all,keep]; simp,eq⟩

theorem accepts_iff (p : Presents S read) (hs : List S.Judgment) (goal : S.Judgment) :
    (∃ lines, accepts S read hs goal lines) ↔ S.Derives (· ∈ hs) goal := by
  rw [← local_iff S read p, derivable_iff]
  constructor
  · rintro ⟨lines,valid⟩
    exact ⟨lines,(Bool.and_eq_true _ _).mp valid |>.2⟩
  · rintro ⟨lines,valid⟩
    obtain ⟨ys,all,same⟩ := trim (localRules S read hs) lines []
    refine ⟨ys,?_⟩
    apply (Bool.and_eq_true _ _).mpr
    exact ⟨beq_iff_eq.mpr (by simpa [established] using all),by
      unfold established
      rw [same]
      exact valid⟩

theorem certificate (p : Presents S read) (hs : List S.Judgment) (goal : S.Judgment) :
    (∃ lines, accepts S read hs goal lines) ↔ proves S X a prior hs goal := by
  rw [accepts_iff S read p,proves_iff]

end Reading

section Images

open Mettapedia.Computability

variable {L : Type} (T : InferenceTheory.{0}) [DecidableEq T.Judgment]
  (target : Rules T.Judgment L)

/-- The map test is local even if there are infinitely many instances.
The right side asks for finite evidence for each one separately. -/
theorem images (p : Presents T target) (f : S.Judgment → T.Judgment) :
    (∃ h : S ⟶ T, h.map = f) ↔
      ∀ x ps, S.rule x ps → ∃ lines, accepts T target (ps.map f) (f x) lines := by
  simp only [accepts_iff T target p,generators]

end Images

section Batch

open CallFirings (Configuration Log)
open RuleSyntax.Bindings
open CallFirings.Live (inspect library)

abbrev Job (Q V : Type) := (List S.Judgment × Q) × V
abbrev Report (Q V : Type) := V × Log (List S.Judgment × Q) V (V × Option (List (Q × V)))
abbrev Task (Q V : Type) := Configuration (List S.Judgment × Q) V (V × Option (List (Q × V)))

def start (p : Job S Q V) : Task S Q V :=
  (⟨.call p.1,[]⟩,[])

def finish (r : Report S Q V) : Task S Q V :=
  (⟨.returned r.1,[]⟩,r.2)

def stopped : Task S Q V → Bool
  | (⟨.returned _,[]⟩,_) => true
  | _ => false

/-- All callers share one installed library and one evolving store.
Only the sequence of values is public. Repeated jobs occupy separate slots. -/
def batch (jobs : List (Job S Q V)) :=
  ∃ reports : List (Report S Q V),
    reports.map Prod.fst = jobs.map Prod.snd ∧
    LiveCalls.Reaches X (LiveCalls.Queue.view inspect (stopped S)) a prior
      (library (entries S label)) (jobs.map (start S),[]) ([],(reports.map (finish S)).reverse)

theorem batch_iff (jobs : List (Job S Q V)) :
    batch S label X a prior jobs ↔
      ∀ p ∈ jobs, CallFirings.Live.Answers (entries S label) X a prior p.1 p.2 := by
  simp only [batch,LiveCalls.Queue.run]
  simp only [CallFirings.Live.Answers,CallFirings.Live.Runs,LiveCalls.reaches_iff]
  induction jobs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => ⟨[],rfl,.nil⟩⟩
  | cons p ps ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨_|⟨⟨v,h⟩,rs⟩,eq,seen⟩
      · cases eq
      obtain ⟨rfl,same⟩ := List.cons.inj eq
      obtain ⟨done,later⟩ := List.forall₂_cons.mp seen
      exact ⟨⟨h,done.1⟩,rs,same,later⟩
    · rintro ⟨⟨h,done⟩,rs,same,later⟩
      exact ⟨(p.2,h)::rs,congrArg (p.2 :: ·) same,.cons ⟨done,rfl,rfl⟩ later⟩

end Batch

section Dynamics

open IndexedOperational
open IndexedOperational.OperationalColimits (Test)
open Mettapedia.CategoryTheory (IndDiagram)

universe v w

variable {C : Type v} [Category.{0} C] {D : C ⥤ InferenceTheory.{0}}
    {T : C ⥤ Type} (R : Dynamics D T)

/-- Both kinds of generators are questions to the same stored program. -/
def relation (kind : Questions D T) (z : C) (x y : T.obj z) :=
  ∃ site, proves (D.obj z) X a prior [] (kind.ask z site x y)

theorem relation_iff (kind : Questions D T) (z : C) (x y : T.obj z) :
    relation X a prior kind z x y ↔ kind.supported z x y :=
  exists_congr fun _ => closed ..

def execution (z : C) : GSLT :=
  generated (relation X a prior R.laws z) (relation X a prior R.moves z)

theorem observation (z : C) (t : Test) (x y : T.obj z) :
    t.holds (execution X a prior R z) x y ↔ t.holds (R.systems.obj z).theory x y := by
  have law (k : Questions D T) : relation X a prior k z = k.supported z :=
    funext fun _ => funext fun _ => propext (relation_iff ..)
  unfold execution
  rw [law,law]
  rfl

variable {B : Type w} {F : B → C} {Z : C}

def atStage (r : ∀ i, F i ⟶ Z) : Mixed.Query F D R.systems → Prop
  | .compare _ i j f g => f ≫ r i = g ≫ r j
  | .prove hs x => proves (D.obj Z) X a prior
      (hs.map (Mixed.moveFact (D := D) r)) (Mixed.moveFact r x)
  | .observe t x y => t.holds (execution X a prior R Z)
      (Mixed.moveState r x) (Mixed.moveState r y)

theorem atStage_iff (r : ∀ i, F i ⟶ Z) (q : Mixed.Query F D R.systems) :
    atStage X a prior R r q ↔ Mixed.localAt r q := by
  cases q with
  | compare => exact Iff.rfl
  | prove => exact proves_iff ..
  | observe => exact observation ..

/-- A finite family of questions may use different hypotheses, labels,
and origins. Only the common receiver needs to run their programs. -/
theorem together (A : IndDiagram C) [Fintype B] (s : B → A.I)
    {E : Type*} [Finite E] (qs : E → Mixed.Query (Mixed.origin A s) D R.systems)
    (edges : List (Σ i j : B, s i ⟶ s j)) :
    (∀ e, Mixed.holds A s (qs e)) ↔ ∃ k, ∃ u : ∀ i, s i ⟶ k,
      (∀ h ∈ edges, h.2.2 ≫ u h.2.1 = u h.1) ∧
      ∀ e, atStage X a prior R (fun i => A.F.map (u i)) (qs e) := by
  rw [Mixed.simultaneous A s qs edges]
  simp only [atStage_iff,Mixed.checked]

/-- At a declared change of language every representative acts on the
question before the local program is run. There is no choice of an
image for a previous derivation. -/
theorem carry {A B' : IndDiagram C} [Fintype B] (s : B → A.I) (t : B → B'.I)
    {E : Type*} [Finite E] (qs : E → Mixed.Query (Mixed.origin A s) D R.systems)
    (edges : List (Σ i j : B, t i ⟶ t j)) (f : A.value ⟶ B'.value)
    (leg : ∀ i, A.F.obj (s i) ⟶ B'.F.obj (t i))
    (name : ∀ i, IndDiagram.Represents f (s i) (t i) (leg i))
    (yes : ∀ e, Mixed.holds A s (qs e)) :
    ∃ k, ∃ u : ∀ i, t i ⟶ k,
      (∀ h ∈ edges, h.2.2 ≫ u h.2.1 = u h.1) ∧
      ∀ e, atStage X a prior R (fun i => B'.F.map (u i)) (Mixed.image id leg (qs e)) :=
  (together X a prior R B' t _ edges).mp
    (fun e => Mixed.carries s t id leg f name (qs e) (yes e))

end Dynamics

#print axioms correct
#print axioms translates
#print axioms carries
#print axioms certificate
#print axioms images
#print axioms batch_iff
#print axioms together
#print axioms carry

end Mettapedia.GSLT.Compilation.Correctness.RuleExecution
