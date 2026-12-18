module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyMapReplayRoutes
public import Mettapedia.CategoryTheory.IndLaxRelActions
public import Mettapedia.GSLT.Compilation.Correctness.FairExecution
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
public import Mettapedia.CategoryTheory.IndExtensionColimits
public import Mettapedia.GSLT.Compilation.Correctness.EffectivePaths
public import Mettapedia.GSLT.Control.ResumableSearch.Cursor

/-!
# Transporting checked records through a filtered family of languages

A record fixes a typed question, a starting term, a recursive proof,
the two conversion representatives, and the result. Each application
in that proof also has a chosen reading. Two offers for a declaration
can give the same ordinal, formation and body.

The transport has two uses. A caller that wants every reading can
use the relation. A caller observing the ordered instructions can
use its quotient. For this observer there is a functor on the actual
ind-category of equation-preserving family maps. The construction
commutes with filtered colimits and is unique with its stage comparison.

For checked records the local comparison uses just the finite data.
A cofinal enumeration of receiving routes gives a positive search
when the ambient free-variable assignments have finite support.
The proof of completeness uses the actual forward enumeration,
replay and firing tables of the declaration reader.

The resumable enumeration takes a single checked source proof and
lists its full receiving records. It can start at any representative
and observes every possible receiving class of the ind-morphism.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open ContextualReduction (Judgment)
open ResolvedCollections (Visit)
open Conversion (Record Observed)

/-! ## The action on all receiving readings -/

namespace Checked

open Mettapedia.GSLT.LanguageDef (mapPattern_id)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Rules PresentationMap)

/-- A record obtained from the proof reader. The decoded uses are kept
with their evidence. They are uniquely determined by the recorded offers. -/
@[ext] structure Reading (A : Stage) where
  ask : Judgment
  input : Pattern
  record : Record A
  uses : List A.family.Use
  read : uses.map Visit.offer = record.data
  accepted : Observed A ask input record

variable {A B C : Stage} {f : A ⟶ B} {g : B ⟶ C}
  {x : Reading A} {y : Reading B} {z : Reading C}

/-- Replay the supplied record at its own judgment. Decoding the offers
recovers each occurrence in order, even under a quantified premise. -/
def read (A : Stage) (ask : Judgment) (s : Pattern) (r : Record A) (level : ℕ) :
    Option (Reading A) :=
  if ok : (Conversion.replay A ask s r).run level then
    match found : decode A r with
    | none => none
    | some uses => some ⟨ask,s,r,uses,(decode_iff ..).mp found,
        (Conversion.replay A ask s r).sound level ok⟩
  else none

theorem read_at (d : Reading A) (n : ℕ) :
    read A d.ask d.input d.record n = some d ↔
      (Conversion.replay A d.ask d.input d.record).run n := by
  unfold read
  split
  · rename_i ok
    refine ⟨fun _ => ok,fun _ => ?_⟩
    have same := (decode_iff ..).mpr d.read
    split <;> rename_i eq
    · rw [same] at eq
      contradiction
    · cases Option.some.inj (same.symm.trans eq)
      rfl
  · simp [*]

theorem read_iff (A : Stage) (j : Judgment) (s : Pattern) (r : Record A) :
    Observed A j s r ↔ ∃ (d : Reading A) (k : ℕ), ∀ n ≥ k, read A j s r n = some d := by
  constructor
  · intro yes
    obtain ⟨tr,h⟩ := yes.2.2.2.2
    let d : Reading A := ⟨j,s,r,_,h,yes⟩
    obtain ⟨k,all⟩ := (Conversion.replay A j s r).complete yes
    exact ⟨d,k,fun n le => (read_at d n).mpr (all n le)⟩
  · rintro ⟨_,k,ready⟩
    have found := ready k le_rfl
    unfold read at found
    split at found
    · exact (Conversion.replay A j s r).sound k (by assumption)
    · contradiction

#print axioms read_iff

def Related (f : A ⟶ B) (x : Reading A) (y : Reading B) :=
  y.ask = question f.syntaxMap.symbols x.ask ∧ y.input = f.syntaxMap.term x.input ∧
  Image f.syntaxMap x.ask x.input x.record y.record

/-- The selected word of a supported map gives one actual record. -/
def push (safe : Conversion.supported f) (x : Reading A) : Reading B where
  ask := question f.syntaxMap.symbols x.ask
  input := f.syntaxMap.term x.input
  record := send f.syntaxMap x.record (f.select x.uses)
  uses := f.select x.uses
  read := rfl
  accepted := Conversion.observed safe x.accepted x.read (f.legal _)

theorem pushed (safe : Conversion.supported f) (x : Reading A) :
    Related f x (push safe x) :=
  ⟨rfl,rfl,x.accepted,(Conversion.supported_iff _).mp safe x.accepted.2.2.1,
    (Conversion.supported_iff _).mp safe x.accepted.2.2.2.1,_,_,x.read,f.legal _,rfl⟩

theorem push_id (safe : Conversion.supported (𝟙 A)) (x : Reading A) : push safe x = x := by
  apply Reading.ext
  · exact question_id _
  · exact mapPattern_id _
  · change send (A := A) (B := A) (PresentationMap.id A.provider A.family.signature) x.record x.uses = _
    simp only [send,PresentationMap.id,PresentationMap.term,mapPattern_id,Rules.identity,x.read]
  · rfl

theorem push_comp (a : Conversion.supported f) (b : Conversion.supported g)
    (both : Conversion.supported (f ≫ g)) (x : Reading A) :
    push both x = push b (push a x) := by
  apply Reading.ext
  · exact question_comp _ _ _
  · exact f.syntaxMap.term_comp g.syntaxMap _
  · exact (send_comp f.syntaxMap g.syntaxMap x.record (f.select x.uses)
      (g.select (f.select x.uses))).symm
  · rfl

theorem Related.next (first : Related f x y) :
    Related g y z ↔ Related (f ≫ g) x z := by
  obtain ⟨ask,input,image⟩ := first
  change _ ↔ z.ask = question (f.syntaxMap.symbols.comp g.syntaxMap.symbols) x.ask ∧
    z.input = (f.syntaxMap.comp g.syntaxMap).term x.input ∧
    Image (f.syntaxMap.comp g.syntaxMap) x.ask x.input x.record z.record
  rw [question_comp,f.syntaxMap.term_comp,← image.next_iff]
  unfold Related
  rw [ask,input]

def relation : LaxRelFunctor.{0} Stage where
  obj := Reading
  rel := Related
  rel_id A x := by
    have safe : Conversion.supported (𝟙 A) := Conversion.supported.id_mem A
    have h := pushed safe x
    rw [push_id] at h
    exact h
  rel_comp := by
    intro _ _ _ a b _ _ _ h k
    exact (Related.next (g := b) h).mp k

theorem carries (h : Related f x y) :
    relation.Cocartesian f x y :=
  fun _ _ => h.next.mpr

/-- The witness and typed instruction at each visit are public. Two
readings can give that instruction different offers. -/
def Reading.view (d : Reading A) :=
  (d.ask,d.input,d.record.before,d.record.proof,d.record.after,d.record.target,A.family.word d.uses)

theorem identity_iff (d e : Reading A) :
    Related (𝟙 A) d e ↔ d.view = e.view := by
  have own : Related (𝟙 A) d d := relation.rel_id A d
  constructor
  · intro h
    obtain ⟨before,proof,after,last,xs,ys,read,seen,words⟩ := agreement own.2.2 h.2.2
    have left := Option.some.inj (read.symm.trans ((decode_iff ..).mpr d.read))
    have right := Option.some.inj (seen.symm.trans ((decode_iff ..).mpr e.read))
    subst xs ys
    exact Prod.ext (own.1.trans h.1.symm) (Prod.ext (own.2.1.trans h.2.1.symm)
      (Prod.ext before (Prod.ext proof (Prod.ext after (Prod.ext last words)))))
  · intro same
    simp only [Reading.view,Prod.mk.injEq] at same
    obtain ⟨ask,input,before,proof,after,last,words⟩ := same
    refine ⟨ask.symm.trans own.1,input.symm.trans own.2.1,d.accepted,
      own.2.2.before,own.2.2.after,d.uses,e.uses,d.read,?_,?_⟩
    · exact (matches_iff ..).mpr (words.symm.trans ((matches_iff ..).mp (self A.family A.provider d.uses)))
    · change send (A := A) (B := A) (PresentationMap.id A.provider A.family.signature) d.record e.uses = _
      simp only [send,PresentationMap.id,PresentationMap.term,mapPattern_id,Rules.identity,
        e.read,before,proof,after,last]

#print axioms identity_iff

#print axioms relation
#print axioms push_comp
#print axioms carries

open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Act Along)

variable {X Y Z : IndDiagram Stage}
abbrev Routes (X : IndDiagram Stage) := relation.Presentation X

/-! ## Comparing checked records without searching for another proof -/

open LanguageDef.WellSorted (FreeTypeContext)
open OpenTypingSearch (Test)

local instance : DecidableEq ReferenceStep.Witness := ReferenceStep.witnessEq

/-- All other lookups return none. A larger finite list works as well. -/
def Supported (names : List String) (env : FreeTypeContext) :=
  ∀ s, s ∉ names → env s = none

theorem Supported.map {names : List String} {env : FreeTypeContext} (ok : Supported names env)
    (u : LanguageDef.LanguageDefSymbolMap) : Supported names (env.map u) := by
  intro t outside
  simp [FreeTypeContext.map,ok t outside]

private theorem equal_free (names : List String) (s t : FreeTypeContext)
    (left : Supported names s) (right : Supported names t) :
    (names.all (fun n => decide (s n = t n))) = true ↔ s = t := by
  rw [List.all_eq_true]
  constructor
  · intro h
    funext n
    by_cases inside : n ∈ names
    · exact of_decide_eq_true (h n inside)
    · exact (left n inside).trans (right n inside).symm
  · rintro rfl
    simp

def agrees (names : List String) (p q : Judgment) :=
  (names.all fun name => decide (p.free name = q.free name)) &&
    decide ((p.ambient,p.input,p.output) = (q.ambient,q.input,q.output))

private theorem agrees_iff {names : List String} {p q : Judgment}
    (left : Supported names p.free) (right : Supported names q.free) :
    agrees names p q = true ↔ p = q := by
  cases p
  cases q
  rw [agrees,Bool.and_eq_true_iff,equal_free names _ _ left right,decide_eq_true_eq]
  simp

/-- At fixed checked readings no new inference is needed. The input,
substitution witness and both conversion representatives are compared
as written. Each visit uses its own instruction image. -/
def compare (names : List String) (a : A ⟶ B) (d : Reading A) (v : Reading B) :=
  let m := a.syntaxMap
  agrees names v.ask (question m.symbols d.ask) &&
    decide ((v.input,v.record.before,v.record.proof,v.record.after,v.record.target,
        B.family.word v.uses) =
      (m.term d.input,m.term d.record.before,m.rules.carry d.record.proof,m.term d.record.after,
        m.term d.record.target,(A.family.word d.uses).map (image m)))

theorem compare_iff {names : List String} {d : Reading A} {v : Reading B}
    (left : Supported names d.ask.free) (right : Supported names v.ask.free) (a : A ⟶ B) :
    compare names a d v = true ↔ Related a d v := by
  have scope : Supported names (question a.syntaxMap.symbols d.ask).free := left.map _
  simp only [compare,Bool.and_eq_true_iff,agrees_iff right scope,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨ask,input,before,proof,after,last,uses⟩
    refine ⟨ask,input,d.accepted,?_,?_,d.uses,v.uses,d.read,(matches_iff ..).mpr uses,?_⟩
    · rw [← input,← before]
      exact v.accepted.2.2.1
    · rw [← after,← last]
      exact v.accepted.2.2.2.1
    · simp only [send,← before,← proof,← after,← last,v.read]
  · rintro ⟨ask,input,seen⟩
    obtain ⟨xs,ys,read,matched,out⟩ := seen.choices
    obtain rfl := A.family.decoded.mp (read.trans d.read.symm)
    have actual : ys.map Visit.offer = v.record.data := congrArg ResolvedSteps.Record.data out
    obtain rfl := B.family.decoded.mp (actual.trans v.read.symm)
    exact ⟨ask,input,congrArg ResolvedSteps.Record.before out.symm,
      congrArg ResolvedSteps.Record.proof out.symm,congrArg ResolvedSteps.Record.after out.symm,
      congrArg ResolvedSteps.Record.target out.symm,(matches_iff ..).mp matched⟩

#print axioms compare_iff

/-- The selected word only fixes how a given diagram identifies records.
Every other compatible word is available across a language map. -/
def routes (X : IndDiagram Conversion.Language) : Routes (Conversion.plain X) where
  step u := push (X.F.map u).property
  step_id i x := by
    change push (X.F.map (𝟙 i)).property x = x
    rw [X.F.map_id]
    exact push_id _ _
  step_comp u v x := by
    change push (X.F.map (u ≫ v)).property x =
      push (X.F.map v).property (push (X.F.map u).property x)
    rw [X.F.map_comp]
    exact push_comp _ _ _ _
  rel_step u x := pushed (X.F.map u).property x

variable (P : Routes X) (Q : Routes Y) (S : Routes Z)

theorem cocartesian : P.Cocartesian :=
  fun u x => carries (P.rel_step u x)

/-- A particular intermediate record is enough. All final records
attainable directly can be obtained from it, even when the middle
diagram has further stages or the legs identify operations. -/
theorem next_record {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    {p : P.Evidence} {q : Q.Evidence} (first : Act P Q f p q) (r : S.Evidence) :
    Act Q S g q r ↔ Act P S (f ≫ g) p r := by
  obtain ⟨i,j,a,x,y,rep,rfl,rfl,rel⟩ := first
  obtain ⟨k,b,leg⟩ := IndDiagram.exists_rep g j
  rw [Q.act_iff S (cocartesian Q) leg,P.act_iff S (cocartesian P) (rep.comp leg)]
  unfold Along
  refine exists_congr fun l => exists_congr fun u => exists_congr fun z =>
    and_congr_left fun _ => ?_
  rw [Category.assoc]
  exact Related.next (g := b ≫ Z.F.map u) (z := z) rel

theorem composite_iff (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value)
    (p : P.Evidence) (r : S.Evidence) :
    (∃ q, Act P Q f p q ∧ Act Q S g q r) ↔
      (∃ q, Act P Q f p q) ∧ Act P S (f ≫ g) p r :=
  ⟨fun ⟨q,a,b⟩ => ⟨⟨q,a⟩,(next_record P Q S a r).mp b⟩,
    fun ⟨⟨q,a⟩,b⟩ => ⟨q,a,(next_record P Q S a r).mpr b⟩⟩

#print axioms next_record
#print axioms composite_iff

/-- Two records can have distinct receipts for the same list of
instructions. Keeping all choices under an identity translation is an
equivalence relation, even after growth. -/
def interchangeable : Setoid P.Evidence where
  r := Act P P (𝟙 X.value)
  iseqv := by
    refine ⟨P.act_id_self,?_,?_⟩
    · intro p q eq
      apply (next_record P P P eq p).mpr
      rw [Category.id_comp]
      exact P.act_id_self p
    · intro p q r a b
      have h := (next_record P P P a r).mp b
      rwa [Category.id_comp] at h

abbrev Class := Quotient (interchangeable P)

/-- Every result of a fixed transport belongs to one class, and
every representative of this class is an attainable result. -/
theorem fibre {f : X.value ⟶ Y.value} {p : P.Evidence} {q : Q.Evidence}
    (seen : Act P Q f p q) (r : Q.Evidence) :
    Act P Q f p r ↔ Quotient.mk (interchangeable Q) q = Quotient.mk (interchangeable Q) r := by
  rw [Quotient.eq]
  have h := next_record P Q Q (g := 𝟙 Y.value) seen r
  rw [Category.comp_id] at h
  exact h.symm

theorem independent {f : X.value ⟶ Y.value} {p p' : P.Evidence}
    (eq : (interchangeable P).r p p') (r : Q.Evidence) :
    Act P Q f p' r ↔ Act P Q f p r := by
  have h := next_record P P Q (g := f) eq r
  rwa [Category.id_comp] at h

/-- Equality at the chosen observation is exactly eventual agreement
of the visible data along two actual routes. It cannot be inferred
from the two endpoint values or the numbers of proofs alone. -/
theorem equal_iff {i j : X.I} (x : Reading (X.F.obj i)) (y : Reading (X.F.obj j)) :
    Quotient.mk (interchangeable P) (P.ι i x) = Quotient.mk (interchangeable P) (P.ι j y) ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k),
        Reading.view (P.step a x) = Reading.view (P.step b y) := by
  rw [Quotient.eq]
  change Act P P (𝟙 _) (P.ι i x) (P.ι j y) ↔ _
  refine (P.act_id_iff (cocartesian P) i x (P.ι j y)).trans ?_
  constructor
  · rintro ⟨l,u,z,h,eq⟩
    obtain ⟨k,v,b,same⟩ := (P.ι_eq_iff z y).mp eq
    refine ⟨k,u ≫ v,b,(identity_iff ..).mp ?_⟩
    apply (Related.next (P.rel_step (u ≫ v) x)).mpr
    rw [Category.comp_id,X.F.map_comp,← same]
    exact relation.rel_comp _ _ h (P.rel_step v z)
  · rintro ⟨k,a,b,same⟩
    refine ⟨k,a,P.step b y,?_,P.ι_step b y⟩
    have second := (identity_iff ..).mpr same
    have first : Related (X.F.map a) x (P.step a x) := P.rel_step a x
    have both := first.next.mp second
    rw [Category.comp_id] at both
    exact both

#print axioms equal_iff

/-- A receiving record is produced by transporting the written
source record, found by forward search and replayed on the compiled
rule and equation tables at the same level. -/
def Returns (a : A ⟶ B) (d : Reading A) (v : Reading B) (n : ℕ) :=
  v.ask = question a.syntaxMap.symbols d.ask ∧ v.input = a.syntaxMap.term d.input ∧
  v.record ∈ run a.syntaxMap d.ask d.input d.record n ∧
  v.record ∈ Conversion.answers B v.ask v.input n ∧
  (Conversion.replay B v.ask v.input v.record).run n ∧
  Conversion.Executed B v.ask v.input v.record
    (ResolvedEquations.level B.family.source.literals B.family.reading n)

theorem returns_iff (a : A ⟶ B) (d : Reading A) (v : Reading B) :
    Related a d v ↔ ∃ k, ∀ n ≥ k, Returns a d v n := by
  constructor
  · rintro ⟨eq,term,yes⟩
    obtain ⟨k,found⟩ := yes.executes
    refine ⟨k,fun n le => ⟨eq,term,?_⟩⟩
    rw [eq,term]
    exact found n le
  · rintro ⟨k,h⟩
    obtain ⟨ask,input,seen,_⟩ := h k le_rfl
    exact ⟨ask,input,sound seen⟩

/-- Given any representative of the ind-morphism, one can compare a
specific receiving record from a different stage. The two legs into
the common stage need not be unique or injective. -/
theorem arrives_iff {m : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (leg : Represents m i j a)
    (d : Reading (X.F.obj i)) (v : Reading (Y.F.obj k)) :
    Act P Q m (P.ι i d) (Q.ι k v) ↔
      ∃ (l : Y.I) (u : j ⟶ l) (w : k ⟶ l) (bound : ℕ),
        ∀ n ≥ bound, Returns (a ≫ Y.F.map u) d (Q.step w v) n := by
  refine (P.act_iff Q (cocartesian P) leg d (Q.ι k v)).trans ?_
  constructor
  · rintro ⟨l,u,z,h,here⟩
    obtain ⟨t,g,w,same⟩ := (Q.ι_eq_iff z v).mp here
    refine ⟨t,u ≫ g,w,(returns_iff ..).mp ?_⟩
    rw [Y.F.map_comp,← Category.assoc,← same]
    exact relation.rel_comp _ _ h (Q.rel_step g z)
  · rintro ⟨l,u,w,h⟩
    exact ⟨l,u,Q.step w v,(returns_iff ..).mpr h,Q.ι_step w v⟩

/-- A different instruction word cannot be substituted in a successful
replay at the same stage, even when both result terms are identical. -/
theorem changed_word {a : A ⟶ B} {d : Reading A} {v r : Reading B}
    (seen : Related a d v) (changed : B.family.word v.uses ≠ B.family.word r.uses)
    (n : ℕ) : ¬ Returns a d r n := by
  rintro ⟨ask,input,hit,_⟩
  have other : Related a d r := ⟨ask,input,sound hit⟩
  have same : Related (𝟙 B) v r := (Related.next seen).mpr (by rwa [Category.comp_id])
  have eq := (identity_iff ..).mp same
  simp only [Reading.view,Prod.mk.injEq] at eq
  exact changed eq.2.2.2.2.2.2

#print axioms arrives_iff
#print axioms changed_word

open Control.FilteredEvaluationSearch (Probe Cofinal)
open Control.ListedStageRoutes (StageArrow routeProbes_cofinal_of_generates)

section Search
variable {m : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {d : Reading (X.F.obj i)} {v : Reading (Y.F.obj k)}
    (names : List String) (left : Supported names d.ask.free) (right : Supported names v.ask.free)

def probe (a : X.F.obj i ⟶ Y.F.obj j) (p : Probe j k) :
    Test (Related (a ≫ Y.F.map p.first) d (Q.step p.second v)) := by
  have scope : Supported names (Reading.ask (Q.step p.second v)).free := by
    have rel : Related (Y.F.map p.second) v (Q.step p.second v) := Q.rel_step p.second v
    rw [rel.1]
    exact right.map _
  have ok := compare_iff left scope (a ≫ Y.F.map p.first)
  exact ⟨fun _ => compare names (a ≫ Y.F.map p.first) d (Q.step p.second v),fun _ h => ok.mp h,
    fun yes => ⟨0,fun _ _ => ok.mpr yes⟩⟩

/-- Dovetail the receiving routes. A successful comparison realizes
the full record on both sides. The check compares a pair of existing
records and never enumerates unrelated derivations or decides equality
of colimit elements. -/
def search (leg : Represents m i j a) {ps : ℕ → Option (Probe j k)} (covers : Cofinal ps) :
    Test (Act P Q m (P.ι i d) (Q.ι k v)) :=
  (FairExecution.visit ps (probe Q names left right a)).via (by
    constructor
    · rintro ⟨_,p,_,rel⟩
      exact (arrives_iff P Q leg d v).mpr ⟨p.stage,p.first,p.second,(returns_iff ..).mp rel⟩
    · intro seen
      obtain ⟨l,u,w,ready⟩ := (arrives_iff P Q leg d v).mp seen
      have atStage := (returns_iff ..).mpr ready
      obtain ⟨n,p,h,f,hu,hw⟩ := covers ⟨l,u,w⟩
      refine ⟨n,p,h,?_⟩
      change u ≫ f = p.first at hu
      change w ≫ f = p.second at hw
      rw [← hu,← hw,Y.F.map_comp,← Category.assoc]
      erw [Q.step_comp w f v]
      exact relation.rel_comp _ _ atStage (Q.rel_step f _))

/-- The arrow listing can be redundant. Only a representative of
the requested morphism at the supplied source stage is needed. -/
def generated (leg : Represents m i j a) [DecidableEq Y.I]
    {arrows : ℕ → Option (StageArrow Y.I)}
    (generates : ∀ {i j : Y.I} (f : i ⟶ j),
      (Control.ListedStageRoutes.listed arrows).multiplicativeClosure f) :=
  search P Q names left right leg (routeProbes_cofinal_of_generates generates j k)

#print axioms search
#print axioms generated
end Search

/-- All the specified transports have *one* representing leg and one
common lower bound for successful search, in both directions. Each
pair retains its own source and destination receipt. -/
theorem simultaneous (f : X.value ⟶ Y.value) (pairs : List (P.Evidence × Q.Evidence)) :
    (∀ pair ∈ pairs, Act P Q f pair.1 pair.2) ↔
      ∃ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j) (k : ℕ), Represents f i j a ∧
        ∀ pair ∈ pairs, ∃ (d : Reading (X.F.obj i)) (v : Reading (Y.F.obj j)),
          P.ι i d = pair.1 ∧ Q.ι j v = pair.2 ∧ ∀ n ≥ k, Returns a d v n := by
  constructor
  · intro h
    obtain ⟨i,j,a,rep,all⟩ := P.finite_support Q (cocartesian P) f pairs h
    have gather (ps : List (P.Evidence × Q.Evidence)) (sub : ps ⊆ pairs) :
        ∃ k, ∀ pair ∈ ps, ∃ (d : Reading (X.F.obj i)) (v : Reading (Y.F.obj j)),
          P.ι i d = pair.1 ∧ Q.ι j v = pair.2 ∧ ∀ n ≥ k, Returns a d v n := by
      induction ps with
      | nil => exact ⟨0,by simp⟩
      | cons p ps ih =>
        obtain ⟨d,v,sourceEq,targetEq,rel⟩ := all p (sub List.mem_cons_self)
        obtain ⟨k,hits⟩ := (returns_iff ..).mp rel
        obtain ⟨m,rest⟩ := ih (fun {_} h => sub (List.mem_cons_of_mem _ h))
        refine ⟨max k m,fun q mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | inside
        · exact ⟨d,v,sourceEq,targetEq,fun n le => hits n ((le_max_left ..).trans le)⟩
        · obtain ⟨u,w,h₁,h₂,ready⟩ := rest _ inside
          exact ⟨u,w,h₁,h₂,fun n le => ready n ((le_max_right ..).trans le)⟩
    obtain ⟨k,hits⟩ := gather pairs (fun {_} h => h)
    exact ⟨i,j,a,k,rep,hits⟩
  · rintro ⟨i,j,a,k,rep,hits⟩ p hp
    obtain ⟨d,v,sourceEq,targetEq,all⟩ := hits p hp
    exact ⟨i,j,a,d,v,rep,sourceEq,targetEq,(returns_iff ..).mpr ⟨k,all⟩⟩

#print axioms simultaneous

noncomputable section

open Conversion (Language)
open Mettapedia.CategoryTheory.IndDiagram (mapHom mapHom_comp mapHom_id)
open _root_.CategoryTheory.Limits

variable {D E F : IndDiagram Language}

abbrev images (f : D.value ⟶ E.value) :=
  Act (routes D) (routes E) (mapHom (wideSubcategoryInclusion Conversion.supported) f)

theorem total (f : D.value ⟶ E.value) (p : (routes D).Evidence) :
    ∃ q, images f p q := by
  obtain ⟨i,x,rfl⟩ := (routes D).exists_ι p
  obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
  exact ⟨(routes E).ι j (push a.property x),i,j,a.hom,x,_,rep.map _,rfl,rfl,pushed a.property x⟩

/-- On maps carrying the source equations the intermediate record
always exists, with no global condition on receiving proof uniqueness. -/
theorem compose (f : D.value ⟶ E.value) (g : E.value ⟶ F.value)
    (p : (routes D).Evidence) (r : (routes F).Evidence) :
    images (f ≫ g) p r ↔ ∃ q, images f p q ∧ images g q r := by
  unfold images
  rw [mapHom_comp,composite_iff,and_iff_right (total f p)]

def carry (f : D.value ⟶ E.value) : Class (routes D) → Class (routes E) :=
  Quotient.lift (fun p => Quotient.mk _ (total f p).choose) (by
    intro x y same
    have left := (total f x).choose_spec
    exact (fibre _ _ left _).mp ((independent _ _ same _).mp (total f y).choose_spec))

theorem carry_iff (f : D.value ⟶ E.value) (p : (routes D).Evidence) (q : (routes E).Evidence) :
    carry f (Quotient.mk _ p) = Quotient.mk _ q ↔ images f p q :=
  (fibre _ _ (total f p).choose_spec q).symm

theorem carry_id (D : IndDiagram Language) : carry (𝟙 D.value) = id := by
  funext x
  induction x using Quotient.inductionOn with
  | _ p =>
    apply (carry_iff _ _ p).mpr
    unfold images
    rw [mapHom_id]
    exact (routes D).act_id_self p

theorem carry_comp (f : D.value ⟶ E.value) (g : E.value ⟶ F.value) :
    carry (f ≫ g) = carry g ∘ carry f := by
  funext x
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨q,h⟩ := total f p
    obtain ⟨r,k⟩ := total g q
    rw [Function.comp_apply,(carry_iff f p q).mpr h,(carry_iff g q r).mpr k,carry_iff,compose]
    exact ⟨q,h,k⟩

/-- The selected word exhibits how to compute the map on classes.
Any related word from the actual receiving search gives the same class. -/
theorem at_leg {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {a : D.F.obj i ⟶ E.F.obj j} (leg : Represents f i j a)
    {d : Reading (D.F.obj i).obj} {v : Reading (E.F.obj j).obj}
    (seen : Related a.hom d v) :
    carry f (Quotient.mk _ ((routes D).ι i d)) =
      Quotient.mk _ ((routes E).ι j v) :=
  (carry_iff ..).mpr ⟨i,j,a.hom,d,v,leg.map _,rfl,rfl,seen⟩

theorem computed {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {a : D.F.obj i ⟶ E.F.obj j} (leg : Represents f i j a) (d : Reading (D.F.obj i).obj) :
    ∃ (v : Reading (E.F.obj j).obj) (k : ℕ),
      carry f (Quotient.mk _ ((routes D).ι i d)) = Quotient.mk _ ((routes E).ι j v) ∧
        ∀ n ≥ k, Returns a.hom d v n := by
  have seen := pushed a.property d
  obtain ⟨k,all⟩ := (returns_iff ..).mp seen
  exact ⟨_,k,at_leg leg seen,all⟩

/-! ## The universal property at the instruction observation -/

abbrev Words (A : Stage) := Quotient (Setoid.ker (Reading.view (A := A)))

theorem push_respects (safe : Conversion.supported f) (d v : Reading A)
    (same : d.view = v.view) : (push safe d).view = (push safe v).view := by
  have sent := (Related.next ((identity_iff ..).mpr same)).mp (pushed safe v)
  rw [Category.id_comp] at sent
  apply (identity_iff ..).mp
  apply (Related.next (pushed safe d)).mpr
  rwa [Category.comp_id]

def words : Language ⥤ Type where
  obj A := Words A.obj
  map a := TypeCat.ofHom (Quotient.map (push a.property) (push_respects a.property))
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro w
    induction w using Quotient.inductionOn with
    | _ d => exact congrArg (Quotient.mk _) (push_id _ d)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro w
    induction w using Quotient.inductionOn with
    | _ d => exact congrArg (Quotient.mk _) (push_comp f.property g.property _ d)

def includeAt (D : IndDiagram Language) (i : D.I) :
    Words (D.F.obj i).obj → Class (routes D) :=
  Quotient.lift (fun x => Quotient.mk _ ((routes D).ι i x)) (by
    intro x y h
    apply (equal_iff ..).mpr
    refine ⟨i,𝟙 _,𝟙 _,?_⟩
    erw [(routes D).step_id i x,(routes D).step_id i y]
    exact h)

def cone (D : IndDiagram Language) : Cocone (D.F ⋙ words) where
  pt := Class (routes D)
  ι :=
    { app i := TypeCat.ofHom (includeAt D i)
      naturality := by
        intro i j u
        apply ConcreteCategory.hom_ext
        intro w
        induction w using Quotient.inductionOn with
        | _ d => exact congrArg (Quotient.mk _) ((routes D).ι_step u d) }

/-- Forming classes commutes with the filtered colimit. The forward
direction uses finite support. The converse needs eventual equality
of the instruction words on common representatives. -/
def realization : IndDiagram.Realization words := fun D =>
  ⟨cone D, Types.FilteredColimit.isColimitOf (D.F ⋙ words) (cone D) (by
    intro w
    induction w using Quotient.inductionOn with
    | _ p =>
      obtain ⟨i,x,rfl⟩ := (routes D).exists_ι p
      exact ⟨i,Quotient.mk _ x,rfl⟩) (by
    intro i j a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro same
        obtain ⟨k,u,v,eq⟩ := (equal_iff (routes D) (i := i) (j := j) x y).mp same
        exact ⟨k,u,v,Quotient.sound (s := Setoid.ker Reading.view) eq⟩)⟩

abbrev records : Ind Language ⥤ Type := IndDiagram.extend words realization

def display (D : IndDiagram Language) : records.obj D.value ≅ Class (routes D) :=
  IndDiagram.extendIso words realization D

theorem descended (f : D.value ⟶ E.value) :
    IndDiagram.descend words (realization D) (realization E) f = TypeCat.ofHom (carry f) := by
  apply ConcreteCategory.hom_ext
  intro w
  induction w using Quotient.inductionOn with
  | _ p =>
    obtain ⟨i,x,rfl⟩ := (routes D).exists_ι p
    obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
    have left := ConcreteCategory.congr_hom
      (IndDiagram.ι_descend words (realization D) (realization E) rep) (Quotient.mk _ x)
    exact left.trans (at_leg rep (pushed a.property x)).symm

theorem natural (f : D.value ⟶ E.value) :
    records.map f ≫ (display E).hom = (display D).hom ≫ TypeCat.ofHom (carry f) := by
  rw [← descended]
  exact IndDiagram.extendIso_naturality words realization f

def original : words ≅ Ind.yoneda ⋙ records :=
  IndDiagram.yonedaExtend words realization

theorem unique {G : Ind Language ⥤ Type} [PreservesFilteredColimitsOfSize.{0,0} G]
    (e : words ≅ Ind.yoneda ⋙ G) :
    ∃! α : records ≅ G, original.hom ≫ Functor.whiskerLeft Ind.yoneda α.hom = e.hom :=
  IndDiagram.unique_extension words realization e

#print axioms realization
#print axioms descended
#print axioms unique

theorem cofinal {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.I) [p.Final] (j : J) (x : Reading (D.F.obj (p.obj j)).obj) :
    carry (D.reindexIso p).hom (Quotient.mk _ ((routes (D.reindex p)).ι j x)) =
      Quotient.mk _ ((routes D).ι (p.obj j) x) :=
  at_leg (D.reindex_rep p j) (relation.rel_id _ x)

#print axioms computed
#print axioms records
#print axioms natural
#print axioms cofinal

end
#print axioms compose
#print axioms carry_id
#print axioms carry_comp
#print axioms fibre

end Checked

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay

/-! ## Enumerating all images of a supplied record -/

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay.Checked

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Act)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Conversion (Record)
open Mettapedia.GSLT.Control.ResumableSearch (Cursor Schedule batchOf)

namespace Enumeration

variable {X Y : IndDiagram Stage} {i : X.I} {j : Y.I}

local instance : DecidableEq Witness := witnessEq

deriving instance DecidableEq for TypedOccurrenceReader.Annotations
deriving instance DecidableEq for ResolvedCollections.Offer
deriving instance DecidableEq for ResolvedSteps.Record

/-- The two indices name the round of the route listing and the
occurrence in that round. No equality on arrows or stage objects is
needed. The record compares every constructor choice and sort offer. -/
abbrev Index {J : Type} [SmallCategory J] {j : J} (list : ℕ → List (EffectivePaths.Visit j)) :=
  Σ n, Fin (list n).length

def visit {J : Type} [SmallCategory J] {j : J} (list : ℕ → List (EffectivePaths.Visit j))
    (p : Index list) := (list p.1).get p.2

abbrev Output (Y : IndDiagram Stage) {j : Y.I} (list : ℕ → List (EffectivePaths.Visit j)) :=
  Σ p : Index list, Record (Y.F.obj (visit list p).stage)

variable {A : Stage} (a : A ⟶ Y.F.obj j) (d : Reading A) (list : ℕ → List (EffectivePaths.Visit j))

def through (p : Index list) := a ≫ Y.F.map (visit list p).route

def Valid (o : Output Y list) :=
  Image (through a list o.1).syntaxMap d.ask d.input d.record o.2

/-- Each rank returns the actual records, retaining equal endpoints
with different choices and repeated routes with different ranks. -/
def offer (rank work : ℕ) : List (Output Y list) :=
  (List.finRange (list rank).length).flatMap fun pos =>
    let p : Index list := ⟨rank,pos⟩
    (run (through a list p).syntaxMap d.ask d.input d.record work).map
      (fun r => ⟨p,r⟩)

theorem at_rank (p : Index list) (r : Record (Y.F.obj (visit list p).stage))
    (n : ℕ) (hit : r ∈ run (through a list p).syntaxMap d.ask d.input d.record n) :
    (⟨p,r⟩ : Output Y list) ∈ offer a d list p.1 n :=
  List.mem_flatMap.mpr ⟨p.2,List.mem_finRange _,List.mem_map.mpr ⟨_,hit,rfl⟩⟩

def menu : Control.ResumableSearch.Presentation ℕ (Output Y list) (Valid a d list) where
  offer := offer a d list
  sound := by
    intro rank level o h
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp here
    exact MapReplay.sound hit
  complete := by
    rintro ⟨p,r⟩ yes
    obtain ⟨n,h⟩ := run_iff.mpr yes
    exact ⟨_,n,at_rank a d list p r n h⟩

abbrev State := Cursor (batchOf (menu a d list) (Schedule.diagonal some))

def start : State a d list := Cursor.start

theorem eventual (c : State a d list) (o : Output Y list) :
    (∃ n, o ∈ (c.resume n).published) ↔ Valid a d list o :=
  ⟨fun ⟨_,h⟩ => (menu a d list).published_valid _ _ h,fun yes =>
    (menu a d list).eventually (Schedule.diagonal_covers (fun k => ⟨k,rfl⟩)) c yes⟩

theorem offered_iff (o : Output Y list) :
    Valid a d list o ↔ ∃ z : Reading (Y.F.obj (visit list o.1).stage),
      Related (through a list o.1) d z ∧ z.record = o.2 := by
  constructor
  · intro yes
    obtain ⟨tr,h⟩ := (show Image _ _ _ _ _ from yes).received.2.2.2.2
    exact ⟨⟨_,_,_,_,h,Image.received yes⟩,⟨rfl,rfl,yes⟩,rfl⟩
  · rintro ⟨z,⟨_,_,good⟩,eq⟩
    rw [eq] at good
    exact good

#print axioms eventual
#print axioms offered_iff

variable (P : Routes X) (Q : Routes Y)
  {m : X.value ⟶ Y.value} {a : X.F.obj i ⟶ Y.F.obj j} (d : Reading (X.F.obj i))

/-- The arrow used to reach a record is explicit. Its semantic class
can have other representatives, including ones from different stages. -/
def Displays (o : Output Y list) (q : Q.Evidence) :=
  ∃ v : Reading (Y.F.obj (visit list o.1).stage),
    v.ask = question (through a list o.1).syntaxMap.symbols d.ask ∧
    v.input = (through a list o.1).syntaxMap.term d.input ∧ v.record = o.2 ∧
      Q.ι (visit list o.1).stage v = q

/-- After any pause, the records at the listed routes represent exactly
the possible images of the specified proof under this ind-morphism.
One later visit for each cospan suffices for completeness on classes. -/
theorem images_iff (leg : Represents m i j a) (covers : EffectivePaths.Covers list)
    (c : State a d list) (q : Q.Evidence) :
    Act P Q m (P.ι i d) q ↔
      ∃ k, ∃ o ∈ (c.resume k).published, Displays (a := a) list Q d o q := by
  refine (P.act_iff Q (cocartesian P) leg d q).trans ?_
  constructor
  · rintro ⟨l,u,z,ok,rfl⟩
    obtain ⟨n,t,member,w,h⟩ := covers l u
    obtain ⟨pos,eq⟩ := List.mem_iff_get.mp member
    let p : Index list := ⟨n,pos⟩
    have reach : ∃ w : l ⟶ (visit list p).stage, u ≫ w = (visit list p).route := by
      change ∃ w : l ⟶ ((list n).get pos).stage, u ≫ w = ((list n).get pos).route
      rw [eq]
      exact ⟨w,h⟩
    obtain ⟨w',hw⟩ := reach
    have final : Related (through a list p) d (Q.step w' z) := by
      rw [through,← hw,Y.F.map_comp,← Category.assoc]
      exact relation.rel_comp _ _ ok (Q.rel_step w' _)
    let o : Output Y list := ⟨p,(Reading.record (Q.step w' z))⟩
    obtain ⟨k,seen⟩ := (eventual a d list c o).mpr final.2.2
    exact ⟨k,o,seen,Q.step w' z,final.1,final.2.1,rfl,Q.ι_step w' z⟩
  · rintro ⟨k,o,here,y,ask,input,eq,atClass⟩
    have hit := (eventual a d list c o).mp ⟨k,here⟩
    unfold Valid at hit
    rw [← eq] at hit
    exact ⟨_,(visit list o.1).route,y,⟨ask,input,hit⟩,atClass⟩

#print axioms images_iff

open Control.ListedStageRoutes (StageArrow routeProbes routeProbes_cofinal_of_generates)

section Generated
variable [DecidableEq Y.I] (arrows : ℕ → Option (StageArrow Y.I))

/-- Enumerate receiving routes from generators. The same stage can
occur with several routes or several presentations of one route. -/
def visits (j : Y.I) (n : ℕ) : List (EffectivePaths.Visit j) :=
  (routeProbes arrows j j n).toList.map fun p => ⟨p.stage,p.first⟩

theorem generated_iff (leg : Represents m i j a)
    (generates : ∀ {s t : Y.I} (f : s ⟶ t),
      (Control.ListedStageRoutes.listed arrows).multiplicativeClosure f)
    (c : State a d (visits arrows j)) (q : Q.Evidence) :
    Act P Q m (P.ι i d) q ↔
      ∃ k, ∃ o ∈ (c.resume k).published, Displays (a := a) (visits arrows j) Q d o q :=
  images_iff (visits arrows j) P Q d leg
    (EffectivePaths.covers_of_common (EffectivePaths.common_of_cofinal
      (routeProbes_cofinal_of_generates generates j j))) c q

#print axioms generated_iff

end Generated

/-- A published answer names its own common receiving stage and
eventually appears there in forward search and verification as well.
Search effort is not a field of the transported proof. -/
theorem executes (c : State a d list) (o : Output Y list) (yes : o ∈ c.published) :
    ∃ v : Reading (Y.F.obj (visit list o.1).stage), v.record = o.2 ∧
      ∃ k, ∀ n ≥ k, Returns (through a list o.1) d v n := by
  obtain ⟨v,h,record⟩ := (offered_iff a d list o).mp
    ((menu a d list).published_valid _ c yes)
  exact ⟨v,record,(returns_iff ..).mp h⟩

/-- The cursor implements the actual map on the quotient for supported
families, while retaining every returned record before that quotient. -/
theorem carry_iff_published {D E : IndDiagram Conversion.Language} {f : D.value ⟶ E.value}
    {s : D.I} {t : E.I} {a : D.F.obj s ⟶ E.F.obj t} (leg : Represents f s t a)
    (d : Reading (D.F.obj s).obj) (list : ℕ → List (EffectivePaths.Visit t))
    (covers : EffectivePaths.Covers list)
    (c : State (Y := Conversion.plain E) (j := t) a.hom d list) (q : (routes E).Evidence) :
    carry f (Quotient.mk _ ((routes D).ι s d)) = Quotient.mk _ q ↔
      ∃ k, ∃ o ∈ (c.resume k).published, Displays (X := Conversion.plain D) (i := s)
        (Y := Conversion.plain E) (j := t) (a := a.hom) list (routes E) d o q :=
  (carry_iff ..).trans (images_iff (X := Conversion.plain D) (i := s)
    (Y := Conversion.plain E) (j := t) (a := a.hom) list (routes D) (routes E) d
      (leg.map _) covers c q)

#print axioms executes
#print axioms carry_iff_published

end Enumeration
end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay.Checked
