module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
public import Mettapedia.GSLT.Compilation.Correctness.ScopedDiagrams

/-!
# Recognizing finite supports in presented filtered diagrams

Finite cones are certified on the declared edges. A path has finite
support, even when the generating quiver is infinite. These observations
give an exact criterion for filteredness of a presented category.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Control.ListedStageRoutes

universe u v w

variable {J : Type u} [SmallCategory J] [DecidableEq J] (P : Presentation J)

/-- A finite family of generator indices with all endpoints included.
An object with no selected incident edges can also be requested. -/
def Inside (S : Finset J) (E : List Nat) : Prop :=
  ∀ n ∈ E, ∃ d, P.arrows n = some d ∧ d.source ∈ S ∧ d.target ∈ S

/-- A common stage, a representative word at each chosen object, and an
equality certificate at each requested edge. -/
def ConeOn (S : Finset J) (E : List Nat) : Prop :=
  ∃ (k : J) (w : J → List Nat),
    (∀ i ∈ S, ∃ f : i ⟶ k, P.read i (w i) = some ⟨k, f⟩) ∧
    ∀ n ∈ E, ∀ d, P.arrows n = some d →
      ∃ rank, P.tryRank d.source (n :: w d.target) rank = some (w d.source)

def Supported : Prop := ∀ S E, P.Inside S E → P.ConeOn S E

theorem finite_support (free : P.Free) [IsFiltered (Quotient P.relation)] :
    P.Supported := by
  classical
  intro S E good
  let Q := P.project
  let vertices := S.image Q.obj
  have inside {i} (h : i ∈ S) : Q.obj i ∈ vertices := Finset.mem_image_of_mem _ h
  choose edge hit ends using good
  let entry (n : {n // n ∈ E}) :=
    (⟨_,_,inside (ends n.1 n.2).1,inside (ends n.1 n.2).2,Q.map (edge n.1 n.2).arrow⟩ :
      Σ' (i j : Quotient P.relation) (_ : i ∈ vertices) (_ : j ∈ vertices), i ⟶ j)
  let edges := E.attach.map entry
  obtain ⟨⟨k⟩,r,hr⟩ := IsFiltered.sup_exists vertices edges.toFinset
  have word (i) (hi : i ∈ S) :
      ∃ w, ∃ f : i ⟶ k, P.read i w = some ⟨k,f⟩ ∧ Q.map f = r (inside hi) := by
    obtain ⟨f,h⟩ := Q.map_surjective (X := i) (Y := k) (r (inside hi))
    obtain ⟨w,hw⟩ := generated_reads (free.generated f)
    exact ⟨w,f,hw,h⟩
  choose! words hwords using word
  refine ⟨k,words,fun i hi => ?_,?_⟩
  · obtain ⟨f,h,_⟩ := hwords i hi
    exact ⟨f,h⟩
  intro n hn d hd
  have de : d = edge n hn := Option.some.inj (hd.symm.trans (hit n hn))
  subst d
  obtain ⟨f,hf,ef⟩ := hwords _ (ends n hn).1
  obtain ⟨g,hg,eg⟩ := hwords _ (ends n hn).2
  have comm : Q.map (edge n hn).arrow ≫ r (inside (ends n hn).2) = r (inside (ends n hn).1) := by
    refine hr (inside (ends n hn).1) (inside (ends n hn).2) ?_
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨n,hn⟩,List.mem_attach _ _,rfl⟩)
  have he : P.read (edge n hn).source [n] =
      some ⟨(edge n hn).target, (edge n hn).arrow⟩ := by
    simp [read,readRoute,hit n hn]
  apply (P.found_iff free (readRoute_append he hg) hf).mpr
  change Q.map _ = Q.map _
  rw [Q.map_comp, ef, eg, comm]


private theorem split {n : Nat} {xs : List Nat} {i j : J} {f : i ⟶ j}
    (h : P.read i (n :: xs) = some ⟨j,f⟩) :
    ∃ k, ∃ p : i ⟶ k, ∃ q : k ⟶ j, P.arrows n = some ⟨i,k,p⟩ ∧
      P.read k xs = some ⟨j,q⟩ ∧ f = p ≫ q := by
  cases hd : P.arrows n with
  | none => simp [read,readRoute,hd] at h
  | some d =>
    obtain ⟨a,k,p⟩ := d
    by_cases start : i = a
    · subst a
      cases tail : P.read k xs with
      | none => simp [read,readRoute,hd,show readRoute P.arrows k xs = none from tail] at h
      | some route =>
        obtain ⟨m,q⟩ := route
        have next : (⟨m,p ≫ q⟩ : Σ l, i ⟶ l) = ⟨j,f⟩ := by
          change readRoute _ _ _ = _ at tail
          exact Option.some.inj (by simpa [read,readRoute,hd,tail] using h)
        cases next
        exact ⟨k,p,q,rfl,tail,rfl⟩
    · simp [read,readRoute,hd,start] at h

private theorem contained {xs : List Nat} {i j : J} {f : i ⟶ j}
    (h : P.read i xs = some ⟨j,f⟩) :
    ∃ S : Finset J, i ∈ S ∧ j ∈ S ∧ P.Inside S xs := by
  induction xs generalizing i with
  | nil => exact ⟨{i,j},by simp,by simp,by simp [Inside]⟩
  | cons n xs ih =>
    obtain ⟨k,p,q,d,t,_⟩ := P.split h
    obtain ⟨S,hk,hj,edges⟩ := ih t
    refine ⟨insert i S, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hj, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,d,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hk⟩
    · obtain ⟨a,ha,u,v⟩ := edges m hm
      exact ⟨a,ha,Finset.mem_insert_of_mem u,Finset.mem_insert_of_mem v⟩

private theorem commute {S : Finset J} {E : List Nat} {k : J} {w : J → List Nat}
    (good : P.Inside S E)
    (legs : ∀ i ∈ S, ∃ f : i ⟶ k, P.read i (w i) = some ⟨k, f⟩)
    (certs : ∀ n ∈ E, ∀ d, P.arrows n = some d →
      ∃ rank, P.tryRank d.source (n :: w d.target) rank = some (w d.source))
    {i j : J} {xs : List Nat} {f : i ⟶ j} {r : i ⟶ k} {s : j ⟶ k}
    (xsIn : ∀ n ∈ xs, n ∈ E)
    (h : P.read i xs = some ⟨j,f⟩)
    (hi : P.read i (w i) = some ⟨k,r⟩) (hj : P.read j (w j) = some ⟨k,s⟩) :
    P.project.map (f ≫ s) = P.project.map r := by
  induction xs generalizing i with
  | nil =>
    cases (Option.some.inj (show some (⟨i,𝟙 i⟩ : Σ j,i ⟶ j) = some ⟨j,f⟩ from h))
    cases (Option.some.inj (hj.symm.trans hi))
    simp
  | cons n xs ih =>
    obtain ⟨a,p,q,d,t,rfl⟩ := P.split h
    have mem := xsIn n List.mem_cons_self
    obtain ⟨edge,de,_,ha⟩ := good n mem
    have deq := Option.some.inj (de.symm.trans d)
    subst edge
    obtain ⟨m,hm⟩ := legs a ha
    obtain ⟨rank,cert⟩ := certs n mem _ d
    have he : P.read i [n] = some ⟨a,p⟩ := by simp [read,readRoute,d]
    obtain ⟨edits,_,applied⟩ := Option.bind_eq_some_iff.mp cert
    obtain ⟨r',hr',eq⟩ := P.sound (readRoute_append he hm) applied
    cases (Option.some.inj (hi.symm.trans hr'))
    have tail := ih (fun z hz => xsIn _ (List.mem_cons_of_mem _ hz)) t hm
    rw [Category.assoc,P.project.map_comp,tail,← P.project.map_comp]
    exact eq

theorem filtered (free : P.Free) (supported : P.Supported) :
    IsFiltered (Quotient P.relation) where
  nonempty := by
    obtain ⟨k,_⟩ := supported ∅ [] (by simp [Inside])
    exact ⟨P.project.obj k⟩
  cocone_objs := by
    rintro ⟨i⟩ ⟨j⟩
    obtain ⟨k,w,legs,_⟩ := supported {i,j} [] (by simp [Inside])
    obtain ⟨p,_⟩ := legs i (by simp)
    obtain ⟨q,_⟩ := legs j (by simp)
    exact ⟨P.project.obj k, P.project.map p, P.project.map q, trivial⟩
  cocone_maps := by
    rintro ⟨i⟩ ⟨j⟩ f g
    obtain ⟨a,rfl⟩ := P.project.map_surjective (X := i) (Y := j) f
    obtain ⟨b,rfl⟩ := P.project.map_surjective (X := i) (Y := j) g
    obtain ⟨x,hx⟩ := generated_reads (free.generated a)
    obtain ⟨y,hy⟩ := generated_reads (free.generated b)
    obtain ⟨S,hi,hj,hs⟩ := P.contained hx
    obtain ⟨T,_,_,ht⟩ := P.contained hy
    have good : P.Inside (S ∪ T) (x ++ y) := by
      intro n hn
      rcases List.mem_append.mp hn with h | h
      · obtain ⟨d,a,u,v⟩ := hs n h
        exact ⟨d,a,Finset.mem_union_left _ u, Finset.mem_union_left _ v⟩
      · obtain ⟨d,a,u,v⟩ := ht n h
        exact ⟨d,a,Finset.mem_union_right _ u, Finset.mem_union_right _ v⟩
    obtain ⟨k,w,legs,certs⟩ := supported _ _ good
    obtain ⟨r,hr⟩ := legs i (Finset.mem_union_left _ hi)
    obtain ⟨s,hk⟩ := legs j (Finset.mem_union_left _ hj)
    refine ⟨P.project.obj k,P.project.map s,?_⟩
    rw [← P.project.map_comp,← P.project.map_comp]
    exact (P.commute good legs certs (fun _ m => List.mem_append_left _ m) hx hr hk).trans
      (P.commute good legs certs (fun _ m => List.mem_append_right _ m) hy hr hk).symm

theorem filtered_iff (free : P.Free) : IsFiltered (Quotient P.relation) ↔ P.Supported :=
  ⟨fun _ => P.finite_support free, P.filtered free⟩


/-- List the images of the same generator occurrences in the presented
category. Two different occurrences can now denote the same arrow. -/
def projected (n : Nat) : Option (StageArrow (Quotient P.relation)) :=
  (P.arrows n).map fun e =>
    ⟨P.project.obj e.source, P.project.obj e.target, P.project.map e.arrow⟩

theorem generated_in_quotient (free : P.Free) {i j : Quotient P.relation} (f : i ⟶ j) :
    (listed P.projected).multiplicativeClosure f := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  obtain ⟨p,rfl⟩ := P.project.map_surjective (X := i) (Y := j) f
  have named {a b : J} {g : a ⟶ b} (h : listed P.arrows g) : listed P.projected (P.project.map g) := by
    obtain ⟨n,hn⟩ := h
    exact ⟨n, by simp only [projected, hn, Option.map_some]⟩
  induction free.generated p with
  | of q h => exact .of _ (named h)
  | id => rw [P.project.map_id]; exact .id _
  | comp_of q r _ hr ih =>
    rw [P.project.map_comp]
    exact .comp_of _ _ ih (named hr)


/-- The selected words witness the actual legs. Every square of the
finite support has an equality proof in the presented category. -/
def Certified (S : Finset J) (E : List Nat) (k : J) (words : J → List Nat)
    (r : ∀ i ∈ S, i ⟶ k) : Prop :=
  (∀ i hi, P.read i (words i) = some ⟨k, r i hi⟩) ∧
  ∀ n ∈ E, ∀ e, P.arrows n = some e →
    ∃ rank, P.tryRank e.source (n :: words e.target) rank = some (words e.source)

/-- Align independently supplied witnesses with all equations required
on a chosen support. Repeated vertices in the input may initially use
different legs from the same origin. They use a single word afterwards. -/
theorem align (free : P.Free) (certs : P.Supported)
    {S : Finset J} {E : List Nat} (good : P.Inside S E)
    {V : Type v} [Finite V] (origin : V → J) (inside : ∀ v, origin v ∈ S)
    {q : Quotient P.relation} (legs : ∀ v, P.project.obj (origin v) ⟶ q) :
    ∃ k w r, ∃ t : q ⟶ P.project.obj k, P.Certified S E k w r ∧
      ∀ v, legs v ≫ t = P.project.map (r (origin v) (inside v)) := by
  classical
  let _ : IsFiltered (Quotient P.relation) := P.filtered free certs
  let _ := Fintype.ofFinite V
  obtain ⟨j,word,reads,squares⟩ := certs S E good
  choose ar path using reads
  obtain ⟨⟨k⟩,t,u,commute⟩ := ListedRepresentatives.align
    (fun v => P.project.obj (origin v)) legs
    (fun v => P.project.map (ar _ (inside v)))
  obtain ⟨a,rfl⟩ := P.project.map_surjective (X := j) (Y := k) u
  obtain ⟨post,tail⟩ := generated_reads (free.generated a)
  refine ⟨k,fun i => word i ++ post,fun i hi => ar i hi ≫ a,t,
    ⟨fun i hi => readRoute_append (path i hi) tail,?_⟩,?_⟩
  · intro n hn e he
    obtain ⟨d,hd,hi,hj⟩ := good n hn
    obtain rfl := Option.some.inj (he.symm.trans hd)
    have edge : P.read e.source [n] = some ⟨e.target,e.arrow⟩ := by
      simp [read,readRoute,he]
    have old := (P.found_iff free (readRoute_append edge (path _ hj)) (path _ hi)).mp
      (squares n hn e he)
    exact (P.found_iff free
      (readRoute_append (readRoute_append edge (path _ hj)) tail)
      (readRoute_append (path _ hi) tail)).mpr (by rw [P.project.map_comp,old,P.project.map_comp])
  · intro v
    rw [P.project.map_comp]
    exact commute v


section Descent

open Mettapedia.CategoryTheory (IndDiagram)

variable {C : Type v} [Category.{u} C]

/-- Every declared parallel pair is respected on the given interpretation. -/
def Respects (F : J ⥤ C) : Prop :=
  ∀ (i j : J) (f g : i ⟶ j), P.relation f g → F.map f = F.map g

noncomputable def diagram (free : P.Free) (certs : P.Supported)
    (F : J ⥤ C) (h : P.Respects F) : IndDiagram C where
  I := Quotient P.relation
  filtered := P.filtered free certs
  F := _root_.CategoryTheory.Quotient.lift P.relation F h

theorem respects_iff {D : Type w} [Category.{u} D] (F : J ⥤ C) (G : C ⥤ D)
    (faithful : G.Faithful) :
    P.Respects (F ⋙ G) ↔ P.Respects F := by
  constructor
  · intro h i j f g r
    exact G.map_injective (h i j f g r)
  · intro h i j f g r
    exact congrArg G.map (h i j f g r)

end Descent

section Compilation

open IndCompilation

variable {I : Type} [SmallCategory I] [DecidableEq I] (R : Presentation I)

/-- Exactly the same declared pairs are valid after compiling the stages. -/
theorem respects_compile (F : I ⥤ Stage) :
    R.Respects (F ⋙ compile) ↔ R.Respects F :=
  R.respects_iff F compile compileFullyFaithful.faithful

/-- At every represented address of the presented diagram, a derivable
judgment is witnessed by a finite word and a trace of compiled calls,
with the same sites and ordered replies as a source derivation. -/
theorem finite_trace (free : R.Free) (certs : R.Supported) (F : I ⥤ Stage) (h : R.Respects F)
    (i : I) (x : (F.obj i).Request × (F.obj i).Value) :
    Derivable (R.diagram free certs F h) (R.project.obj i) x ↔
      ∃ (j : I) (f : i ⟶ j) (word : List Nat), R.read i word = some ⟨j,f⟩ ∧
        Witness (F.obj j) ((F.map f).map x) := by
  refine Iff.trans (derivable_iff_witness (R.diagram free certs F h) (R.project.obj i) x) ?_
  constructor
  · rintro ⟨⟨j⟩,g,hg⟩
    obtain ⟨f,rfl⟩ := R.project.map_surjective (X := i) (Y := j) g
    obtain ⟨word,hw⟩ := generated_reads (free.generated f)
    exact ⟨j,f,word,hw,hg⟩
  · rintro ⟨j,f,_,_,proof⟩
    exact ⟨R.project.obj j,R.project.map f,proof⟩

end Compilation


section Observations

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open IndexedOperational.OperationalColimits (Test theory inject simultaneous)
open ScopedMaps.Forward (Language Evidence system atStage evidence_iff)

variable {I : Type} [SmallCategory I] [DecidableEq I] (R : Presentation I)


/-- Simultaneous evidence at the level of operational theories.
The vertex type and the carrier of a term may both vary. -/
theorem network (free : R.Free) (certs : R.Supported)
    (D : Quotient R.relation ⥤ IndexedOperational.OperationalTheory.{0})
    {S : Finset I} {gens : List Nat} (good : R.Inside S gens)
    {V : Type v} {E : Type w} [Finite V] [Finite E]
    (origin : V → I) (inside : ∀ a, origin a ∈ S)
    (terms : ∀ a, (D.obj (R.project.obj (origin a))).theory.Term)
    (src dst : E → V) (query : E → Test) :
    let _ := R.filtered free certs
    (∀ e, (query e).holds (theory D)
      (inject D _ (terms (src e))) (inject D _ (terms (dst e)))) ↔
    ∃ k words r, R.Certified S gens k words r ∧ ∀ e,
      (query e).holds (D.obj (R.project.obj k)).theory
        ((D.map (R.project.map (r _ (inside (src e))))).mapTerm (terms (src e)))
        ((D.map (R.project.map (r _ (inside (dst e))))).mapTerm (terms (dst e))) := by
  intro filtered
  let stage : V → Quotient R.relation := fun a => R.project.obj (origin a)
  refine (simultaneous D stage terms src dst query).trans ?_
  constructor
  · rintro ⟨j,legs,answers⟩
    let u : ∀ a, stage a ⟶ j := fun a => legs _ (Set.mem_range_self a)
    obtain ⟨k,words,r,t,checked,commute⟩ := R.align free certs good origin inside u
    refine ⟨k,words,r,checked,fun e => ?_⟩
    have later := (query e).carry (D.map t) (answers e)
    have compare (v : V) :
        (D.map t).mapTerm ((D.map (u v)).mapTerm (terms v)) =
          (D.map (R.project.map (r _ (inside v)))).mapTerm (terms v) := by
      change (D.map (u v) ≫ D.map t).mapTerm _ = _
      rw [← D.map_comp,commute v]
    exact Eq.mp (congrArg₂ ((query e).holds (D.obj (R.project.obj k)).theory)
      (compare (src e)) (compare (dst e))) later
  · rintro ⟨k,w,r,_,answers⟩
    have inside' (a : Quotient R.relation) (m : a ∈ Set.range stage) : a.as ∈ S := by
      obtain ⟨v,rfl⟩ := m
      exact inside v
    exact ⟨R.project.obj k, fun a m => R.project.map (r a.as (inside' a m)), answers⟩


/-- A finite network of primitive steps, paths, conversions and equalities
is true precisely when the chosen observations have scoped evidence at
one stage, using words that also certify the requested generator squares.

The words need not be shortest. Their proof of commutation uses declared
path equations, independently of whether distinct arrows act alike. -/
theorem finite_evidence (free : R.Free) (certs : R.Supported)
    (F : I ⥤ Language) (h : R.Respects F)
    {S : Finset I} {gens : List Nat} (good : R.Inside S gens)
    {V : Type v} {E : Type w} [Finite V] [Finite E]
    (origin : V → I) (inside : ∀ a, origin a ∈ S)
    (terms : V → Pattern) (src dst : E → V) (query : E → Test) :
    let X := R.diagram free certs F h
    (∀ e, (query e).holds (theory (system X))
      (atStage X (R.project.obj (origin (src e))) (terms (src e)))
      (atStage X (R.project.obj (origin (dst e))) (terms (dst e)))) ↔
    ∃ k words r, R.Certified S gens k words r ∧ Nonempty (∀ e,
      Evidence (F.obj k)
        ((F.map (r _ (inside (src e)))).hom.mapTerm (terms (src e)))
        ((F.map (r _ (inside (dst e)))).hom.mapTerm (terms (dst e))) (query e)) := by
  intro X
  refine Iff.trans (R.network free certs (system X) good origin inside terms src dst query) ?_
  refine exists_congr fun k => exists_congr fun w => exists_congr fun r => and_congr_right (fun _ => ?_)
  exact ⟨fun all => ⟨fun e => Classical.choice ((evidence_iff _ _ _ _).mp (all e))⟩,
    fun ⟨proof⟩ e => (evidence_iff _ _ _ _).mpr ⟨proof e⟩⟩

end Observations

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation
