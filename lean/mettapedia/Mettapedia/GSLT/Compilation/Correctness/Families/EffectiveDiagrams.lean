module

public import Mettapedia.GSLT.Compilation.Correctness.Families.OfferedQuestions

/-!
# Diagrams with one written arrow for each index

A listing assigns an arrow to each natural number, or fails there. An
arrow takes part in the diagram when its interpretation passes all checks
at some formation rank. Its number records the index and the first such
rank, so the same index never gives two generators. The vertices are the
written stages and the ends of the accepted arrows.

Whether every finite part has a cone depends on the listing. For a finite
listing one cone over everything decides it. A listing that leads from
every vertex to the next one always has these cones.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph

open _root_.CategoryTheory
open Control.ListedStageRoutes

variable {V E : Type} [DecidableEq V] (G : NamedGraph V E)

/-- Keep the named edges in their original positions when imposing
equations on their composites. -/
def withEquations (laws : Nat → Option (Equation G.Index)) : Presentation G.Index :=
  {G.presentation with equations := laws}

theorem free_withEquations (laws : Nat → Option (Equation G.Index)) :
    (G.withEquations laws).Free := ⟨G.free.generated,G.free.unique⟩

/-- One cone over all vertices and generators serves every finite part. -/
theorem supported_of_visit (laws : Nat → Option (Equation G.Index)) {objects : List V} (all : ∀ v, v ∈ objects) {edges : List Nat}
    (every : ∀ n g, G.generators n = some g → n ∈ edges) {rank : Nat}
    {ne : objects.map G.point ≠ []}
    (ok : ((G.withEquations laws).visit (objects.map G.point) ne edges rank).isSome) :
    (G.withEquations laws).Supported := by
  obtain ⟨⟨k,u⟩,found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,path,align⟩ := (G.withEquations laws).visit_sound found
  have member (i : G.Index) : i ∈ (objects.map G.point).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨G.name i,all _,rfl⟩)
  intro S L inScope
  refine ⟨k,_,fun i _ => ⟨u i (member i),path i _⟩,?_⟩
  intro i hi d here
  obtain ⟨g,hg⟩ := G.generator_exists here
  exact align i (every i g hg) d here

section Successors

variable (name : Nat → V) (number : Nat → Nat) (label : Nat → E)
  (given : ∀ i, G.generators (number i) = some ⟨name i,name (i+1),label i⟩)

/-- The numbers of the arrows that lead from one vertex to a later one. -/
def onward (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => number i :: onward (i+1) k

include given in
theorem onward_read (i n : Nat) : ∃ f : G.point (name i) ⟶ G.point (name (i+n)),
    G.presentation.read (G.point (name i)) (onward number i n) =
      some ⟨G.point (name (i+n)),f⟩ := by
  induction n generalizing i with
  | zero => exact ⟨𝟙 _,rfl⟩
  | succ n ih =>
    rw [show i + (n+1) = i+1+n by omega]
    obtain ⟨g,tail⟩ := ih (i+1)
    have first : G.presentation.read (G.point (name i)) [number i] =
        some ⟨G.point (name (i+1)),(Paths.of _).map
          (show G.Link ⟨name i⟩ ⟨name (i+1)⟩ from ⟨number i,label i,given i⟩)⟩ := by
      simp [Presentation.read,readRoute,G.at_generator (given i)]
      exact ⟨rfl,rfl⟩
    exact ⟨_,readRoute_append first tail⟩

include given in
/-- A graph in which each vertex has one arrow to the next has a cone for
every finite part, namely its largest vertex. -/
theorem supported_of_successors (apart : Function.Injective name)
    (cover : ∀ v, ∃ i, v = name i)
    (only : ∀ n g, G.generators n = some g → ∃ i, n = number i) :
    G.presentation.Supported := by
  choose at' here using cover
  have back (i : Nat) : at' (name i) = i := (apart (here (name i))).symm
  intro S E inside
  let k := S.sup fun i => at' (G.name i)
  refine ⟨G.point (name k),fun i => onward number (at' (G.name i)) (k - at' (G.name i)),?_,?_⟩
  · intro i mem
    have le : at' (G.name i) ≤ k := Finset.le_sup (f := fun i => at' (G.name i)) mem
    have read := G.onward_read name number label given (at' (G.name i)) (k - at' (G.name i))
    rw [Nat.add_sub_of_le le,← here (G.name i)] at read
    exact read
  · intro n mem d named
    obtain ⟨g,known⟩ := G.generator_exists named
    obtain ⟨i,rfl⟩ := only n g known
    obtain ⟨d',found,_,last⟩ := inside _ mem
    cases Option.some.inj (found.symm.trans named)
    cases Option.some.inj ((G.at_generator (given i)).symm.trans found)
    have bound : i+1 ≤ k := by
      have := Finset.le_sup (f := fun i => at' (G.name i)) last
      rwa [show G.name (G.point (name (i+1))) = name (i+1) from rfl,back] at this
    change ∃ rank, G.presentation.tryRank (G.point (name i))
      (number i :: onward number (at' (name (i+1))) (k - at' (name (i+1)))) rank =
        some (onward number (at' (name i)) (k - at' (name i)))
    rw [back,back,show k-i = k-(i+1)+1 by omega,onward]
    exact ⟨Encodable.encode ([] : List Edit),by
      simp [Presentation.tryRank,Presentation.applyEdits]⟩

end Successors

#print axioms supported_of_visit
#print axioms supported_of_successors

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages OpenInterpretation)
open LbnfDecode (Decode)
open Mettapedia.GSLT.FamilyInterpretation.Positive (GraphFamily)

/-- An address with its language. -/
structure Place (language : Vertex → Decode Submission) where
  address : Vertex
  input : Submission
  found : language address = .ok input

namespace Place

variable {language : Vertex → Decode Submission}

theorem same {p q : Place language} (eq : p.address = q.address) : p = q := by
  obtain ⟨v,x,h⟩ := p
  obtain ⟨w,y,g⟩ := q
  cases eq
  cases Except.ok.inj (h.symm.trans g)
  rfl

instance : DecidableEq (Place language) := fun p q =>
  if h : p.address = q.address then .isTrue (same h) else .isFalse fun eq => h (eq ▸ rfl)

def read (language : Vertex → Decode Submission) (v : Vertex) : Decode (Place language) :=
  match h : language v with
  | .ok x => .ok ⟨v,x,h⟩
  | .error m => .error m

theorem read_iff {v : Vertex} {p : Place language} : read language v = .ok p ↔ p.address = v := by
  unfold read
  constructor
  · intro ok
    split at ok
    · cases Except.ok.inj ok
      rfl
    · contradiction
  · rintro rfl
    split
    · exact congrArg _ (same rfl)
    · rename_i _ bad
      cases bad.symm.trans p.found

end Place

/-- The ends and the label of a written arrow. -/
structure Ends (language : Vertex → Decode Submission) where
  source : Place language
  target : Place language
  label : Atom

/-- An arrow with a checked interpretation. -/
structure Step (r : ModuleGrammar.Reader) (language : Vertex → Decode Submission)
    extends Ends language where
  map : Interpreted r source.input target.input label

namespace Step

variable {r : ModuleGrammar.Reader} {language : Vertex → Decode Submission} (s : Step r language)

def between : {p q : Place language} → s.source = p → s.target = q →
    ActionOf p.input.program q.input.program
  | _,_,rfl,rfl => s.map.action

theorem between_images {p q : Place language} (a : s.source = p) (b : s.target = q) :
    PositiveImages (s.between a b) (.any q.input.program) := by
  subst a b
  exact s.map.images

theorem between_open {p q : Place language} (a : s.source = p) (b : s.target = q)
    (opens : OpenInterpretation s.map.action) : OpenInterpretation (s.between a b) := by
  subst a b
  exact opens

end Step

/-- Read the ends of a written arrow and find their languages. -/
def Ends.read (language : Vertex → Decode Submission) (row : Atom) : Decode (Ends language) := do
  let [origin,step] ← fields "arrow" row | throw "expected an origin and a stage map"
  let [target,label] ← fields "to" step | throw "expected a target and an interpretation"
  return ⟨← Place.read _ (← vertex origin),← Place.read _ (← vertex target),label⟩

/-- The languages at the addresses, the stages that were written on their
own, the arrow at each index and a search for its interpretation. -/
structure Listing (r : ModuleGrammar.Reader) (lookup : String → Option Doc) where
  language : Vertex → Decode Submission
  stands : ∀ {v x}, language v = .ok x → Stands r lookup v.site x
  stages : List Vertex
  row : Nat → Decode Atom
  check : Nat → Nat → Option (Step r language)
  check_ends : ∀ {i k s}, check i k = some s → (row i >>= Ends.read language) = .ok s.toEnds

namespace Listing

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} (L : Listing r lookup)

def ends (i : Nat) : Decode (Ends L.language) := L.row i >>= Ends.read L.language

theorem ends_row {i : Nat} {e : Ends L.language} (ok : L.ends i = .ok e) :
    ∃ a, L.row i = .ok a :=
  (SortReadback.bind_ok ok).imp fun _ h => h.1

/-- Test the arrow at an index at the given formation rank. -/
def testAt (language : Vertex → Decode Submission) (row : Nat → Decode Atom) (i k : Nat) :
    Option (Step r language) := do
  let e ← (row i >>= Ends.read language).toOption
  let a ← (Interpreted.atRank r k e.source.input e.target.input e.label).toOption
  return ⟨e,a⟩

/-- Every site has the language that its file declares there, and every
arrow is tested on its own. -/
def tested (stages : List Vertex) (row : Nat → Decode Atom) : Listing r lookup where
  language v := FamilyReading.submit r lookup v.site
  stands := .submitted
  stages := stages
  row := row
  check := testAt _ row
  check_ends := by
    intro i k s ok
    obtain ⟨e,he,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,_,last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    exact to_option.mp he

/-- Every number is a pair of an index and a rank. Only the first rank
at which the arrow passes gives a generator. -/
def found (n : Nat) : Option (Step r L.language) :=
  if (List.range n.unpair.2).all fun m => (L.check n.unpair.1 m).isNone then
    L.check n.unpair.1 n.unpair.2
  else none

theorem found_check {n : Nat} {s : Step r L.language} (ok : L.found n = some s) :
    L.check n.unpair.1 n.unpair.2 = some s := by
  unfold found at ok
  split at ok
  · exact ok
  · contradiction

private theorem found_first {m n : Nat} {s t : Step r L.language} (first : L.found m = some s)
    (last : L.found n = some t) (same : m.unpair.1 = n.unpair.1) :
    ¬ m.unpair.2 < n.unpair.2 := by
  intro less
  unfold found at last
  split at last
  · rename_i none
    have empty := List.all_eq_true.mp none _ (List.mem_range.mpr less)
    rw [← same,L.found_check first] at empty
    contradiction
  · contradiction

/-- An index has at most one number. -/
theorem found_once {m n : Nat} {s t : Step r L.language} (first : L.found m = some s)
    (last : L.found n = some t) (same : m.unpair.1 = n.unpair.1) : m = n := by
  have eq : m.unpair.2 = n.unpair.2 := Nat.le_antisymm
    (Nat.le_of_not_lt (L.found_first last first same.symm))
    (Nat.le_of_not_lt (L.found_first first last same))
  rw [← Nat.pair_unpair m,← Nat.pair_unpair n,same,eq]

/-- An arrow that passes at some rank has a number. -/
theorem found_of_check {i k : Nat} (ok : (L.check i k).isSome) :
    ∃ m ≤ k, ∃ s, L.found (Nat.pair i m) = some s := by
  let P := fun m => (L.check i m).isSome = true
  have some : ∃ m, P m := ⟨k,ok⟩
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (Nat.find_spec some)
  refine ⟨Nat.find some,Nat.find_min' some ok,s,?_⟩
  unfold found
  simp only [Nat.unpair_pair]
  rw [ite_eq_left (List.all_eq_true.mpr fun m mem => ?_)]
  · exact hs
  · have no := Nat.find_min some (List.mem_range.mp mem)
    simpa [P] using no

/-- The vertices are the written stages and the ends of all arrows. -/
def Occurs (p : Place L.language) : Prop :=
  p.address ∈ L.stages ∨ ∃ n s, L.found n = some s ∧ (s.source = p ∨ s.target = p)

abbrev Point := {p : Place L.language // L.Occurs p}

def generators (n : Nat) : Option (Generator L.Point (Step r L.language)) :=
  match h : L.found n with
  | some s => some ⟨⟨s.source,.inr ⟨n,s,h,.inl rfl⟩⟩,⟨s.target,.inr ⟨n,s,h,.inr rfl⟩⟩,s⟩
  | none => none

theorem generators_iff {n : Nat} {g : Generator L.Point (Step r L.language)} :
    L.generators n = some g ↔ L.found n = some g.label ∧
      g.label.source = g.source.val ∧ g.label.target = g.target.val := by
  unfold generators
  split
  · rename_i s h
    constructor
    · intro eq
      cases Option.some.inj eq
      exact ⟨h,rfl,rfl⟩
    · rintro ⟨same,a,b⟩
      obtain ⟨⟨p,hp⟩,⟨q,hq⟩,t⟩ := g
      cases Option.some.inj (h.symm.trans same)
      change t.source = p at a
      change t.target = q at b
      subst a b
      rfl
  · rename_i h
    exact ⟨nofun,fun ⟨same,_⟩ => by cases h.symm.trans same⟩

def graph : NamedGraph L.Point (Step r L.language) := ⟨L.generators,fun _ => none⟩

def graphFamily : GraphFamily L.graph where
  input p := p.val.input
  act e := e.payload.between (L.generators_iff.mp e.declared).2.1 (L.generators_iff.mp e.declared).2.2
  images e := e.payload.between_images _ _

def family : Positive.Family L.graph.presentation :=
  L.graphFamily.family fun _ _ same => by
    obtain ⟨_,_,_,law,_⟩ := same
    exact nomatch law

/-- Every arrow of the diagram acts on open derivations. -/
def Open : Prop := ∀ {n s}, L.found n = some s → OpenInterpretation s.map.action

theorem family_open (opens : L.Open) : L.family.Open :=
  L.graphFamily.family_open _ fun e =>
    e.payload.between_open _ _ (opens (L.generators_iff.mp e.declared).1)

/-! ### The vertices and numbers found at a rank

The rank gives a bound on the indices and one on the formation ranks. -/

def number (k i : Nat) : Option Nat :=
  ((List.range (k.unpair.2+1)).find? fun m => (L.found (Nat.pair i m)).isSome).map (Nat.pair i)

theorem number_sound {k i n : Nat} (ok : L.number k i = some n) :
    n.unpair.1 = i ∧ ∃ s, L.found n = some s := by
  obtain ⟨m,here,rfl⟩ := Option.map_eq_some_iff.mp ok
  have yes := List.find?_some here
  exact ⟨by rw [Nat.unpair_pair],Option.isSome_iff_exists.mp yes⟩

theorem number_complete {k n : Nat} {s : Step r L.language} (ok : L.found n = some s)
    (bound : n.unpair.2 ≤ k.unpair.2) : L.number k n.unpair.1 = some n := by
  have here : ((List.range (k.unpair.2+1)).find? fun m =>
      (L.found (Nat.pair n.unpair.1 m)).isSome).isSome := by
    rw [List.find?_isSome]
    exact ⟨n.unpair.2,List.mem_range.mpr (Nat.lt_succ_of_le bound),by rw [Nat.pair_unpair,ok]; rfl⟩
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp here
  have yes := List.find?_some hm
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp yes
  rw [number,hm,Option.map_some,L.found_once ht ok (by rw [Nat.unpair_pair])]

def near (k : Nat) (p : Place L.language) : Bool :=
  (L.stages.any fun v => decide (v = p.address)) || (List.range (k.unpair.1+1)).any fun i =>
    ((L.number k i).bind L.found).any fun s => decide (s.source = p) || decide (s.target = p)

theorem near_occurs {k : Nat} {p : Place L.language} (ok : L.near k p) : L.Occurs p := by
  rcases Bool.or_eq_true_iff.mp ok with here | here
  · obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp here
    exact .inl (of_decide_eq_true eq ▸ mem)
  · obtain ⟨i,_,h⟩ := List.any_eq_true.mp here
    obtain ⟨s,found,ends⟩ := (Option.any_eq_true _ _).mp h
    obtain ⟨n,_,hn⟩ := Option.bind_eq_some_iff.mp found
    refine .inr ⟨n,s,hn,?_⟩
    rcases Bool.or_eq_true_iff.mp ends with a | a
    · exact .inl (of_decide_eq_true a)
    · exact .inr (of_decide_eq_true a)

theorem occurs_near {p : Place L.language} (ok : L.Occurs p) : ∃ k, L.near k p := by
  rcases ok with here | ⟨n,s,found,ends⟩
  · exact ⟨0,Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨_,here,decide_eq_true rfl⟩))⟩
  · refine ⟨n,Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨n.unpair.1,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩))⟩
    rw [L.number_complete found le_rfl,Option.bind_some,found]
    rcases ends with a | a <;> simp [a]

def place (k : Nat) (v : Vertex) : Option L.graph.Index :=
  match Place.read L.language v with
  | .ok p => if h : L.near k p then some (L.graph.point ⟨p,L.near_occurs h⟩) else none
  | .error _ => none

theorem placed {k : Nat} {v : Vertex} {j : L.graph.Index} (ok : L.place k v = some j) :
    L.language v = .ok (L.family.input j) := by
  unfold place at ok
  split at ok
  · rename_i p read
    split at ok
    · cases Option.some.inj ok
      exact Place.read_iff.mp read ▸ p.found
    · contradiction
  · contradiction

theorem place_complete (j : L.graph.Index) :
    ∃ k, L.place k (L.graph.name j).val.address = some j := by
  obtain ⟨k,near⟩ := L.occurs_near (L.graph.name j).property
  refine ⟨k,?_⟩
  unfold place
  rw [Place.read_iff.mpr rfl]
  exact dite_eq_left near

def receiver : Receiver r lookup where
  J := L.graph.Index
  shape := L.graph.presentation
  family := L.family
  free := L.graph.free
  language := L.language
  stands := L.stands
  place := L.place
  placed := L.placed
  number := L.number

/-! ### When every finite part has a cone -/

/-- The arrows lead from each address to the next one, and all of them
pass their checks. -/
theorem supported_of_chain (address : Nat → Vertex) (apart : Function.Injective address)
    (stages : ∀ v ∈ L.stages, ∃ i, v = address i)
    (rows : ∀ i e, L.ends i = .ok e →
      e.source.address = address i ∧ e.target.address = address (i+1))
    (passes : ∀ i, ∃ k, (L.check i k).isSome) : L.graph.presentation.Supported := by
  have each i : ∃ m s, L.found (Nat.pair i m) = some s := by
    obtain ⟨k,ok⟩ := passes i
    obtain ⟨m,_,s,h⟩ := L.found_of_check ok
    exact ⟨m,s,h⟩
  choose m s found using each
  have placeOf {n : Nat} {t : Step r L.language} (h : L.found n = some t) :
      t.source.address = address n.unpair.1 ∧ t.target.address = address (n.unpair.1+1) :=
    rows _ _ (L.check_ends (L.found_check h))
  have here i : (s i).source.address = address i ∧ (s i).target.address = address (i+1) := by
    simpa only [Nat.unpair_pair] using placeOf (found i)
  let name (i : Nat) : L.Point := ⟨(s i).source,.inr ⟨_,_,found i,.inl rfl⟩⟩
  refine L.graph.supported_of_successors name (fun i => Nat.pair i (m i)) s (fun i => ?_) ?_ ?_ ?_
  · exact L.generators_iff.mpr ⟨found i,rfl,
      Place.same ((here i).2.trans (here (i+1)).1.symm)⟩
  · intro i j eq
    have addresses := congrArg (fun p : L.Point => p.val.address) eq
    exact apart ((here i).1.symm.trans (addresses.trans (here j).1))
  · rintro ⟨p,occurs⟩
    have at' {i : Nat} (eq : p.address = address i) : ∃ i, (⟨p,occurs⟩ : L.Point) = name i :=
      ⟨i,Subtype.ext (Place.same (eq.trans (here i).1.symm))⟩
    rcases occurs with mem | ⟨n,t,h,rfl | rfl⟩
    · exact at' (stages _ mem).choose_spec
    · exact at' (placeOf h).1
    · exact at' (placeOf h).2
  · intro n g given
    exact ⟨n.unpair.1,L.found_once (L.generators_iff.mp given).1 (found n.unpair.1)
      (by rw [Nat.unpair_pair])⟩

section Finite

variable (size k : Nat)

def numbers : List Nat := (List.range size).filterMap (L.number k)

def points : List L.Point :=
  (L.stages.attach.filterMap fun v => match h : Place.read L.language v.val with
    | .ok p => some ⟨p,.inl (Place.read_iff.mp h ▸ v.property)⟩
    | .error _ => none) ++
  (L.numbers size k).flatMap fun n => match L.generators n with
    | some g => [g.source,g.target]
    | none => []

/-- All arrows of a finite listing are found at this rank. -/
def complete : Bool := (List.range size).all fun i => (L.number k i).isSome

variable {size k} in
theorem numbered (bounded : ∀ i a, L.row i = .ok a → i < size) (all : L.complete size k)
    {n : Nat} {s : Step r L.language} (h : L.found n = some s) : n ∈ L.numbers size k := by
  obtain ⟨a,row⟩ := L.ends_row (L.check_ends (L.found_check h))
  have below := bounded _ _ row
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp all _ (List.mem_range.mpr below))
  obtain ⟨same,t,ht⟩ := L.number_sound hm
  cases L.found_once ht h same
  exact List.mem_filterMap.mpr ⟨_,List.mem_range.mpr below,hm⟩

/-- One cone includes all arrows of a finite listing. -/
def cone (rank : Nat) (laws : Nat → Option (Equation L.graph.Index) := fun _ => none) : Bool :=
  L.complete size k &&
    if ne : (L.points size k).map L.graph.point ≠ [] then
      ((L.graph.withEquations laws).visit ((L.points size k).map L.graph.point) ne
        (L.numbers size k) rank).isSome
    else false

theorem supported_of_cone {rank : Nat} (bounded : ∀ i a, L.row i = .ok a → i < size)
    {laws : Nat → Option (Equation L.graph.Index)}
    (ok : L.cone size k rank laws) : (L.graph.withEquations laws).Supported := by
  obtain ⟨all,cone⟩ := Bool.and_eq_true_iff.mp ok
  split at cone
  · refine L.graph.supported_of_visit laws ?_
      (fun n g given => L.numbered bounded all (L.generators_iff.mp given).1) cone
    rintro ⟨p,mem | ⟨n,s,h,ends⟩⟩
    · refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨⟨p.address,mem⟩,List.mem_attach _ _,?_⟩)
      split
      · rename_i q read
        exact congrArg some (Subtype.ext (Place.same (Place.read_iff.mp read)))
      · rename_i _ bad
        cases bad.symm.trans (Place.read_iff.mpr rfl)
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,L.numbered bounded all h,?_⟩)
      have given : L.generators n = some ⟨⟨s.source,.inr ⟨n,s,h,.inl rfl⟩⟩,
        ⟨s.target,.inr ⟨n,s,h,.inr rfl⟩⟩,s⟩ := L.generators_iff.mpr ⟨h,rfl,rfl⟩
      rw [given]
      rcases ends with rfl | rfl <;> simp
  · contradiction

end Finite

#print axioms receiver
#print axioms family_open
#print axioms place_complete
#print axioms supported_of_chain
#print axioms supported_of_cone

end Listing
end Mettapedia.GSLT.FamilyInterpretation
