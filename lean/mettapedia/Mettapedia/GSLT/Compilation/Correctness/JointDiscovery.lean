module

public import Mettapedia.GSLT.Compilation.Correctness.JointObservations

/-!
# Discovering answers from the authored files

At each height use the actual vector and laws of each selected parse.
Try the finite answer tables reached so far, retaining the table and
parse with the returned value. A later round can discover additional
solutions without invalidating the earlier ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JointDerivation.Discovery

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open IndexedOperational IndexedOperational.OperationalColimits
open AuthoredCompilation ModuleGrammar ModuleGrammar.Notation
open RelationReads (Use extend)
open ConversionReads (Supply)
open ResidualQueries.Scoped (program)

variable {Context Judgment Instance Label : Type}
variable {G : System Context Judgment Instance Label}

/-- Conversions may occur on both sides of each contraction. The first
hint is the input itself. Enumeration still covers every other term. -/
def run {k} (l : LanguageDef.Source) (lib : PathsModulo.Library k)
    (s : Pattern) (what : Test) (n : Nat) : List Pattern :=
  let convert := ConditionalSearch.presentations lib [s] (CollectionSearch.instances l)
  let edges := fun i x => (convert i x).flatMap fun a =>
    (ScopedSearch.endpointsWith lib.image convert [s] i a).flatMap (convert i)
  match what with
  | .same => [s]
  | .equivalent => convert n s
  | .contraction => edges n s
  | .reach => boundedEndpoints edges n s
  | .modulo => (boundedEndpoints edges n s).flatMap (convert n)


private def representatives (env : Engine.RelationEnv) (l : LanguageDef.Source) (s : Pattern) :=
  ConditionalSearch.presentations (program env l) [s] (CollectionSearch.instances l)

private theorem converted (env : Engine.RelationEnv) (l : LanguageDef.Source) (s x : Pattern) :
    Enumerates (fun n => representatives env l s n x) ((equivalentSetoid env l).r x) := by
  have found := ConditionalSearch.presentations_exact (program env l) [s] _
    (CollectionSearch.covers l) x
  rw [ResidualQueries.Scoped.conversion_eq] at found
  exact ⟨fun n y h => (ConditionalExecution.conversion_iff env l .schematic x y).mp (found.sound n y h),
    fun y h => found.complete y ((ConditionalExecution.conversion_iff env l .schematic x y).mpr h)⟩

private def edges (env : Engine.RelationEnv) (l : LanguageDef.Source) (s : Pattern) (i : Nat) (x : Pattern) :=
  let showAt := representatives env l s
  (showAt i x).flatMap fun a =>
    (ScopedSearch.endpointsWith (program env l).image showAt [s] i a).flatMap (showAt i)

private theorem edges_exact (env : Engine.RelationEnv) (l : LanguageDef.Source) (s x : Pattern) :
    Enumerates (fun n => edges env l s n x) ((ScopedContexts.source env l .equational).Step x) := by
  have roots (a : Pattern) :
      Enumerates (fun n => ScopedSearch.endpointsWith (program env l).image
        (representatives env l s) [s] n a) (StepWith (declaredBoundaryPolicy env l) env l a) := by
    have hits := ScopedSearch.endpointsWith_enumerate (converted env l s)
      (ResidualQueries.Scoped.translate env l) [s] a
    have eq (b : Pattern) :
        (∃ w, ScopedContexts.converted (equivalentSetoid env l)
          (ResidualQueries.Scoped.translate env l) a w b) ↔ StepWith (declaredBoundaryPolicy env l) env l a b := by
      rw [ResidualQueries.Scoped.converted_eq]
      exact CallConversion.returns_iff_step_at _ env l .schematic a b
    exact ⟨fun n b h => (eq b).mp (hits.sound n b h), fun b h => hits.complete b ((eq b).mpr h)⟩
  constructor
  · intro n y h
    obtain ⟨a,ma,cont⟩ := List.mem_flatMap.mp h
    obtain ⟨b,mb,post⟩ := List.mem_flatMap.mp cont
    exact ⟨a,b,(converted env l s x).sound n a ma,(roots a).sound n b mb,(converted env l s b).sound n y post⟩
  · rintro y ⟨a,b,pre,fire,post⟩
    obtain ⟨i,u⟩ := (converted env l s x).complete a pre
    obtain ⟨j,v⟩ := (roots a).complete b fire
    obtain ⟨k,w⟩ := (converted env l s b).complete y post
    exact ⟨max (max i j) k,fun n le => List.mem_flatMap.mpr ⟨a,u n (by omega),
      List.mem_flatMap.mpr ⟨b,v n (by omega),w n (by omega)⟩⟩⟩

theorem exact_at (env : Engine.RelationEnv) (l : LanguageDef.Source) (s : Pattern) (what : Test) :
    Enumerates (run l (program env l) s what)
      (fun z => what.holds (ScopedContexts.source env l .equational) s z) := by
  let S := ScopedContexts.source env l .equational
  have e := endpoints_enumerate (step := S.Step) (next := edges env l s)
    (edges_exact env l s) s
  have reach : Enumerates (fun n => boundedEndpoints (edges env l s) n s) (S.MultiStep s) := by
    constructor
    · intro n u h
      have p := e.sound n u h
      clear h
      induction p with
      | refl => exact .refl _
      | tail _ one ih => exact PathsModulo.snoc ih one
    · intro u h
      apply e.complete u
      exact GSLT.MultiStep.rec (S := S)
        (motive := fun a b _ => Relation.ReflTransGen S.Step a b)
        (fun _ => .refl) (fun edge _ ih => .head edge ih) h
  cases what with
  | same =>
    exact ⟨fun _ _ h => (List.mem_singleton.mp h).symm,
      fun _ h => ⟨0,fun _ _ => List.mem_singleton.mpr (Eq.symm h)⟩⟩
  | equivalent => exact converted env l s s
  | contraction => exact edges_exact env l s s
  | reach => exact reach
  | modulo =>
    constructor
    · intro n y found
      obtain ⟨a,ma,rest⟩ := List.mem_flatMap.mp found
      exact ⟨a,reach.sound n a ma,(converted env l s a).sound n y rest⟩
    · rintro y ⟨a,p,post⟩
      obtain ⟨i,u⟩ := reach.complete a p
      obtain ⟨j,v⟩ := (converted env l s a).complete y post
      exact ⟨max i j,fun n le => List.mem_flatMap.mpr ⟨a,u n (by omega),v n (by omega)⟩⟩

variable [DecidableEq Judgment]
variable (L : Search.Presentation G) (γ : Context)
  (text : String) (files : Files String) (pick : ApplicationPolicy)
  (s : Pattern) (what : Test)

/-- Every returned row retains its originating parse. The selected
context determines both the language and the ambient relation provider. -/
def answers (n : Nat) : Option (List (Translation × List Use × Pattern)) :=
  (compileAt (G.ambient γ) text files pick n).map fun ts =>
    ts.flatMap fun t =>
      if t.entry.language = G.language γ then
        (Search.round L n).tables.flatMap fun m =>
          (run t.entry.language (Reply.load t.entry.language t.program (m γ)) s what n).map
            fun z => (t,m γ,z)
      else []

def Seen (t : Translation) (rows : List Use) (z : Pattern) (n : Nat) :=
  ∃ result, answers L γ text files pick s what n = some result ∧ (t,rows,z) ∈ result

theorem seen_at (t : Translation) (rows : List Use) (z : Pattern) (n : Nat) :
    Seen L γ text files pick s what t rows z n ↔
      (∃ ts, compileAt (G.ambient γ) text files pick n = some ts ∧ t ∈ ts) ∧
      t.entry.language = G.language γ ∧
      (∃ m ∈ (Search.round L n).tables, m γ = rows) ∧
      z ∈ run (G.language γ) (program (extend (G.ambient γ) rows) (G.language γ)) s what n := by
  have reindex (t : Translation) (ok : Issued (G.ambient γ) text files pick t)
      (eq : t.entry.language = G.language γ) (us : List Use) :
      run t.entry.language (Reply.load t.entry.language t.program us) s what n =
        run (G.language γ) (program (extend (G.ambient γ) us) (G.language γ)) s what n := by
    rw [program_of_issued _ _ _ _ ok, Reply.load_compile, eq]
  constructor
  · rintro ⟨output, done, present⟩
    obtain ⟨ts,atLevel,rfl⟩ := Option.map_eq_some_iff.mp done
    obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp present
    split at m
    next eq =>
      obtain ⟨j,hj,b⟩ := List.mem_flatMap.mp m
      obtain ⟨v,visited,h⟩ := List.mem_map.mp b
      cases h
      rw [reindex t ⟨n,ts,atLevel,ma⟩ eq] at visited
      exact ⟨⟨ts,atLevel,ma⟩,eq,⟨j,hj,rfl⟩,visited⟩
    next => contradiction
  · rintro ⟨⟨ts,atLevel,ma⟩,eq,⟨j,hj,rfl⟩,visited⟩
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨ts,atLevel,rfl⟩, List.mem_flatMap.mpr ⟨t,ma,?_⟩⟩
    rw [ite_eq_left eq]
    refine List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨z,?_,rfl⟩⟩
    rw [reindex t ⟨n,ts,atLevel,ma⟩ eq]
    exact visited


theorem table_sound {z : Pattern} {n : Nat} {m : Search.Table Context}
    (mem : m ∈ (Search.round L n).tables)
    (found : z ∈ run (G.language γ)
      (program (Search.provider G m γ) (G.language γ)) s what n) :
    ∃ rs : List (Reply G γ), Reply.rows rs = m γ ∧
        what.holds (Reply.batch rs).stage.source s z := by
  have good := Search.invariant L (D := G.established) G.valid_closed.source n
  let f : (G.supply G.established γ).Batch := ⟨m γ,good.2 m mem γ⟩
  have hit : what.holds f.stage.source s z :=
    (exact_at f.provider (G.language γ) s what).sound n z found
  obtain ⟨rs,same⟩ := Reply.obtain_replies f
  have equal : Reply.batch rs = f := by
    have ext {a b : (G.supply G.established γ).Batch} (eq : a.rows = b.rows) : a = b := by
      cases a; cases b; cases eq; rfl
    exact ext same
  exact ⟨rs,same,by rw [equal]; exact hit⟩

/-- The issued parse and the exact list of proposed rows can be kept
together with the evidence for every use. Soundness requires no claim
about future rounds of the enumerator. -/
theorem supported {t : Translation} {us : List Use} {z : Pattern} {n : Nat}
    (seen : Seen L γ text files pick s what t us z n) :
    Issued (G.ambient γ) text files pick t ∧ t.entry.language = G.language γ ∧
      ∃ rs : List (Reply G γ), Reply.rows rs = us ∧
        what.holds (Reply.batch rs).stage.source s z := by
  obtain ⟨⟨ts,atLevel,read⟩,eq,⟨m,mem,rfl⟩,found⟩ :=
    (seen_at L γ text files pick s what _ _ _ _).mp seen
  exact ⟨⟨n,ts,atLevel,read⟩,eq,table_sound L γ s what mem found⟩

theorem sound {t : Translation} {us : List Use} {z : Pattern} {n : Nat}
    (seen : Seen L γ text files pick s what t us z n) :
    Admits text files pick t.entry.source ∧ t.entry.language = G.language γ ∧
      what.holds (G.source γ) s z := by
  obtain ⟨issued,lang,rs,_,valid⟩ := supported L γ text files pick s what seen
  exact ⟨(issued_entry _ _ _ _ _).mp ⟨_,issued,rfl⟩,lang,
    Test.carry (Reply.batch rs).inclusion what valid⟩

variable {L} (cover : Search.Covers L)
include cover

theorem table_complete {z : Pattern} (valid : what.holds (G.source γ) s z) :
    ∃ m : Search.Table Context, ∃ k, ∀ n ≥ k, m ∈ (Search.round L n).tables ∧
      z ∈ run (G.language γ) (program (Search.provider G m γ) (G.language γ)) s what n := by
  have same : G.established = Search.Seen L := by
    funext j
    apply propext
    exact (Search.search_iff cover (.claim j)).symm.trans
      (exists_congr fun n => decide_eq_true_iff)
  unfold System.source at valid
  rw [same] at valid
  obtain ⟨f,small⟩ := ((G.supply (Search.Seen L) γ).finite what s z).mpr valid
  obtain ⟨m,b,k,eq,grows,present⟩ := Search.snapshot cover f
  have lifted : what.holds b.stage.source s z :=
    Supply.Batch.carry (q := what) (x := s) (y := z) grows small
  obtain ⟨d,h⟩ := (exact_at b.provider (G.language γ) s what).complete z lifted
  refine ⟨m,max k d,fun n le => ⟨present n (by omega),?_⟩⟩
  have reached := h n (by omega)
  simpa only [Supply.Batch.provider, eq, Search.provider, System.supply] using reached

theorem complete {t : Translation} {z : Pattern}
    (issued : Issued (G.ambient γ) text files pick t)
    (lang : t.entry.language = G.language γ) (valid : what.holds (G.source γ) s z) :
    ∃ (us : List Use) (k : Nat), ∀ n ≥ k, Seen L γ text files pick s what t us z n := by
  obtain ⟨a,known⟩ := persists _ _ _ _ issued
  obtain ⟨m,k,present⟩ := table_complete γ s what cover valid
  refine ⟨m γ,max a k,fun n le => (seen_at _ _ _ _ _ _ _ _ _ _ _).mpr ?_⟩
  obtain ⟨here,run⟩ := present n (by omega)
  exact ⟨known n (by omega),lang,⟨m,here,rfl⟩,run⟩

/-- All five tests start at the actual files. Once the parse and a
sufficient table have appeared, the same observation persists. -/
theorem authored (e : Resolution) (z : Pattern) :
    (∃ t : Translation, ∃ us n, t.entry = e ∧ Seen L γ text files pick s what t us z n) ↔
      Admits text files pick e.source ∧ e.language = G.language γ ∧ what.holds (G.source γ) s z := by
  constructor
  · rintro ⟨t,us,n,rfl,h⟩
    exact sound L γ text files pick s what h
  · rintro ⟨read,lang,h⟩
    obtain ⟨t,issued,rfl⟩ := (issued_entry (G.ambient γ) text files pick e).mpr read
    obtain ⟨us,k,found⟩ := complete γ text files pick s what cover issued lang h
    exact ⟨t,us,k,rfl,found k le_rfl⟩

#print axioms exact_at
#print axioms authored

end Mettapedia.GSLT.Compilation.Correctness.JointDerivation.Discovery
