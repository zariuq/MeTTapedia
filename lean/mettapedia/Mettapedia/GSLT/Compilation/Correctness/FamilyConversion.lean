module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyHistories
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedSteps
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredExpansion
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Resolved equations under a change of declaration family

An equation ordinal names a declaration. Each use has a separately
checked reading. A routing chooses one destination ordinal for each
source declaration and a compatible reading for each use. Several
readings of the same declaration can occur together in one table.

In that table the physical indices stay in place. The authored indices
change by the family arrow and the routing. This gives a presentation
map between the actual instruction tables to which conditional
conversion and equation firing apply.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (mapEquation mapEquation_id mapEquation_comp mapRewriteRule)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap)
open ScopedEquationExecution (Orientation)
open ResolvedEquations (Tables equality)

abbrev Law (A : Stage) := A.family.LawVisit
abbrev Ordinal (A : Stage) := Fin A.family.signature.equations.length
abbrev Table (A : Stage) := Tables A.family.source.literals A.family.reading
abbrev EqAt (A : Stage) := equality A.family.source.literals A.family.reading A.provider
abbrev Complete (A : Stage) := DeclarationFamilies.Formed A.family.source.literals A.family.reading

variable {A B C : Stage}

/-- Every successful oriented application has convertible endpoints
in the receiver. A derivation there may use several different laws. -/
def supported : MorphismProperty Stage := fun A B f =>
  ∀ (d n : ℕ) (s t : Pattern) (v : Law A) (side : Orientation),
    (v,side,t) ∈ ResolvedEquations.answers A.family.source.literals A.family.reading A.provider d s n →
    ∃ k, f.syntaxMap.term t ∈ ResolvedEquations.representatives B.family.source.literals
      B.family.reading B.provider (f.syntaxMap.term s) k

theorem filled {s t : Pattern} (p : (EqAt A).r s t) (c : DerivedContexts.OneHoleContext) :
    (EqAt A).r (c.fill s) (c.fill t) := by
  obtain ⟨D,same⟩ := p
  exact ⟨D,AuthoredStages.Expansion.fill _ _ c same⟩

/-- This criterion uses successful matchers alone. Structural
equations already travel by the map of constructor declarations. -/
theorem supported_iff (f : A ⟶ B) :
    supported f ↔ ∀ {s t}, (EqAt A).r s t → (EqAt B).r (f.syntaxMap.term s) (f.syntaxMap.term t) := by
  constructor
  · rintro ok s t ⟨D,h⟩
    rw [← equivalent_fixed] at h
    change Relation.EqvGen _ s t at h
    induction h with
    | refl => exact (EqAt B).iseqv.refl _
    | symm _ _ _ ih => exact (EqAt B).iseqv.symm ih
    | trans _ _ _ _ _ a b => exact (EqAt B).iseqv.trans a b
    | rel _ _ edge =>
      cases edge with
      | apply c arg =>
        unfold PresentationMap.term
        rw [← LanguageDef.CIGSLT.mapOneHoleContext_fill,← LanguageDef.CIGSLT.mapOneHoleContext_fill]
        apply filled
        rcases arg with h | ⟨e,known,side,d,used⟩
        · let E : Table B := ⟨[],[]⟩
          have terms : LanguageDef.SchematicTransport.Terms f.syntaxMap.symbols
              D.language E.language := f.syntaxMap.terms
          refine ⟨E,?_⟩
          rw [← equivalent_fixed]
          exact .rel _ _ (.apply .hole (.inl (terms.structural h)))
        · obtain ⟨v,member,rfl⟩ := List.mem_map.mp known
          obtain ⟨n,later⟩ := (ResolvedEquations.answers_exact A.family.source.literals A.family.reading
            A.provider d _).complete (v,side,_) ⟨D,member,used⟩
          obtain ⟨k,seen⟩ := ok d n _ _ v side (later n le_rfl)
          exact (ResolvedEquations.representatives_exact _ _ _ _).sound k _ seen
  · intro preserve d n s t v side used
    obtain ⟨k,appears⟩ := ResolvedEquations.reciprocal _ _ _ _ _ used .hole
    have same : (EqAt A).r s t :=
      (ResolvedEquations.representatives_exact _ _ _ _).sound k _ (appears k le_rfl).1
    obtain ⟨m,visible⟩ := (ResolvedEquations.representatives_exact _ _ _ _).complete _ (preserve same)
    exact ⟨m,visible m le_rfl⟩

instance : supported.IsMultiplicative where
  id_mem A := by
    apply (supported_iff _).mpr
    intro s t h
    change (EqAt A).r (LanguageDef.mapPattern .id s) (LanguageDef.mapPattern .id t)
    rwa [LanguageDef.mapPattern_id,LanguageDef.mapPattern_id]
  comp_mem f g left right := by
    apply (supported_iff _).mpr
    intro s t h
    change (EqAt _).r ((f.syntaxMap.comp g.syntaxMap).term s) ((f.syntaxMap.comp g.syntaxMap).term t)
    rw [f.syntaxMap.term_comp,f.syntaxMap.term_comp]
    exact (supported_iff g).mp right ((supported_iff f).mp left h)

abbrev Language := WideSubcategory supported

structure Routing (f : A ⟶ B) where
  index : Ordinal A → Ordinal B
  source : ∀ i, B.family.signature.equations.get (index i) =
    mapEquation f.syntaxMap.symbols (A.family.signature.equations.get i)
  send : Law A → Law B
  position : ∀ v, (send v).offer.position = index v.offer.position
  law : ∀ v, (send v).law = mapEquation f.syntaxMap.symbols v.law

namespace Routing

def identity (A : Stage) : Routing (𝟙 A) where
  index := id
  source _ := (mapEquation_id _).symm
  send := id
  position _ := rfl
  law _ := (mapEquation_id _).symm

variable {f : A ⟶ B} {g : B ⟶ C} (r : Routing f)

def comp (s : Routing g) : Routing (f ≫ g) where
  index := s.index ∘ r.index
  send := s.send ∘ r.send
  source i := (s.source _).trans ((congrArg (mapEquation g.syntaxMap.symbols) (r.source i)).trans
    (mapEquation_comp _ _ _).symm)
  position v := (s.position _).trans (congrArg s.index (r.position v))
  law v := (s.law _).trans ((congrArg (mapEquation g.syntaxMap.symbols) (r.law v)).trans
    (mapEquation_comp _ _ _).symm)

/-- Each visit has a finite receiving level. The bound can depend
on the visit, even for one fixed equation ordinal. -/
theorem exists_iff (f : A ⟶ B) :
    Nonempty (Routing f) ↔ ∀ i : Ordinal A, ∃ j : Ordinal B,
      B.family.signature.equations.get j =
        mapEquation f.syntaxMap.symbols (A.family.signature.equations.get i) ∧
      ∀ v : Law A, v.offer.position = i →
        ∃ n, ∃ w ∈ ResolvedEquations.atLevel B.family.source.literals B.family.reading j n,
          w.law = mapEquation f.syntaxMap.symbols v.law := by
  constructor
  · rintro ⟨r⟩ i
    refine ⟨r.index i,r.source i,?_⟩
    rintro v rfl
    obtain ⟨n,here⟩ := ResolvedEquations.eventually _ _ (r.send v)
    exact ⟨n,r.send v,by rw [← r.position];exact here n le_rfl,r.law v⟩
  · intro each
    choose index lookup using each
    have read (v : Law A) := (lookup v.offer.position).2 v rfl
    choose n send ok using read
    exact ⟨⟨index,fun i => (lookup i).1,send,fun v =>
      ResolvedEquations.at_origin _ _ (ok v).1,fun v => (ok v).2⟩⟩

theorem written (v : Law A) :
    (r.send v).source = mapEquation f.syntaxMap.symbols v.source ∧
    B.family.source.spelling.equations[(r.index v.offer.position).val]?.map Equation.name =
      some (f.syntaxMap.symbols.equation v.law.name) := by
  constructor
  · unfold ResolvedEquations.Visit.source
    rw [r.position]
    exact r.source _
  · rw [← r.position,B.family.law_name,r.law]
    rfl

def table (D : Table A) : Table B :=
  ⟨D.equations.map r.send,f.select D.rewrites⟩

theorem laws (D : Table A) :
    (r.table D).language.equations = D.language.equations.map (mapEquation f.syntaxMap.symbols) := by
  simp only [Tables.language,table,List.map_map]
  exact List.map_congr_left (fun v _ => r.law v)

theorem rules (D : Table A) :
    (r.table D).language.rewrites = D.language.rewrites.map (mapRewriteRule f.syntaxMap.symbols) := by
  have kept := congrArg (List.map Instruction.body) ((matches_iff ..).mp (f.legal D.rewrites))
  simp only [word,List.map_map] at kept
  simp only [Tables.language,table,List.map_map]
  exact kept

def presentation (D : Table A) :
    PresentationMap A.provider B.provider D.language (r.table D).language where
  symbols := f.syntaxMap.symbols
  rules :=
    { reserved := f.syntaxMap.rules.reserved
      providers := f.syntaxMap.rules.providers
      index := id
      lookup := by
        intro i q found
        rw [r.rules,List.getElem?_map,id_eq,found]
        rfl }
  types := f.syntaxMap.types
  terms := f.syntaxMap.terms
  equations e present := by
    rw [r.laws]
    exact List.mem_map_of_mem present

include r

theorem equality_map {s t : Pattern} (yes : (EqAt A).r s t) :
    (EqAt B).r (f.syntaxMap.term s) (f.syntaxMap.term t) := by
  obtain ⟨D,same⟩ := yes
  exact ⟨r.table D,(r.presentation D).conversion same⟩

theorem admissible : supported f := (supported_iff f).mpr (fun {_ _} => r.equality_map)

theorem uses (D : Table A) {v : Law A} {side : Orientation} {depth s t}
    (seen : D.Uses A.provider depth s (v,side,t)) :
    (r.table D).Uses B.provider depth (f.syntaxMap.term s)
      (r.send v,side,f.syntaxMap.term t) := by
  refine ⟨List.mem_map_of_mem seen.1,?_⟩
  have used := (r.presentation D).rules.enabled (r.presentation D).conversion seen.2
  change EquationClosure.Instance _ _ _ _ (r.send v).law _ _ _ _
  rw [r.law]
  exact used

/-- The receiving matcher keeps its orientation, depth and checked
law. In particular neither orientation relies on the other matching. -/
theorem answers {v : Law A} {side : Orientation} {depth s t n}
    (used : (v,side,t) ∈ ResolvedEquations.answers A.family.source.literals A.family.reading
      A.provider depth s n) :
    ∃ k, ∀ m ≥ k, (r.send v,side,f.syntaxMap.term t) ∈
      ResolvedEquations.answers B.family.source.literals B.family.reading B.provider depth
        (f.syntaxMap.term s) m := by
  obtain ⟨D,h⟩ := (ResolvedEquations.answers_exact _ _ _ _ _).sound n _ used
  exact (ResolvedEquations.answers_exact _ _ _ _ _).complete _ ⟨r.table D,r.uses D h⟩

/-- The target table can join any other finite selection in the
enumerated family. This observation does not require unused declarations
to have formations. -/
theorem conversion {s t : Pattern} (yes : (EqAt A).r s t) :
    ∃ k, ∀ n ≥ k, t ∈ ResolvedEquations.representatives A.family.source.literals A.family.reading
      A.provider s n ∧
      f.syntaxMap.term t ∈ ResolvedEquations.representatives B.family.source.literals B.family.reading
        B.provider (f.syntaxMap.term s) n := by
  obtain ⟨i,left⟩ := (ResolvedEquations.representatives_exact _ _ _ _).complete _ yes
  obtain ⟨j,right⟩ := (ResolvedEquations.representatives_exact _ _ _ _).complete _ (r.equality_map yes)
  exact ⟨max i j,fun n h => ⟨left n ((Nat.le_max_left _ _).trans h),right n ((Nat.le_max_right _ _).trans h)⟩⟩

theorem reflect {g : B ⟶ A} (back : Routing g)
    (split : f.syntaxMap.comp g.syntaxMap = PresentationMap.id A.provider A.family.signature)
    {s t : Pattern} :
    (EqAt B).r (f.syntaxMap.term s) (f.syntaxMap.term t) ↔ (EqAt A).r s t := by
  refine ⟨fun h => ?_,r.equality_map⟩
  have same := back.equality_map h
  rw [← f.syntaxMap.term_comp,← f.syntaxMap.term_comp,split] at same
  simpa only [PresentationMap.id,PresentationMap.term,LanguageDef.mapPattern_id] using same

end Routing

#print axioms supported_iff
#print axioms Routing.exists_iff
#print axioms Routing.presentation
#print axioms Routing.equality_map
#print axioms Routing.answers
#print axioms Routing.reflect

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion
