module

public import Mettapedia.GSLT.Compilation.Correctness.LawTransport
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionShared

/-!
# Replay of dependent equation events in larger tables

A table contains physical positions, each with its entire declaration
reading. A change of positions can identify repeated entries but has to
keep the reading of every entry it uses. The receiving computation has
the same dependent caller and the very same evidence for its premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open ScopedEquationExecution (Orientation)
open TypedConversion (Tree)
open TypedFirings (compile)

namespace ResolvedEquations.Tables

variable {l notationLanguage : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  {B D F : Tables notationLanguage R}

structure Reindex (B D : Tables notationLanguage R) where
  law : Fin B.language.equations.length → Fin D.language.equations.length
  rule : B.rules.Site → D.rules.Site
  equation : ∀ i, D.visit (law i) = B.visit i
  rewrite : ∀ i, D.rewriteVisit (rule i) = B.rewriteVisit i

namespace Reindex

def identity (B : Tables notationLanguage R) : Reindex B B :=
  ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def comp (g : Reindex D F) (f : Reindex B D) : Reindex B F :=
  ⟨g.law ∘ f.law,g.rule ∘ f.rule,
    fun i => (g.equation _).trans (f.equation i),fun i => (g.rewrite _).trans (f.rewrite i)⟩

theorem included (f : Reindex B D) : B.Included D := by
  constructor
  · intro v mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    let j : Fin B.language.equations.length := ⟨i.val,by simp [language]⟩
    change B.visit j ∈ D.equations
    rw [← f.equation]
    exact List.mem_of_getElem? (D.visit_at _)
  · intro v mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    let j : Fin B.language.rewrites.length := ⟨i.val,by simp [language]⟩
    change B.rewriteVisit j ∈ D.rewrites
    rw [← f.rewrite j]
    exact List.mem_of_getElem? (D.rule_at _).2

theorem exists_iff : Nonempty (Reindex B D) ↔ B.Included D := by
  refine ⟨fun ⟨f⟩ => f.included,fun h => ?_⟩
  have law (i) : ∃ j, D.visit j = B.visit i := by
    obtain ⟨j,same⟩ := List.mem_iff_get.mp (h.1 (List.mem_of_getElem? (B.visit_at i)))
    exact ⟨⟨j.val,by simp [language]⟩,same⟩
  have rule (i) : ∃ j, D.rewriteVisit j = B.rewriteVisit i := by
    obtain ⟨j,same⟩ := List.mem_iff_get.mp (h.2 (List.mem_of_getElem? (B.rule_at i).2))
    exact ⟨⟨j.val,by simp [language]⟩,same⟩
  exact ⟨⟨fun i => (law i).choose,fun i => (rule i).choose,
    fun i => (law i).choose_spec,fun i => (rule i).choose_spec⟩⟩

theorem retains (f : Reindex B D) (i) (side : Orientation) :
    TypedConversion.Law.Retains (B.visit i) (D.visit (f.law i)) side := by
  rw [f.equation]
  exact .refl

theorem aligns (f : Reindex B D) (w : TypedConversion.Tree B.rules.Site) :
    TypedConversion.Aligned B.rules D.rules id f.rule w := by
  intro u _
  have named : D.rules.rule (f.rule u.1) = B.rules.rule u.1 := by
    exact (D.rule_at _).1.trans ((congrArg (fun v => v.result.source) (f.rewrite u.1)).trans
      (B.rule_at _).1.symm)
  have same : D.rules.formation (f.rule u.1) = B.rules.formation u.1 :=
    congrArg (fun v => v.result.formation) (f.rewrite u.1)
  have old := TypedConversion.Corresponds.refl
    (P := compile .empty B.rules) (i := u.1) (bs := u.2)
  refine ⟨?_,congrArg TypedOccurrences.Formation.input same,
    congrArg TypedOccurrences.Formation.output same,congrArg TypedOccurrences.Formation.premises same,?_,?_⟩
  · exact congrArg (ScopedPremiseCorrespondence.RequestInputs.encode .schematic) named
  · change ∀ x Δ a, (x,Δ,a) ∈ (D.rules.formation (f.rule u.1)).locals →
      u.2.lookup x ≠ none → (x,Δ,a) ∈ (B.rules.formation u.1).locals
    rw [same]
    exact old.assigned
  · change TypedOccurrences.Fillers.covers id u.2 (B.rules.formation u.1).locals
      u.2 (D.rules.formation (f.rule u.1)).locals = true
    rw [same]
    exact old.openSlots

theorem transport (f : Reindex B D) {i side policy judge Γ s t d env}
    {gs : List (TypedConversion.Tree B.rules.Site)}
    (ok : TypedConversion.Law.Source (B.visit i) side policy judge Γ s t d env B.rules
      (equivalentSetoid env B.language) gs) :
    TypedConversion.Law.Source (D.visit (f.law i)) side policy judge Γ s t d env D.rules
      (equivalentSetoid env D.language) (Tree.relabelList f.rule gs) := by
  have ext : TypedConversion.Extension (compile env B.rules) (compile env D.rules) judge judge
      (equivalentSetoid env B.language) (equivalentSetoid env D.language) :=
    ⟨fun h => h,fun _ _ => List.Subset.refl _,fun h => f.included.conversion env _ _ h⟩
  exact TypedConversion.Law.transport (f.retains i side) ext (f.aligns (.each gs))
    (by simpa only [Tree.relabelList_id] using ok)

end Reindex
end ResolvedEquations.Tables

namespace SharedJudgments.Reading.ObjectProgram.Law

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open DependentJudgments
open ResolvedEquations (Tables level sufficient)
open ResolvedEquations.Use (Receipt endpoint)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller}
  {a : Term γ.depth} {p : r.ObjectProgram} {q : r.Boundary γ a a}
  {B D : p.LawTable} {i : Fin B.language.equations.length}
  {side : Orientation} {env : RelationEnv} {domain : Objects.Domain}
  {s t : Pattern} {d : Receipt} {gs : List (TypedConversion.Tree B.rules.Site)}

/-- The two formation receipts, caller evidence and actual list of
judgment answers are reused. Only physical sites change. -/
def carry (f : B.Reindex D) (z : PortEvent p q B i side env domain s t d gs) :
    PortEvent p q D (f.law i) side env domain s t d (Tree.relabelList f.rule gs) := by
  have typed := f.transport z.property
  exact ⟨⟨z.val.supply,z.val.left,z.val.right,by rw [f.equation]; exact z.val.category,
    TypedConversion.Law.projects _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) typed⟩,typed⟩

variable (h : Objects.Advice) (R : Reader) (input : Files String)

/-- Eliminate a hand-selected table from the observation. Every sufficiently
large table generated by the reader has a replay of every event in B.
The choice of indices works for all events at that table simultaneously. -/
theorem eventually_carried (p : r.ObjectProgram) (B : p.LawTable) :
    ∃ k, ∀ n ≥ k, ∃ f : B.Reindex (level r.entry.literals p.reading n),
      ∀ {γ : r.Caller} {a : Term γ.depth} {q : r.Boundary γ a a}
        {i : Fin B.language.equations.length} {side env domain s t d gs}
        (z : PortEvent p q B i side env domain s t d gs),
        ∃ j m, replayPorts p q (level r.entry.literals p.reading n) (f.law i)
          side env domain s t d (Tree.relabelList f.rule gs) h j m = some (carry f z) := by
  obtain ⟨k,ok⟩ := sufficient _ _ B
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨f⟩ := Tables.Reindex.exists_iff.mpr (ok n le)
  exact ⟨f,fun z => ports_discovered _ _ _ _ _ _ _ _ _ _ _ h (carry f z)⟩

/-- The selected declaration comes from the same offer. All child
visits keep their full readings, in order, even after several visits
to an identical source position. -/
theorem selected (f : B.Reindex D) (i) (gs : List (TypedConversion.Tree B.rules.Site)) :
    (D.visit (f.law i)).offer = (B.visit i).offer ∧
      (Tree.sites (Tree.relabelList f.rule gs)).map D.rewriteVisit =
        (Tree.sites gs).map B.rewriteVisit := by
  erw [f.equation, Tree.sites_relabel, List.map_map]
  exact ⟨rfl,List.map_congr_left fun j _ => f.rewrite j⟩

/-- A source observation performed with some finite choice of declared
readings is exactly an observation eventually issued on the generated
tables. The equation offer and every visited child reading are fixed. -/
theorem generated_iff (p : r.ObjectProgram) (q : r.Boundary γ a a)
    (side : Orientation) (env : RelationEnv) (domain : Objects.Domain)
    (s t : Pattern) (d : Receipt) (offer : ResolvedEquations.Offer r.entry.literals p.reading)
    (calls : List (ResolvedCollections.Visit r.entry.literals p.reading)) :
    (R.Parses input files ∧ ∃ (B : p.LawTable) (i : Fin B.language.equations.length)
        (gs : List (TypedConversion.Tree B.rules.Site)),
      (B.visit i).offer = offer ∧ (Tree.sites gs).map B.rewriteVisit = calls ∧
      PortSource p q B i side env domain s t d gs) ↔
    ∃ k, ∀ n ≥ k, let D := level r.entry.literals p.reading n
      ∃ (j : Fin D.language.equations.length) (ws : List (TypedConversion.Tree D.rules.Site)),
        (D.visit j).offer = offer ∧ (Tree.sites ws).map D.rewriteVisit = calls ∧
        ∃ m tree, (tree,⟨files,r⟩) ∈ R.enumerate input choose m ∧
          r.objects = .ok p ∧ r.boundary γ a a = some q ∧
          ∃ u v z, replayPorts p q D j side env domain s t d ws h u v = some z := by
  constructor
  · rintro ⟨parsed,B,i,gs,rfl,rfl,observed⟩
    obtain ⟨z⟩ := (port_event_iff ..).mpr observed
    obtain ⟨k,found⟩ := eventually_carried h p B
    refine ⟨k,fun n le => ?_⟩
    obtain ⟨f,success⟩ := found n le
    obtain ⟨m,tree,read⟩ := (r.issued R input).mpr parsed
    obtain ⟨u,v,checked⟩ := success z
    exact ⟨f.law i,_,(selected f i gs).1,(selected f i gs).2,
      m,tree,read,r.objects_issued p,r.boundary_read γ a a q,u,v,carry f z,checked⟩
  · rintro ⟨k,found⟩
    obtain ⟨j,ws,law,children,run⟩ := found k le_rfl
    obtain ⟨parsed,observed⟩ := (ports_from_source p q _ j side env domain s t d ws h R input).mp run
    exact ⟨parsed,_,j,ws,law,children,observed⟩

end SharedJudgments.Reading.ObjectProgram.Law

#print axioms SharedJudgments.Reading.ObjectProgram.Law.generated_iff
#print axioms ResolvedEquations.Tables.Reindex.exists_iff
#print axioms ResolvedEquations.Tables.Reindex.transport
#print axioms SharedJudgments.Reading.ObjectProgram.Law.carry

#print axioms SharedJudgments.Reading.ObjectProgram.Law.eventually_carried
#print axioms SharedJudgments.Reading.ObjectProgram.Law.selected

end Mettapedia.GSLT.Compilation.Correctness
