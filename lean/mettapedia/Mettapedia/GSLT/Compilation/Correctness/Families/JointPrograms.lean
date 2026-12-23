module

public import Mettapedia.GSLT.Compilation.Correctness.Families.ArrivingQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.CompiledQuestions
public import Mettapedia.GSLT.Compilation.Correctness.ProgramAlternatives

/-!
# One execution with hypotheses and endpoints from several stages

The first choice is of representatives and a receiving cone. Once
the images meet, assemble the questions in that language, retaining
their order and all slots of the local context. Send the resulting
list to the four rules of the family. Failure of one alternative
does not discard the other choices.

This theorem works without filteredness or a law about transport
of hypotheses. Both the choice of a stage and the derivations in
it are part of what is found.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (positive)

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K}
    {t : Family Q}

namespace Support

variable (b : t.Support) (names : Fin b.size → Vertex) (raw : Atom)

/-- The chosen interpretations supply the entrance to the family.
They do not choose proofs of the question. -/
def entrance (a : b.Choice) : t.Entrance where
  size := b.size
  name := names
  stage := b.stage
  landing i := (a i).landing
  leg i := (a i).leg

/-- All claims in one answer have the same receiving language. -/
abbrev Questions (t : Family Q) := Σ k, List (t.input k).Claim

def submit (a : b.Choice) (c : b.Candidate a) : Option (Questions t) := do
  let E := b.entrance names a
  let ws ← (E.batch raw).toOption
  let cs ← ws.mapM (E.issue c.maps)
  return ⟨c.1,cs⟩

def requests : RuleSearch.Alternatives (Questions t) (fun _ => t.Goal) where
  offer := b.select (b.submit names raw)
  program _ := t.fourRules
  asks qs := qs.2.map (.shown qs.1)

def compiled := (b.requests names raw).compile

instance : Finite (b.compiled names raw).Site :=
  inferInstanceAs (Finite (b.requests names raw).compile.Site)

theorem requested (qs : Questions t) :
    (∀ g ∈ (b.requests names raw).asks qs,
      ∃ n, ((b.requests names raw).program qs).search g n) ↔
      ∀ q ∈ qs.2, answers (t.input qs.1).program q := by
  change (∀ g ∈ qs.2.map (Goal.shown qs.1), ∃ n, t.fourRules.search g n) ↔ _
  rw [List.forall_mem_map]
  exact forall_congr' fun q => imp_congr_right fun _ =>
    (t.fourRules.search_theory t.fourRules_read _).trans (shown_iff _ _)

/-- The whole list must be submitted under the same choice. -/
theorem submitted :
    (∃ n, (b.compiled names raw).search .start n) ↔
      ∃ v : b.Reception,
        let E := b.entrance names v.images
        ∃ ws cs, E.batch raw = .ok ws ∧ ws.mapM (E.issue v.maps) = some cs ∧
          ∀ q ∈ cs, answers (t.input v.stage).program q := by
  rw [compiled,RuleSearch.Alternatives.search]
  constructor
  · rintro ⟨k,qs,ok,found⟩
    obtain ⟨v,read⟩ := (b.select_iff (b.submit names raw) qs).mp ⟨k,ok⟩
    obtain ⟨ws,source,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨cs,formed,last⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj last
    exact ⟨v,ws,cs,to_option.mp source,formed,(b.requested names raw _).mp found⟩
  · rintro ⟨v,ws,cs,source,formed,done⟩
    have read : b.submit names raw v.images ⟨v.stage,v.legs⟩ = some ⟨v.stage,cs⟩ :=
      Option.bind_eq_some_iff.mpr ⟨ws,to_option.mpr source,
        Option.bind_eq_some_iff.mpr ⟨cs,formed,rfl⟩⟩
    obtain ⟨k,ok⟩ := (b.select_iff _ _).mpr ⟨v,read⟩
    exact ⟨k,_,ok,(b.requested names raw ⟨v.stage,cs⟩).mpr done⟩

theorem compile_at_stage :
    (∃ n, (b.compiled names raw).search .start n) ↔
      ∃ v : b.Reception,
        let E := b.entrance names v.images
        ∃ ws, E.batch raw = .ok ws ∧ ∀ w ∈ ws, E.result w v.stage v.maps := by
  refine (b.submitted names raw).trans (exists_congr fun v => exists_congr fun ws => ?_)
  exact exists_and_left.trans (and_congr_right fun _ =>
    (b.entrance names v.images).results_iff ws v.stage v.maps)

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (o : Obj) (prior : G)

theorem one_installation :
    CallFirings.Live.Answers (b.compiled names raw).entry X o prior .start () ↔
      ∃ v : b.Reception, (t.input v.stage).Witnessed ∧
        let E := b.entrance names v.images
        ∃ ws cs, E.batch raw = .ok ws ∧ ws.mapM (E.issue v.maps) = some cs ∧
          (∀ q ∈ cs, positive (t.input v.stage).program q) ∧
          (t.input v.stage).program.executePlans X o prior cs.get := by
  refine ((b.compiled names raw).executes X o prior _).symm.trans
    ((b.submitted names raw).trans (exists_congr fun v => ?_))
  rw [and_iff_right (t.input v.stage).witnessed]
  refine exists_congr fun ws => exists_congr fun cs =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Program.executePlans_iff]
  constructor
  · exact fun known => ⟨fun q h => (known q h).1,fun i => (known _ (List.get_mem cs i)).2⟩
  · rintro ⟨pos,run⟩ q mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨pos _ mem,run i⟩

section Limit

variable (free : Q.Free) (cert : Q.Supported)

/-- For each choice of images the way in which its caller slots fit
together must be preserved under continuation. This condition is only
used in passing between individual answers and a common answer. -/
def Stable : Prop :=
  ∀ a : b.Choice, (∀ i, ∃ n, a i ∈ b.offered i n) →
    ∀ ws, (b.entrance names a).batch raw = .ok ws →
      ∀ w ∈ ws, (b.entrance names a).Stable w

/-- All the squares and the individual questions may first hold at
different stages. The program finds them together. -/
theorem compile_iff (stable : b.Stable names raw) :
    (∃ n, (b.compiled names raw).search .start n) ↔
      ∃ a : b.Choice, (∀ i, ∃ n, a i ∈ b.offered i n) ∧
        (∀ l ∈ b.links, ∃ k r, t.Commutes a l k r) ∧
        let E := b.entrance names a
        ∃ ws, E.batch raw = .ok ws ∧ ∀ w ∈ ws, E.Satisfies (t.Holds free cert) w := by
  refine (b.compile_at_stage names raw).trans ?_
  constructor
  · rintro ⟨v,ws,read,done⟩
    refine ⟨v.images,v.offered,fun l mem => ⟨_,v.maps,v.squares l mem⟩,ws,read,?_⟩
    intro w mem
    exact ((b.entrance names v.images).satisfies_facts free cert w
      (stable _ v.offered ws read w mem)).mpr ⟨_,v.maps,done w mem⟩
  · rintro ⟨a,offered,squares,ws,read,each⟩
    let E := b.entrance names a
    have stays : ∀ w ∈ ws, E.Stable w := stable a offered ws read
    let tasks : Fin b.links.length ⊕ Fin ws.length → Q.Observation (fun i => (a i).landing)
      | .inl i => t.square a free (b.links.get i)
      | .inr i => E.observation free (ws.get i) (stays _ (List.get_mem ws i))
    have holds : ∀ e, ∃ k u, (tasks e).holds k u := by
      rintro (i|i)
      · exact squares _ (List.get_mem b.links i)
      · exact (E.satisfies_facts free cert _ (stays _ (List.get_mem ws i))).mp
          (each _ (List.get_mem ws i))
    let S := (t.supply b.offered).origins b.extra a
    have more {x : K} (mem : x ∈ b.extra.toFinset) : x ∈ S.toFinset :=
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp mem))
    have good : Q.Inside S.toFinset b.edges := by
      intro i mem
      obtain ⟨d,named,first,last⟩ := b.inside i mem
      exact ⟨d,named,more first,more last⟩
    obtain ⟨k,words,legs,certified,all⟩ :=
      (Presentation.common_receiver tasks free cert good
        ((t.supply b.offered).landed b.extra a)).mp holds
    refine ⟨⟨a,offered,k,words,legs,certified,?_⟩,ws,read,?_⟩
    · intro l mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact all (.inl i)
    · intro w mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact all (.inr i)

#print axioms compile_iff

end Limit

#print axioms compile_at_stage
#print axioms one_installation

end Support
end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
