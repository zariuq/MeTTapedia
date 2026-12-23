module

public import Mettapedia.GSLT.Compilation.Correctness.ProgramAlternatives
public import Mettapedia.GSLT.Compilation.Correctness.Families.IndTransform

/-!
# One program for a question over a listed family

A selection of a receiving component can itself require search. The
request starts with a question in a module, before any component or
interpretation has been picked. Open a reading, then make one move of
its program at a time. The ordinary Transform queue interleaves these
moves with attempts to open other readings.

The result gives one installation of a common stage for the entire
batch. The comparison with the simpler numerical search uses the
meaning of the question. It does not identify their search orders.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Posed

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  {file family request : String} (p : Posed r lookup file family request)

/-- A component together with the stages and the question read in it. -/
structure Reading where
  part : Component
  selected : Accepted p part

/-- The two choices of component (an indexed listing, or a singleton
arrival) and the work spent on reading it vary independently. -/
def offer (n : Nat) : Option p.Reading := do
  let c ← (p.components n.unpair.1)[n.unpair.2.unpair.1]?
  let a ← (Accepted.find p c n.unpair.2.unpair.2).toOption
  return ⟨c,a⟩

theorem offered (test : p.Reading → Prop) :
    (∃ n a, p.offer n = some a ∧ test a) ↔
      ∃ i, ∃ c ∈ p.components i, ∃ k a, Accepted.find p c k = .ok a ∧ test ⟨c,a⟩ := by
  constructor
  · rintro ⟨n,a,ok,seen⟩
    obtain ⟨c,here,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj ok
    exact ⟨_,c,List.mem_of_getElem? here,_,b,to_option.mp read,seen⟩
  · rintro ⟨i,c,mem,k,a,read,seen⟩
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    exact ⟨Nat.pair i (Nat.pair j k),⟨_,a⟩,by simp [offer,hj,read,Except.toOption],seen⟩

abbrev Task (t : p.Reading) := t.selected.diagram.receiver.family.Goal

def choices : RuleSearch.Alternatives p.Reading p.Task where
  offer := p.offer
  program s := s.selected.program
  asks s := [.batch s.selected.problem.batch]

def program := p.choices.compile

instance : Finite p.program.Site :=
  inferInstanceAs (Finite p.choices.compile.Site)

/-- Each successful run gives a single accepted interpretation of
the whole question. All arrows commute at that choice of images. -/
theorem program_compile :
    (∃ n, p.program.search .start n) ↔
      ∃ i, ∃ c ∈ p.components i, ∃ k a, Accepted.find p c k = .ok a ∧ a.Holds := by
  refine p.choices.search.trans ?_
  refine Iff.trans ?_ (p.offered fun s => s.selected.Holds)
  refine exists_congr fun n => exists_congr fun s => and_congr_right fun _ => ?_
  simpa only [choices,List.forall_mem_singleton] using s.selected.program_compile

theorem agrees : (∃ n, p.program.search .start n) ↔ ∃ k, p.search k :=
  p.program_compile.trans p.compile.symm

/-- The extra premise concerns only questions about inference rules.
A question about states in the operational colimit uses the path
semantics of every accepted reading, including interpretations that
replace a step with a path. -/
theorem ind_transform
    (support : ∀ i, ∀ c ∈ p.components i, ∀ k a, Accepted.find p c k = .ok a →
      a.problem.batch.onlyPaths = false → a.diagram.receiver.family.CofinalSupport) :
    (∃ n, p.program.search .start n) ↔
      ∃ i, ∃ c ∈ p.components i, ∃ k a, Accepted.find p c k = .ok a ∧
        let R := a.diagram.receiver
        R.family.Derivable R.free a.diagram.cones a.problem.batch := by
  refine p.program_compile.trans (exists_congr fun i => exists_congr fun c =>
    and_congr_right fun mem => exists_congr fun k => exists_congr fun a =>
      and_congr_right fun found => ?_)
  exact a.program_compile.symm.trans (a.ind_transform (support i c mem k a found))

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (o : Obj) (prior : G)

theorem executes :
    CallFirings.Live.Answers p.program.entry X o prior .start () ↔
      ∃ i, ∃ c ∈ p.components i, ∃ k a, Accepted.find p c k = .ok a ∧ a.Holds :=
  (p.program.executes X o prior _).symm.trans p.program_compile

/-- One successful search chooses one source reading and one receiving
stage. Each occurrence of a question has its own position in the
execution, even when two of the questions coincide. -/
theorem one_installation :
    (∃ n, p.program.search .start n) ↔
      ∃ i, ∃ c ∈ p.components i, ∃ k a, Accepted.find p c k = .ok a ∧
        let F := a.diagram.receiver.family
        let b := a.problem.batch
        ∃ v : b.toSupport.Reception, (F.input v.stage).Witnessed ∧
          ∃ cs : Fin b.asks.length → (F.input v.stage).Claim,
            (∀ e, F.Received v.images (b.asks.get e) v.stage v.maps (cs e) ∧
              Receiving.positive (F.input v.stage).program (cs e)) ∧
            (F.input v.stage).program.executePlans X o prior cs := by
  refine p.program_compile.trans (exists_congr fun i => exists_congr fun c =>
    and_congr_right fun _ => exists_congr fun k => exists_congr fun a =>
      and_congr_right fun _ => ?_)
  exact a.program_compile.symm.trans
    (a.diagram.receiver.family.common_execution X o prior a.problem.batch)

#print axioms ind_transform
#print axioms one_installation
#print axioms program_compile
#print axioms agrees
#print axioms executes

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Posed
