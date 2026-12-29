module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Controls
public import Mettapedia.GSLT.Compilation.AnswerSearch.Occurrences
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution

/-!
# Why the compilation hypotheses matter

A proof address, an answer value and a choice of first answer have
different jobs. The examples distinguish them. Each example exhibits
an actual computation or an independently given derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Boundaries

open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

namespace Choices

inductive Job where
  | inputs | pick | mixed
open Job

def page : Definition Job Bool
  | inputs => .alt (.give true) (.give true)
  | pick => .alt (.give true) (.give false)
  | mixed => .use inputs fun _ => .one pick .give

abbrev allReports := Reported (page.step .either)

private theorem pair :
    allReports inputs (.done [true,true]) ∧ allReports pick (.done [true,false]) ∧
    allReports pick (.done [false,true]) := by
  unfold allReports
  rw [Definition.unfold_at page .either inputs, Definition.unfold_at page .either pick]
  exact ⟨Or.inl ⟨[true],[true],Or.inr rfl,Or.inr rfl,rfl⟩,
    Or.inl ⟨[true],[false],Or.inr rfl,Or.inr rfl,rfl⟩,
    Or.inr ⟨rfl,[false],[true],Or.inr rfl,Or.inr rfl,rfl⟩⟩

private theorem chosen {x y : Bool} (picked : allReports pick (.done [x,y])) :
    (Clause.one pick Clause.give).read .either allReports (.done [x]) :=
  Search.bind_done.mpr ⟨[x],⟨_,Or.inr picked,rfl⟩,[x],[],Or.inr rfl,rfl,rfl⟩

theorem independent :
    page.Ends .either mixed {true,false} ∧ page.Ends .written mixed {true,true} ∧
    ¬Coherent allReports := by
  refine ⟨⟨[true,false],?_,rfl⟩,(compiled_iff ..).mpr ⟨[true,true],2,rfl,rfl⟩,?_⟩
  · rw [Definition.unfold_at page .either mixed]
    exact Search.bind_done.mpr ⟨_,Or.inr pair.1,[true],[false],chosen pair.2.1,
      ⟨[false],[],chosen pair.2.2,rfl,rfl⟩,rfl⟩
  · intro coherent
    have e := coherent.winner pick (xs := [true]) (ys := [false])
      ⟨_,pair.2.1,rfl⟩ ⟨_,pair.2.2,rfl⟩
    cases e

theorem independent_counts :
    ∃ F, Resolution page .either (page mixed) F ∧
      Nat.card {t // F true t} = 1 ∧ Nat.card {t // F false t} = 1 := by
  obtain ⟨F,h,c⟩ := (possible_counts ..).mp ((compile_iff ..).mpr independent.1)
  exact ⟨F,h,by rw [← (c true).2.1];simp,by rw [← (c false).2.1];simp⟩

end Choices

namespace Addresses

open Hosting.Premises.CallReturn

def source : Program Unit Bool Unit Unit where
  entry _ _ b := b = .yield true
  holds _ := True

def repeated : List (Unit × Body Unit Bool Unit) := [((),.yield true),((),.yield true)]

def doubled : Definition Unit Bool := fun _ => Calls.alternatives (fun _ => True) repeated

/-- Extensional coverage and no invention of rows hold. Reusing the
same address twice still gives two results from a single source proof. -/
theorem duplicate_address :
    (∀ i b, (i,b) ∈ repeated ↔ source.entry () i b) ∧ ¬(repeated.map Prod.fst).Nodup ∧
    doubled.Ends .written () {true,true} ∧
    (∃! t, Evaluation source (.call ()) true t) := by
  refine ⟨by rintro ⟨⟩ b; simp [repeated,source],by simp [repeated],
    (compiled_iff ..).mpr ⟨[true,true],1,rfl,rfl⟩,?_⟩
  refine ⟨_,.enter (r := ()) (b := .yield true) rfl (.yield _),?_⟩
  intro trace h
  cases h with
  | enter e child =>
    obtain rfl : _ = Body.yield true := e
    cases child
    rfl

/-- A finite input/output signature by itself gives no finite list of
applicable rules. Here the parameter of a supplied fact is unconstrained. -/
def anyNumber : Program Unit Nat Unit Nat where
  entry _ i b := b = .yield i
  holds _ := True

theorem no_menu : ¬Nonempty (Calls.Menu anyNumber) := by
  rintro ⟨m⟩
  obtain ⟨n,fresh⟩ := Finset.exists_notMem ((m.rows ()).map Prod.fst).toFinset
  apply fresh
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(n,.yield n),(m.mem ..).mpr rfl,rfl⟩)

end Addresses

namespace Decoding

open Mettapedia.Languages.MeTTa.PeTTa
open PeTTaExecution CompletedEquations

def ambiguous : Layout Unit Bool where
  head _ := "colour"
  inputs _ := []
  encode _ := .symbol "red"

def oneColour : SpaceSemantics.Program where
  declarations := []
  equations := [⟨"colour",[],.symbol "red"⟩]

def red : Definition Unit Bool := fun _ => .give true

theorem matched : Implements ambiguous oneColour (compile red) where
  arity _ := ⟨rfl,rfl,rfl,List.mem_cons_self⟩
  rows _ := by
    simp [Layout.rows, ambiguous, oneColour, Eval.clauses, compile, red, translate,
      SpaceSemantics.matchValue.matchValues]
    exact .one (.literal rfl)

/-- All local execution checks hold. With a non-injective reader the
same PeTTa run can be read back as the *wrong* singleton. -/
theorem ambiguous_result (w : World) :
    ReturnsBag ambiguous oneColour () w {false} w ∧ ¬red.Ends .written () {false} := by
  have done : (compile red).runs .written () (.done [true]) := (end_iff ..).mpr ⟨1,rfl⟩
  refine ⟨⟨_,matched.forward done w,rfl⟩,?_⟩
  intro wrong
  obtain ⟨xs,g,e⟩ := (compile_iff ..).mpr wrong
  rw [unique_end _ _ g done] at e
  simp at e

end Decoding

end Mettapedia.GSLT.Compilation.AnswerSearch.Boundaries
