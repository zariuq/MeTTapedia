module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CompositeMaps

/-!
# From a choice of written maps to a single Transform program

A family can state a map directly, compare it with another map,
or offer one at each index. The questions, their order, and all their
origins precede the choice of a receiver. The compiler chooses one
map for the batch. It then invokes the compiled rules of its tip.
The result for these positive visits grants no authority to infer a
formula about all future stages.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (ActionOf positive)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Route followedBy followed_claim agree_iff_claims)

open Mettapedia.GSLT.FamilyInterpretation.Positive (Received)
open Mettapedia.GSLT.FamilyInterpretation.Positive.Family (answers)

/-- The selected declaration fixes the question before any supplier
is sampled. Its first available entry need not be at index zero. -/
structure Request (r : ModuleGrammar.Reader) (lookup : String → Option Doc)
    (file family request : String) extends Located r lookup file family request where
  asked : Atom
  fixed : question.constant file = .ok asked

namespace Request

def find (r : ModuleGrammar.Reader) (lookup : String → Option Doc)
    (file family request : String) : Decode (Request r lookup file family request) := do
  let p ← Located.find r lookup file family request
  let ⟨q,here⟩ ← seen (p.question.constant file)
  return ⟨p,q,here⟩

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
    {file family request : String} (p : Request r lookup file family request)

theorem constant (i : Nat) :
    p.question.sample file i = .ok p.asked :=
  Closure.sample_of_constant p.fixed i

/-- If the simultaneous reading has a value, this is its own listing
and the question still has its original meaning. -/
theorem reading {i : Nat} {q : Inquiry} (read : named r lookup file family request i = .ok q) :
    p.listing.sample file i = .ok q.listing ∧ q.question = p.asked := by
  obtain ⟨left,right⟩ := p.sampled read
  exact ⟨left,Except.ok.inj (right.symm.trans (p.constant i))⟩

def atRank (i : Choices) (k : Nat) : Decode (Selected r lookup) :=
  selection r lookup k p.asked i (k+1) (.written file p.listing)

def choose (n : Nat) : Option Received := do
  let d ← (p.atRank (choices n.unpair.1) n.unpair.2).toOption
  d.images.batch p.asked

theorem chosen {n : Nat} {b : Received} :
    p.choose n = some b ↔
      ∃ d, p.atRank (choices n.unpair.1) n.unpair.2 = .ok d ∧ d.images.batch p.asked = some b := by
  refine Option.bind_eq_some_iff.trans (exists_congr fun d => and_congr to_option Iff.rfl)

theorem origin {n : Nat} {b : Received} (ok : p.choose n = some b) :
    b.questions.length = (TypedDiagram.questions p.asked).length ∧
      ∃ v, submit r lookup v = .ok b.site := by
  obtain ⟨d,_,read⟩ := p.chosen.mp ok
  obtain ⟨site,count⟩ := d.images.ordered read
  exact ⟨count,d.tip.address.site,site.symm ▸ d.tip.found⟩

def program := Received.program p.choose

instance : Finite p.program.Site := inferInstanceAs (Finite (Received.program p.choose).Site)

/-- Every interpretation and every local plan can occur at a different
rank. Successful questions nevertheless share the actual installation. -/
theorem compile_iff :
    (∃ n, p.program.search .start n) ↔
      ∃ i k d b, p.atRank i k = .ok d ∧ d.images.batch p.asked = some b ∧
        b.site = d.tip.input ∧ ∀ q ∈ b.questions, answers b.site.program q := by
  refine (Received.search p.choose).trans ?_
  constructor
  · rintro ⟨n,b,ch,ok⟩
    obtain ⟨d,seen,read⟩ := p.chosen.mp ch
    exact ⟨_,_,d,b,seen,read,(d.images.ordered read).1,ok⟩
  · rintro ⟨i,k,d,b,seen,read,_,ok⟩
    obtain ⟨j,rfl⟩ := choices_reach i
    exact ⟨Nat.pair j k,b,p.chosen.mpr ⟨d,by simpa only [Nat.unpair_pair] using seen,read⟩,ok⟩

theorem execution_iff {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    CallFirings.Live.Answers p.program.entry X o prior .start () ↔
      ∃ n b, p.choose n = some b ∧ b.site.Witnessed ∧
        (∃ v, submit r lookup v = .ok b.site) ∧
        b.questions.length = (TypedDiagram.questions p.asked).length ∧
        (∀ q ∈ b.questions, positive b.site.program q) ∧
        b.site.program.executePlans X o prior b.questions.get := by
  refine (Received.execution p.choose X o prior).trans
    (exists_congr fun n => exists_congr fun b => and_congr_right fun yes => ?_)
  rw [and_iff_right (p.origin yes).1,and_iff_right (p.origin yes).2]

/-- A positive answer is supported by one of the checked maps,
independently of the proof choices made during the run. -/
theorem answers_iff :
    (∃ n, p.program.search .start n) ↔
      ∃ i k d, p.atRank i k = .ok d ∧ d.images.answered p.asked := by
  rw [p.compile_iff]
  constructor
  · rintro ⟨i,k,d,a,offered,read,_,done⟩
    exact ⟨i,k,d,offered,a,read,done⟩
  · rintro ⟨i,k,d,offered,a,read,done⟩
    exact ⟨i,k,d,a,offered,read,(d.images.ordered read).1,done⟩

variable {otherFile otherFamily otherName : String}
  (next : Request r lookup otherFile otherFamily otherName)

/-- A continuation of one actual offer of the source file.
Only declaration data enter this test. The next question can have a
different name and the continuation can omit the intermediate tip. -/
def Continues (d : Selected r lookup) : Prop :=
  ∃ (i : Choices) (k : Nat) (g : Selected r lookup) (h : Leg d.tip g.tip),
    d.compose g h = (next.atRank i k) ∧ (next.atRank i k).isOk

/-- Each number is checked at its own declaration. The continuation
witness is found from the proposed routes, including their suffixes. -/
theorem continued {i : Choices} {k : Nat} {raw extra : Field} {d g : Selected r lookup}
    (given : (Field.written otherFile next.listing).view k i.index =
      .ok ("postcompose",[raw,extra]))
    (origin : selection r lookup k next.asked i k raw = .ok d)
    (last : mapAt r lookup k none (k+1) extra = .ok g)
    (ok : (d.join g k).isOk) : next.Continues d := by
  have action : next.atRank i k = d.join g k := by
    rw [atRank,selection,given]
    simp only [bind,Except.bind,origin,last]
  cases result : d.join g k with
  | error msg => rw [result] at ok; contradiction
  | ok t =>
    obtain ⟨h,_,stops,valid,rfl⟩ := d.joined result
    refine ⟨i,k,g,h,?_,by rw [action]; exact ok⟩
    rw [action,result,Transfer.compose,stops,valid]
    rfl

theorem carry (same : p.asked = next.asked)
    (slots : ∀ i k d, p.atRank i k = .ok d →
      Positive.Family.Origins.slots d.domain.origins.name d.domain.origins.stage p.asked)
    (extension : ∀ i k d, p.atRank i k = .ok d → next.Continues d)
    (done : ∃ n, p.program.search .start n) :
    ∃ n, next.program.search .start n := by
  obtain ⟨i,k,d,here,known⟩ := p.answers_iff.mp done
  obtain ⟨j,l,g,h,choice,ok⟩ := extension i k d here
  cases result : next.atRank j l with
  | error msg => rw [result] at ok; contradiction
  | ok t =>
    obtain ⟨_,_,rfl⟩ := d.composed g (choice.trans result)
    apply next.answers_iff.mpr
    rw [← same]
    exact ⟨j,l,_,result,d.images.follow_answered h (slots i k d here) known⟩

#print axioms choices_reach
#print axioms carry
#print axioms continued
#print axioms reading
#print axioms origin
#print axioms compile_iff
#print axioms execution_iff

end Request

end Mettapedia.GSLT.FamilyInterpretation.Cospan
