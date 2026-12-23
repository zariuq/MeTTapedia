module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectivePrograms

/-!
# Presentations with an arbitrary effective supply of arrows and equations

There is no general test for filteredness of a program that prints
arrows. We can nevertheless compile its declarations. Read each
generator with the stages and the interpretation written there. Read
each parallel pair with the generator numbers of this very listing.
Search for a common receiver by the same rules as for finite diagrams.

Agreement with the written diagram requires that each offered arrow
and equation pass its local tests at some finite rank. The two
inventory theorems identify precisely the positions installed under
these assumptions. Filteredness is a separate mathematical hypothesis
in the limit theorem. The program and its execution do not require it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-- The arrow field of a receiving diagram, before interpreting any
generators or identifying any words. -/
def Target.field : Atom → Option Atom
  | .expression [.symbol "diagram",_,arrows]
  | .expression [.symbol "fragment",_,arrows,_] => some arrows
  | _ => none

theorem Target.written_field {t : Target} {file : String} {i : Nat} {raw : Atom}
    (ok : t.read file i = .ok raw) :
    ∃ x, field raw = some x ∧ t.arrows.read file i = .ok x := by
  cases t with
  | fragment vs es ns =>
    obtain ⟨ds,read,last⟩ := bind_ok ok
    cases Except.ok.inj last
    obtain _ | ⟨_,_ | ⟨edge,_ | ⟨_,_ | _⟩⟩⟩ :=
      Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
    exact ⟨_,rfl,edge⟩
  | diagram vs es =>
    obtain ⟨ds,read,last⟩ := bind_ok ok
    cases Except.ok.inj last
    obtain _ | ⟨_,_ | ⟨edge,_ | _⟩⟩ :=
      Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
    exact ⟨_,rfl,edge⟩

/-- In a generated diagram or a refinement the initial offer is the
empty path. An explicit supply has its own field. -/
def Form.fields : Atom → Option (Atom × Atom)
  | .expression [.symbol "generated",arrows] => some (arrows,.expression [.symbol "via"])
  | .expression [.symbol "refinements",target] =>
    (Target.field target).map fun a => (a,.expression [.symbol "via"])
  | .expression [.symbol "representatives",_,supply,target] =>
    (Target.field target).map fun a => (a,supply)
  | _ => none

theorem Form.written_fields {f : Form} {file : String} {i : Nat} {raw : Atom}
    (ok : f.read file i = .ok raw) :
    ∃ x s y, fields raw = some (x,s) ∧ f.supply file i = .ok s ∧
      f.arrows.read file i = .ok y ∧
      (x = y ∨ x = .expression [.symbol "presented",y,.expression [.symbol "equations"]]) := by
  cases f with
  | generated es =>
    obtain ⟨ds,read,last⟩ := bind_ok ok
    cases Except.ok.inj last
    obtain _ | ⟨edge,_ | _⟩ := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
    obtain ⟨y,chosen,h⟩ := Closure.bare_read edge
    exact ⟨_,_,y,rfl,rfl,Closure.captured_read chosen,h⟩
  | refinements t =>
    obtain ⟨a,read,last⟩ := bind_ok ok
    cases Except.ok.inj last
    obtain ⟨x,seen,edge⟩ := Target.written_field read
    obtain ⟨y,chosen,h⟩ := Closure.bare_read edge
    exact ⟨x,_,y,by simp [fields,seen],rfl,Closure.captured_read chosen,h⟩
  | representatives vs es supply t =>
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨s,offer,ok⟩ := bind_ok ok
    obtain ⟨a,read,last⟩ := bind_ok ok
    cases Except.ok.inj last
    obtain ⟨x,seen,edge⟩ := Target.written_field read
    obtain ⟨y,chosen,h⟩ := Closure.bare_read edge
    exact ⟨x,s,y,by simp [fields,seen],Closure.sample_of_read offer,Closure.captured_read chosen,h⟩

/-- The generators and the path equations are independent listings.
An unavailable law at i cannot erase generator i, or conversely. -/
def Closure.tables (c : Closure) (file : String) (i : Nat) : Decode Atom × Decode Atom :=
  match c.fields "presented" with
  | some [arrows,laws] => (arrows.sample file i,laws.sample file i)
  | _ =>
    let combined := c.sample file i
    ((fun a => (Form.entries a).1) <$> combined, (fun a => (Form.entries a).2) <$> combined)

theorem Closure.tables_of_read {c : Closure} {file : String} {i : Nat} {raw : Atom}
    (ok : c.read file i = .ok raw) :
    c.tables file i = (.ok (Form.entries raw).1,.ok (Form.entries raw).2) := by
  unfold tables
  split
  · rename_i arrows laws parts
    obtain ⟨ds,read,rfl⟩ := fields_read (by simp [records]) parts ok
    obtain _ | ⟨one,_ | ⟨two,_ | _⟩⟩ := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
    exact congrArg₂ Prod.mk (sample_of_read one) (sample_of_read two)
  · rw [sample_of_read ok]
    rfl

/-- A list of equations or the equation offered at this index. -/
def Form.equationAt (i : Nat) (a : Atom) : Decode Atom :=
  match a with
  | .expression [.symbol "listed",.expression [.symbol "offered",_,eq]] => .ok eq
  | .expression (.symbol "equations" :: rows) =>
    match rows[i]? with
    | some eq => .ok eq
    | none => .error "no equation at this index"
  | _ => .error "expected a listing of equations"

namespace Posed

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  {file family request : String} (p : Posed r lookup file family request)

/-- Projecting the generators and the representatives of a source
question separately preserves the simultaneous reading at every
index where the latter exists. Only an empty list of equations can
be elided. -/
theorem written_parts {i : Nat} {x : Inquiry}
    (read : FamilyInterpretation.named r lookup file family request i = .ok x) :
    p.question.sample file i = .ok x.question ∧
      ∃ a s b, Form.fields x.listing = some (a,s) ∧ p.form.supply file i = .ok s ∧
        p.form.arrows.sample file i = .ok b ∧
        p.form.arrows.tables file i = (.ok (Form.entries b).1,.ok (Form.entries b).2) ∧
        (a = b ∨ a = .expression [.symbol "presented",b,.expression [.symbol "equations"]]) :=
  by
    obtain ⟨formed,asked⟩ := p.written read
    obtain ⟨a,s,b,raw,supplied,found,same⟩ := Form.written_fields formed
    exact ⟨Closure.sample_of_read asked,a,s,b,raw,supplied,Closure.sample_of_read found,
      Closure.tables_of_read found,same⟩

#print axioms written_parts

/-- Read the fixed parts of a question once. The generators, equations
and offers of representatives are allowed to vary with the index. -/
structure PresentationData where
  question : Receiver.Request
  source : p.requestAt 0 = .ok question

def presentationData : Decode p.PresentationData := do
  let ⟨q,read⟩ ← seen (p.requestAt 0)
  return ⟨q,read⟩

def generator (i : Nat) : Decode Atom :=
  (p.form.arrows.tables file i).1 >>= Form.rowAt i

def equation (i : Nat) : Decode Atom :=
  (p.form.arrows.tables file i).2 >>= Form.equationAt i

namespace PresentationData

variable {p} (d : p.PresentationData)

def listing : Listing r lookup := .tested d.question.receiving (p.generator)

/-- Equations are indexed by their written position and the formation
rank of the terms and routes. A repeated successful check imposes the
same relation. -/
def laws : d.listing.Laws := fun n =>
  (p.equation n.unpair.1).toOption.bind (fun e => (d.listing.lawAt n.unpair.2 e).toOption)

def receiver : Receiver r lookup := d.listing.receiving d.laws

/-- No generator can enter the search without an authored arrow and
the two selected languages of its checked action. -/
theorem generator {n : Nat} {s : Step r d.listing.language}
    (found : d.listing.found n = some s) :
    ∃ row, p.generator n.unpair.1 = .ok row ∧
      Ends.read d.listing.language row = .ok s.toEnds := by
  obtain ⟨row,read,ends⟩ := bind_ok (d.listing.check_ends (d.listing.found_check found))
  exact ⟨row,read,ends⟩

/-- Complete local formation preserves the positions of all the
generators, including two occurrences of the same arrow. -/
theorem generator_positions
    (admits : ∀ i row, p.generator i = .ok row → ∃ k, (d.listing.check i k).isSome)
    (i : Nat) :
    (∃ row, p.generator i = .ok row) ↔
      ∃ k g, d.listing.generators (Nat.pair i k) = some g := by
  constructor
  · rintro ⟨row,read⟩
    obtain ⟨k,passes⟩ := admits i row read
    obtain ⟨m,_,s,found⟩ := d.listing.found_of_check passes
    refine ⟨m,⟨⟨s.source,.inr ⟨_,s,found,.inl rfl⟩⟩,⟨s.target,.inr ⟨_,s,found,.inr rfl⟩⟩,s⟩,?_⟩
    exact d.listing.generators_iff.mpr ⟨found,rfl,rfl⟩
  · rintro ⟨k,g,here⟩
    obtain ⟨row,read,_⟩ := d.generator (d.listing.generators_iff.mp here).1
    exact ⟨row,by simpa only [Nat.unpair_pair] using read⟩

theorem law {n : Nat} {e : d.listing.Law} (found : d.laws n = some e) :
    ∃ x, p.equation n.unpair.1 = .ok x ∧ d.listing.lawAt n.unpair.2 x = .ok e := by
  obtain ⟨x,seen,read⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨x,to_option.mp seen,to_option.mp read⟩

/-- The only relations are the declared equations, with both words
checked for endpoints and agreement on every operation. -/
theorem equation_positions
    (admits : ∀ i x, p.equation i = .ok x → ∃ k e, d.listing.lawAt k x = .ok e)
    (i : Nat) :
    (∃ x, p.equation i = .ok x) ↔ ∃ k e, d.receiver.shape.equations (Nat.pair i k) = some e := by
  constructor
  · rintro ⟨x,read⟩
    obtain ⟨k,e,ok⟩ := admits i x read
    refine ⟨k,e.val,Option.map_eq_some_iff.mpr ⟨e,?_,rfl⟩⟩
    simp [laws,read,ok,Except.toOption]
  · rintro ⟨k,e,ok⟩
    obtain ⟨pair,found,_⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨x,read,_⟩ := d.law found
    exact ⟨x,by simpa only [Nat.unpair_pair] using read⟩

/-- A rank bounds the inspection of the written request, independently
of either the proof search or the indices of its offered images. -/
def choices : RuleSearch.Alternatives d.receiver.Problem
    (fun _ => d.receiver.family.Goal) where
  offer k := (d.receiver.problem k d.question).toOption
  program _ := d.receiver.family.fourRules
  asks b := [.batch b.batch]

def program := d.choices.compile

instance : Finite d.program.Site := inferInstanceAs (Finite d.choices.compile.Site)

theorem search :
    (∃ n, d.program.search .start n) ↔
      ∃ k b, d.receiver.problem k d.question = .ok b ∧
        ∃ n, d.receiver.family.fourRules.search (.batch b.batch) n := by
  refine d.choices.search.trans ?_
  refine exists_congr fun k => exists_congr fun b => and_congr to_option ?_
  simp only [choices,List.forall_mem_singleton]

/-- The proof about the limit uses filteredness, not a syntactic
classification of the function that offers the next arrow. -/
theorem ind_transform (cones : d.receiver.shape.Supported)
    (support : ∀ k b, d.receiver.problem k d.question = .ok b → b.batch.onlyPaths = false →
      d.receiver.family.CofinalSupport) :
    (∃ n, d.program.search .start n) ↔
      ∃ k b, d.receiver.problem k d.question = .ok b ∧
        d.receiver.family.Derivable d.receiver.free cones b.batch := by
  refine d.search.trans (exists_congr fun k => exists_congr fun b => and_congr_right fun read => ?_)
  exact d.receiver.family.compile_iff_derivable d.receiver.free cones _
    (Receiver.problem_settled read) (support k b read)

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (o : Obj) (prior : G)

/-- Whether the diagram is filtered or not, every successful run
executes the batch under one common installation. -/
theorem one_installation :
    CallFirings.Live.Answers d.program.entry X o prior .start () ↔
      ∃ k b, d.receiver.problem k d.question = .ok b ∧
        let F := d.receiver.family
        ∃ v : b.batch.toSupport.Reception, (F.input v.stage).Witnessed ∧
          ∃ cs : Fin b.asks.length → (F.input v.stage).Claim,
            (∀ e, F.Received v.images (b.asks.get e) v.stage v.maps (cs e) ∧
              Receiving.positive (F.input v.stage).program (cs e)) ∧
            (F.input v.stage).program.executePlans X o prior cs := by
  refine (d.program.executes X o prior _).symm.trans (d.search.trans ?_)
  exact exists_congr fun k => exists_congr fun b => and_congr_right fun _ =>
    d.receiver.family.common_execution X o prior b.batch

#print axioms generator_positions
#print axioms equation_positions
#print axioms ind_transform
#print axioms one_installation

end PresentationData
end Posed
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
