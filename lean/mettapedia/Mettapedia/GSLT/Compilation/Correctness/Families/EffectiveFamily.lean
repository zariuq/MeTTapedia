module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveSource
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveDiagrams

/-!
# The growing table as a listing

Every stage of the successor diagram has the same declarations, so its
label without rows acts as the identity on questions. The arrows still
have an effect on the answers: the permissions of a later stage include
the new rows.

An interpretation of whole proofs also respects each rule and each
permission. Hence no arrow of this listing needs a test of its own, and
every finite part of the listing has a cone.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open DependentJudgments PresentedRoutes IndCompiler IndCompiler.Contextual
open Program (Reads Reading)
open LbnfDecode (Decode)

namespace Receiving

/-- It is enough to know the image of every sequent that has a proof. -/
theorem PositiveImages.of_closed {A B : Program} {a : ActionOf A B} {R : Reading B}
    (h : ∀ q, A.closed q → Reads R (a.claim q)) : PositiveImages a R where
  site i _ Γ hs σ ready ok := h ⟨_,ok⟩ (Program.closed_by_instance
    (Motion.instance_mono A.root (fun _ ⟨ok,known⟩ => ⟨ok,known.1⟩) ⟨i,_,Γ,hs,σ,rfl,ready⟩))
  extra q _ granted premises _ :=
    h q (Program.closed_by_use granted fun p mem => (premises p mem).1)

/-- Every judgment of the program is found under its own name. -/
def ownNames (A : Program) : Bool :=
  (List.finRange A.root.judgments.length).all fun i =>
    decide (targetIndex A (A.root.judgments.get i).header.name = some i)

/-- A label without rows is the identity between two stages of one theory. -/
theorem action_identity {A : Program} (names : ownNames A) (ss : List Service) {h : Hop}
    (sorts : h.sorts = []) (ops : h.ops = []) (modes : h.modes = []) :
    action h A {A with services := ss} = some (OpenAction.identity A.root.judgments) := by
  refine action_iff.mpr ⟨OperatorSubstitution.registry_identity _ sorts ops,fun i => ?_⟩
  have named : binding h (A.root.judgments.get i) =
      ⟨(A.root.judgments.get i).header.name,(A.root.judgments.get i).count,none⟩ := by
    rw [binding,modes]
    rfl
  refine portCall_iff.mpr ?_
  rw [named]
  exact ⟨rfl,of_decide_eq_true (List.all_eq_true.mp names i (List.mem_finRange i)),
    by simp [compatible,OpenAction.identity],rfl⟩

end Receiving

namespace GrowingTable.Chain

variable {ν : Names} {r : ModuleGrammar.Reader} {lookup : String → Option Document} {file : String}
  (c : Chain ν r lookup file)

abbrev stageAt (n : Nat) : Submission := c.stages.input ((Successors.graph label).point n)

theorem keeps {i j : (Successors.graph label).Index} (u : i ⟶ j) {q : (c.stages.input i).Claim}
    (proof : (c.stages.input i).program.closed q) : (c.stages.input j).program.closed q := by
  obtain ⟨f,eq⟩ := (images_iff _ _ _).mp (c.stages.all_images (Successors.graph label).free u)
  have moved := (systems.map f).holds ((Program.closed_iff _ q).mp proof)
  rw [eq] at moved
  exact (Program.closed_iff _ _).mpr moved

/-- The action on declarations. All stages have the same ones. -/
def move (n : Nat) : Receiving.ActionOf (c.stageAt n).program (c.stageAt (n+1)).program :=
  ⟨OpenAction.identity _,TypedDiagram.identity_typed (c.stageAt n)⟩

theorem move_claim (n : Nat) (q : (c.stageAt n).Claim) : (c.move n).claim q = q :=
  Subtype.ext (OpenAction.identity_sequent _)

theorem move_images (n : Nat) :
    Receiving.PositiveImages (c.move n) (.any (c.stageAt (n+1)).program) :=
  .of_closed fun q proof => .proved (by
    rw [c.move_claim]
    exact c.keeps ((Paths.of _).map
      (show (Successors.graph label).Link ⟨n⟩ ⟨n+1⟩ from ⟨n,label n,rfl⟩)) proof)

theorem move_open (n : Nat) : Receiving.OpenInterpretation (c.move n) := by
  refine (Positive.open_iff_images _).mpr ?_
  rw [show (c.move n).claim = id from funext (c.move_claim n)]
  exact c.stages.all_images (Successors.graph label).free ((Paths.of _).map
    (show (Successors.graph label).Link ⟨n⟩ ⟨n+1⟩ from ⟨n,label n,rfl⟩))

/-- The interpretation written at an index. It is the identity on
declarations, and each of its rules and permissions has an image. -/
def step (names : Receiving.ownNames c.start.submission.program) (n : Nat) :
    Interpreted r (c.stageAt n) (c.stageAt (n+1)) (label n) where
  hop := ⟨nowhere,nowhere,label n,[],[],[],[]⟩
  read := by simp [Receiving.readHop,label,fields,Receiving.unique,bind,Except.bind,pure,Except.pure]
  action := c.move n
  acts := Receiving.action_identity (A := (c.stageAt n).program) names _ rfl rfl rfl
  images := c.move_images n

/-- The language at each address. The written stages of the chain have
the ones that their offers install. -/
def language (v : Vertex) : Decode Submission :=
  match v.indices with
  | [n] => if v = entry ν file n then .ok (c.stageAt n) else FamilyReading.submit r lookup v.site
  | _ => FamilyReading.submit r lookup v.site

theorem language_entry (n : Nat) : c.language (entry ν file n) = .ok (c.stageAt n) := by
  change (if entry ν file n = entry ν file n then _ else _) = _
  exact ite_eq_left rfl

theorem stands {v : Vertex} {x : Submission} (ok : c.language v = .ok x) :
    Stands r lookup v.site x := by
  unfold language at ok
  split at ok
  · split at ok
    · rename_i n _ here
      cases Except.ok.inj ok
      rw [here]
      exact ⟨c.start.document,c.start.selected,c.installed n⟩
    · exact .submitted ok
  · exact .submitted ok

def place (n : Nat) : Place c.language := ⟨entry ν file n,c.stageAt n,c.language_entry n⟩

theorem ends (n : Nat) :
    Ends.read c.language (arrowRow ν file n) = .ok ⟨c.place n,c.place (n+1),label n⟩ := by
  have here (k : Nat) : Place.read c.language (entry ν file k) = .ok (c.place k) :=
    Place.read_iff.mpr rfl
  simp [Ends.read,arrowRow,fields,point_read,here,bind,Except.bind,pure,Except.pure]

variable (names : Receiving.ownNames c.start.submission.program) (stages : List Vertex)
  {row : Nat → Decode Atom} (written : ∀ n, row n = .ok (arrowRow ν file n))

def listing : Listing r lookup where
  language := c.language
  stands := c.stands
  stages := stages
  row := row
  check n _ := some ⟨⟨c.place n,c.place (n+1),label n⟩,c.step names n⟩
  check_ends := by
    intro n k s ok
    cases Option.some.inj ok
    rw [written]
    exact c.ends n

theorem supported (inside : ∀ v ∈ stages, ∃ n, v = entry ν file n) :
    (c.listing names stages written).graph.presentation.Supported := by
  refine Listing.supported_of_chain _ (entry ν file) ?_ inside ?_ fun _ => ⟨0,rfl⟩
  · intro m n eq
    have same : [m] = [n] := congrArg Vertex.indices eq
    simpa using same
  · intro n e ok
    have first := (c.listing names stages written).check_ends (i := n) (k := 0) rfl
    cases Except.ok.inj (ok.symm.trans first)
    exact ⟨rfl,rfl⟩

theorem listing_open : (c.listing names stages written).Open := by
  intro n s ok
  cases Option.some.inj (Listing.found_check _ ok)
  exact c.move_open _

end GrowingTable.Chain

#print axioms Receiving.PositiveImages.of_closed
#print axioms Receiving.action_identity
#print axioms GrowingTable.Chain.listing
#print axioms GrowingTable.Chain.supported
#print axioms GrowingTable.Chain.listing_open

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
