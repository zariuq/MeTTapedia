module

public import Mettapedia.GSLT.Compilation.Correctness.Families.ReceivingRoutes
public import Mettapedia.Data.List.OptionMapM

/-!
# Joining a question along compatible legs

The question keeps its own origins. An interpretation acts on
each part before the receiver identifies its caller slots. Agreement
on generators gives the same assembled questions, including repeated
occurrences of a hypothesis, irrespective of how a leg was factored.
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

open QuestionContexts (Statement Combined assemble assemble_iff)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Received)

variable {r : ModuleGrammar.Reader} {L : Vertex → Decode Submission}
    {b : Part r L} {tip z : Place L}

namespace Part.Cone

variable (c : b.Cone tip)

def atIndex (i : Fin b.sites.length) := c.leg (b.sites.get i) (List.get_mem b.sites i)

def sent (ps : List (Σ i, Statement (b.origins.stage i).program)) :
    List (Statement tip.input.program) :=
  ps.map fun x => x.2.image (c.atIndex x.1).action

def ask : b.origins.Written → Option tip.input.Claim
  | .whole i q => some ((c.atIndex i).action.claim q)
  | .parts ps => assemble (c.sent ps)

theorem ask_agree {d : b.Cone tip} (same : c.agree d) (w : b.origins.Written) :
    c.ask w = d.ask w := by
  have act := (c.agree_iff d).mp same
  cases w with
  | whole i q => exact congrArg some (act _ (List.get_mem b.sites i) q)
  | parts ps =>
    refine congrArg assemble (List.map_congr_left ?_)
    exact fun x _ => Statement.ext (act _ (List.get_mem b.sites x.1) x.2.claim) rfl

theorem sent_follow (h : Leg tip z) (ps : List (Σ i, Statement (b.origins.stage i).program)) :
    (c.follow h).sent ps = (c.sent ps).map (Statement.image h.action) := by
  simp only [sent,List.map_map]
  exact List.map_congr_left fun x _ => Statement.ext
    ((c.atIndex x.1).then_claim h x.2.claim) rfl

/-- Distinctions only matter between slots of the same name.
Caller slots with different labels are always distinct. -/
theorem follow_ask (h : Leg tip z) {w : b.origins.Written} {q : tip.input.Claim}
    (read : c.ask w = some q)
    (apart : ∀ ps, w = .parts ps → ∀ v, QuestionContexts.gathered (c.sent ps) = .ok v →
      v.1.KeepsApart h.action) :
    (c.follow h).ask w = some (h.action.claim q) := by
  cases w with
  | whole i question =>
    cases Option.some.inj read
    exact congrArg some ((c.atIndex i).then_claim h question)
  | parts ps =>
    rw [ask,c.sent_follow]
    exact assemble_iff.mpr ((assemble_iff.mp read).image_of_keepsApart (apart ps rfl))

/-- The receiving language is fixed before any premise is selected. -/
def batch (raw : Atom) : Option Received := do
  let ws ← (b.origins.batch raw).toOption
  let qs ← ws.mapM c.ask
  return ⟨tip.input,qs⟩

theorem batch_agree {d : b.Cone tip} (same : c.agree d) (raw : Atom) :
    c.batch raw = d.batch raw := by
  unfold batch
  rw [funext (c.ask_agree same)]

theorem ordered {raw : Atom} {a : Received} (read : c.batch raw = some a) :
    a.site = tip.input ∧ a.questions.length = (TypedDiagram.questions raw).length := by
  obtain ⟨ws,source,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨qs,here,read⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj read
  refine ⟨rfl,?_⟩
  have orig := Mettapedia.Data.List.mapM_success_forall₂ (b.origins.read)
    (TypedDiagram.questions raw) ws (to_option.mp source)
  exact (Mettapedia.Data.List.option_mapM_forall₂ _ _ _ here).length_eq.symm.trans orig.length_eq.symm


def answered (raw : Atom) : Prop :=
  ∃ a, c.batch raw = some a ∧ ∀ q ∈ a.questions, Positive.Family.answers a.site.program q

/-- All the local contexts are joined before the questions are posed
to the common stage. An extension carries answers occurrence by
occurrence, without requiring the same derivation in the new language. -/
theorem follow_answered {raw : Atom} (h : Leg tip z)
    (slots : Positive.Family.Origins.slots b.origins.name b.origins.stage raw)
    (ok : c.answered raw) : (c.follow h).answered raw := by
  obtain ⟨a,reading,done⟩ := ok
  obtain ⟨ws,here,reading⟩ := Option.bind_eq_some_iff.mp reading
  obtain ⟨qs,each,reading⟩ := Option.bind_eq_some_iff.mp reading
  cases Option.some.inj reading
  have explicit := b.origins.checked_parts slots (to_option.mp here)
  have answered (w) (m : w ∈ ws) :
      ∃ q, (c.follow h).ask w = some q ∧ Positive.Family.answers z.input.program q := by
    obtain ⟨q,read⟩ := Mettapedia.Data.List.option_mapM_input _ _ each w m
    have mem : q ∈ qs := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
      have reach := Mettapedia.Data.List.option_mapM_getElem? _ each i.val
      rw [List.getElem?_eq_getElem i.isLt] at reach
      exact List.mem_of_getElem? (reach.symm.trans read)
    refine ⟨h.action.claim q,c.follow_ask h read ?_,h.send (done q mem)⟩
    rintro ps shape _ formed
    have good := explicit w m ps shape
    exact .of_injective (QuestionContexts.gathered_unique (by
      intro x member
      obtain ⟨p,orig,rfl⟩ := List.mem_map.mp member
      exact good p orig) formed)
  obtain ⟨cs,formed⟩ := Mettapedia.Data.List.option_mapM_exists (c.follow h).ask ws
    (fun w m => (answered w m).imp fun _ h => h.1)
  refine ⟨⟨z.input,cs⟩,Option.bind_eq_some_iff.mpr ⟨ws,here,?_⟩,?_⟩
  · exact Option.bind_eq_some_iff.mpr ⟨cs,formed,rfl⟩
  · intro q mem
    obtain ⟨w,old,place⟩ := Mettapedia.Data.List.option_mapM_origin _ _ _ formed q mem
    obtain ⟨_,same,succeed⟩ := answered w old
    cases Option.some.inj (same.symm.trans place)
    exact succeed

#print axioms follow_answered
#print axioms ask_agree
#print axioms follow_ask
#print axioms ordered

end Part.Cone

end Mettapedia.GSLT.FamilyInterpretation.Cospan
