module

public import Mettapedia.GSLT.Compilation.AnswerSearch.AnswerEncoding
public import Mettapedia.GSLT.Compilation.AnswerSearch.PortUse
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

/-!
# Reading a completed PeTTa run in the source answer type

The input to read-back may be any actual output bag. The theorem
derives membership in the image of the answer encoding. No external
well-formedness proof about the output is required. Replacement may
change the private calls, the unfolding schedule, the representation
of values and the actual program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension

universe u v x y
variable {Q : Type u} {V : Type v} {L : Layout Q} {p : Program} {base w : World}
  {P : Equations Q V} {E : Encoding V Atom}

theorem returns_observed (p : Program) (s : State) (out : Multiset Atom) :
    Returns p s out ↔ Search.ends (observations p s) out := by
  constructor
  · rintro ⟨i,z,done,rfl⟩
    exact ⟨_,(observations_done ..).mpr ⟨i,z,done,rfl⟩,rfl⟩
  · rintro ⟨xs,seen,rfl⟩
    obtain ⟨i,z,done,rfl⟩ := (observations_done ..).mp seen
    exact ⟨i,z,done,rfl⟩

theorem encoded_reports (impl : Implements L p base (E.program P))
    (good : Preserved base w) (key : Nat) (q : Q) :
    observations p (request L w key q) = E.image (P.runs .written q) := by
  rw [request_reports impl q good,E.runs]

def cut (L : Layout Q) (w : World) (key : Nat) (q : Q) : State :=
  evaluate w key (L.env q) (firstTerm (callTerm L q)) []

/-- This observation executes the actual delimiter on the call.
The producer need not return a completed list. -/
theorem first_at (impl : Implements L p base (E.program P))
    (good : Preserved base w) (key : Nat) (q : Q) :
    observations p (cut L w key q) = E.image (Search.once (P.runs .written q)) := by
  have body : Body L (.once (.call q)) (L.env q)
      (firstTerm (callTerm L q)) (L.result q) := .once (.call fun _ h => h)
  have start : Search.start ((E.program P).runs .written q) =
      (E.program P).runs .written q := by
    funext r
    exact propext ⟨by rintro (rfl|h);exact .stop _;exact h,Or.inr⟩
  rw [cut,reports impl body good,Code.eval,Code.eval,start,E.runs,E.once_image]

theorem first_done (impl : Implements L p base (E.program P))
    (good : Preserved base w) (key : Nat) (q : Q) (xs : List V) :
    (∃ i z, Streaming.run p i (cut L w key q) = .complete z ∧ values z.answers = xs.map E.send) ↔
      Search.once (P.runs .written q) (.done xs) := by
  rw [← observations_done,first_at impl good,E.image_done]
  constructor
  · rintro ⟨ys,observed,eq⟩
    obtain rfl : ys = xs := List.map_injective_iff.mpr E.faithful eq
    exact observed
  · exact fun got => ⟨_,got,rfl⟩

theorem readback (impl : Implements L p base (E.program P)) (good : Preserved base w)
    (key : Nat) (q : Q) (out : Multiset Atom) :
    Returns p (request L w key q) out ↔
      ∃ b, P.Returns .written q b ∧ E.bag out = some b ∧ b.map E.send = out := by
  rw [returns_observed,encoded_reports impl good]
  constructor
  · rintro ⟨xs,done,rfl⟩
    obtain ⟨ys,found,rfl⟩ := (E.image_done ..).mp done
    exact ⟨ys,⟨ys,found,rfl⟩,E.read_bag ↑ys,rfl⟩
  · rintro ⟨b,found,_,rfl⟩
    exact (E.image_ends ..).mpr found

theorem encoded_iff (impl : Implements L p base (E.program P)) (good : Preserved base w)
    (key : Nat) (q : Q) (b : Multiset V) :
    Returns p (request L w key q) (b.map E.send) ↔ P.Returns .written q b := by
  rw [returns_observed,encoded_reports impl good,E.image_ends]
  rfl

/-- Count source derivations after any choice of call sites to
unfold. The completed run supplies the entire input to this theorem. -/
theorem source_count [DecidableEq V] (D : Definition Q V) (choose : Q → Q → Bool)
    (impl : Implements L p base (E.program ((compile D).inlineProgram choose)))
    (good : Preserved base w) (key : Nat) (q : Q) {out : Multiset Atom}
    (finished : Returns p (request L w key q) out) :
    ∃ b, E.bag out = some b ∧ b.map E.send = out ∧ D.Ends .written q b ∧
      ∀ v, let proof := DerivesUsing D (Reported (D.step .written)) (D q) v
           Finite {t // proof t} ∧ b.count v = Nat.card {t // proof t} ∧
             (v ∈ b ↔ ∃ t, proof t) := by
  obtain ⟨b,run,read,exactBag⟩ := (readback impl good key q out).mp finished
  have done := (inline_iff ..).mp run
  exact ⟨b,read,exactBag,done,count_observed D q ((compile_iff ..).mpr done)⟩

variable {R : Type x} {C : Type y} {Q' : Type*}
  {client : C → Code (R ⊕ C) V}

theorem replace_executable (plan : PortUse.Plan client)
    (P : Equations Q V) (P' : Equations Q' V) (a : R → Q) (b : R → Q')
    (forward : ∀ r n, plan.imports r n →
      PortUse.Preserves (P.runs .written (a r)) (P'.runs .written (b r)) n)
    (backward : ∀ r n, plan.imports r n →
      PortUse.Preserves (P'.runs .written (b r)) (P.runs .written (a r)) n)
    (choose : (Q ⊕ C) → (Q ⊕ C) → Bool) (choose' : (Q' ⊕ C) → (Q' ⊕ C) → Bool)
    {layout : Layout (Q ⊕ C)} {layout' : Layout (Q' ⊕ C)}
    {E' : Encoding V Atom} {p' : Program} {base' w' : World}
    (old : Implements layout p base (E.program ((P.link a client).inlineProgram choose)))
    (new : Implements layout' p' base' (E'.program ((P'.link b client).inlineProgram choose')))
    (good : Preserved base w) (good' : Preserved base' w') (key key' : Nat)
    {c : C} (entry : plan.nodes c .bag) (out : Multiset V) :
    Returns p (request layout w key (.inr c)) (out.map E.send) ↔
      Returns p' (request layout' w' key' (.inr c)) (out.map E'.send) := by
  rw [encoded_iff old good,encoded_iff new good']
  exact plan.replace P P' a b .written forward backward choose choose' entry out

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
