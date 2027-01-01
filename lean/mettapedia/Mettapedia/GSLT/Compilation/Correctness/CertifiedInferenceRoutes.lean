module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceImages
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceQueries

/-!
# Ordered operational images supplied by inference receipts

Translate each submitted derivation, retain its table occurrence and
check the resulting table against the receiving family. Then check the
ordered proof of the object-language transition using these providers.
The observation of native bindings alone can also survive the addition
of alternatives at either end.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages.Derived.Ordered
open ModuleGrammar (Files)

/-- Every ordinal of the provider batch has a checked image. The
condition is local to the offered batch, independent of other proofs. -/
def Carries (m : Change) (A B : Family) (ps : List Receipt) : Prop :=
  ∀ p ∈ ps, Related m A B p

def Change.row (m : Change) (r : Row) : Row := ⟨m.answer r.toAnswer,m.origin r.origin⟩

variable {m n : Change} {A B C : Family} {L K D : LanguageDef.Source} {v : Native.View}
    {ps : List Receipt} {c : Call}

theorem Carries.rows (h : Carries m A B ps) :
    B.rows (ps.map m.send) = (A.rows ps).map m.row := by
  rw [Family.rows,Family.rows,List.zipIdx_map,List.filterMap_map,List.map_filterMap]
  apply List.filterMap_congr
  rintro ⟨p,i⟩ here
  obtain ⟨a,yes,there⟩ := (h p (List.mem_of_getElem?
    (List.mk_mem_zipIdx_iff_getElem?.mp here))).output
  simp [yes,there,Change.row,Change.origin]

theorem Carries.factor (h : Carries m A B ps) :
    Carries (m.comp n) A C ps ↔ Carries n B C (ps.map m.send) := by
  simp only [Carries,List.forall_mem_map]
  exact forall_congr' fun p => forall_congr' fun member => (h _ member).factor

theorem Carries.preserves (h : Carries .identity A B ps) :
    B.rows ps = A.rows ps := by
  have move : Change.identity.row = id := by
    funext x
    simp [Change.row,Change.origin,Change.send_id,Change.answer_id]
  have send : Change.identity.send = id := funext Change.send_id
  simpa only [send,move,List.map_id] using h.rows

theorem Carries.grows (h : Carries .identity A B ps) {qs : List Receipt} (more : ps ⊆ qs) :
    Native.Extends (A.provider ps) (B.provider qs) := by
  have same : A.provider ps = B.provider ps := by
    simp [Family.provider,Family.table,h.preserves]
  rw [same]
  exact B.more more

/-- Only the image of the supplied batch is used in the exact comparison. -/
def Acts (v : Native.View) (m : Change) (A : Family) (L : LanguageDef.Source)
    (B : Family) (K : LanguageDef.Source) (ps : List Receipt) (c : Call) : Prop :=
  Carries m A B ps ∧
  Native.Linked v m.image (A.provider ps) L (B.provider (ps.map m.send)) K c

def transport (v : Native.View) (m : Change) (A : Family) (L : LanguageDef.Source)
    (B : Family) (K : LanguageDef.Source) (ps : List Receipt) (c : Call) : Bool :=
  ps.all (accepts m A B) &&
    Native.accepts v m.image (A.provider ps) L (B.provider (ps.map m.send)) K c

theorem transport_iff :
    transport v m A L B K ps c ↔ Acts v m A L B K ps c := by
  simp only [transport,Acts,Carries,Bool.and_eq_true,List.all_eq_true,accepts_iff,Native.accepts_iff]

theorem identity :
    Acts v .identity A L A L ps c ↔
      (∀ p ∈ ps, (A.check p).isSome) ∧
      checkStep (A.provider ps) L c.start c.proof = some c.finish := by
  rw [Acts,← Native.accepts_iff,show Change.identity.send = id from funext Change.send_id,
    List.map_id,show Change.identity.image = Native.Image.identity from rfl,Native.identity_iff]
  simp only [Carries,identity_iff]

theorem self_query (offers : Family.Offers) (depth : Nat) (a : Answer) :
    let choices := A.query offers depth a
    Acts v .identity A L A L choices c ↔
      checkStep (A.provider choices) L c.start c.proof = some c.finish := by
  intro choices
  rw [identity,and_iff_right]
  exact fun p member => Option.isSome_of_eq_some ((A.discover_iff ..).mp member).2

theorem Acts.factor (left : Acts v m A L B K ps c) :
    Acts v (m.comp n) A L C D ps c ↔
      Acts v n B K C D (ps.map m.send) (m.image.plan.send c) := by
  have listEq : ps.map (m.comp n).send = (ps.map m.send).map n.send := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ => m.send_comp n p
  rw [Acts,left.1.factor,listEq,Acts]
  exact and_congr_right (fun _ => left.2.factor)

theorem Acts.compose (left : Acts v m A L B K ps c)
    (right : Acts v n B K C D (ps.map m.send) (m.image.plan.send c)) :
    Acts v (m.comp n) A L C D ps c := left.factor.mpr right

/-- Growth can add proofs on the receiver without obliging the
author to predict them when choosing the original witnesses. -/
theorem Acts.extend (left : Acts v m A L B K ps c)
    (old : Carries .identity B C (ps.map m.send)) {qs : List Receipt}
    (growth : ps.map m.send ⊆ qs) :
    Native.Linked .native m.image (A.provider ps) L (C.provider qs) K c :=
  left.2.more (.refl _) (old.grows growth)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
