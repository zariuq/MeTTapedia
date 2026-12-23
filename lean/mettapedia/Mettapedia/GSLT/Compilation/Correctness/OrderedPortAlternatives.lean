module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortAudit

/-!
# Distinguishing a change of guard from a change of member

Four selected provider answers occur at fixed positions. Their
ordered receiving answers determine all four choices injectively,
even though the same witness, the same arguments and the same
endpoint can be replayed for every tested choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Fields (Carried)
open Native.Copying.Converting (Request)

def answers (w : Word) : List (List Pattern) :=
  w.bits.map fun bit => outputs (if bit then d else c)

theorem injective : Function.Injective answers := by
  have separate (x y : Bool)
      (eq : outputs (if x then d else c) = outputs (if y then d else c)) : x = y := by
    cases x <;> cases y <;> first | rfl | contradiction
  rintro ⟨l,r,h,t⟩ ⟨x,y,u,z⟩ eq
  simp only [answers,Word.bits,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨first,second,third,last⟩ := eq
  rw [separate _ _ first,separate _ _ second,separate _ _ third,separate _ _ last]

theorem replies {s t : Declaration} {i : (sites s).Site} {j : (sites t).Site} {w : Word}
    {b : Request (sites t).Site}
    (ok : Carried callers (sites s) recipients (sites t) many (fun _ => j) (job i w) question b) :
    b.proof.ports.queries.map RelationReads.Use.result = answers w := by
  rw [ok.rows]
  change w.bits.map (fun x => many.fields "want" [row x,blue]) = _
  apply List.map_congr_left
  intro bit _
  cases bit <;> rfl

theorem compared {s t : Declaration} {i : (sites s).Site} {j : (sites t).Site} {w v : Word}
    {b c : Request (sites t).Site}
    (left : Carried callers (sites s) recipients (sites t) many (fun _ => j) (job i w) question b)
    (right : Carried callers (sites s) recipients (sites t) many (fun _ => j) (job i v) question c) :
    b.call (index (sites t)) = c.call (index (sites t)) ∧
    (b.proof.ports.queries = c.proof.ports.queries ↔ w = v) ∧ (b = c ↔ w = v) := by
  have only (same : b.proof.ports.queries = c.proof.ports.queries) : w = v := by
    apply injective
    rw [← replies left,← replies right,same]
  have equal (eq : w = v) : b = c := by
    subst v
    exact Option.some.inj (left.1.symm.trans right.1)
  exact ⟨left.2.2.1.trans right.2.2.1.symm,
    ⟨only,fun h => congrArg (fun x => x.proof.ports.queries) (equal h)⟩,
    ⟨fun h => only (congrArg (fun x => x.proof.ports.queries) h),equal⟩⟩

theorem observed_records :
    ∃ (s : CertifiedStages.ModuleAt files (Batch.request "AuditSource"))
      (t : CertifiedStages.ModuleAt files (Batch.request "AuditTarget")),
    selected "AuditSource" = some s ∧ selected "AuditTarget" = some t ∧
    ∃ (i : (sites s.entry).Site) (j : (sites t.entry).Site),
      ∀ w ∈ [abba,baba,abab],
        ∃ b : Request (sites t.entry).Site,
          Carried callers (sites s.entry) recipients (sites t.entry) many (fun _ => j)
            (job i w) question b := by
  have checked := runs
  simp only [read,test,← agrees,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Option.pure_def,Option.some.injEq] at checked
  obtain ⟨_,⟨s,left,rfl⟩,_,⟨t,right,rfl⟩,i,_,j,_,list⟩ := checked
  refine ⟨s,t,left,right,i,j,?_⟩
  have yes : [abba,baba,abab].all (fun w => (issue (s := s.entry) (t := t.entry) i j w).isSome) := by
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at list
    simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
    exact list
  intro w mem
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp yes w mem)
  exact ⟨_,Native.Copying.Fields.sound hit⟩

theorem separation (order : Nat → Bool) :
    ∃ (s : CertifiedStages.ModuleAt files (Batch.request "AuditSource"))
      (t : CertifiedStages.ModuleAt files (Batch.request "AuditTarget")),
    ∃ b c d : Request (sites t.entry).Site,
      b.call (index (sites t.entry)) = c.call (index (sites t.entry)) ∧
      b.call (index (sites t.entry)) = d.call (index (sites t.entry)) ∧
      b.proof.ports.queries ≠ c.proof.ports.queries ∧
      b.proof.ports.queries ≠ d.proof.ports.queries ∧
      (∀ r ∈ [b,c,d], ScopedContexts.fires .equational order (t.result recipients).program
        r.start (r.proof.witness (index (sites t.entry))) r.finish) ∧
      ∃ i : (sites s.entry).Site, ScopedContexts.fires .equational order (s.result callers).program
        (audit a) ((job i abba).proof.witness (index (sites s.entry))) finish := by
  obtain ⟨s,t,_,_,i,j,accepted⟩ := observed_records
  obtain ⟨b,first⟩ := accepted abba (by simp)
  obtain ⟨c,second⟩ := accepted baba (by simp)
  obtain ⟨d,third⟩ := accepted abab (by simp)
  have old := (first.emitted (fun _ => rfl) (fun _ => rfl) order).1
  refine ⟨s,t,b,c,d,(compared first second).1,(compared first third).1,
    mt (compared first second).2.1.mp (by decide),mt (compared first third).2.1.mp (by decide),
    ?_,i,old⟩
  intro r hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact (first.emitted (fun _ => rfl) (fun _ => rfl) order).2.1
  · exact (second.emitted (fun _ => rfl) (fun _ => rfl) order).2.1
  · exact (third.emitted (fun _ => rfl) (fun _ => rfl) order).2.1

#print axioms compared
#print axioms observed_records
#print axioms separation

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
