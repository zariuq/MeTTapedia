module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScopedActions

/-!
# Re-reading assigned evidence

The installation computes exactly the same annotation after
assignment. When the receiving installation recovers the moved
capture depths, assigning before transport and assigning directly to
its own evidence have identical witnesses and endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

open Change (assign send)

variable {L K : LanguageDef.Source} (σ : Assignment)

theorem capture_again (d : Nat) (s : Frame) (bs : Bindings) :
    capture d s (values ((assign σ).fields (capture d s bs))) =
      (assign σ).fields (capture d s bs) := by
  simp [capture,values,Change.fields,Change.field,List.map_map,Function.comp_def]

mutual
theorem again : ∀ (w : Witness) {d : Nat} {t : Proof},
    record L d w = some t →
      record L d ((assign σ).proof t).erase = some ((assign σ).proof t)
  | .rule i bs ws,_,_,ok => by
    simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨r,site,ts,hit,rfl⟩ := ok
    simp only [Change.proof,Proof.erase,record,show (assign σ).site = id from rfl,id_eq,
      site,Option.bind_eq_bind,Option.bind_some,capture_again,show (assign σ).keep i =
        (fun _ => true) from rfl,againList ws 0 hit,Option.pure_def]
  | .base ..,_,_,ok | .premiseStep ..,_,_,ok | .forAll ..,_,_,ok => by cases ok

theorem againOne : ∀ (w : Witness) {d : Nat} {s : Frame} {p : Premise} {t : Proof},
    recordOne L d s p w = some t →
      recordOne L d s p ((assign σ).proof t).erase = some ((assign σ).proof t)
  | .rule ..,_,_,_,_,ok => by cases ok
  | .base ..,_,_,_,_,ok => by
    rw [recordOne] at ok
    split at ok
    · rename_i h
      cases ok
      rw [Change.proof,Proof.erase,recordOne,ite_eq_left h,capture_again]
    · contradiction
  | .premiseStep child y ms z,_,_,_,_,ok => by
    simp only [recordOne,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,ends,_,hit,rfl⟩ := ok
    rw [Change.proof,Proof.erase,recordOne,ends]
    simp only [Option.bind_eq_bind,Option.bind_some,again child hit,capture_again,Option.pure_def]
    rfl
  | .forAll ws,_,_,p,_,ok => by
    cases p <;> try cases ok
    simp only [recordOne,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    simp [Change.proof,Proof.erase,recordOne,againMembers ws 0 hit]

theorem againMembers : ∀ (ws : List Witness) (i : Nat) {d : Nat} {s : Frame} {p : Premise}
    {ts : List Proof}, recordMembers L d s p ws = some ts →
      let us := (assign σ).proofs (fun _ => true) i ts
      recordMembers L d s p (eraseList us) = some us
  | [],_,_,_,_,_,ok => by cases ok; rfl
  | w :: ws,i,_,_,_,_,ok => by
    simp only [recordMembers,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,_,rest,rfl⟩ := ok
    simp [Change.proofs,eraseList,recordMembers,againOne w hit,againMembers ws (i+1) rest]

theorem againList : ∀ (ws : List Witness) (i : Nat) {d : Nat} {s : Frame} {ps : List Premise}
    {ts : List Proof}, recordList L d s ps ws = some ts →
      let us := (assign σ).proofs (fun _ => true) i ts
      recordList L d s ps (eraseList us) = some us
  | [],_,_,_,ps,_,ok => by cases ps <;> cases ok; rfl
  | w :: ws,i,_,_,ps,_,ok => by
    cases ps <;> try cases ok
    simp only [recordList,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,_,rest,rfl⟩ := ok
    simp [Change.proofs,eraseList,recordList,againOne w hit,againList ws (i+1) rest]
end

variable {a : Call} {t : Application} {p : Layout}

theorem reread (h : annotate L a = some t) :
    annotate L (t.specialize σ) = some ((assign σ).act t) := by
  simp only [annotate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,hit,rfl⟩ := h
  simp [annotate,Application.specialize,Application.erase,Change.act,again σ _ hit]

def Respects (K : LanguageDef.Source) (p : Layout) (t : Application) :=
  annotate K (p.send t.erase) = some ((send p).act t)

instance (K : LanguageDef.Source) (p : Layout) (t : Application) : Decidable (Respects K p t) := by
  unfold Respects
  infer_instance

theorem Respects.assigned (same : Respects K p t) :
    Respects K p ((assign σ).act t) := by
  have read := reread (p.image.plan.term ∘ σ) same
  rw [← specialize] at read
  rw [Respects,Change.commute]
  exact read

theorem square (h : annotate L a = some t) (same : Respects K p t) :
    annotate L (t.specialize σ) = some ((assign σ).act t) ∧
    annotate K (p.send (t.specialize σ)) = some ((send p).act ((assign σ).act t)) ∧
    p.send (t.specialize σ) = ((send p).act t).specialize (p.image.plan.term ∘ σ) :=
  ⟨reread σ h,same.assigned σ,specialize p σ t⟩

#print axioms reread
#print axioms square

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
