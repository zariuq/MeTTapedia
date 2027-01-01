module

public import Mettapedia.GSLT.Compilation.Correctness.ReplyWithdrawal
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OccurrenceCreations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.RetainedEvidence

/-!
# Optional origins for compiled relation reads

One execution records a list of uses. An instrumented execution can
choose a supporting occurrence for each supplied use, in order, even
if the same tuple is read more than once. An ambient read claims only
availability. Forgetting the choices gives precisely ordinary execution.

When the table changes, a particular assignment still works exactly
when its occurrences survived and its cited facts are still offered.
The table can be supplied by a different service at the later state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RelationReads

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open OccurrenceAllocationRenaming (Cursor Name erase finish)

variable {O : Type} {s t : Pattern} {l : LanguageDef.Source} {w : Witness}
  {T : Setoid Pattern} {env : Engine.RelationEnv} {rows : List (O × Use)}

structure Citation (O : Type) where
  use : Use
  origin : Option (Name O)

namespace Citation

/-- An ambient premise can continue to hold for different reasons.
A supplied one must be offered by the specified occurrence. -/
def Offered (l : LanguageDef.Source) (env : Engine.RelationEnv) (rows : List (O × Use)) (a : Citation O) : Prop :=
  match a.origin with
  | none => Available l env a.use
  | some k => (erase k, a.use) ∈ rows

def Current (c : Cursor O) (a : Citation O) : Prop :=
  ∀ k, a.origin = some k → c.current (erase k) = k

/-- An ordered list of choices over the ordinary machine trace. -/
def Issued (T : Setoid Pattern) (l : LanguageDef.Source) (env : Engine.RelationEnv)
    (rows : List (O × Use)) (s : Pattern) (w : Witness) (t : Pattern)
    (c : Cursor O) (cs : List (Citation O)) : Prop :=
  (∃ tr, Executes T l (extend env (rows.map Prod.snd)) s w t tr ∧ reads tr = cs.map Citation.use) ∧
  ∀ a ∈ cs, a.Offered l env rows ∧ a.Current c

theorem available {a : Citation O} (h : a.Offered l env rows) :
    Available l (extend env (rows.map Prod.snd)) a.use := by
  apply (extend_iff ..).mpr
  unfold Offered at h
  split at h
  · exact .inl h
  · exact .inr (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem choices (c : Cursor O) (us : List Use)
    (ok : ∀ u ∈ us, Available l (extend env (rows.map Prod.snd)) u) :
    ∃ cs : List (Citation O), cs.map Citation.use = us ∧ ∀ a ∈ cs, a.Offered l env rows ∧ a.Current c := by
  induction us with
  | nil => exact ⟨[],rfl,fun _ h => nomatch h⟩
  | cons u us ih =>
    obtain ⟨cs,values,valid⟩ := ih (fun v h => ok v (List.mem_cons_of_mem u h))
    have head : ∃ a : Citation O, a.use = u ∧ a.Offered l env rows ∧ a.Current c := by
      rcases (extend_iff ..).mp (ok u List.mem_cons_self) with base | supplied
      · exact ⟨⟨u,none⟩,rfl,base,fun _ h => nomatch h⟩
      obtain ⟨⟨o,v⟩,inside,rfl⟩ := List.mem_map.mp supplied
      refine ⟨⟨v,some (c.current o)⟩,rfl,?_,?_⟩
      · simpa only [Offered, c.projects] using inside
      · simp [Current, c.projects]
    obtain ⟨a,rfl,good⟩ := head
    refine ⟨a :: cs, by rw [List.map_cons, values], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | member
    · exact good
    · exact valid _ member

/-- Every trace has at least one such assignment. Erasure preserves
the actual witness, endpoints, order and repeated uses. -/
theorem erasure (c : Cursor O) (us : List Use) :
    (∃ cs, Issued T l env rows s w t c cs ∧ cs.map Citation.use = us) ↔
    ∃ tr, Executes T l (extend env (rows.map Prod.snd)) s w t tr ∧ reads tr = us := by
  constructor
  · rintro ⟨cs,⟨⟨tr,h,same⟩,_⟩,values⟩
    exact ⟨tr,h,same.trans values⟩
  · rintro ⟨tr,h,rfl⟩
    obtain ⟨cs,values,valid⟩ := choices c _ (used h)
    exact ⟨cs,⟨⟨tr,h,values.symm⟩,valid⟩,values⟩

/-- A trace can be instrumented along the compiled call machine
without introducing new firings or losing an ordered observation. -/
theorem firings (c : Cursor O) (us : List Use) :
    (∃ cs, Issued T l env rows s w t c cs ∧ cs.map Citation.use = us) ↔
      ∃ tr : List (EventAt T (extend env (rows.map Prod.snd)) l),
        Relation.ReflTransGen
          (CallFirings.Move (CallConversion.compile T (image (extend env (rows.map Prod.snd)) l)))
          (⟨.call (.inl s),[]⟩,[]) (⟨.returned (ScopedPremiseCorrespondence.answer (w,t)),[]⟩,tr.reverse) ∧ reads tr = us := by
  rw [erasure]
  exact exists_congr fun tr => and_congr_left' (firings_iff tr).symm

theorem issued_iff (c : Cursor O) :
    (∃ cs, Issued T l env rows s w t c cs) ↔
      StepValid (extend env (rows.map Prod.snd)) l s w t (.equational T) := by
  rw [← executes_iff]
  constructor
  · rintro ⟨_,⟨tr,h,_⟩,_⟩
    exact ⟨tr,h⟩
  · rintro ⟨tr,h⟩
    obtain ⟨cs,good,_⟩ := (erasure c _).mpr ⟨tr,h,rfl⟩
    exact ⟨cs,good⟩

variable [DecidableEq O]

def needs (cs : List (Citation O)) : Finset O :=
  ((cs.filterMap Citation.origin).map erase).toFinset

theorem mem_needs {cs : List (Citation O)} {o : O} :
    o ∈ needs cs ↔ ∃ a ∈ cs, ∃ k, a.origin = some k ∧ erase k = o := by
  simp only [needs,List.mem_toFinset,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨k,⟨a,h,eq⟩,rfl⟩
    exact ⟨a,h,k,eq,rfl⟩
  · rintro ⟨a,h,k,eq,rfl⟩
    exact ⟨k,⟨a,h,eq⟩,rfl⟩

universe uO uT uH uS uF

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Interface.Frames Tm Hom} {State : Type uS}
  {Firing : State → Type uF} {P : Interface.Step X O State Firing} {start : State}

/-- The endpoint table can offer a tuple again under the same local
number. The old citation must also retain its original creation. -/
theorem survives_iff {c : Cursor O} {cs : List (Citation O)}
    (old : Issued T l env rows s w t c cs) (r : P.Run start)
    (base : Engine.RelationEnv) (after : List (O × Use))
    (live : ∀ x ∈ after, x.1 ∈ P.present r.last) :
    Issued T l base after s w t (finish c r.allocations) cs ↔
      Interface.Step.Run.continuous (needs cs) r ∧ ∀ a ∈ cs, a.Offered l base after := by
  rw [Interface.Step.Run.continuous_iff_creations r c]
  constructor
  · rintro ⟨-,valid⟩
    refine ⟨?_,fun a h => (valid a h).1⟩
    intro o h
    obtain ⟨a,member,k,eq,rfl⟩ := mem_needs.mp h
    have present := (valid a member).1
    rw [Offered,eq] at present
    exact ⟨live _ present, ((valid a member).2 k eq).trans ((old.2 a member).2 k eq).symm⟩
  · rintro ⟨kept,offered⟩
    obtain ⟨tr,ran,same⟩ := old.1
    have allowed : ∀ u ∈ reads tr, Available l (extend base (after.map Prod.snd)) u := by
      rw [same]
      intro u h
      obtain ⟨a,member,rfl⟩ := List.mem_map.mp h
      exact available (offered a member)
    obtain ⟨other,new,readsEq⟩ := (reuse ran allowed).2
    refine ⟨⟨other,new,readsEq.trans same⟩,fun a h => ⟨offered a h,?_⟩⟩
    intro k eq
    exact (kept _ (mem_needs.mpr ⟨a,h,k,eq,rfl⟩)).2.trans ((old.2 a h).2 k eq)

#print axioms erasure
#print axioms firings
#print axioms issued_iff
#print axioms survives_iff

end Citation

namespace Citation.Examples

open RedexSupport.Examples
open RuleSyntax.RuleOccurrences (track)
open RuleSyntax.RuleOccurrences.TrackedExamples (recycledRun)

/-- The policy offers Ready once for the message at 0 and once for
the standing rule at 0 whenever the respective occurrence is present.
Both endpoints of the relay example publish exactly this table. -/
def offers : List ((ℕ ⊕ ℕ) × Use) :=
  [(.inl 0,readyUse), (.inr 0,readyUse)]

theorem offered_at_both_ends :
    let before := RuleSyntax.RuleOccurrences.Relay.start 2
    let after := recycledRun.last
    ∀ x ∈ offers, x.1 ∈ before.present.disjSum before.rules ∧
      x.1 ∈ after.present.disjSum after.rules := by
  intro before after x member
  rcases List.mem_cons.mp member with rfl | other
  · decide +kernel
  · obtain rfl := List.mem_singleton.mp other
    decide +kernel

def cite (o : ℕ ⊕ ℕ) (u : Use) : Citation (ℕ ⊕ ℕ) :=
  ⟨u, if u = readyUse then some (.inl o) else none⟩

abbrev served := Issued ⊥ language (extend .empty [noise]) offers (delay zero) acceptProof done

/-- Two assignments to the very same ordered reads certify the same
compiled step. Reusing the number preserves the ordinary proof but
only one of the original assignments still works. -/
theorem same_reads :
    let later := finish Cursor.initial (track recycledRun).allocations
    ∃ a b, served Cursor.initial a ∧ served Cursor.initial b ∧
      a.map Citation.use = b.map Citation.use ∧ ¬ served later a ∧ served later b := by
  intro later
  obtain ⟨⟨tr,h⟩,required⟩ := needs_ready
  have ready := required tr h
  have ambient : ∀ u ∈ reads tr, u ≠ readyUse → Available language (extend .empty [noise]) u := by
    intro u read ne
    apply (extend_iff ..).mpr
    rcases (extend_iff ..).mp (used h u read) with base | offered
    · exact .inl base
    · rcases List.mem_cons.mp offered with eq | last
      · exact .inr (List.mem_singleton.mpr eq)
      · exact (ne (List.mem_singleton.mp last)).elim
  have issue (o : ℕ ⊕ ℕ) (member : (o, readyUse) ∈ offers) :
      served Cursor.initial ((reads tr).map (cite o)) := by
    have facts : ∀ a ∈ (reads tr).map (cite o),
        Offered language (extend .empty [noise]) offers a ∧ Current Cursor.initial a := by
      intro a ha
      obtain ⟨u,inReads,rfl⟩ := List.mem_map.mp ha
      by_cases eq : u = readyUse
      · subst u
        simp [cite,Offered,Current,erase,Cursor.initial,member]
      · simp [cite,Offered,Current,eq,ambient u inReads eq]
    have ok : ∀ u ∈ reads tr, Available language (extend (extend .empty [noise]) (offers.map Prod.snd)) u :=
      fun u hu => available (facts _ (List.mem_map.mpr ⟨u,hu,rfl⟩)).1
    obtain ⟨other,ran,same⟩ := (reuse h ok).2
    exact ⟨⟨other,ran,by simp [same,Function.comp_def,cite]⟩,facts⟩
  have first := issue (.inl 0) (by simp [offers])
  have second := issue (.inr 0) (by simp [offers])
  refine ⟨_,_,first,second,by simp [Function.comp_def,cite],?_,?_⟩
  · intro retained
    have c := (retained.2 _ (List.mem_map.mpr ⟨readyUse,ready,rfl⟩)).2
    have bad : later.current (.inl 0) = .inl (.inl 0) := c (.inl (.inl 0)) (by simp [cite])
    exact (by decide +kernel : later.current (.inl 0) ≠ .inl (.inl 0)) bad
  · refine ⟨second.1,fun a ha => ⟨(second.2 a ha).1,?_⟩⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    by_cases eq : u = readyUse
    · simp [cite,Current,eq,erase]
      decide +kernel
    · simp [cite,Current,eq]

#print axioms same_reads

end Citation.Examples

end Mettapedia.GSLT.Compilation.Correctness.RelationReads
