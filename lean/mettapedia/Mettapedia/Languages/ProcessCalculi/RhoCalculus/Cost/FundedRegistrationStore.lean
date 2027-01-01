module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FundedPersistentContacts
public import Mettapedia.Languages.ProcessCalculi.Replication.RegistrationStore

/-!
# Standing receivers still pay per contact

Separating a registration from the data store commutes with the located
purse cover, including the actual spend event. For a finite schedule of
one persistent receiver we get the same requests, receipts and remaining
purses in both directions. The choice of required signature can be imposed
on the common list of events.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FundedRegistrationStore

open Mettapedia.Languages.ProcessCalculi.Replication.RegistrationStore
open FundedPersistentContacts

variable {O R G : Type*} [DecidableEq O]

abbrev Local (O G : Type*) := Parked O × Multiset (LocatedPurse G)

def project (isReg : O → Bool) (s : State O G) : Local O G :=
  (park isReg s.1, s.2)

variable (label : O → R) (isReg : O → Bool) (matchesAt : Shot O → Prop)
  (listener : O) (site : CostName G)

def typed (req : O × Finset O) : Prop :=
  isReg listener = true ∧ isReg req.1 = false ∧ matchesAt ⟨listener,req.1,req.2⟩

inductive PaidWake : (O × Finset O) → Local O G → Receipt G → Local O G → Prop
  | serve {msg : O} {out : Finset O} {s : Parked O}
      {before after : Multiset (LocatedPurse G)} {price : CostSig G}
      (enabled : wake matchesAt s ⟨listener,msg,out⟩)
      (valid : price.RuntimeValid)
      (cover : LocatedTokenCover site price before after) :
      PaidWake (msg,out) (s,before) (cover.toFundingSelection.toSpendEvent valid)
        (fireWake isReg s ⟨listener,msg,out⟩,after)

theorem one {req : O × Finset O} {s : State O G} {t : Local O G} {ev : Receipt G} :
    PaidWake isReg matchesAt listener site req (project isReg s) ev t ↔
      typed isReg matchesAt listener req ∧
        ∃ next, Contact label listener site req s ev next ∧ project isReg next = t := by
  obtain ⟨store,purses⟩ := s
  obtain ⟨msg,out⟩ := req
  constructor
  · intro step
    simp only [project] at step
    cases step with
    | serve enabled valid cover =>
      have h := (ready label isReg matchesAt store ⟨listener,msg,out⟩).mpr enabled
      refine ⟨⟨h.1,h.2.1,h.2.2.1⟩,_,.commit h.2.2.2 valid cover,?_⟩
      exact Prod.ext (update label isReg matchesAt h) rfl
  · rintro ⟨⟨lr,mr,ok⟩,_,contact,rfl⟩
    cases contact with
    | commit enabled valid cover =>
      have h : read label isReg matchesAt store ⟨listener,msg,out⟩ := ⟨lr,mr,ok,enabled⟩
      have fired := update label isReg matchesAt h
      unfold fireRead at fired
      simp only [project,fired]
      exact .serve ((ready label isReg matchesAt store _).mp h) valid cover

inductive Schedule : Local O G → List (O × Finset O) → List (Receipt G) → Local O G → Prop
  | nil (s : Local O G) : Schedule s [] [] s
  | cons {s m t : Local O G} {q : O × Finset O} {qs : List (O × Finset O)}
      {e : Receipt G} {es : List (Receipt G)}
      (first : PaidWake isReg matchesAt listener site q s e m)
      (rest : Schedule m qs es t) : Schedule s (q :: qs) (e :: es) t

theorem word {qs : List (O × Finset O)} {es : List (Receipt G)}
    {s : State O G} {t : Local O G} :
    Schedule isReg matchesAt listener site (project isReg s) qs es t ↔
      (∀ q ∈ qs, typed isReg matchesAt listener q) ∧
        ∃ last, Trace label listener site s qs es last ∧ project isReg last = t := by
  induction qs generalizing s es with
  | nil =>
    constructor
    · intro steps
      cases steps
      exact ⟨by simp,_,.nil _,rfl⟩
    · rintro ⟨_,_,path,rfl⟩
      cases path
      exact .nil _
  | cons q qs ih =>
    constructor
    · intro steps
      cases steps with
      | cons first rest =>
        obtain ⟨hq,m,fire,rfl⟩ := (one label isReg matchesAt listener site).mp first
        obtain ⟨hqs,last,tail,endEq⟩ := ih.mp rest
        exact ⟨List.forall_mem_cons.mpr ⟨hq,hqs⟩,last,.cons fire tail,endEq⟩
    · rintro ⟨ok,last,path,eq⟩
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      cases path with
      | cons first rest =>
        exact .cons ((one label isReg matchesAt listener site).mpr ⟨head,_,first,rfl⟩)
          (ih.mpr ⟨tail,last,rest,eq⟩)

include label in
theorem balance {qs : List (O × Finset O)} {es : List (Receipt G)}
    {s : State O G} {t : Local O G}
    (steps : Schedule isReg matchesAt listener site (project isReg s) qs es t) :
    es.length = qs.length ∧ inventory s.2 = inventory t.2 + (es.map SpendEvent.rawSpend).sum := by
  obtain ⟨_,_,trace,rfl⟩ := (word label isReg matchesAt listener site).mp steps
  exact trace.accounted.2.2

include label in
theorem exhausted {s : State O G} (empty : inventory s.2 = 0)
    (req : O × Finset O) (ev : Receipt G) (t : Local O G) :
    ¬ PaidWake isReg matchesAt listener site req (project isReg s) ev t := by
  intro step
  obtain ⟨_,next,contact,_⟩ := (one label isReg matchesAt listener site).mp step
  exact cannot_reuse_exhausted_funding empty ⟨ev,next,contact⟩

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FundedRegistrationStore
