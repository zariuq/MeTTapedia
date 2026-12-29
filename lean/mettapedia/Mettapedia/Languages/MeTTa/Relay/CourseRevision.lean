module

public import Mettapedia.Languages.MeTTa.Relay.FamilyQuestions
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.InterpretationSupport

/-!
# Transport of exact grouped application judgments

The source frame supports a set of client conclusions. A receiving
interpretation may change the order of its declarations, substitute
for local variables, or change assignments not reached by the clients.
Exact agreement of the written conclusions is a stronger observer
than equality of normalized values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.CourseRevision

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantSubstitution
open ConstantExpansion (constantNames)
open TypedEquality TypedEquality.Normalization QuestionTelescope
open SignatureFormation (Frame sortAt)
open ProductRecursion (send)
open ConstructorLayer (meaning)
open InterfaceRelocation (Link Knows)
open TransparentComparison (Reading)
open FamilyQuestions (Holds Opens)
open InductionArticle (Term)

variable {n m k : Nat} {S : Setting Tower.Head Nat}
  {Γ : Ctx Tower.Head m} {Δ : Ctx Tower.Head k} {δ : Sub Tower.Head m k}
  {v : Values Tower.Head m} {w : Values Tower.Head k}
  {ρ : Sub Tower.Head n m} {τ : Sub Tower.Head n k}

def conclusions (b : Group.Grouped Nat n) : List (Term n × Term n) :=
  b.entries.flatMap fun c => (appSpine c.head c.args,c.result) :: c.args.zip c.domains

def ports (b : Group.Grouped Nat n) : List (Term n) :=
  (conclusions b).flatMap fun p => [p.1,p.2]

def UsesSlot (b : Group.Grouped Nat n) (i : Fin n) :=
  ∃ x ∈ ports b, i ∈ (x.mapHead sortAt).freeVariables

def UsesName (b : Group.Grouped Nat n) (c : DeclName) :=
  ∃ x ∈ ports b, c ∈ constantNames (x.mapHead sortAt)

def Exact (b : Group.Grouped Nat n) (δ : Sub Tower.Head m k)
    (v : Values Tower.Head m) (ρ : Sub Tower.Head n m)
    (w : Values Tower.Head k) (τ : Sub Tower.Head n k) :=
  ∀ x ∈ ports b, subst δ (send sortAt v ρ x) = send sortAt w τ x

variable {b : Group.Grouped Nat n}

theorem exact_iff : Exact b δ v ρ w τ ↔
    (∀ i, UsesSlot b i → subst δ (ρ i) = τ i) ∧
    (∀ c, UsesName b c → subst δ (v c) = w c) := by
  simp only [Exact,send,subst_interpret,exact_support]
  constructor
  · intro h
    constructor
    · rintro i ⟨x,hx,use⟩
      exact (h x hx).1 i use
    · rintro c ⟨x,hx,use⟩
      exact (h x hx).2 c use
  · rintro ⟨bound,named⟩ x hx
    exact ⟨fun i use => bound i ⟨x,hx,use⟩,fun c use => named c ⟨x,hx,use⟩⟩

def Supported (R : Rules Tower.Head) (Γ : Ctx Tower.Head m)
    (v : Values Tower.Head m) (ρ : Sub Tower.Head n m) (b : Group.Grouped Nat n) :=
  ∀ x A, (x,A) ∈ conclusions b → Holds R Γ v ρ x A


theorem transfer {R : Rules Tower.Head} (before : Supported R Γ v ρ b)
    (env : SubstMor R Γ Δ δ) (stable : Exact b δ v ρ w τ) :
    Supported R Δ w τ b := by
  intro x A member
  have term : x ∈ ports b :=
    List.mem_flatMap.mpr ⟨(x,A), member, List.mem_cons_self⟩
  have type : A ∈ ports b :=
    List.mem_flatMap.mpr ⟨(x,A), member, List.mem_cons_of_mem _ List.mem_cons_self⟩
  unfold Holds
  rw [← stable x term,← stable A type]
  exact Typed.substitute (before x A member) env

theorem reviewed (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (wf : CtxFormed S.R Γ)
    (seen : Group.Observations (Holds S.R Γ v ρ) (fun T A B => Opens S.R Γ v ρ T (.pi A B))
      (Holds S.R Γ v ρ) b.source b.shape b.heads b.report) :
    Supported S.R Γ v ρ b := by
  intro x A member
  obtain ⟨c,inside,used⟩ := List.mem_flatMap.mp member
  obtain ⟨_,head,path⟩ := (Group.valid_iff b).mp seen c inside
  obtain ⟨call,args⟩ := FamilyQuestions.inputs_typed facts roots heads wf head path
  rcases List.mem_cons.mp used with eq | arg
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact call
  exact args x A arg


section
variable {R : Rules Tower.Head} {s t : Frame} {p : Reading s} {r : Reading t}
    (h : Link R p r) (θ : Sub Tower.Head r.size k) (locals : Sub Tower.Head n p.size)

/-- The name part of a link discharges all the declaration tests.
The local part may still differ at every variable outside the group. -/
theorem linked (known : ∀ x ∈ ports b, Knows s x) :
    Exact b (subComp θ h.values) (meaning p ids) locals (meaning r θ) τ ↔
      ∀ i, UsesSlot b i → subst (subComp θ h.values) (locals i) = τ i := by
  rw [exact_iff]
  refine and_iff_left ?_
  rintro c ⟨x,occ,used⟩
  obtain ⟨v,read⟩ := known x occ c used
  rw [← h.lookup θ read]
  simp only [meaning,subComp_ids_left,subst_subComp]

theorem relocate (env : SubstMor R r.target Δ θ)
    (ok : Supported R p.target (meaning p ids) locals b)
    (known : ∀ x ∈ ports b, Knows s x)
    (live : ∀ i, UsesSlot b i → subst (subComp θ h.values) (locals i) = τ i) :
    Supported R Δ (meaning r θ) τ b :=
  transfer ok (env.compose h.typed) ((linked h θ locals known).mpr live)

end

end Mettapedia.Languages.MeTTa.Relay.CourseRevision
