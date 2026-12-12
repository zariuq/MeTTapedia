module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission

/-! # Open addressed requests as ordinary rule reads, checks and tells
A variable at a specified port of a selected pattern is a capture only
after opening. Matching the input, unlike a bare path, can supply a
constructor that the entry knowledge alone did not determine. The proof
uses the actual selected input equations, not a local matcher that is
allowed to instantiate the same state variable differently for each port. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartRequests
open Mettapedia.Logic.LP PrincipalPart JointPartRequests
open OneFrame (frames Terms)
open FiniteOpeningObservation (FO)
open MeTTaCalculus.OccurrenceCommits (Enabled)
variable {σ : LPSignature} {O : Type} [DecidableEq O] {P : Program (Terms (Term σ))}
local notation "X" => frames (FO σ)
abbrev F := FreshOpeningAdmission.Event
abbrev S := FiniteOpeningObservation.World

def data (s : S σ O) : JointPartRequests.World σ O := fun o => if o ∈ s.present then some (s.label o) else none

structure Port (σ : LPSignature) (O : Type) extends Request σ O where
  localName : σ.vars

def Port.tell (x : Port σ O) : Term σ × Term σ := (.var x.localName,x.wanted)
def Port.check (x : Port σ O) : Check (Term σ) := .equal (.var x.localName) x.wanted

def Captured (s : S σ O) (f : F σ O P) (x : Port σ O) : Prop :=
  x.occurrence ∈ s.present ∧ ∃ pat, follow pat x.path = .hit (.var x.localName) ∧
   ((pat,x.occurrence) ∈ (f.opened X).take.zip f.selection.taken ∨
    (pat,x.occurrence) ∈ (f.opened X).read.zip f.selection.read)

omit [DecidableEq O] in
theorem read_capture {s : S σ O} {f : F σ O P} {x : Port σ O} (h : Captured s f x)
    (δ : Subst σ) (m : Unifies δ (f.askInformation X s)) :
    follow (δ.applyTerm (s.label x.occurrence)) x.path = .hit (δ x.localName) := by
  obtain ⟨_,pat,part,port⟩ := h
  have matched : (pat,f.row X s x.occurrence) ∈ f.askInformation X s := by
    rcases port with take | read
    · exact List.mem_append_left _ (List.mem_append_right _ (f.matching_mem take))
    · exact List.mem_append_right _ (f.matching_mem read)
  have same := m _ matched
  change δ.applyTerm pat = δ.applyTerm ((Subst.id σ).applyTerm (s.label x.occurrence)) at same
  rw [Subst.applyTerm_id] at same
  rw [← same,transport,part,resume,Subst.applyTerm_var]

theorem capture_iff {s : S σ O} {f : F σ O P} {x : Port σ O} (h : Captured s f x)
    (δ : Subst σ) (m : Unifies δ (f.askInformation X s)) :
    Holds (data s) δ x.toRequest ↔ δ x.localName = δ.applyTerm x.wanted := by
  simp [Holds,data,h.1,read_capture h δ m]

/-- A syntactic profile, not an admission assumption. Arbitrary ordinary
takes, reads and outputs are allowed. The declared checks and tells are
equalities on the specified captures, and there is no collect. -/
structure Profile (s : S σ O) (f : F σ O P) (ts qs : List (Port σ O)) : Prop where
  ports : ∀ x ∈ ts ++ qs, Captured s f x
  tells : (f.opened X).tell = ts.map Port.tell
  checks : (f.opened X).checks = qs.map Port.check
  collects : f.collectOpened X = []

theorem information {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)}
    (p : Profile s f ts qs) (δ : Subst σ) :
    Unifies δ (f.information X s) ↔ Unifies δ (f.askInformation X s) ∧
      ∀ q ∈ ts.map Port.toRequest, Holds (data s) δ q := by
  rw [Firing.information_eq_ask,p.tells]
  constructor
  · intro m
    have old : Unifies δ (f.askInformation X s) := fun e he => m e (List.mem_append_left _ he)
    refine ⟨old,?_⟩
    intro q h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (capture_iff (p.ports x (List.mem_append_left _ hx)) δ old).mpr
      (m x.tell (List.mem_append_right _ (List.mem_map_of_mem hx)))
  · rintro ⟨old,told⟩ e he
    rcases List.mem_append.mp he with hin | ht
    · exact old e hin
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact (capture_iff (p.ports x (List.mem_append_left _ hx)) δ old).mp
        (told _ (List.mem_map_of_mem hx))

theorem conditions {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)}
    (p : Profile s f ts qs) (δ : Subst σ) (old : Unifies δ (f.askInformation X s)) :
    f.Holds X s (b := PUnit.unit) δ ↔ ∀ q ∈ qs.map Port.toRequest, Holds (data s) δ q := by
  unfold Firing.Holds
  rw [p.checks,p.collects]
  simp [List.zip]
  exact forall_congr' fun x => forall_congr' fun hx =>
    (capture_iff (p.ports x (List.mem_append_right _ hx)) δ old).symm

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def logical (timing : SetStore.AskTiming) (s : S σ O) (f : F σ O P) : Prop :=
  match timing with
  | .beforeTells => f.AdmitsBeforeTells X s
  | .afterTells => f.Admits X s

/-- At either original ask point, deciding the explicit part requests
agrees with admission of the original firing. No capture, missing input
or reused take is licensed by the constraint solver. -/
theorem admission {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)}
    (p : Profile s f ts qs) (timing : SetStore.AskTiming) :
    logical timing s f ↔ f.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧
      ∃ out, JointPartAdmission.run timing (data s) (f.askInformation X s)
        (ts.map Port.toRequest) (qs.map Port.toRequest) = .commit out := by
  rw [JointPartAdmission.commit_exact]
  have available : ∀ δ, Unifies δ (f.askInformation X s) → ∀ q ∈ ts.map Port.toRequest,
      JointPartAdmission.At (data s) δ q := by
    intro δ m q h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have c := p.ports x (List.mem_append_left _ hx)
    exact ⟨s.label x.occurrence,δ x.localName,by simp [data,c.1],read_capture c δ m⟩
  have sat : (X).Solvable (a := PUnit.unit) (f.information X s) ↔
      ∃ δ, Unifies δ (f.askInformation X s) ∧ ∀ q ∈ ts.map Port.toRequest, Holds (data s) δ q := by
    exact ⟨fun ⟨_,δ,m⟩ => ⟨δ,(information p δ).mp m⟩,
      fun ⟨δ,m⟩ => ⟨PUnit.unit,δ,(information p δ).mpr m⟩⟩
  cases timing with
  | beforeTells =>
    unfold logical Firing.AdmitsBeforeTells JointPartAdmission.Allowed
    rw [and_iff_right available,sat]
    apply and_congr_right; intro _; apply and_congr_right; intro _; apply and_congr_right; intro _
    exact ⟨fun test δ m _ => (conditions p δ m).mp (test PUnit.unit δ m),
      fun test _ δ m => (conditions p δ m).mpr (test δ m trivial)⟩
  | afterTells =>
    unfold logical Firing.Admits JointPartAdmission.Allowed
    rw [and_iff_right available,sat]
    apply and_congr_right; intro _; apply and_congr_right; intro _; apply and_congr_right; intro _
    exact ⟨fun test δ m binds => (conditions p δ m).mp (test PUnit.unit δ ((information p δ).mpr ⟨m,binds⟩)),
      fun test _ δ m => let h := (information p δ).mp m; (conditions p δ h.1).mpr (test δ h.1 h.2)⟩

theorem same_models {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)}
    (p : Profile s f ts qs) {timing out}
    (ok : JointPartAdmission.run timing (data s) (f.askInformation X s)
      (ts.map Port.toRequest) (qs.map Port.toRequest) = .commit out) (δ : Subst σ) :
    Unifies δ out ↔ Unifies δ (f.result X s).knowledge :=
  (JointPartAdmission.output_models ok δ).trans (information p δ).symm

theorem publishes {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)}
    (p : Profile s f ts qs) {timing out} (shape : f.Shapes X s)
    (enabled : Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)))
    (ok : JointPartAdmission.run timing (data s) (f.askInformation X s)
      (ts.map Port.toRequest) (qs.map Port.toRequest) = .commit out) :
    RuleDomains.Fires (E := OneFrame.ext (FO σ)) (.roots P) X s (f.result X s)
      (fun _ => true,fun _ _ _ => true) := by
  have a := (admission p timing).mpr ⟨shape,enabled,out,ok⟩
  apply (RuleDomains.roots_exact ..).mpr
  exact ⟨f,by cases timing with
           | beforeTells => exact Firing.admits_of_beforeTells X s f a
           | afterTells => exact a,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartRequests
