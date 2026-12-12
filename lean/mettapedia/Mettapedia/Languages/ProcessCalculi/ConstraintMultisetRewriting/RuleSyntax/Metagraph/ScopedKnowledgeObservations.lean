module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportFutures

/-! # Exact guard answers are independent of solver choices, not of the cut
The semantic observer quantifies over all future declaration families.
Two completed classifications agree if the two possible truth values have
witnesses on exactly the same sides. Residual queues and search costs are
not compared by this argument. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem Models mapProblem)
open ContextualFrameWorklist (Result)
variable {S : Signature} {V : Type} {d : V → MetaArity S}

def Grants (K : Facts d) (q : Query d) (mode : Mode) : Prop :=
  match mode with
  | .equal => Possible K q true ∧ ¬Possible K q false
  | .different => Possible K q false ∧ ¬Possible K q true

theorem mask_spec {K : Facts d} {q : Query d} {s : Status} (sound : Meaning K q s) {ab : Bool × Bool}
    (exact_ : s.mask=some ab) : (ab.1=true ↔ Possible K q true) ∧ (ab.2=true ↔ Possible K q false) := by
  cases s <;> cases exact_ <;> simp_all [Meaning]

theorem gate_allows {K : Facts d} {q : Query d} {s : Status} (sound : Meaning K q s) (mode : Mode)
    (ok : s.gate mode = .allow) : Grants K q mode := by
  cases mode <;> cases s <;> cases ok <;> simp_all [Grants,Meaning,and_comm]

theorem gate_refuses {K : Facts d} {q : Query d} {s : Status} (sound : Meaning K q s) (mode : Mode)
    (no : s.gate mode = .refuse) : ¬Grants K q mode := by
  cases mode <;> cases s <;> cases no <;> simp_all [Grants,Meaning]

theorem same_mask {K K' : Facts d} {q q' : Query d} {s t : Status}
    (left : Meaning K q s) (right : Meaning K' q' t) {a b : Bool × Bool}
    (l : s.mask=some a) (r : t.mask=some b) (same : ∀ v, Possible K q v ↔ Possible K' q' v) : a=b := by
  obtain ⟨al,ar⟩ := mask_spec left l
  obtain ⟨bl,br⟩ := mask_spec right r
  exact Prod.ext (Bool.eq_iff_iff.mpr (al.trans ((same true).trans bl.symm)))
    (Bool.eq_iff_iff.mpr (ar.trans ((same false).trans br.symm)))

theorem possible_of_models {K K' : Facts d} (q : Query d)
    (same : ∀ {Y : Type} (next : Y → MetaArity S) (h : Assignment d next), Holds h K ↔ Holds h K') (b : Bool) :
    Possible K q b ↔ Possible K' q b := by
  constructor
  · rintro ⟨Y,t,h,sol,obs⟩; exact ⟨Y,t,h,(same t h).mp sol,obs⟩
  · rintro ⟨Y,t,h,sol,obs⟩; exact ⟨Y,t,h,(same t h).mpr sol,obs⟩

theorem possible_after {K : Facts d} (added : Facts d) (q : Query d) (b : Bool) :
    Possible (K.add added) q b → Possible K q b := by
  rintro ⟨Y,t,h,full,obs⟩
  exact ⟨Y,t,h,((holds_add ..).mp full).1,obs⟩

/-- Adding constraints can remove a possible reading, not create one. A
formerly forced guard remains forced only if a model still exists. -/
theorem grants_after {K : Facts d} (added : Facts d) (q : Query d) (m : Mode)
    (allowed : Grants K q m) (live : ∃ (Y : Type) (t : Y → MetaArity S) (h : Assignment d t), Holds h (K.add added)) :
    Grants (K.add added) q m := by
  obtain ⟨Y,t,h,sol⟩ := live
  by_cases eq : Fits h q
  · have yes : Possible (K.add added) q true := ⟨Y,t,h,sol,⟨fun _ => rfl,fun _ => eq⟩⟩
    cases m with
    | equal => exact ⟨yes,fun bad => allowed.2 (possible_after added q false bad)⟩
    | different => exact False.elim (allowed.2 (possible_after added q true yes))
  · have no : Possible (K.add added) q false := ⟨Y,t,h,sol,by simpa using eq⟩
    cases m with
    | equal => exact False.elim (allowed.2 (possible_after added q false no))
    | different => exact ⟨no,fun bad => allowed.2 (possible_after added q true bad)⟩

open ScopedOpening.Export (action futures future_models future_value)
open ScopedOpening.Activation (decl)
variable {L C : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures

def renameQuery (π : Equiv.Perm Nat) (q : Query D) : Query D :=
  (instantiateObservation (action π) q.1,instantiateObservation (action π) q.2)

private theorem future_obs (π : Equiv.Perm Nat) {Y : Type} {next : Y → MetaArity S}
    (h : Assignment D next) (o : Observation S D) :
    instantiateObservation (futures π h) (instantiateObservation (action π) o) = instantiateObservation h o := by
  obtain ⟨ctx,s,t⟩ := o
  exact congrArg observe (future_value π h t)

theorem fits_future (π : Equiv.Perm Nat) {Y : Type} {next : Y → MetaArity S}
    (h : Assignment D next) (q : Query D) : Fits (futures π h) (renameQuery π q) ↔ Fits h q := by
  simp only [Fits,renameQuery,future_obs]

def renameFacts (π : Equiv.Perm Nat) (K : Facts D) : Facts D :=
  ⟨mapProblem (action π) K.equal,mapProblem (action π) K.apart⟩

theorem holds_future (π : Equiv.Perm Nat) {Y : Type} {t : Y → MetaArity S} (h : Assignment D t) (K : Facts D) :
    Holds (futures π h) (renameFacts π K) ↔ Holds h K := by
  change (_ ∧ Keeps (futures π h) (K.apart.map (renameQuery π))) ↔ (_ ∧ Keeps h K.apart)
  apply and_congr (future_models π h K.equal)
  constructor
  · intro separated q member eq
    exact separated (renameQuery π q) (List.mem_map_of_mem member) ((fits_future π h q).mpr eq)
  · intro separated q member eq
    obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp member
    exact separated orig mem ((fits_future π h orig).mp eq)

theorem possible_renamed (π : Equiv.Perm Nat) (K : Facts D) (q : Query D) (b : Bool) :
    Possible (renameFacts π K) (renameQuery π q) b ↔ Possible K q b := by
  constructor
  · rintro ⟨Y,t,h,sol,obs⟩
    let h' := (futures π).symm h
    have back : futures π h'=h := (futures π).apply_symm_apply h
    exact ⟨Y,t,h',(holds_future π h' K).mp (back.symm ▸ sol), (fits_future π h' q).symm.trans (back.symm ▸ obs)⟩
  · rintro ⟨Y,t,h,sol,obs⟩
    exact ⟨Y,t,futures π h,(holds_future π h K).mpr sol,(fits_future π h q).trans obs⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
