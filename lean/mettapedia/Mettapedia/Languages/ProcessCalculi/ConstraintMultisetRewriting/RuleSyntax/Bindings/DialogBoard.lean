module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.DialogStep

/-!
# Interleaved conversations on one board

The abstraction forgets physical addresses. It retains each task's
ordered journal, its continuation, its name, and the multiplicities of
all tasks and responding objects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (Returns thenDo done)
open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (System consistent)
open MeTTaCalculus.OccurrenceCommits (fire)
open Relation (ReflTransGen)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Q A E J O G : Type} {R : Q → Type}


variable (H : Handler J R E)

def PairStep (before after : Multiset (Cell J R A E)) : Prop :=
  ∃ (t u : Task J R A) (e f : E) (rest : Multiset (Cell J R A E)), before = .inl t ::ₘ .inr e ::ₘ rest ∧
    Respond H t e u f ∧ after = .inl u ::ₘ .inr f ::ₘ rest

def entry {T : Type} : T ⊕ Cell J R A E → Option (Cell J R A E)
  | .inl _ => none
  | .inr v => some v

variable (X : Frames Tm Hom) (prior : G) [DecidableEq O] (s : World Tm O G J R A E)

def board := (s.present.val.map s.label).filterMap entry

omit [DecidableEq O] in
theorem member (v : Cell J R A E) :
    v ∈ board s ↔ ∃ i, live s i v := by
  rw [board,Multiset.mem_filterMap]
  constructor
  · rintro ⟨t,h,a⟩
    obtain ⟨i,hi,found⟩ := Multiset.mem_map.mp h
    cases t with
    | inl => contradiction
    | inr w => cases a; exact ⟨i,hi,found⟩
  · rintro ⟨i,hi,found⟩
    exact ⟨_,Multiset.mem_map.mpr ⟨i,hi,found⟩,rfl⟩

abbrev remaining (j h : O) := (s.present.erase j).erase h
abbrev rest (j h : O) := ((remaining s j h).val.map s.label).filterMap entry

omit [DecidableEq O] in
theorem distinct {j h : O} {t : Task J R A} {e : E}
    (job : live s j (.inl t)) (host : live s h (.inr e)) : j ≠ h := by
  rintro rfl
  cases job.2.symm.trans host.2

private theorem split {j : O} {p : Finset O} (h : j ∈ p) :
    p.val = j ::ₘ (p.erase j).val :=
  (congrArg Finset.val (Finset.insert_erase h)).symm.trans
    (Finset.insert_val_of_notMem (Finset.notMem_erase j p))

theorem chosen {j h : O} {t : Task J R A} {e : E}
    (job : live s j (.inl t)) (host : live s h (.inr e)) :
    board s = .inl t ::ₘ .inr e ::ₘ rest s j h := by
  have inside := Finset.mem_erase.mpr ⟨(distinct s job host).symm,host.1⟩
  unfold board
  rw [split job.1,split inside,Multiset.map_cons,Multiset.map_cons,job.2,host.2]
  simp [entry,rest,remaining]

theorem present (i : Sites O) (u : Task J R A) (f : E) :
    (next X s i u f).present = insert i.resume (insert i.update (remaining s i.job i.host)) := by
  ext j
  simp [next,publish,change,replace,Selection.commit,fire,remaining]
  tauto

theorem populated {i : Sites O} (u : Task J R A) (f : E) (free : fresh s i) :
    board (next X s i u f) = .inl u ::ₘ .inr f ::ₘ rest s i.job i.host := by
  obtain ⟨ne,r,v⟩ := free
  let a := remaining s i.job i.host
  have old : a ⊆ s.present := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have noR : i.resume ∉ insert i.update a :=
    fun h => (Finset.mem_insert.mp h).elim ne (fun q => r (old q))
  have noU : i.update ∉ a := fun h => v (old h)
  have unchanged : a.val.map (next X s i u f).label = a.val.map s.label := by
    apply Multiset.map_congr rfl
    intro k live
    have d : k ≠ i.resume := fun h => r (h ▸ old live)
    have g : k ≠ i.update := fun h => v (h ▸ old live)
    simp only [next,publish,change,replace,relabel,d,g,↓reduceIte]
    exact (extend X _).act_id _
  have resume : (next X s i u f).label i.resume = .inr (.inl u) := by
    simp [next,publish,change,replace,relabel]
  have updated : (next X s i u f).label i.update = .inr (.inr f) := by
    simp [next,publish,change,replace,relabel,ne.symm]
  unfold board
  erw [present,Finset.insert_val_of_notMem noR,Finset.insert_val_of_notMem noU,
    Multiset.map_cons,Multiset.map_cons,unchanged,resume,updated]
  simp [entry,rest,a]
  exact Multiset.filterMap_cons_some _ _ _ rfl

theorem valid_next (i : Sites O) (u : Task J R A) (f : E) :
    valid X (next X s i u f) ↔ valid X s := by
  unfold valid
  change consistent (extend X _) s.frame ((change X s i u f).facts (extend X _) s) ↔ _
  rw [facts X s i u f]

variable {s t : World Tm O G J R A E}

theorem project (step : (execution X H prior).Moves s t) :
    valid X t ∧ PairStep H (board s) (board t) := by
  obtain ⟨ok,i,u,f,⟨w,e,j,h,act⟩,free,rfl⟩ := (step_iff ..).mp step
  exact ⟨(valid_next ..).mpr ok,_,_,_,_,_,chosen s j h,act,populated X s u f free⟩

variable [Infinite O]

theorem lift_to {after : Multiset (Cell J R A E)} (ok : valid X s)
    (step : PairStep H (board s) after) :
    ∃ t, (execution X H prior).Moves s t ∧ board t = after := by
  obtain ⟨w,u,e,f,r,before,act,rfl⟩ := step
  have left : Sum.inl w ∈ board s := by rw [before]; simp
  have right : Sum.inr e ∈ board s := by rw [before]; simp
  obtain ⟨j,job⟩ := (member s _).mp left
  obtain ⟨h,host⟩ := (member s _).mp right
  have rem : rest s j h = r :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp ((chosen s job host).symm.trans before))
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset s.present
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (insert b s.present)
  let i : Sites O := ⟨j,h,a,b⟩
  have free : fresh s i := ⟨fun h => ha (Finset.mem_insert.mpr (.inl h)),
    fun h => ha (Finset.mem_insert.mpr (.inr h)),hb⟩
  refine ⟨next X s i u f,(step_iff ..).mpr
    ⟨ok,i,u,f,⟨w,e,job,host,act⟩,free,rfl⟩,?_⟩
  rw [populated X s u f free]
  exact congrArg (fun r => Sum.inl u ::ₘ Sum.inr f ::ₘ r) rem

theorem run_iff (ok : valid X s) (after : Multiset (Cell J R A E)) :
    (∃ t, ReflTransGen (execution X H prior).Moves s t ∧ board t = after) ↔
      ReflTransGen (PairStep H) (board s) after := by
  constructor
  · rintro ⟨t,path,rfl⟩
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (project H X prior step).2
  · intro path
    induction path with
    | refl => exact ⟨s,.refl,rfl⟩
    | tail _ step ih =>
      obtain ⟨t,path,rfl⟩ := ih
      have still : valid X t := by
        cases path with
        | refl => exact ok
        | tail _ last => exact (project H X prior last).1
      obtain ⟨u,last,eq⟩ := lift_to H X prior still step
      exact ⟨u,path.tail last,eq⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog
