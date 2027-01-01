module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Handoff
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# An installed group at a later cut of a live theory

A read-only lookup program builds the source group. Its reads include
absent declarations, ordered alternatives and other decisions of the
reader. A missing definition can be the reason an expression was built
as data. On a version mismatch a slow check may validate the actual
reads. A deferred check simply runs the language on the current cut.

A checked result is paired with the versions at the cut where it was
checked. A later successful comparison certifies that result, even if
the positive recheck happened well after the original compilation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Live

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.Machines.ReadOnlyQuery (Program Reads checkReads checkReads_iff run_eq_of_agrees)
open Stack (Env Memory)

universe u v w z

variable {K : Type u} {D : Type v} {A : Type w} {C : Type z} {n : Nat}
    {store : History n K D} {group : K → C} {revision : Cut n → C → Nat}

def read (world : K → D) (query : Program K D A) :=
  Mettapedia.Machines.ReadOnlyQuery.run world query

variable [DecidableEq C] [DecidableEq D]

def held (query : Program K D A) (compiled checked : Cut n)
    (store : History n K D) (group : K → C) (revision : Cut n → C → Nat) (now : Cut n) :=
  let keys := (read (store compiled) query).reads
  checkReads (store checked) keys && checkStamp revision now (takeStamp group revision checked keys)

theorem same_cut (clock : IsVersioning store group revision)
    {compiled checked now : Cut n} (later : checked ≤ now) (query : Program K D A)
    (valid : held query compiled checked store group revision now) :
    read (store now) query = read (store compiled) query := by
  obtain ⟨seen,version⟩ := Bool.and_eq_true_iff.mp valid
  exact run_eq_of_agrees _ _ query (agrees_of_stampAgrees clock later
    ((checkReads_iff ..).mp seen) ((checkStamp_iff ..).mp version))

/-- The retry policy can withhold an optimization. It never grants
it on the basis of an old successful observation alone. -/
def choose (query : Program K D A) (compiled checked : Cut n)
    (store : History n K D) (group : K → C) (revision : Cut n → C → Nat)
    (now : Cut n) (recheck : Bool) : A :=
  let saved := read (store compiled) query
  if held query compiled checked store group revision now ||
    (recheck && checkReads (store now) saved.reads)
  then saved.answer else (read (store now) query).answer

theorem delayed (clock : IsVersioning store group revision)
    {compiled checked now : Cut n} (later : checked ≤ now) (query : Program K D A)
    (recheck : Bool) :
    choose query compiled checked store group revision now recheck =
      (read (store now) query).answer := by
  simp only [choose]
  split
  · rename_i accepted
    have same : read (store now) query = read (store compiled) query := by
      rcases Bool.or_eq_true_iff.mp accepted with recent|slow
      · exact same_cut clock later query recent
      · exact run_eq_of_agrees _ _ query ((checkReads_iff ..).mp
          (Bool.and_eq_true_iff.mp slow).2)
    rw [same]
  · rfl

variable {F : Type} [DecidableEq F] {sig : Signature F}

/-- The current group is determined by the source equations obtained
at this cut. Link failure is outside the native answer judgment. -/
def Answers (world : K → D) (query : Program K D (Option (Definitions sig)))
    (c : Call sig) (budget : Nat) (v : Word) : Prop :=
  ∃ (source : Definitions sig) (code : Family sig) (k : Nat), (read world query).answer = some source ∧
    (∀ f, link sig f (source f) = some (code f)) ∧ k < budget ∧
    Returns code (code c.name) c.args k v

omit [DecidableEq D] in
/-- Once a reader supplies the source at the current cut, dispatch is
independent of how that reader established its freshness. -/
theorem current_iff {world : K → D}
    (query : Program K D (Option (Definitions sig))) {source : Definitions sig}
    (available : (read world query).answer = some source)
    {code : Family sig} (linked : ∀ f, link sig f (source f) = some (code f))
    {table : Table code} {limit : Nat} {grants : List Nat} {c : Call sig}
    {unused : Env (width sig)} {scratch : Memory}
    (space : run table limit grants c unused scratch ≠ .full) (v : Word) :
    run table limit grants c unused scratch = .answer v ↔
      Answers world query c grants.sum v := by
  rw [result_iff space]
  constructor
  · rintro ⟨k,spent,answer⟩
    exact ⟨source,code,k,available,linked,spent,answer⟩
  · rintro ⟨defs,actual,k,readout,built,spent,answer⟩
    obtain rfl := Option.some.inj (available.symm.trans readout)
    have same : actual = code := funext fun f => Option.some.inj ((built f).symm.trans (linked f))
    subst actual
    exact ⟨k,spent,answer⟩

theorem installed_iff {compiled checked now : Cut n}
    (query : Program K D (Option (Definitions sig))) {source : Definitions sig}
    (issued : (read (store compiled) query).answer = some source)
    {code : Family sig} (linked : ∀ f, link sig f (source f) = some (code f))
    (clock : IsVersioning store group revision) (later : checked ≤ now)
    (valid : held query compiled checked store group revision now)
    {table : Table code} {limit : Nat} {grants : List Nat} {c : Call sig}
    {unused : Env (width sig)} {scratch : Memory}
    (space : run table limit grants c unused scratch ≠ .full) (v : Word) :
    run table limit grants c unused scratch = .answer v ↔
      Answers (store now) query c grants.sum v := by
  have available := (congrArg (fun r => r.answer) (same_cut clock later query valid)).trans issued
  exact current_iff query available linked space v

end Live

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
