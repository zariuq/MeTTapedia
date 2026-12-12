module

public import Mettapedia.Logic.TierZero.ScopedTransform

/-! # Named parent edges survive a physical Transform firing

Occurrences have an address and a sequent label. A store represents an open
proof cache if looking up an address agrees with membership of the addressed
occurrence. A successful firing preserves this representation after appending the
result, including when two premises read the same physical occurrence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Physical
open Mettapedia.Logic.TierZero
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (fire)
universe u

variable {T : Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]
abbrev Named (T : Theory.{u}) := Kid × Sequent T
abbrev NamedStore (T : Theory.{u}) := Configuration (Sequent T) (Named T)

def Represents (lib done : List (Sequent T)) (s : NamedStore T) := ∀ k j,
    (k,j) ∈ s.present ↔ lookup (P := presentation T) lib done k = some j

private theorem addresses (lib done : List (Sequent T)) (s : NamedStore T) (rep : Represents lib done s)
    (ps : List (Sequent T)) (kids : List Kid) :
    discharge (P := presentation T) (lookup lib done) ps kids = true ↔
      ∃ read : List (Named T), read.map Prod.fst = kids ∧ read.map Prod.snd = ps ∧
        ∀ o ∈ read, o ∈ s.present := by
  induction ps generalizing kids with
  | nil =>
    cases kids with
    | nil => exact ⟨fun _ => ⟨[],rfl,rfl,by simp⟩,fun _ => rfl⟩
    | cons k ks =>
      constructor
      · intro h; contradiction
      · rintro ⟨read,h1,h2,_⟩; cases read <;> contradiction
  | cons p ps ih =>
    cases kids with
    | nil =>
      constructor
      · intro h; contradiction
      · rintro ⟨read,h1,h2,_⟩; cases read <;> contradiction
    | cons k ks =>
      change (decide (lookup (P := presentation T) lib done k = some p) && _) = true ↔ _
      rw [Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨hit,tail,ksEq,psEq,present⟩
        exact ⟨(k,p) :: tail,by simp [ksEq],by simp [psEq],by
          intro o m; rcases List.mem_cons.mp m with rfl | m
          · exact (rep k p).mpr hit
          · exact present o m⟩
      · rintro ⟨read,h1,h2,present⟩
        cases read with
        | nil => contradiction
        | cons o rest =>
          obtain ⟨i,j⟩ := o
          obtain ⟨rfl,kids⟩ := List.cons.inj h1
          obtain ⟨rfl,claims⟩ := List.cons.inj h2
          exact ⟨(rep _ _).mp (present _ List.mem_cons_self),rest,kids,claims,
            fun o m => present o (List.mem_cons_of_mem _ m)⟩

/-- Read the cited parent occurrences and allocate exactly the next proof-node address. -/
def selection (read : List (Named T)) (idx : Nat) (c : Sequent T) : Selection (Named T) :=
  ⟨[],read,[(.node idx,c)]⟩

private theorem valid_read (s : NamedStore T) (consistent : (GroundAtomEffects.action _).Consistent s.equations)
    (ps : List (Sequent T)) (c : Sequent T) (idx : Nat) (read : List (Named T))
    (same : read.map Prod.snd = ps) (present : ∀ o ∈ read, o ∈ s.present)
    (fresh : (Kid.node idx,c) ∉ s.present) :
    (selection read idx c).Valid (GroundAtomEffects.action _) Prod.snd (firing ps c) s := by
  obtain rfl := same
  obtain ⟨⟨⟩,solved⟩ := consistent
  refine ⟨by simp [selection],by simp [selection],rfl,by simp [firing,selection],rfl,?_,?_,by intro check m; cases m⟩
  · exact ⟨by simp [selection,Selection.commit],fun o m => present o (List.mem_toFinset.mp m),
      by simp [selection,Selection.commit],by simpa [selection,Selection.commit] using fresh,
      by simp [selection,Selection.commit]⟩
  · refine ⟨(),?_⟩
    simp only [Selection.problem,SubstitutionAction.models_append]
    refine ⟨⟨⟨solved,by intro pair m; cases m⟩,?_⟩,by intro pair m; cases m⟩
    apply (Selection.models_equations_iff _ _ _ (by simp [firing,selection])).mpr
    change List.Forall₂ (fun p o => p = o.2) (read.map Prod.snd) read
    clear present
    induction read with
    | nil => exact .nil
    | cons o os ih => exact .cons rfl ih

private theorem represented_after (lib done : List (Sequent T)) (s : NamedStore T)
    (rep : Represents lib done s) (ps : List (Sequent T)) (c : Sequent T) (read : List (Named T)) :
    Represents lib (done ++ [c]) ((selection read done.length c).result Prod.snd (firing ps c) s) := by
  intro k j
  change (k,j) ∈ fire s.present (selection read done.length c).commit ↔ _
  have old := rep k j
  simp only [fire,selection,Selection.commit,List.toFinset_nil,Finset.sdiff_empty,Finset.mem_union,
    List.mem_toFinset,List.mem_singleton,old]
  cases k with
  | hyp i => simp [lookup]
  | node i =>
    by_cases earlier : i < done.length
    · simp [lookup,List.getElem?_append_left earlier,Nat.ne_of_lt earlier]
    · have hle : done.length ≤ i := Nat.le_of_not_gt earlier
      by_cases last : i = done.length
      · subst i; simp [lookup,eq_comm]
      · have diff : i - done.length ≠ 0 := by omega
        simp [lookup,List.getElem?_eq_none hle,List.getElem?_append_right hle,last,diff]

/-- At every represented cache, the source's ordered edge check is equivalent to
an actual Transform selection naming those same parents and producing the next
node at its new address. The result represents the extended cache. -/
theorem named_firing (lib done : List (Sequent T)) (s : NamedStore T) (rep : Represents lib done s)
    (consistent : (GroundAtomEffects.action _).Consistent s.equations)
    (ps : List (Sequent T)) (c : Sequent T) (kids : List Kid) :
    discharge (P := presentation T) (lookup lib done) ps kids = true ↔
    ∃ read : List (Named T), read.map Prod.fst = kids ∧
      (selection read done.length c).Valid (GroundAtomEffects.action _) Prod.snd (firing ps c) s ∧
      Represents lib (done ++ [c]) ((selection read done.length c).result Prod.snd (firing ps c) s) := by
  rw [addresses lib done s rep]
  constructor
  · rintro ⟨read,names,values,present⟩
    have fresh : (Kid.node done.length,c) ∉ s.present := by simp [rep _ _,lookup]
    exact ⟨read,names,valid_read s consistent ps c _ read values present fresh,
      represented_after lib done s rep ps c read⟩
  · rintro ⟨read,names,valid,_⟩
    obtain ⟨⟨⟩,solved⟩ := valid.consistent
    have matched :=  (Selection.models_problem _ valid solved).2.2.1
    change List.Forall₂ (fun p o => p = o.2) ps read at matched
    have eq : List.Forall₂ Eq ps (read.map Prod.snd) := List.forall₂_map_right_iff.mpr matched
    exact ⟨read,names,(show ps = read.map Prod.snd by simpa only [List.forall₂_eq_eq_eq] using eq).symm,fun o m =>
      valid.occurrences.kept_subset (List.mem_toFinset.mpr m)⟩

/-- A receipt per graph node. The same ordered physical read list feeds the
selection validator and identifies the original incoming edges. The list of
outputs records exactly one produced value per firing. -/
inductive NamedTrace (T : Theory.{u}) [DecidableEq T.Decl] [DecidableEq T.J] :
    Nat → NamedStore T → Graph T → List (Sequent T) → NamedStore T → Prop
  | nil {n s} : NamedTrace T n s [] [] s
  | cons {n s r Γ kids ps c read rest outputs final} :
    (presentation T).inst r Γ = some (ps,c) →
    read.map Prod.fst = kids →
    (selection read n c).Valid (GroundAtomEffects.action _) Prod.snd (firing ps c) s →
    NamedTrace T (n+1) ((selection read n c).result Prod.snd (firing ps c) s) rest outputs final →
    NamedTrace T n s ((r,Γ,kids) :: rest) (c :: outputs) final

private theorem run_found {P : Presentation.{u}} [DecidableEq P.J] (lib done : List P.J)
    {r a ps c kids} (g : List (Node P)) (instance_ : P.inst r a = some (ps,c)) :
    run lib done ((r,a,kids) :: g) =
      (if discharge (P := P) (lookup lib done) ps kids then run lib (done ++ [c]) g else none) := by
  simp [run,instance_]

private theorem run_missing {P : Presentation.{u}} [DecidableEq P.J] (lib done : List P.J)
    {r a} (instance_ : P.inst r a = none) (kids : List Kid) (rest : List (Node P)) :
    run lib done ((r,a,kids) :: rest) = none := by simp [run,instance_]

theorem trace_of_run (lib done : List (Sequent T)) (g : Graph T) (s : NamedStore T)
    (rep : Represents lib done s) (consistent : (GroundAtomEffects.action _).Consistent s.equations)
    {out} (h : run (P := presentation T) lib done g = some out) :
    ∃ writes t, out = done ++ writes ∧ NamedTrace T done.length s g writes t := by
  induction g generalizing done s with
  | nil => cases h; exact ⟨[],s,by simp,.nil⟩
  | cons node g ih =>
    obtain ⟨r,Γ,kids⟩ := node
    cases row : (presentation T).inst r Γ with
    | none => rw [run_missing lib done row] at h; contradiction
    | some rowData =>
      obtain ⟨ps,c⟩ := rowData
      rw [run_found lib done g row] at h
      split at h
      · rename_i enabled
        obtain ⟨read,names,valid,after⟩ := (named_firing lib done s rep consistent ps c kids).mp enabled
        obtain ⟨writes,t,result,trace⟩ := ih (done ++ [c]) _ after valid.consistent h
        exact ⟨c :: writes,t,by simpa using result,.cons row names valid (by simpa using trace)⟩
      · contradiction

theorem run_of_trace {lib done : List (Sequent T)} {n s g writes t}
    (tr : NamedTrace T n s g writes t) (index : n = done.length) (rep : Represents lib done s)
    (consistent : (GroundAtomEffects.action _).Consistent s.equations) :
    run (P := presentation T) lib done g = some (done ++ writes) ∧ Represents lib (done ++ writes) t := by
  induction tr generalizing done with
  | nil => simpa [run] using rep
  | @cons n s r Γ kids ps c read rest outputs final row names valid _ ih =>
    subst n
    have nextRep := represented_after lib done s rep ps c read
    have enabled := (named_firing lib done s rep consistent ps c kids).mpr ⟨read,names,valid,nextRep⟩
    rw [run_found lib done rest row, ite_eq_left enabled]
    simpa using ih (done := done ++ [c]) (by simp) nextRep valid.consistent

/-- All receipts compose. An open ordered graph and its named physical execution
return exactly the same cache, including on malformed parent lists or forward references. -/
theorem named_trace_iff (lib done out : List (Sequent T)) (g : Graph T) (s : NamedStore T)
    (rep : Represents lib done s) (consistent : (GroundAtomEffects.action _).Consistent s.equations) :
    (∃ writes t, out = done ++ writes ∧ NamedTrace T done.length s g writes t) ↔
      run (P := presentation T) lib done g = some out := by
  refine ⟨?_, trace_of_run lib done g s rep consistent⟩
  rintro ⟨writes,t,rfl,tr⟩
  exact (run_of_trace tr rfl rep consistent).1

theorem firing_count {n s g writes t} (tr : NamedTrace T n s g writes t) :
    writes.length = g.length := by induction tr <;> simp_all

def initialNamed (lib : List (Sequent T)) : NamedStore T :=
  ⟨[],(lib.mapIdx (fun i j => (Kid.hyp i,j))).toFinset⟩

theorem initial_represents (lib : List (Sequent T)) : Represents lib [] (initialNamed lib) := by
  intro k j
  cases k with
  | node i => simp [initialNamed,List.mem_mapIdx,lookup]
  | hyp i =>
    simp [initialNamed,List.mem_mapIdx,lookup,List.getElem?_eq_some_iff]


/-- From the concrete import store, there is a receipt sequence producing exactly
the given result cache iff the authored graph checker returns that cache. -/
theorem initial_trace_iff (lib : List (Sequent T)) (g : Graph T) (out : List (Sequent T)) :
    (∃ t, NamedTrace T 0 (initialNamed lib) g out t) ↔ run (P := presentation T) lib [] g = some out := by
  have consistent : (GroundAtomEffects.action (Sequent T)).Consistent (initialNamed lib).equations :=
    ⟨(),by intro pair mem; cases mem⟩
  have h := named_trace_iff lib [] out g (initialNamed lib) (initial_represents lib) consistent
  simpa using h


end Mettapedia.Logic.TierZero.Scoped.Physical
