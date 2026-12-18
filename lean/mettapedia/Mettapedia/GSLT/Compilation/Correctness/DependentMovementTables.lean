module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSupport
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# A finite table for every successful dependent reading

A table records answers at actual scoped terms. Unlisted questions
receive no answer. Entries for separate declarations are indexed by
their full source origins, so equal display names cause no collision.
The table can be read directly by the ordinary source elaborator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Advice

open MovementTelescopes (Site Origin)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ParametricDecode (Hypothesis)


abbrev Reply (x : Question) := Option (Term x.size)
abbrev Table := List (Σ x : Question, Reply x)

def lookup (x : Question) : Table → Reply x
  | [] => none
  | ⟨y,a⟩ :: rest => if same : y = x then cast (congrArg Reply same) a else lookup x rest

def record (f : Suggestions) (xs : List Question) : Table :=
  xs.map fun x => ⟨x,f x.context x.subject⟩

def answer (t : Table) : Suggestions := fun Γ x => lookup ⟨_,Γ,x⟩ t

theorem on_record (f : Suggestions) (xs : List Question) :
    Agrees f (answer (record f xs)) xs := by
  intro x mem
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases same : y = x
    · subst y
      simp [answer,lookup,record]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
      simpa only [answer,record,List.map_cons,lookup,show ¬y = x from same,↓reduceDIte] using tail

variable (e : Entry) (sig : Signature) (policy : Advice)

theorem represents (r : Site) :
    ∃ t, lower e sig (answer t) r = lower e sig (policy e r) r := by
  obtain ⟨xs,h⟩ := finite (ds := sig) e r (policy e r)
  exact ⟨record (policy e r) xs,h _ (on_record _ xs)⟩

abbrev Tables := List (MovementTelescopes.Origin × Table)

def read (tables : Tables) : Advice :=
  fun _ site => answer ((tables.lookup site.origin).getD [])

theorem together (sites : List Site) (unique : (sites.map Site.origin).Nodup) :
    ∃ tables : Tables, tables.map Prod.fst = sites.map Site.origin ∧
      ∀ r ∈ sites, lower e sig (read tables e r) r = lower e sig (policy e r) r := by
  induction sites with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain ⟨table,first⟩ := represents e sig policy x
    obtain ⟨records,order,rest⟩ := ih unique.2
    refine ⟨(x.origin,table) :: records,by simp [order],?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | other
    · simpa [read] using first
    · have apart : r.origin ≠ x.origin := by
        intro same
        exact unique.1 (List.mem_map.mpr ⟨r,other,same⟩)
      simpa [read,List.lookup,beq_eq_false_iff_ne.mpr apart,beq_eq_false_iff_ne.mpr apart.symm] using rest r other

theorem installed (T : Theory) :
    ∃ ts : Tables, ts.map Prod.fst = T.source.sites.map Site.origin ∧
      T.source.sites.mapM (fun r => lower T.entry T.judgments (read ts T.entry r) r) =
        some T.sites := by
  obtain ⟨tables,present,reproduces⟩ := together T.entry T.judgments T.advice
    T.source.sites T.source.distinct
  refine ⟨tables,present,List.mapM_eq_some_iff_forall₂.mpr
    (List.forall₂_iff_get.mpr ⟨T.count,?_⟩)⟩
  intro k a b
  rw [reproduces _ (List.get_mem _ _)]
  exact (List.forall₂_iff_get.mp T.aligned).2 k a b

def Installed (T : Theory) (choice : Advice) :=
  T.source.sites.mapM (fun r => lower T.entry T.judgments (choice T.entry r) r) =
    some T.sites

def reread (T : Theory) (choice : Advice) (h : Installed T choice) : Theory :=
  {T with advice := choice,installed := h}

theorem recompiled (T : Theory) (choice : Advice) (h : Installed T choice) :
    compile T.source choice = .ok (reread T choice h) := by
  unfold compile
  split
  · rename_i err
    rw [T.objects] at err
    contradiction
  · rename_i obj equal
    obtain rfl := Except.ok.inj (equal.symm.trans T.objects)
    split
    · rename_i err
      rw [T.headers] at err
      contradiction
    · rename_i ds success
      obtain rfl := Option.some.inj (success.symm.trans T.headers)
      split
      · rename_i err
        rw [show _ = some T.sites from h] at err
        contradiction
      · rename_i rs built
        obtain rfl := Option.some.inj (built.symm.trans h)
        rfl

theorem exactly (T : Theory) : compile T.source T.advice = .ok T :=
  recompiled T T.advice T.installed

end Advice

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Advice.installed
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Advice.recompiled
