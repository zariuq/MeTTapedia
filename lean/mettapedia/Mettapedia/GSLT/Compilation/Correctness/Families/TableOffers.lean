module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveTables
public import Mettapedia.GSLT.Compilation.Correctness.Families.SuccessorRoutes

/-!
# Interpreting a growing table of providers

An offer fixes the parse, the selected theory and all its rules. An
extension of a table keeps each previous row at its own position. We
derive the action on every open rule instance, including on conversions
of a tuple at a dependent relation. No statement about answers at a
later stage is needed as a premise.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments IndCompiler IndCompiler.Contextual
open SortReadback (bind_ok)
open LbnfDecode (Decode)
open PresentedRoutes

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document} {s : Site}

/-- Locate the actual service offered by each closed declaration.
Computed judgments come first. The remaining service slots have the
order of the declarations, including tables with no rows. -/
theorem Installed.services (a : Installed r lookup s) {ds : List Atom}
    (env : s.providers = .expression (.symbol "relations" :: ds)) :
    ∃ extra, a.submission.program.services =
      a.submission.program.root.judgments.filterMap Service.ofDeclaration ++ extra ∧
      List.Forall₂ (fun d v => SourceInstallation.service a.submission.program.root d = .ok v)
        (ds.filter ProviderTables.installedProvider) extra := by
  obtain ⟨_,_,_,_,seen⟩ := a.submission.provenance.1
  rw [a.source] at seen
  change (a.document.selection s).services _ = .ok _ at seen
  unfold Document.selection at seen
  unfold Selection.services at seen
  obtain ⟨extra,read,eq⟩ := bind_ok seen
  rw [Site.steps,env] at read
  exact ⟨extra,(Except.ok.inj eq).symm,
    Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read⟩

namespace GrowingTable

theorem closed (ν : Names) (n : Nat) : ProviderTables.closedOperand (numeral ν n) := by
  induction n with
  | zero => simp [numeral,text,ProviderTables.closedOperand]
  | succ n ih => simp [numeral,text,ProviderTables.closedOperand,ih]

theorem admitted (ν : Names) (n : Nat) : ProviderTables.installedProvider (table ν n) := by
  change (rows ν n).all ProviderTables.closedOperand
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  simp [row,ProviderTables.closedOperand,closed]

variable {ν : Names} {base : Submission} {n : Nat} {T : Motion.Theory}

def provide (ν : Names) (k : Nat) (T : Motion.Theory) : Decode (List Service) := do
  return [← SourceInstallation.service T (table ν k)]

/-- The family reader installs precisely the service given by this offer. -/
theorem provides_at (k : Nat) (s : Site)
    (env : s.providers = .expression [.symbol "relations",table ν k]) :
    (SourceInstallation.selection s.pick s.steps).providers = provide ν k := by
  funext t
  rw [Site.steps,env]
  simp only [List.filter_cons,admitted,↓reduceIte,List.filter_nil]
  change [table ν k].mapM (SourceInstallation.service t) = _
  rw [List.mapM_cons,provide]
  cases SourceInstallation.service t (table ν k) <;> rfl

theorem typed_rows {v : Service}
    (seen : SourceInstallation.service T (table ν n) = .ok v) :
    ∃ ts entries, [text ν.sort].mapM (SourceOperands.typeOf T 0 []) = .ok ts ∧
      (rows ν n).mapM (SourceInstallation.tuple T ts) = .ok entries ∧
      v = ⟨ν.relation,.table ts entries⟩ := by
  rw [table,text,SourceInstallation.service] at seen
  obtain ⟨ts,types,seen⟩ := bind_ok seen
  obtain ⟨entries,read,eq⟩ := bind_ok seen
  exact ⟨_,_,types,read,(Except.ok.inj eq).symm⟩

theorem at_row {v : Service} (seen : SourceInstallation.service T (table ν n) = .ok v) :
    ∃ ts entries, v = ⟨ν.relation,.table ts entries⟩ ∧ entries.length = n ∧
      ∀ k, k < n → ∃ xs, entries[k]? = some xs ∧
        SourceInstallation.tuple T ts (row ν k) = .ok xs := by
  obtain ⟨ts,entries,_,read,rfl⟩ := typed_rows seen
  have aligned := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
  have len : (rows ν n).length = n := by simp [rows]
  have same := aligned.length_eq.symm.trans len
  refine ⟨_,_,rfl,same,fun k less => ?_⟩
  have a : k < (rows ν n).length := by simpa [len] using less
  have b : k < entries.length := by simpa [same] using less
  refine ⟨entries[k],List.getElem?_eq_getElem b,?_⟩
  simpa [rows] using (List.forall₂_iff_get.mp aligned).2 k a b

theorem inclusion {v w : Service}
    (first : SourceInstallation.service T (table ν n) = .ok v)
    (next : SourceInstallation.service T (table ν (n+1)) = .ok w) : v.Included w := by
  obtain ⟨ts,entries,types,before,rfl⟩ := typed_rows first
  obtain ⟨us,more,same,after,rfl⟩ := typed_rows next
  cases Except.ok.inj (types.symm.trans same)
  rw [rows_succ,List.mapM_append,before] at after
  cases h : [row ν n].mapM (SourceInstallation.tuple T ts) with
  | error msg => simp [h,bind,Except.bind] at after
  | ok last =>
    simp [h,bind,Except.bind] at after
    cases Except.ok.inj after
    exact .append _ _ _ _

def request (ν : Names) (s : Submission) (k : Nat) := Offer.check s (provide ν k)

theorem received {v : Offer base} (ok : request ν base n = .ok v) :
    ∃ p, SourceInstallation.service base.program.root (table ν n) = .ok p ∧
      v.services = base.program.root.judgments.filterMap Service.ofDeclaration ++ [p] := by
  unfold request Offer.check at ok
  split at ok
  · contradiction
  · rename_i services seen
    split at ok
    · cases Except.ok.inj ok
      unfold Selection.services at seen
      obtain ⟨xs,items,eq⟩ := bind_ok seen
      change provide ν n _ = .ok _ at items
      obtain ⟨p,checked,one⟩ := bind_ok items
      cases Except.ok.inj one
      exact ⟨_,checked,(Except.ok.inj eq).symm⟩
    · contradiction

theorem add_last (pre : List Service) {v w : Service} (h : v.Included w)
    (i : Nat) (z : Service) (old : (pre ++ [v])[i]? = some z) :
    ∃ t, (pre ++ [w])[i]? = some t ∧ z.Included t := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | zero => cases old; exact ⟨_,rfl,h⟩
    | succ i => simp at old
  | cons s rest ih =>
    cases i with
    | zero => cases old; exact ⟨_,rfl,.same _⟩
    | succ i => exact ih i old

theorem larger {v w : Offer base} (here : request ν base n = .ok v)
    (there : request ν base (n+1) = .ok w) :
    Images v.submission w.submission id := by
  obtain ⟨s,a,src⟩ := received here
  obtain ⟨t,b,dst⟩ := received there
  apply v.larger w id
  intro i z seen
  change v.services[i]? = some z at seen
  rw [src] at seen
  rw [dst]
  exact add_last _ (inclusion a b) i z seen

def label (_ : Nat) : Atom := .expression [.symbol "interpret",
    .expression [.symbol "sorts"],.expression [.symbol "operators"],.expression [.symbol "judgments"]]

/-- Each arrow keeps the syntax action and adds one fact. It can
therefore enable a new computation even though it preserves all old
ones. -/
def diagram (ν : Names) (base : Submission) (v : Nat → Offer base)
    (accepted : ∀ i, request ν base i = .ok (v i)) :
    Actions (Successors.index label) where
  input i := (v ((Successors.graph label).name i)).submission
  act _ := id
  unit _ _ := rfl
  join _ _ _ := rfl
  images := by
    intro i j u given
    obtain ⟨k,seen⟩ := given
    rw [Successors.arrow] at seen
    cases seen
    exact larger (accepted k) (accepted (k+1))
  agree _ _ _ _ := rfl

#print axioms Installed.services
#print axioms at_row
#print axioms larger
#print axioms diagram

end GrowingTable
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
