module

public import Mettapedia.GSLT.Compilation.Correctness.Families.NumeralOperands

/-!
# All stages of the successor diagram are admitted

The first stage installs the empty table. Its relation, arity, position
and authority remain fixed. The only fresh obligation at each successor
is the formation of one more row at the declared sort.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open IndCompiler IndCompiler.Contextual
open PresentedRoutes

namespace Vocabulary

variable {ν : Names} {T : Motion.Theory} (b : Vocabulary ν T)

def entries (n : Nat) := (List.range n).map fun i => [b.u.term i]
def service (n : Nat) : Service := ⟨ν.relation,.table [b.u.type] (b.entries n)⟩

theorem service_rows (n : Nat) :
    (rows ν n).mapM (SourceInstallation.tuple T [b.u.type]) = .ok (b.entries n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows_succ,List.mapM_append,ih,List.mapM_cons,b.tuple]
    simp [entries,List.range_succ,bind,pure,Except.bind,Except.pure]

theorem service_read (n : Nat) :
    SourceInstallation.service T (table ν n) = .ok (b.service n) := by
  have sort : SourceOperands.typeOf T 0 [] (text ν.sort) = .ok b.u.type := by
    rw [text,SourceOperands.typeOf,b.nat]
    rfl
  rw [table,text,SourceInstallation.service]
  simp only [List.mapM_cons,List.mapM_nil,sort,bind,pure,Except.bind,Except.pure,service_rows]
  rfl

theorem all_typed (n : Nat) :
    (b.entries n).all (Service.wellTyped T.entry [b.u.type]) := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact b.typed i

theorem declared {p : Program} (v : Vocabulary ν p.root)
    (start : p.declared (v.service 0)) (n : Nat) : p.declared (v.service n) := by
  simp only [Program.declared,Program.unused,service,Service.valid,v.all_typed] at *
  exact start

theorem layout {p : Program} (v : Vocabulary ν p.root) (prior : List Service)
    (start : ({p with services := prior ++ [v.service 0]} : Program).validLayout)
    (n : Nat) : ({p with services := prior ++ [v.service n]} : Program).validLayout := by
  simp only [Program.validLayout,Program.readDenials,List.map_append,List.map_cons,List.map_nil,List.all_append,
    List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at start ⊢
  obtain ⟨⟨⟨layout,prior,first⟩,neg⟩,bound⟩ := start
  exact ⟨⟨⟨layout,prior,declared v first n⟩,neg⟩,bound⟩

end Vocabulary

variable {ν : Names} {r : ModuleGrammar.Reader} {lookup : String → Option Document} {file : String}

abbrev First (ν : Names) (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file : String) :=
  Installed r lookup (entry ν file 0).site

namespace First

variable (a : First ν r lookup file) (v : Vocabulary ν a.submission.program.root)

theorem initial :
    a.submission.program.services =
      a.submission.program.root.judgments.filterMap Service.ofDeclaration ++ [v.service 0] := by
  obtain ⟨⟨docs,_,_,_,supplied⟩,_⟩ := a.submission.provenance
  rw [a.source] at supplied
  unfold Selection.services at supplied
  have chosen : (a.document.selection (entry ν file 0).site).providers = provide ν 0 :=
    provides_at 0 (entry ν file 0).site rfl
  simp only [chosen,provide,v.service_read,bind,pure,Except.bind,Except.pure] at supplied
  exact (Except.ok.inj supplied).symm

def offer (n : Nat) : Offer a.submission where
  providers := provide ν n
  services := a.submission.program.root.judgments.filterMap Service.ofDeclaration ++ [v.service n]
  offered := by
    simp [Selection.services,provide,v.service_read,bind,pure,Except.bind,Except.pure]
  valid := by
    apply Vocabulary.layout v _ _ n
    rw [← initial a v]
    exact a.submission.stage.layout

theorem accepted (n : Nat) :
    request ν a.submission n = .ok (offer a v n) := by
  have h := (offer a v n).offered
  have ready := (offer a v n).valid
  unfold request Offer.check
  split
  · rename_i eq
    exact nomatch eq.symm.trans h
  · rename_i services eq
    change ({a.submission.source.pick with providers := provide ν n} : Selection).services _ =
      .ok (offer a v n).services at h
    cases Except.ok.inj (eq.symm.trans h)
    rw [dite_eq_left ready]
    rfl

theorem same_source (n : Nat) :
    (offer a v n).submission.source =
      ⟨r,a.document.input,a.document.selection (entry ν file n).site⟩ := by
  change ({a.submission.source with pick := {a.submission.source.pick with
      providers := provide ν n}} : Source) = _
  rw [a.source,← provides_at n (entry ν file n).site rfl]
  rfl

def actions := diagram ν a.submission (offer a v) (accepted a v)

#print axioms accepted
#print axioms same_source
#print axioms actions

end First
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable
