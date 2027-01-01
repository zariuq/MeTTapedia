module

public import Mettapedia.GSLT.Compilation.AnswerSearch.DeclaredViews
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeReadback
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingReadback

/-!
# Reading scoped observations from streaming PeTTa runs

One proof reads back the named inference histories of a well-moded
signature. The second covers observations at named sites on a mutually
recursive graph. Only declared sites have to be implemented.

The local compilation checks in `StreamingRealization.Implements`
concern ports, unification, selected equations and bodies. Unsupported
host primitives cannot be justified by this theorem. The representation
of a source term carries its indices, operation and binder widths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped

open Hosting.Premises
open ModedInferences
open LanguageDef.SignatureIndexedABT (Term)
open LanguageDef.SignatureIndexedABT.Scheme (fill)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open SpaceSemantics (Program)
open StreamingRealization
open Streaming Streaming.CallerExtension

variable {K N : Type} {index : K → Nat} {lookup : Nat → Option K}
  (law : ∀ a, lookup (index a) = some a)
  {machine : Program} {base w : World}

def Syntax.encoding : Encoding (Term K) Atom :=
  ⟨Syntax.numbered index,Syntax.read lookup,Syntax.read_numbered law⟩

variable [DecidableEq K] {F : Inferences K} [∀ s, DecidableEq (F.Names s)]

/-- A raw completed answer bag decodes, and its multiplicities
are the cardinalities of the original named inference histories. -/
theorem Page.streaming (p : Page F) (tests : Tests F) (moded : ∀ s, (F.inference s).WellModed)
    {layout : Layout (Dictionary.Request (Term K) ⊕ Question K)}
    (compiled : Implements layout machine base ((Syntax.encoding law).program (p.executable tests)))
    (good : Preserved base w) (key : Nat) (q : Question K) {raw : Multiset Atom}
    (finished : Returns machine (request layout w key (.inr q)) raw) :
    ∃ b, (Syntax.encoding law).bag raw = some b ∧ b.map (Syntax.numbered index) = raw ∧
      ∀ a, (a ∈ b ↔ ModedInferences.Derives F p.supplies q a) ∧
      Finite {t // CallReturn.Evaluation (ModedInferences.program F p.supplies) (.call q) a t} ∧
      b.count a = Nat.card {t // CallReturn.Evaluation
        (ModedInferences.program F p.supplies) (.call q) a t} := by
  obtain ⟨b,run,read,encoded⟩ := (readback compiled good key _ raw).mp finished
  rw [Equations.Returns,p.reports] at run
  refine ⟨b,read,encoded,fun a => ⟨p.completed tests moded (o := .written) (q := q) run a,?_⟩⟩
  rw [Page.equations,p.definition_eq] at run
  exact p.count_named (o := .written) (q := q) run a

namespace Observations

open RecursiveObservations (Sites close replies)
variable {I : Type} (S : Sites (Question K) (Term K) I)
    {layout : Layout (Question K ⊕ I)}
    (impl : Implements layout machine base ((Syntax.encoding law).program (compile S.declared)))
    (good : Preserved base w) (key : Nat)

include impl good

omit [DecidableEq K] in
theorem done (q : Question K ⊕ I) (b : Multiset (Term K)) :
    Returns machine (request layout w key q) (b.map (Syntax.numbered index)) ↔
      (close S.full).Ends .written (S.forget q) b := by
  exact (encoded_iff impl good key q b).trans
    ((compile_iff ..).trans (S.answers .written q b))

variable [DecidableEq N] (pat : Pattern K N) (v : N → Term K)
    (parent : Question K) (i : I) (site : S.view i = pat.view v parent)

include site

theorem collection (b : Multiset (Term K)) :
    Returns machine (request layout w key (.inr i)) (b.map (Syntax.numbered index)) ↔
      ∃ raw, (close S.full).Ends .written (.inl (pat.ask.question v parent)) raw ∧
        b = raw.filterMap (pat.view v parent).select ∧
        ∀ x, x ∈ b ↔ ∃ z, (∀ n ∈ pat.fixedNames, z n = v n) ∧
          pat.ask.answer z ∈ raw ∧ fill id z 0 pat.result = x := by
  rw [done law S impl good,Sites.forget,Sum.map_inr,site]
  exact RecursiveObservations.Scoped.collected ..

theorem negative :
    Returns machine (request layout w key (.inr i)) 0 ↔
      ∃ raw, (close S.full).Ends .written (.inl (pat.ask.question v parent)) raw ∧
        ¬∃ z, (∀ n ∈ pat.fixedNames, z n = v n) ∧ pat.ask.answer z ∈ raw := by
  have rule := done law S impl good key (.inr i) 0
  rw [Multiset.map_zero,Sites.forget,Sum.map_inr,site] at rule
  exact rule.trans (RecursiveObservations.Scoped.absent_iff ..)

/-- The first match can be preceded by any number of mismatches.
A positive observation uses only a finite part of the unfiltered
producer. It is not necessary to enumerate the remaining replies. -/
theorem first (x : Term K) :
    (∃ budget z, Streaming.run machine budget (cut layout w key (.inr i)) = .complete z ∧
        values z.answers = [Syntax.numbered index x]) ↔
      ∃ r, replies S.full .written (.inl (pat.ask.question v parent)) r ∧ ∃ before z after,
        r.visible = before ++ pat.ask.answer z :: after ∧
        (∀ a ∈ before, (pat.view v parent).select a = none) ∧
        (∀ n ∈ pat.fixedNames, z n = v n) ∧ fill id z 0 pat.result = x := by
  have rule := first_done impl good key (.inr i) [x]
  rw [S.reports,Sites.forget,Sum.map_inr,site] at rule
  exact rule.trans (RecursiveObservations.Scoped.first_iff ..)

end Observations
end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped
