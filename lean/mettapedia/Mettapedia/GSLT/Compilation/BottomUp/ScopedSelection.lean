module

public import Mettapedia.GSLT.Compilation.BottomUp.PortMatching
public import Mettapedia.GSLT.Compilation.BottomUp.StagingEmission
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeStreaming

/-!
# A selected and staged module on the scoped PeTTa machine

The certificate compares the dispatched equation syntax, including
the supplied question and its local hypotheses. The cut test allows
sharing and inlining. The operational theorem uses the existing local
PeTTa layout and body conditions. It neither assumes termination nor
compares one particular executable with a reference transcript.

A static key denotes a specialization. A finite bank of such keys need
not enumerate the arguments of a language. Calls hidden under a binder
must keep live public destinations or have their dependencies covered.
An infinite question space should use the unbounded slice law when no
finite implementation has been established.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp

open AnswerSearch AnswerSearch.Scoped
open Hosting.Premises Hosting.Premises.ModedInferences
open LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open SpaceSemantics (Program)
open StreamingRealization
open Streaming Streaming.CallerExtension

universe u v w
variable {R : Type u} {V : Type v} {Q : Type w} [DecidableEq R]

/-- Selection and cost evidence have separate fields. A smaller output
cannot certify an otherwise unsound opcode. -/
structure Plan (source : Equations Q V) (target : Equations R V) where
  proof : Slice source target
  probe : Staging.Probe V
  keys : List R
  publicKey : R → Bool
  distinct : keys.Nodup
  covered : Staging.Covered target probe keys (Staging.policy target probe keys publicKey)

namespace Plan
open Staging
variable {P : Equations Q V} {T : Equations R V} (plan : Plan P T)
    {i : Q} {j : R}

def emits := emittedBodies T plan.probe plan.keys plan.publicKey

def program := installed T plan.probe plan.keys plan.publicKey

theorem budget : (plan.emits.map (fun entry => size plan.probe entry.2)).sum ≤
    weight (bodyCost T plan.probe) plan.keys := output_size _ _ _ _ plan.distinct

structure Entry (i : Q) (j : R) (n : PortUse.Need) : Prop where
  present : j ∈ plan.keys
  publicCall : plan.publicKey j = true
  supported : plan.proof.ports i j n

theorem Entry.execution {plan : Plan P T} {n} (ok : plan.Entry i j n) (o : Order) :
    plan.program.runs o j = T.runs o j :=
  install_correct T plan.probe plan.keys plan.publicKey plan.distinct plan.covered
    ok.present ok.publicCall o

theorem done (ok : plan.Entry i j .bag) (o : Order) (b : Multiset V) :
    plan.program.Returns o j b ↔ P.Returns o i b := by
  rw [Equations.Returns,ok.execution]
  exact (plan.proof.bags o ok.supported b).symm

theorem once (ok : plan.Entry i j .first) (o : Order) (xs : List V) :
    Search.once (plan.program.runs o j) (.done xs) ↔ Search.once (P.runs o i) (.done xs) := by
  rw [ok.execution]
  exact (plan.proof.first o ok.supported xs).symm

end Plan

section Machine
variable {P : Equations Q V} {T : Equations R V} (plan : Plan P T)
    {i : Q} {j : R} {E : Encoding V Atom}
    {machine : Program} {layout : Layout R} {base w : World}
    (impl : Implements layout machine base (E.program plan.program))
    (ok : Preserved base w) (key : Nat)
include impl ok

theorem Plan.machine_answers (admitted : plan.Entry i j .bag) (raw : Multiset Atom) :
    Returns machine (request layout w key j) raw ↔
      ∃ b, P.Returns .written i b ∧ E.bag raw = some b ∧ b.map E.send = raw := by
  rw [readback impl ok]
  simp only [plan.done admitted]

theorem Plan.machine_first (admitted : plan.Entry i j .first) (xs : List V) :
    (∃ budget z, Streaming.run machine budget (cut layout w key j) = .complete z ∧
        values z.answers = xs.map E.send) ↔ Search.once (P.runs .written i) (.done xs) :=
  (first_done impl ok key j xs).trans (plan.once admitted ..)

end Machine

section ScopedMachine

variable {K : Type} [DecidableEq K] {F : Inferences K} [∀ s, DecidableEq (F.Names s)]
    {index : K → Nat} {lookup : Nat → Option K}
    (law : ∀ a, lookup (index a) = some a)
    (page : Page F) (tests : Tests F) (moded : ∀ s, (F.inference s).WellModed)
    {T : Equations R (Term K)} (plan : Plan (page.executable tests) T)
    {machine : Program} {layout : Layout R} {base w : World}
    (impl : Implements layout machine base ((Syntax.encoding law).program plan.program))
    (ok : Preserved base w) (key : Nat)
    {q : Question K} {j : R}
include impl ok

theorem scoped_iff (root : plan.Entry (.inr q) j .bag) (b : Multiset (Term K)) :
    Returns machine (request layout w key j) (b.map (Syntax.numbered index)) ↔
      page.clauses.Ends .written q b := by
  have move := (encoded_iff impl ok key j b).trans (plan.done root _ _)
  rw [Equations.Returns,page.reports, Page.equations,page.definition_eq] at move
  exact move.trans (compile_iff ..)

include moded in
theorem scoped_count (root : plan.Entry (.inr q) j .bag) {raw : Multiset Atom}
    (observed : Returns machine (request layout w key j) raw) :
    ∃ b, (Syntax.encoding law).bag raw = some b ∧ b.map (Syntax.numbered index) = raw ∧
      ∀ a, (a ∈ b ↔ ModedInferences.Derives F page.supplies q a) ∧
      Finite {t // CallReturn.Evaluation (ModedInferences.program F page.supplies) (.call q) a t} ∧
      b.count a = Nat.card {t // CallReturn.Evaluation
        (ModedInferences.program F page.supplies) (.call q) a t} := by
  obtain ⟨b,run,read,encoded⟩ :=
    (Plan.machine_answers plan impl ok key root raw).mp observed
  rw [Equations.Returns,page.reports] at run
  refine ⟨b,read,encoded,fun a => ⟨page.completed tests moded (o := .written) (q := q) run a,?_⟩⟩
  rw [Page.equations,page.definition_eq] at run
  exact page.count_named (o := .written) (q := q) run a

end ScopedMachine

end Mettapedia.GSLT.Compilation.BottomUp
