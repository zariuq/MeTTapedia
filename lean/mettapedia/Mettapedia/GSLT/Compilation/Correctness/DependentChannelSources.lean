module

public import Mettapedia.GSLT.Compilation.Correctness.DependentSupport
public import Mettapedia.GSLT.Compilation.Correctness.DependentJudgmentSources

/-!
# Reading dependent observations in an authored language

The ambient names scope over the state sort and the assumptions.
The two endpoint names are available only in the selected calls.
Declaration and profile evidence suffice to construct the checked
view used for operational interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open Mettapedia.GSLT.LanguageDef
open ContextualOperationDeclarations (Argument)
open ModuleSource
open IndexedOperational.OperationalColimits (Test)

variable {n : Nat}

namespace Profile

structure Data where
  context : List Argument
  sort : InductiveSyntax.Term
  first : String
  last : String
  assumptions : List Judgments.Call := []
  equations : List Judgments.Call := []
  moves : List Judgments.Call := []

def ofScope (p : Data) (L : Language) (ctx : Environment) : Option (Profile L ctx.size) := do
  guard (p.first ≠ p.last)
  let a ← DependentSignatures.read DependentFormation.Standard.defaults.projections ctx.sorts p.sort
  let assumptions ← p.assumptions.mapM (readCall L.entry L.judgments ctx.names)
  let scope := DependentSignatures.bind (DependentSignatures.bind ctx.names p.first) p.last
  let laws ← p.equations.mapM (readCall L.entry L.judgments scope)
  let steps ← p.moves.mapM (readCall L.entry L.judgments scope)
  return ⟨ctx.context,a,assumptions,fun k => match k with
    | .equation => laws
    | .reduction => steps⟩

def Data.resolve (p : Data) (L : Language) (n : Nat) : Option (Profile L n) := do
  let ctx ← parameters L.entry p.context
  if e : ctx.size = n then return e ▸ (← ofScope p L ctx)
  else none

def Data.reads (p : Data) (L : Language) (q : Profile L n) :=
  ∃ ctx, parameters L.entry p.context = some ctx ∧
    ∃ e : ctx.size = n, ∃ t, ofScope p L ctx = some t ∧ e ▸ t = q

theorem Data.resolve_iff (p : Data) (L : Language) (q : Profile L n) :
    p.resolve L n = some q ↔ p.reads L q := by
  simp only [resolve,reads,bind,pure,Option.bind_eq_some_iff]
  apply exists_congr
  intro ctx
  apply and_congr_right
  intro _
  split
  · rename_i e
    simp [Option.bind_eq_some_iff,e]
  · rename_i no
    simp [no]

variable {L : Language} (p : Profile L n)

abbrev Evidence := Receipts L.declarations × Receipts p.required

def inspect (w : p.Evidence) :=
  replay L.entry L.declarations w.1 && replay L.entry p.required w.2

theorem inspect_iff :
    (∃ w, p.inspect w) ↔ Formed L ∧ p.WellFormed := by
  rw [← verified, p.wellFormed_iff]
  constructor
  · rintro ⟨⟨a,b⟩,ok⟩
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨a,x⟩,b,y⟩
  · rintro ⟨⟨a,x⟩,b,y⟩
    exact ⟨(a,b),Bool.and_eq_true_iff.mpr ⟨x,y⟩⟩

def view (w : p.Evidence) (ok : p.inspect w) : View n :=
  ⟨⟨L,((inspect_iff p).mp ⟨w,ok⟩).1⟩,p,((inspect_iff p).mp ⟨w,ok⟩).2⟩

def Data.prepare (p : Data) (L : Language) (n fuel : Nat) : Option (View n) := do
  let q ← p.resolve L n
  let w : q.Evidence := (← propose L.entry fuel L.declarations,← propose L.entry fuel q.required)
  if ok : q.inspect w then return q.view w ok
  else none

theorem Data.prepared (p : Data) (L : Language) {fuel : Nat} {A : View n}
    (seen : p.prepare L n fuel = some A) : A.L = L ∧ p.reads A.L A.profile := by
  unfold prepare at seen
  obtain ⟨q,h,k⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,u⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨_,_,v⟩ := Option.bind_eq_some_iff.mp u
  dsimp only at v
  split at v
  · cases v
    exact ⟨rfl,(p.resolve_iff L q).mp h⟩
  · contradiction

end Profile

namespace View

open ModuleGrammar (Reader Files)

/-- Questions about the text retain a complete parse witness. The
checked view fixes the interpretation of the endpoint names, including
the order of equal channels. -/
theorem from_source (R : Reader) (input : Files String) (selection : Option String)
    (p : Profile.Data) (A : View n) (t : Test) (x y : Term n) :
    (∃ depth parse w, (parse,A.L) ∈ R.enumerate input (load selection) depth ∧
      p.resolve A.L n = some A.profile ∧ A.inspect t x y w) ↔
    ∃ docs, R.Parses input docs ∧ Provides selection docs A.L ∧
      p.reads A.L A.profile ∧ ∃ a b : A.State, a.val = x ∧ b.val = y ∧
        t.holds ((original n).obj A).theory a b := by
  constructor
  · rintro ⟨d,k,w,parsed,profile,ok⟩
    obtain ⟨files,yes,produced⟩ := (source_iff R input selection A.L).mp ⟨d,k,parsed⟩
    exact ⟨files,yes,produced,(p.resolve_iff _ _).mp profile,(A.inspect_iff t x y).mp ⟨w,ok⟩⟩
  · rintro ⟨files,yes,produced,profile,valid⟩
    obtain ⟨d,k,parsed⟩ := (source_iff R input selection A.L).mpr ⟨files,yes,produced⟩
    obtain ⟨w,ok⟩ := (A.inspect_iff t x y).mpr valid
    exact ⟨d,k,w,parsed,(p.resolve_iff _ _).mpr profile,ok⟩

end View

#print axioms Profile.Data.prepared
#print axioms View.from_source

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
