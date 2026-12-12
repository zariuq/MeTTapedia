module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedRuleData

/-! # Dispatch an addressed clause without compiling a program per selection
A proposal contains choices, not a clause body or a grant. Its opening is
typed by the selected rule's declared frame. The solver supplies semantic
admission; the one placement/write procedure below stages the entire edit
on the current data state. Neither the solver nor search order is fixed. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDispatch
open RuleDomains RulePositions Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O : Type} {H : Obj → Obj → Type} [DecidableEq O] {E : Extensions H}
structure Proposal (E : Extensions H) (O : Type) (a locals : Obj) where
  extension : E.Ext a
  opening : H locals (E.target extension)
  selection : Selection (Slot O)
  seen : List (Finset (Slot O))
  captures : List Captured

def event (c : Clause Obj) (p : Proposal E O a c.core.locals) (P : Program (@Values Obj))
    (occurrence : P.Occurrences (c.specialize p.captures)) : Firing (Slot O) E P a :=
  ⟨c.specialize p.captures,occurrence,p.extension,p.opening,p.selection,p.seen⟩

abbrev detached (c : Clause Obj) (p : Proposal E O a c.core.locals) :=
  event c p (Program.ofSet Set.univ) (Program.ofSetOccurrence (Set.mem_univ _))

variable (X : Interface.Frames (@Values Obj) H)

def Admitted (m : Policy) (sym : Option SymbolCodec) (s : State (@Values Obj) O) (c : Clause Obj)
    (p : Proposal E O s.frame c.core.locals) : Prop :=
  c.Checked m sym s p.selection p.captures ∧
  (∀ v ∈ p.captures, X.act p.opening v.value = v.value ∧ ∀ b (σ : H (E.target p.extension) b), X.act σ v.value = v.value) ∧
  (detached c p).Admits X (expose m s) ∧ stableSelection X s m (detached c p)

def issue? (m : Policy) (can : Write O → Bool) (s : State (@Values Obj) O) (c : Clause Obj)
    (p : Proposal E O s.frame c.core.locals) : Option (State (@Values Obj) O) := do
  if !placed p.selection.taken c.outputs p.selection.made then none else
    let f := detached c p
    let edits ← writes? p.selection (f.opened X).produce
    let out ← stage can ⟨s.present,fun o => X.act (E.weaken p.extension) (s.label o)⟩ edits
    return ⟨E.target p.extension,f.information X (expose m s),out.live,out.label⟩

/-- This comparison retains the selected clause, opening, capture spans,
ordered takes/reads/makes, collected occurrence sets and resulting
knowledge. Only inventory membership is moved out of the firing record. -/
theorem clause_step_iff (m : Policy) (ds : Rules Obj) (can : Write O → Bool) (s t : State (@Values Obj) O) :
    Fires (E := E) (.parts m ds) X s t can ↔
      ∃ c ∈ ds.clauses, ∃ p : Proposal E O s.frame c.core.locals,
        Admitted X m ds.symbols s c p ∧ issue? X m can s c p = some t := by
  constructor
  · rintro ⟨f,c,cs,edits,out,stored,special,route,literals,place,admission,stable,writes,published,answer⟩
    obtain ⟨rule,mem,ext_,opening,sel,seen⟩ := f
    dsimp only at special; subst rule
    let p : Proposal E O s.frame c.core.locals := ⟨ext_,opening,sel,seen,cs⟩
    refine ⟨c,stored,p,⟨route,literals,admission,stable⟩,?_⟩
    change placed sel.taken c.outputs sel.made = true at place
    change writes? p.selection ((detached c p).opened X).produce = some edits at writes
    simp only [issue?,show placed p.selection.taken c.outputs p.selection.made = true from place,
      Bool.not_true,Bool.false_eq_true,ite_false]
    exact Option.bind_eq_some_iff.mpr ⟨edits,writes,Option.bind_eq_some_iff.mpr ⟨out,published,congrArg some answer.symm⟩⟩
  · rintro ⟨c,mem,p,⟨route,literals,admission,stable⟩,issued⟩
    let f := event c p (rulesOf ds) (rulesOfOccurrence mem p.captures)
    cases place : placed p.selection.taken c.outputs p.selection.made with
    | false => simp [issue?,place] at issued
    | true =>
      simp only [issue?,place,Bool.not_true,Bool.false_eq_true,ite_false] at issued
      obtain ⟨edits,plan,rest⟩ := Option.bind_eq_some_iff.mp issued
      obtain ⟨out,committed,last⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨f,c,p.captures,edits,out,mem,rfl,route,literals,place,admission,stable,plan,committed,(Option.some.inj last).symm⟩

/-- Reusing the choices is distinct from reusing a previous result: the
selected clause and the write permission are supplied anew on each call. -/
def Contract (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool)
    (s t : State (@Values Obj) O) (c : Clause Obj) :=
  ∃ p : Proposal E O s.frame c.core.locals, Admitted X m sym s c p ∧ issue? X m can s c p = some t

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDispatch
