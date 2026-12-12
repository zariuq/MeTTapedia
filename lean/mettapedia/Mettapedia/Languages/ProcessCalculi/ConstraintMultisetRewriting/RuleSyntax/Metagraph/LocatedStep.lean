module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootCommit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions

/-! # A conservative position-labelled extension of the rule step
Root firings use the existing rule syntax, knowledge and opening. A language
can additionally authorize replacement at a proper part; it changes the
value of one present occurrence. It is not a deletion of a constructor port.
The constructor-context instance has an independent physical realization on
immutable shared atoms. A dialect decides which contexts permit such moves.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Interface (Frames)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

inductive Location (O : Type*) where
  | roots
  | inside (occurrence : O) (path : Path)
  deriving DecidableEq

variable {Obj : Type*} {Tm : Obj → Type*} {Hom : Obj → Obj → Type*} {O : Type*} [DecidableEq O]
  {E : Extensions Hom} (X : Frames Tm Hom) (P : Program Tm)

inductive Located (partRule : ∀ a, EquationStore (Tm a) → Tm a → Path → Tm a → Prop) :
    Location O → State Tm O → State Tm O → Prop where
  | roots (s : State Tm O) (f : Firing O E P s.frame) (live : Finset O) :
    RootCommit.batch? s.present f.selection (fun _ => true) (fun _ => true) = some live →
    RootCommit.Allowed X (RootCommit.flat s) f →
    Located partRule .roots s (RootCommit.project (RootCommit.issue X (RootCommit.flat s) f
      (RootCommit.flatOutput X (RootCommit.flat s) f) live))
  | inside (s : State Tm O) (o : O) (p : Path) (v : Tm s.frame) : o ∈ s.present → p ≠ [] →
    partRule s.frame s.knowledge (s.label o) p v →
    Located partRule (.inside o p) s {s with label := Function.update s.label o v}

theorem roots_iff (rule) (s t : State Tm O) :
    Located (E := E) X P rule .roots s t ↔
      ∃ (f : Firing O E P s.frame) (ok : (step X O E P).Admits (s := s) f), (step X O E P).result f ok = t := by
  constructor
  · intro h
    cases h with
    | roots _ f live valid allowed =>
      obtain ⟨adm,den⟩ := (RootCommit.root_adequacy X (RootCommit.flat s) f
        (RootCommit.flatOutput X (RootCommit.flat s) f) _).mp ⟨live,valid,allowed,rfl⟩
      exact ⟨f,adm,den⟩
  · rintro ⟨f,ok,rfl⟩
    obtain ⟨live,valid,allowed,same⟩ := (RootCommit.root_adequacy X (RootCommit.flat s) f
      (RootCommit.flatOutput X (RootCommit.flat s) f) _).mpr ⟨ok,rfl⟩
    have doneStep := Located.roots (partRule := rule) s f live valid allowed
    rw [same] at doneStep
    exact doneStep

/-- Only the source policy decides which proper contexts may fire. This
instance is a pure, knowledge-preserving value rewrite on ordered constructors. -/
def permitted (rule : Tree → Tree → Prop) (source : Tree) (p : Path) (target : Tree) :=
  ∃ a b, part? source p = some a ∧ rule a b ∧ Edit source p b target

def worldState (w : World O) (known : EquationStore Tree) : State (fun _ : Unit => Tree) O :=
  ⟨(),known,w.roots.live,fun o => (w.sees o).getD (.leaf [])⟩

theorem physical_inside {H : Unit → Unit → Type*} {extensions : Extensions H}
    (frames : Frames (fun _ : Unit => Tree) H) (rules : Program (fun _ : Unit => Tree))
    (rule : Tree → Tree → Prop) (w out : World O) {o : O} {p : Path} {a b : Tree}
    (source : observe? w.heap w.roots w.values o p = some a) (redex : rule a b)
    (proper : p ≠ []) (edit : Changes w o p b out) (known : EquationStore Tree) :
    Located (E := extensions) frames rules (fun _ _ => permitted rule) (.inside o p)
      (worldState w known) (worldState out known) := by
  obtain ⟨t,v,get,step,live,values⟩ := reflect_edit edit
  by_cases mem : o ∈ w.roots.live
  · have entry : w.values[w.roots.target o]? = some t := by simpa [World.sees,Roots.read,mem] using get
    have atPart : part? t p = some a := by
      simpa [observe?,mem,follow_exact w.layout entry] using source
    have h := Located.inside (E := extensions) (X := frames) (P := rules)
      (partRule := fun _ _ => permitted rule) (worldState w known) o p v mem proper
      (by change permitted rule ((w.sees o).getD _) p v; rw [get]; exact ⟨a,b,atPart,redex,step⟩)
    suffices eq : worldState out known = {worldState w known with label := Function.update (worldState w known).label o v} by rwa [eq]
    unfold worldState
    rw [live]
    congr 1
    funext q
    rw [values q]
    by_cases same : q = o <;> simp [same,Function.update_of_ne]
  · simp [observe?,mem] at source

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
