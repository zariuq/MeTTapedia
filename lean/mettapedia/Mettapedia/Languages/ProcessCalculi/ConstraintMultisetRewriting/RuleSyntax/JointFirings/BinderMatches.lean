module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.MaximalGroups
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualTargets

/-!
# A match that determines the body under an abstraction

Two rows are present. The first is λx.F[x] for an unknown unary F.
The other is a ticket. One rule reads λx.x. Two sites compete for the
ticket. Blue tests that the ticket is present, or in the variant,
that the identity is present. In the latter case the first match
can justify Blue even though Blue fails by itself.

The rule bodies are closed. The *state* and the possible target
frames of an instantiation carry genuine contextual variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Contextual (Terms)
open Interface.Frames (Frame)

abbrev language : Signature where
  Srt := Unit
  Op _ := Bool
  arity op := if op then [([()],())] else []

abbrev World := Frame language
abbrev Obs := Terms language
abbrev maps (F G : World) := Assignment F.arity G.arity
abbrev machine := Frames.contextual language
abbrev extensions : Extensions.{1,0,0} maps := Extensions.identity machine
abbrev blank : World := ⟨Empty,Empty.elim⟩
abbrev initial : World := ⟨Unit,fun _ => ([()],())⟩

def ticket (F : World) : Obs F :=
  observe (Γ := []) (sort := ()) (.op (.inl false) .nil)

def wrap (F : World) (body : Term (signature language F.arity) [()] ()) : Obs F :=
  observe (Γ := []) (sort := ()) (.op (.inl true) (.cons body .nil))

def ident (F : World) : Obs F := wrap F (.var .zero)
def request := wrap initial (generator initial.arity ())

abbrev start : State Obs Bool :=
  ⟨initial,[],Finset.univ,fun o => if o then ticket initial else request⟩

def solution : maps initial initial := fun _ => .var .zero
def constant : maps initial initial := fun _ => .op (.inl false) .nil

theorem rooms : Rooms Obs maps :=
  fun _ _ => ⟨fun _ => .op (.inl false) .nil⟩

theorem project {F : World} (u : maps initial F) :
    machine.act u request = wrap F (u ()) := by
  change observe (.op (.inl true) (.cons (instantiate u (generator initial.arity ())) .nil)
    : Term (signature language F.arity) [] ()) = _
  rw [instantiate_generator]
  rfl

theorem solves : machine.act solution request = ident initial :=
  project solution

theorem different : machine.act constant request ≠ ident initial := by
  rw [project]
  intro eq
  have raw := observe_injective (S := language) (source := initial.arity)
    (Γ := []) (sort := ()) eq
  have body := eq_of_heq (Term.op.inj raw).2
  cases (Args.cons.inj body).1

theorem separate {F : World} (u : maps initial F) :
    machine.act u request ≠ ticket F := by
  rw [project]
  intro eq
  have raw := observe_injective (S := language) (source := F.arity)
    (Γ := []) (sort := ()) eq
  exact Bool.noConfusion (Sum.inl.inj (Term.op.inj raw).1)

theorem apart {F : World} : ident F ≠ ticket F := by
  intro eq
  have raw := observe_injective (S := language) (source := F.arity)
    (Γ := []) (sort := ()) eq
  exact Bool.noConfusion (Sum.inl.inj (Term.op.inj raw).1)

inductive Site where
  | learn | red | blue
  deriving DecidableEq

open Site

def guard (dependent : Bool) (F : World) :=
  if dependent then ident F else ticket F

abbrev rule (dependent : Bool) : Site → Rule Obs
  | learn => ⟨blank,⟨[],[ident blank],[],[],[]⟩,[]⟩
  | red => ⟨blank,⟨[ticket blank],[],[],[],[]⟩,[]⟩
  | blue => ⟨blank,⟨[ticket blank],[],[],[.count (guard dependent blank) 1],[]⟩,[]⟩

abbrev program (d : Bool) : Program Obs := ⟨Site,rule d⟩

abbrev unit : extensions.Ext start.frame := PUnit.unit

abbrev Row (d : Bool) := Member Bool extensions (program d) unit

abbrev row (d : Bool) : Site → Row d
  | learn => ⟨rule d learn,⟨learn,rfl⟩,(fun e => nomatch e),⟨[],[false],[]⟩,[]⟩
  | red => ⟨rule d red,⟨red,rfl⟩,(fun e => nomatch e),⟨[true],[],[]⟩,[]⟩
  | blue => ⟨rule d blue,⟨blue,rfl⟩,(fun e => nomatch e),⟨[true],[],[]⟩,[]⟩

def site (d : Bool) : MatchIdentity Bool extensions (program d) :=
  ⟨Site,fun f => f.site⟩

def table : List Site := [learn,red,blue]

theorem fresh (d : Bool) :
    (Bag.mk unit (table.map (row d))).Fresh machine start := by
  intro b g learnAt redAt blueAt
  have vars (t : Obs initial) :
      machine.E (machine.act g (machine.act (machine.id initial) t)) (machine.act g t) := by
    exact congrArg (machine.act g) (machine.act_id t)
  refine ⟨g,⟨⟨fun t _ => vars t,?_⟩,?_⟩,?_⟩
  · intro t h
    change t ∈ ([ident blank] : List (Obs (row d learn).rule.locals)) at h
    rw [List.mem_singleton.mp h]
    rfl
  · intro t h
    change t ∈ ([ticket blank] : List (Obs (row d red).rule.locals)) at h
    rw [List.mem_singleton.mp h]
    rfl
  · intro t h
    change t ∈ ([ticket blank,guard d blank] : List (Obs (row d blue).rule.locals)) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rfl
    · cases d <;> rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder
