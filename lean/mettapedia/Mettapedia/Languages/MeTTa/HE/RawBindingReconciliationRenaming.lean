module

public import Mettapedia.Languages.MeTTa.HE.RawBindingEditRenaming
public import Mettapedia.Machines.ReadOnlyQueryProjection

/-!
# The ordered raw reconciliation run under one renaming

The same name map transports the requested comparisons and each
occurrence of their replies. Reconciliation does not run a newly
available branch after a missing comparison. The semantic assumptions
are only the three declared operations of the source profile.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame Class names renameFrame names_renamed renameFrame_append
  contains_renamed name_beq_renamed)
open Mettapedia.Machines.ReadOnlyQuery

abbrev Transports {A B : Type} (p : Equiv.Perm String) (first second : Request → Reply)
    (answer : A → B) :=
  Projects first second (Request.rename p) (renameReply p) answer

variable {A B C D : Type} {p : Equiv.Perm String} {before after_ : Request → Reply}

theorem continue_transports {left : Query (Option A)} {right : Query (Option B)} {answer : A → B}
    {next : A → Query (Option C)} {later : B → Query (Option D)} {result : C → D}
    (ran : Transports p before after_ (Option.map answer) left right)
    (resumes : ∀ value, Transports p before after_ (Option.map result) (next value) (later (answer value))) :
    Transports p before after_ (Option.map result) (continueWith left next) (continueWith right later) := by
  apply Projects.bind ran
  intro reply
  cases reply with
  | none => exact Projects.pure _ none
  | some value => exact resumes value

theorem traverse_transports (items : List A) (item : A → B) (answer : C → D)
    {first : A → Query (Option (List C))} {second : B → Query (Option (List D))}
    (visit : ∀ value, Transports p before after_ (Option.map (List.map answer))
      (first value) (second (item value))) :
    Transports p before after_ (Option.map (List.map answer))
      (traverseWord items first) (traverseWord (items.map item) second) := by
  induction items with
  | nil => exact Projects.pure _ (some [])
  | cons value rest ih =>
    simp only [traverseWord,List.map_cons]
    apply continue_transports (visit value)
    intro word
    apply ih.map
    intro later
    cases later <;> simp [List.map_append]

theorem fold_transports (items : List A) (item : A → B) (answer : C → D) (initial : C)
    {first : C → A → Query (Option C)} {second : D → B → Query (Option D)}
    (visit : ∀ state value, Transports p before after_ (Option.map answer)
      (first state value) (second (answer state) (item value))) :
    Transports p before after_ (Option.map answer)
      (foldWord items initial first) (foldWord (items.map item) (answer initial) second) := by
  induction items generalizing initial with
  | nil => exact Projects.pure _ (some initial)
  | cons value rest ih =>
    simp only [foldWord,List.map_cons]
    exact continue_transports (visit initial value) (fun state => ih state)

def ReadRenaming (p : Equiv.Perm String) (before after_ : Request → Reply) : Prop :=
  ∀ request, after_ (request.rename p) = renameReply p (before request)

theorem ask_transports (reads : ReadRenaming p before after_) (request : Request) :
    Transports p before after_ (renameReply p) (ask request) (ask (request.rename p)) :=
  Projects.read (fun request => (reads request).symm) request

theorem reconcile_transports (reads : ReadRenaming p before after_) (frame : Frame) (first second : Value) :
    Transports p before after_ (renameReply p) (reconcile frame first second)
      (reconcile (renameFrame p frame) (first.rename p) (second.rename p)) := by
  unfold reconcile
  apply continue_transports (ask_transports reads (.atoms first second))
  intro candidates
  apply traverse_transports candidates (renameFrame p) (renameFrame p)
  intro framePatch
  exact ask_transports reads (.merge framePatch frame)

theorem groundedBody_renamed (p : Equiv.Perm String) {source target : Profile}
    (law : ProfileRenaming p source target) (left right : Value) :
    groundedBody target (left.rename p) (right.rename p) = renameReply p (groundedBody source left right) := by
  have hookDefault (token : GroundedValue) (other : Value) :
      some ((target.matchGrounded token (other.rename p)).getD []) =
        renameReply p (some ((source.matchGrounded token other).getD [])) := by
    rw [law.hooked]
    cases source.matchGrounded token other <;> rfl
  cases left <;> cases right <;>
    simp only [Value.rename_symbol,Value.rename_var,Value.rename_grounded,Value.rename_expression,groundedBody] <;> try rfl
  case symbol.grounded written token =>
    simpa only [Value.rename_symbol] using hookDefault token (.symbol written)
  case var.grounded name token =>
    simpa only [Value.rename_var] using hookDefault token (.var name)
  case expression.grounded status children token =>
    simpa only [Value.rename_expression] using hookDefault token (.expression status children)
  case grounded.symbol token written =>
    simpa only [Value.rename_symbol] using hookDefault token (.symbol written)
  case grounded.var token name =>
    simpa only [Value.rename_var] using hookDefault token (.var name)
  case grounded.expression token status children =>
    simpa only [Value.rename_expression] using hookDefault token (.expression status children)
  case grounded.grounded first second =>
    have leftHook := law.hooked first (.grounded second)
    have rightHook := law.hooked second (.grounded first)
    have literal := law.equality (.grounded first) (.grounded second)
    simp only [Value.rename_grounded] at leftHook rightHook literal
    simp only [leftHook,rightHook,literal]
    cases source.matchGrounded first (.grounded second) with
    | some offered => rfl
    | none =>
      cases source.matchGrounded second (.grounded first) with
      | some offered => rfl
      | none =>
        cases source.sameAtom (.grounded first) (.grounded second) with
        | none => rfl
        | some same => cases same <;> rfl

theorem matchAndMerge_transports (reads : ReadRenaming p before after_) (frame : Frame) (first second : Value)
    (retainFirst retainSecond : List Frame → List Frame)
    (retains : ∀ word, retainSecond (renameWord p word) = renameWord p (retainFirst word)) :
    Transports p before after_ (renameReply p) (matchAndMerge frame first second retainFirst)
      (matchAndMerge (renameFrame p frame) (first.rename p) (second.rename p) retainSecond) := by
  unfold matchAndMerge
  apply continue_transports (ask_transports reads (.atoms first second))
  intro candidates
  change Transports p before after_ (renameReply p) _ (traverseWord (nonLooping (renameWord p candidates)) _)
  rw [nonLooping_renamed]
  apply traverse_transports (nonLooping candidates) (renameFrame p) (renameFrame p)
  intro candidate
  apply (ask_transports reads (.merge candidate frame)).map
  intro reply
  cases reply with
  | none => rfl
  | some word =>
    change some (renameWord p (retainFirst word)) = some (retainSecond (renameWord p word))
    rw [retains]

#print axioms traverse_transports
#print axioms fold_transports
#print axioms reconcile_transports
#print axioms groundedBody_renamed
#print axioms matchAndMerge_transports

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
