module

public import Mettapedia.GSLT.Compilation.ProgramText.Reading
public import Mettapedia.GSLT.Compilation.ProgramText.Cancellation
public import Mettapedia.GSLT.Compilation.ProgramText.Nominator
public import Mettapedia.GSLT.Compilation.ProgramText.ClauseSuffix
public import Mettapedia.GSLT.Compilation.ProgramText.Directed
meta import Mettapedia.GSLT.Compilation.ProgramText.Reading
import all Mettapedia.GSLT.Compilation.ProgramText.Scoped
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import Mettapedia.Tools.KernelReflexivity
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic

/-!
# Reading a space with acting transforms

The same binder structure comes from an explicit abstraction or from
the input variables of a receiver. A program can contain either or both
kinds of transform, a quoted one as data, and a directed rewrite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (readSource)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Reflection.Acting
open RuleSyntax.Contextual (Terms)
open Interface.Frames (Frame)

/-- Read exactly one closed description. -/
def closedText (text : String) : Option (Term sig [] ()) := do
  let [x] ← (readSource text).toOption | none
  closed (scope [] [] x)

def mode (text : String) : Option Mode :=
  ((closedText text).bind decode).map Prod.fst

/-- Activating a received name reads a particular description exactly
when every earlier solution identifies that name with the quotation.
No solution introduced by the new firing can change this test. -/
theorem known_drop {s : RuleSyntax.State (Terms sig) Nat} {o : Nat}
    (n : ObjTerm s.frame) (drop : s.label o = observe (activation n))
    (tree : Term sig [] ()) (m : Mode) (r : ScopedRule) :
    (description tree m r).Known s o ↔
      action.Entails s.knowledge (fun b σ =>
        action.E (observe (quotation (Rigid.includeTerm b.arity tree)))
          (observe (instantiate σ n))) := by
  unfold Transform.Known Interface.Frames.Entails
  rw [drop]
  exact forall_congr' fun b => forall_congr' fun σ =>
    imp_congr_right fun _ => (match_inverse (Rigid.includeTerm b.arity tree) (instantiate σ n)).symm

open HeadMatching in
/-- A bare operator name may be assigned to the head field. Re-reading
its escaped spelling as a unary application recovers exactly the pair. -/
theorem escaped_after_assignment {a : Frame sig} {Γ : Ctx sig} (h : String) (x : Under a Γ)
    (σ : Assignment a.arity (frame []).arity) :
    atPoint σ (instantiate (supply (symbol h) x) (pattern Γ)) =
      surface (.sym (printHead h)) [atPoint σ x] := by
  rw [substituted,read_print_head]
  rfl

namespace Examples

def receiver := "(await (take (msg $x)) (make (tea $x)))"
def explicit := "(await (x. (clauses (take (msg x)) (make (tea x)))))"

def clausesAt (x : Atom) : List Atom := [
  .expression [.symbol "take",.expression [.symbol "msg",x]],
  .expression [.symbol "make",.expression [.symbol "tea",x]]]

def short : Atom := .expression (.symbol "await" :: clausesAt (.var "x"))
def long : Atom := .expression [.symbol "await",.expression [.symbol "y.",
  .expression (.symbol "clauses" :: clausesAt (.symbol "y"))]]

theorem input_binds : scope [] [] short = scope [] [] long := by
  kernel_reflexivity

theorem once : (((closed (scope [] [] short)).bind decode).map Prod.fst) = some .await := by
  kernel_reflexivity

theorem quoted : ((closed (scope [] [] (.expression [.symbol "@", short]))).bind decode).isSome =
    false := by
  kernel_reflexivity

theorem bare_names :
    scope [] [] (.symbol "@") = .sym "@" ∧ scope [] [] (.symbol "*") = .sym "*" ∧
    scope [] [] (.expression [.symbol "op",.symbol "@"]) = .list [.sym "op",.sym "@"] ∧
    scope [] [] (.expression [.symbol "op",.symbol "*"]) = .list [.sym "op",.sym "*"] := by
  refine ⟨?_,?_,?_,?_⟩ <;> kernel_reflexivity

theorem written_heads (x : Form) :
    surface (.sym "@") [x] = quoteForm x ∧ surface (.sym "*") [x] = dropForm x ∧
    surface (.sym "\\@") [x] = .list [.sym "@",x] ∧
    surface (.sym "\\*") [x] = .list [.sym "*",x] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def parsedHead (s : String) : Option String :=
  match (closedText s).map shape with
  | some (.list [.sym h,.sym "x"]) => some h
  | _ => none

#guard parsedHead "(\\@ x)" == some "@" && parsedHead "(\\* x)" == some "*"
#guard parsedHead "(\\\\@ x)" == some "\\@" && parsedHead "(\\\\* x)" == some "\\*"
#guard (parsedHead "(@ x)").isNone && (parsedHead "(* x)").isNone

def suffixBody : Atom :=
  .expression [.symbol "x.",.expression [.symbol "clauses",
    .expression [.symbol "take",.symbol "x"],
    .expression [.symbol "@rest",.expression [.symbol "@apply",.var "cs",.symbol "x"]]]]

/-- The suffix under the binder is a contextual application to x. -/
theorem scoped_suffix :
    elaborate ClauseSuffix.slots [] (scope [] [] suffixBody) =
      some (.op (.inl .lambda) (.cons (ClauseSuffix.marker .clauses
        [unary "take" (.var .zero)] (ClauseSuffix.request (.var .zero))) .nil)) := by
  kernel_reflexivity

theorem no_parameter_suffix :
    elaborate [(.free "cs",0)] [()] (scope [] [.named "x."]
      (.expression [.symbol "clauses",.expression [.symbol "@rest",.var "cs"]])) =
      some (ClauseSuffix.marker .clauses [] ClauseSuffix.unparameterized) := by
  kernel_reflexivity

theorem directed :
    ((closed (.lam (.list [.sym "~>", .list [.sym "a",.bound 0],
      .list [.sym "b",.bound 0]]))).bind decode).map Prod.fst = some .whenever := by
  kernel_reflexivity

theorem wrong_clause :
    ((closed (.list [.sym "whenever",.list [.sym "tak",.list [.sym "gone"]]])).bind decode).isSome =
      false := by
  kernel_reflexivity

#guard mode receiver == some .await
#guard mode explicit == some .await
#guard mode "(* (@ (whenever (read (a)) (make (b)))))" == some .whenever
#guard mode "(await (take (msg $x)) (make (tea $y)))" == none
#guard mode "(x. (~> (a x) (b x)))" == some .whenever
#guard (readText "(tcalc (transforms (step (take (water)) (make (tea)))) (space multiset (mode fast) (water) (step 1)))").map
    (fun p => (p.fixed.length, p.initial.present.card)) == some (1,3)
#guard (readText "(tcalc (space set) (space set))").isNone
#guard (readText "(tcalc (space multiset) (transfroms))").isNone

def sourceAtoms : Source := { atoms := [short,.expression [.symbol "msg",.symbol "mint"]] }

def code : Term sig [] () :=
  (closed (scope [] [] short)).get (by kernel_reflexivity)

def mint {a : Frame sig} : ObjTerm a := .op (.inl (.symbol "mint")) .nil

def sample : Reading :=
  let rows : List (Field []) := [HigherOrder.atom code (frame []), observe (unary "msg" mint)]
  let fallback : Tree [] [] := .op (.inl (.tuple 0)) .nil
  Reading.mk sourceAtoms [] (RuleSyntax.State.mk (frame []) [] (Finset.range 2)
    (fun i => rows[i]?.getD (observe fallback)))

theorem read_sample : read sourceAtoms = some sample := by
  kernel_reflexivity

def locals := frame [(.slot 0,0)]

def argument : ObjTerm locals := generator locals.arity ⟨0,by decide⟩

def clause : ScopedRule :=
  ⟨locals,⟨[observe (unary "msg" argument)],[],[],[],[observe (unary "tea" argument)]⟩,[]⟩

theorem decoded_receiver : decode code = some (.await,clause) := by
  kernel_reflexivity

theorem canonical : Canonical code := by
  unfold Canonical
  kernel_reflexivity

def transform := description code .await clause

def choice : transform.Choice Nat (RuleSyntax.Contextual.declarations sig) sample.initial.frame :=
  ⟨0,locals,RuleSyntax.Contextual.canonicalOpening sig sample.initial.frame locals,
    ⟨[1],[],[2]⟩,[]⟩

theorem admitted : choice.firing.Admits action sample.initial := by
  refine ⟨⟨?_, by change ([0,1] : List Nat).Nodup; decide, List.nodup_singleton _,
    rfl,rfl,rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro b g h
    exact ⟨RuleSyntax.Contextual.copair sig g h,
      fun x _ => by
        have eq := RuleSyntax.Contextual.copair_weaken sig g h x
        exact fun σ => congrArg (fun z => image (instantiateObservation σ z)) eq,
      fun y _ => by
        have eq := RuleSyntax.Contextual.copair_opening sig g h y
        exact fun σ => congrArg (fun z => image (instantiateObservation σ z)) eq⟩
  · apply (Pair.enabled_iff _ _).mpr
    change (∀ o ∈ ([0,1] : List Nat), o ∈ Finset.range 2) ∧
      (∀ o ∈ ([] : List Nat), o ∈ Finset.range 2) ∧
      (∀ o ∈ ([0,1] : List Nat), o ∉ ([] : List Nat)) ∧ (∀ o ∈ [2], o ∉ Finset.range 2)
    simp
  · let mint : Assignment locals.arity (frame []).arity := fun _ => .op (.inl (.symbol "mint")) .nil
    refine ⟨frame [],RuleSyntax.Contextual.copair sig (point sample.initial.frame) mint, ?_⟩
    intro e mem
    change e ∈ [(_,_),(_,_)] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · have same : action.act choice.firing.opening (transform.atom transform.rule.locals) =
          choice.firing.row action sample.initial choice.own :=
        (transform.closed choice.opening).trans
          (transform.closed ((RuleSyntax.Contextual.declarations sig).weaken choice.ext)).symm
      erw [same]
      exact (action.equivalence _).refl _
    · obtain rfl := List.mem_singleton.mp m
      exact (action.equivalence _).refl _
  · intro _ _ _
    exact ⟨(fun _ h => nomatch h),(fun _ h => nomatch h)⟩

def served := choice.firing.result action sample.initial

theorem serves : sample.program = ∅ ∧ sample.one sample.initial served ∧ served.present = {2} := by
  refine ⟨rfl,.inr ⟨transform,⟨code,.await,clause,canonical,decoded_receiver,rfl⟩,choice,
    transform.literal ?_,admitted,rfl⟩,?_⟩
  · rfl
  · change Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire (Finset.range 2)
      ((⟨[0,1],[],[2]⟩ : Selection Nat).commit (T := Unit)) = {2}
    decide

/-- The selected message fixes the argument of the made term in every
solution. The label of the product need not itself be ground. -/
theorem tea (b : Frame sig) (σ : Assignment served.frame.arity b.arity)
    (solved : action.Models σ served.knowledge) :
    action.E (instantiateObservation σ (served.label 2))
      (observe (unary "tea" (mint (a := b)))) := by
  have matched := choice.firing.take_solved (s := sample.initial) (X := action) solved
    (o := 1) (p := action.act choice.opening (observe (unary "msg" argument)))
    (List.mem_cons_of_mem _ List.mem_cons_self)
  intro τ
  let v := meaning (project (instantiate τ (instantiate σ (instantiate choice.opening argument))))
  have eq : Form.list [.sym "msg",v] = .list [.sym "msg",.sym "mint"] :=
    (Prod.mk.inj (matched τ)).2
  obtain ⟨h,_⟩ := List.cons.inj (List.cons.inj (Form.list.inj eq)).2
  change (([] : Ctx sig), Form.list [.sym "tea",v]) = ([],Form.list [.sym "tea",.sym "mint"])
  rw [h]

/-- One unknown on its own does not license even a description with
which it can unify. -/
def loose : RuleSyntax.State (Terms sig) Nat :=
  ⟨locals,[],{0}, fun _ => observe argument⟩

def filled := {loose with knowledge := [(transform.atom locals,observe argument)]}

def assign (x : ObjTerm (frame [])) : Assignment locals.arity (frame []).arity
  | ⟨0,_⟩ => x

theorem loose_waits (t : Transform action) : ¬ t.Known loose 0 := by
  let other : ObjTerm (frame []) := .op (.inl (.symbol "rose")) .nil
  apply t.waits (b := frame []) (σ := assign mint) (τ := assign other)
    (Interface.Frames.models_nil _) (Interface.Frames.models_nil _)
  intro same
  have wrong : Form.sym "mint" = .sym "rose" := (Prod.mk.inj (same (point _))).2
  exact (by decide : ("mint" : String) ≠ "rose") (Form.sym.inj wrong)

theorem fill_possible : action.Solvable filled.knowledge := by
  let σ := assign (Rigid.includeTerm (frame []).arity code)
  refine ⟨frame [],σ,?_⟩
  intro e h
  obtain rfl := List.mem_singleton.mp h
  have known := transform.closed (a := locals) (b := frame []) σ
  have instantiated : action.act σ (observe argument) = transform.atom (frame []) :=
    congrArg observe (instantiate_generator σ ⟨0,by decide⟩)
  unfold Interface.Frames.Solves
  dsimp only
  erw [known, instantiated]
  exact (action.equivalence _).refl _

theorem after_filling : transform ∈ live language filled ∧ transform ∉ live language loose := by
  refine ⟨⟨⟨code,.await,clause,canonical,decoded_receiver,rfl⟩,0,Finset.mem_singleton_self _,?_⟩,?_⟩
  · intro b σ h
    have same := h (transform.atom locals,observe argument) List.mem_cons_self
    unfold Interface.Frames.Solves at same
    dsimp only at same
    erw [transform.closed σ] at same
    exact same
  · rintro ⟨_,o,mem,known⟩
    obtain rfl := Finset.mem_singleton.mp mem
    exact loose_waits _ known


end Examples

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
