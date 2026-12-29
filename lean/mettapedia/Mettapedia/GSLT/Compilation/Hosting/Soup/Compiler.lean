module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Program
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Program
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.Defs

/-!
# The soup compiler: one rule per reaction, heating and clearing per bag former

A **soup presentation** over a binding signature `S` (`Presentation`) has

* a **bag former** (`BagFormer`): the sort of soups `proc`, the sort `list` of their member lists, the bag of a
  list, the empty list, a member before a list, and the null soup `unit`;
* **reactions** (`Reaction`): a frame of unknowns, the members a reaction takes and the members it makes, closed
  terms of sort `proc` over the unknowns;
* a **similarity** (`Similarity`): an equivalence on ground observations. It carries the equations that are not
  bag laws; the bag laws are carried by the multiset of atoms and by heating.

**The compiler** (`compile`) emits one rule per reaction (`BagFormer.reactionRule`: take the members, make the
made members) and three rules per bag former: heating (`BagFormer.heatRule`: take `bag (first :: rest)`, make
`first` and `bag rest`), and clearing (`BagFormer.clearBagRule`, `BagFormer.clearUnitRule`: take `bag []`, take
`unit`, make nothing). The knowledge (`knowledgeOf`) is the contextual frames of `S`, two terms being equal when
every grounding makes them similar. The step (`stepOf`) is `RuleSyntax.step` of the compiled program at that
knowledge. The compiler reads no name of a language: the program is a function of the bag former and the
reactions (`mem_compile`).

**The reflective placement is an instance.** For the twin-binder signature of the reflective calculus with its bag
former (`rhoFormer`), communication as its one reaction (`rhoComm`) and name equivalence as its similarity
(`rhoSimilarity`), the compiled program is `ByInstantiation.program` (`rho_program_eq`), the knowledge is
`ByInstantiation.knowledge` (`rho_knowledge_eq`), and the step is `ByInstantiation.theStep` (`rho_step_eq`), each
by definition. The heating frame uses the reflective placement's own unknowns (`ByInstantiation.HeatUnknown`), so
that the heating rule of the placement is the generic one at its bag former.

**Text** (`programText`): the program in tcalc notation, one `take`/`make` rule per compiled rule
(`rho_programText`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open Interface.Frames (Frame)

/-! ## Bag formers -/

/-- **A bag former** over a binding signature: the sort of soups and the sort of their member lists, the bag of a
list, the empty list, a member before a list, and the null soup, with their arities. -/
structure BagFormer (S : Signature) where
  proc : S.Srt
  list : S.Srt
  bag : S.Op proc
  nil : S.Op list
  cons : S.Op list
  unit : S.Op proc
  bag_arity : S.arity bag = [([], list)]
  nil_arity : S.arity nil = []
  cons_arity : S.arity cons = [([], proc), ([], list)]
  unit_arity : S.arity unit = []

/-- The declaration family with no unknowns: its terms are ground. -/
def noUnknowns (S : Signature) : Empty → MetaArity S := fun e => nomatch e

/-- The frame with no unknowns. -/
abbrev groundFrame (S : Signature) : Frame S := ⟨Empty, noUnknowns S⟩

namespace BagFormer

variable {S : Signature} (B : BagFormer S) {V : Type} {D : V → MetaArity S} {Γ : Ctx S}

/-- The bag of a list of members. -/
def bagT (l : Term (signature S D) Γ B.list) : Term (signature S D) Γ B.proc :=
  .op (.inl B.bag) (castArgsArity (T := signature S D) B.bag_arity.symm (.cons l .nil))

/-- The empty list of members. -/
def nilT : Term (signature S D) Γ B.list :=
  .op (.inl B.nil) (castArgsArity (T := signature S D) B.nil_arity.symm .nil)

/-- A member before a list. -/
def consT (p : Term (signature S D) Γ B.proc) (l : Term (signature S D) Γ B.list) :
    Term (signature S D) Γ B.list :=
  .op (.inl B.cons) (castArgsArity (T := signature S D) B.cons_arity.symm (.cons p (.cons l .nil)))

/-- The null soup. -/
def unitT : Term (signature S D) Γ B.proc :=
  .op (.inl B.unit) (castArgsArity (T := signature S D) B.unit_arity.symm .nil)

/-- An observation of a closed soup term. -/
abbrev obs (t : Term (signature S D) [] B.proc) : Observation S D := ⟨[], B.proc, t⟩

/-- The unknowns of heating, at the bag former's sorts: the first member and the rest. -/
def heatArity : ByInstantiation.HeatUnknown → MetaArity S
  | .first => ([], B.proc)
  | .rest => ([], B.list)

abbrev heatFrame : Frame S := ⟨ByInstantiation.HeatUnknown, B.heatArity⟩

/-- `bag (first :: rest)`. -/
def heatTake : Term (signature S B.heatArity) [] B.proc :=
  B.bagT (B.consT (generator B.heatArity .first) (generator B.heatArity .rest))

/-- **Heating**: take `bag (first :: rest)`, make `first` and `bag rest`. -/
abbrev heatRule : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) where
  locals := B.heatFrame
  body := { take := [B.obs B.heatTake], read := [], tell := [], checks := [],
            produce := [B.obs (generator B.heatArity .first), B.obs (B.bagT (generator B.heatArity .rest))] }
  collect := []

/-- **Clearing the empty bag.** -/
abbrev clearBagRule : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) where
  locals := groundFrame S
  body := { take := [B.obs (B.bagT B.nilT)], read := [], tell := [], checks := [], produce := [] }
  collect := []

/-- **Clearing the null soup.** -/
abbrev clearUnitRule : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) where
  locals := groundFrame S
  body := { take := [B.obs B.unitT], read := [], tell := [], checks := [], produce := [] }
  collect := []

end BagFormer

/-! ## Reactions and presentations -/

/-- **A reaction**: a frame of unknowns, the members it takes and the members it makes, closed terms of the soup
sort over the unknowns. `spelling` names the unknowns in the program's text. -/
structure Reaction (S : Signature) (proc : S.Srt) where
  frame : Frame S
  take : List (Term (signature S frame.arity) [] proc)
  make : List (Term (signature S frame.arity) [] proc)
  spelling : frame.Names → String

/-- **The similarity of the knowledge**: an equivalence on ground observations. -/
structure Similarity (S : Signature) where
  similar : Observation S (noUnknowns S) → Observation S (noUnknowns S) → Prop
  equivalence : Equivalence similar

/-- **A soup presentation**: a bag former, reactions at its soup sort, and a similarity. -/
structure Presentation (S : Signature) where
  former : BagFormer S
  reactions : List (Reaction S former.proc)
  similarity : Similarity S

variable {S : Signature}

/-- **The rule of a reaction**: take its members, make its made members. -/
abbrev BagFormer.reactionRule (B : BagFormer S) (r : Reaction S B.proc) :
    RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) where
  locals := r.frame
  body := { take := r.take.map B.obs, read := [], tell := [], checks := [], produce := r.make.map B.obs }
  collect := []

/-- **The compiled program**: one rule per reaction, heating, and clearing. -/
def compile (P : Presentation S) : RuleSyntax.Program (RuleSyntax.Contextual.Terms S) :=
  P.reactions.foldr (fun r rules => insert (P.former.reactionRule r) rules)
    {P.former.heatRule, P.former.clearBagRule, P.former.clearUnitRule}

theorem mem_foldr_insert (B : BagFormer S) (reactions : List (Reaction S B.proc))
    (rest : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) (r : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S)) :
    r ∈ reactions.foldr (fun x rules => insert (B.reactionRule x) rules) rest ↔
      (∃ x ∈ reactions, r = B.reactionRule x) ∨ r ∈ rest := by
  induction reactions with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons, RuleSyntax.Program.mem_insert, ih, List.mem_cons, exists_eq_or_imp]
      exact or_assoc.symm

/-- **What the compiler emits**: the rules of the reactions, heating, and the two clearings. -/
theorem mem_compile (P : Presentation S) (r : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S)) :
    r ∈ compile P ↔ (∃ x ∈ P.reactions, r = P.former.reactionRule x) ∨ r = P.former.heatRule ∨
      r = P.former.clearBagRule ∨ r = P.former.clearUnitRule := by
  unfold compile
  rw [mem_foldr_insert]
  simp only [RuleSyntax.Program.mem_insert, RuleSyntax.Program.mem_singleton]

/-! ## The sites of the compiled program

Each listed reaction has its own site, in order, so a reaction listed twice occurs twice; the three
structural rules follow. -/

/-- **The site of the `k`-th listed reaction** in a program its rules are inserted into. -/
def listedSite (B : BagFormer S) : (reactions : List (Reaction S B.proc)) →
    (rest : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) → Fin reactions.length →
      (reactions.foldr (fun x rules => insert (B.reactionRule x) rules) rest).Site
  | [], _, k => k.elim0
  | _ :: _, _, ⟨0, _⟩ => none
  | _ :: reactions, rest, ⟨k + 1, small⟩ => some (listedSite B reactions rest ⟨k, Nat.lt_of_succ_lt_succ small⟩)

theorem rule_listedSite (B : BagFormer S) : (reactions : List (Reaction S B.proc)) →
    (rest : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) → (k : Fin reactions.length) →
      (reactions.foldr (fun x rules => insert (B.reactionRule x) rules) rest).rule (listedSite B reactions rest k) =
        B.reactionRule reactions[k]
  | [], _, k => k.elim0
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: reactions, rest, ⟨k + 1, small⟩ => rule_listedSite B reactions rest ⟨k, Nat.lt_of_succ_lt_succ small⟩

/-- **The site of a rule of the rest** in a program the listed reactions' rules are inserted into. -/
def restSite (B : BagFormer S) : (reactions : List (Reaction S B.proc)) →
    (rest : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) → rest.Site →
      (reactions.foldr (fun x rules => insert (B.reactionRule x) rules) rest).Site
  | [], _, i => i
  | _ :: reactions, rest, i => some (restSite B reactions rest i)

theorem rule_restSite (B : BagFormer S) : (reactions : List (Reaction S B.proc)) →
    (rest : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) → (i : rest.Site) →
      (reactions.foldr (fun x rules => insert (B.reactionRule x) rules) rest).rule (restSite B reactions rest i) =
        rest.rule i
  | [], _, _ => rfl
  | _ :: reactions, rest, i => rule_restSite B reactions rest i

/-! ## The knowledge and the step -/

/-- **The knowledge of a similarity**: the contextual frames of the signature, two terms at a frame being equal
when every grounding of the frame makes them similar. -/
def knowledgeOf (K : Similarity S) : Interface.Frames (fun F : Frame S => Observation S F.arity)
    (fun F G : Frame S => Assignment F.arity G.arity) where
  E := fun s t => ∀ g : Assignment _ (noUnknowns S),
    K.similar (instantiateObservation g s) (instantiateObservation g t)
  equivalence _ := ⟨fun _ _ => K.equivalence.refl _, fun same g => K.equivalence.symm (same g),
    fun one two g => K.equivalence.trans (one g) (two g)⟩
  act := fun f t => instantiateObservation f t
  id F := generator F.arity
  comp := fun g f => Assignment.compose g f
  act_id := instantiateObservation_identity
  act_comp := fun g f t => (instantiateObservation_comp f g t).symm
  preserves := fun {_ _} f {s t} same g => by
    show K.similar (instantiateObservation g (instantiateObservation f s))
      (instantiateObservation g (instantiateObservation f t))
    rw [instantiateObservation_comp, instantiateObservation_comp]
    exact same (Assignment.compose g f)

/-- **The step of a soup presentation**: `RuleSyntax.step` of the compiled program at its knowledge, occurrences
numbered by `ℕ`, firings extending the frame by declarations. -/
abbrev stepOf (P : Presentation S) :=
  RuleSyntax.step (knowledgeOf P.similarity) ℕ (RuleSyntax.Contextual.declarations S) (compile P)

/-! ## Text -/

/-- How the text spells the formers of a signature. -/
structure Spelling (S : Signature) where
  op : {s : S.Srt} → S.Op s → String

section Text

variable (spell : Spelling S) {V : Type} {D : V → MetaArity S} (unknown : V → String)

mutual
  /-- A term in tcalc notation: a variable by its position, a former by its spelling, an unknown with `$`. -/
  def termText : {Γ : Ctx S} → {s : S.Srt} → Term (signature S D) Γ s → String
    | _, _, .var v => s!"#{ByInstantiation.position v}"
    | _, _, .op (.inl o) args => s!"({spell.op o}{argsText args})"
    | _, _, .op (.inr (.mk v)) args => s!"(${unknown v}{argsText args})"

  /-- Arguments in tcalc notation; an argument that binds `k` positions is `(bind k body)`. -/
  def argsText : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args (signature S D) as Γ → String
    | _, _, .nil => ""
    | _, _, .cons (bs := bs) head tail =>
        (if bs.isEmpty then s!" {termText head}" else s!" (bind {bs.length} {termText head})") ++
          argsText tail
end

/-- One rule in tcalc notation: its takes and its makes. -/
def ruleText (name : String) (take make : List (Observation S D)) : String :=
  let taken := take.map fun o => " " ++ termText spell unknown o.2.2
  let made := make.map fun o => " " ++ termText spell unknown o.2.2
  s!"(transform {name} (take{String.join taken}) (make{String.join made}))"

end Text

/-- **The compiled program as text**: the contextual step, one rule per reaction, heating and clearing. -/
def programText (P : Presentation S) (spell : Spelling S) : String :=
  let B := P.former
  let reactions := P.reactions.zipIdx.map fun (r, index) =>
    ruleText spell r.spelling s!"r{index}" (r.take.map B.obs) (r.make.map B.obs)
  let heatNames : ByInstantiation.HeatUnknown → String
    | .first => "first"
    | .rest => "rest"
  let housekeeping :=
    [ruleText spell heatNames "heat" B.heatRule.body.take B.heatRule.body.produce,
      ruleText spell (fun e : Empty => nomatch e) "clearBag" B.clearBagRule.body.take [],
      ruleText spell (fun e : Empty => nomatch e) "clearUnit" B.clearUnitRule.body.take []]
  "\n".intercalate (["(step contextual)"] ++ reactions ++ housekeeping) ++ "\n"

/-! ## The reflective placement is an instance -/

section Rho

open ByInstantiation (sig)

/-- The bag former of the twin-binder signature: processes, lists of processes, the parallel bag, and `0`. -/
def rhoFormer : BagFormer sig where
  proc := .pr
  list := .ps
  bag := .bag
  nil := .pnil
  cons := .pcons
  unit := .zero
  bag_arity := rfl
  nil_arity := rfl
  cons_arity := rfl
  unit_arity := rfl

/-- **Communication, as a reaction**: take `input(n, p⟨y, ŷ⟩)` and `output(n, q)`, make `p⟨@q, q⟩`; the unknowns
are spelled as the presentation spells them. -/
def rhoComm : Reaction sig rhoFormer.proc where
  frame := ByInstantiation.commFrame
  take := [ByInstantiation.commInput, ByInstantiation.commOutput]
  make := [ByInstantiation.commMade]
  spelling
    | .channel => "n"
    | .body => "p"
    | .payload => "q"

/-- Name equivalence at closed names, and nothing else (`ByInstantiation.ObsSimilar`). -/
def rhoSimilarity : Similarity sig where
  similar := ByInstantiation.ObsSimilar
  equivalence := ⟨ByInstantiation.obsSimilar_refl, ByInstantiation.obsSimilar_symm,
    ByInstantiation.obsSimilar_trans⟩

/-- The reflective calculus as a typed soup presentation. -/
def rhoTyped : Presentation sig where
  former := rhoFormer
  reactions := [rhoComm]
  similarity := rhoSimilarity

/-- **The compiled program is the reflective placement's program.** -/
theorem rho_program_eq : compile rhoTyped = ByInstantiation.program := rfl

/-- **The knowledge is the reflective placement's knowledge.** -/
theorem rho_knowledge_eq : knowledgeOf rhoTyped.similarity = ByInstantiation.knowledge := rfl

/-- **The step is the reflective placement's step.** -/
theorem rho_step_eq : stepOf rhoTyped = ByInstantiation.theStep := rfl

/-- The spelling of the twin-binder formers. -/
def rhoSpelling : Spelling sig where
  op
    | .zero => "PZero"
    | .bag => "bag"
    | .pnil => "nil"
    | .pcons => "cons"
    | .input => "PInput"
    | .output => "POutput"
    | .dropq => "dropq"
    | .quote => "NQuote"

/-- **The text of the compiled reflective program.** -/
theorem rho_programText : programText rhoTyped rhoSpelling =
    "(step contextual)\n" ++
    "(transform r0 (take (PInput ($n) (bind 2 ($p #0 #1))) (POutput ($n) ($q))) (make ($p (NQuote ($q)) ($q))))\n" ++
    "(transform heat (take (bag (cons ($first) ($rest)))) (make ($first) (bag ($rest))))\n" ++
    "(transform clearBag (take (bag (nil))) (make))\n" ++
    "(transform clearUnit (take (PZero)) (make))\n" := by
  decide +kernel

end Rho

#print axioms mem_compile
#print axioms rho_program_eq
#print axioms rho_knowledge_eq
#print axioms rho_step_eq
#print axioms rho_programText

end Mettapedia.GSLT.Compilation.Hosting.Soup
