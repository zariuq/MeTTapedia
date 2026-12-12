module

public import Mettapedia.GSLT.Compilation.Correctness.Presentation
public import Mettapedia.GSLT.Compilation.ScopedStepInference
public import Mettapedia.OSLF.Syntax.IntrinsicScopedLocalCongruence

/-!
# Frame declarations: contraction in place at declared ports

A language may declare where its step contracts below the root: at a **port** (`Port`), an argument
position of an operator. The hole of a port lies under the binders of its argument, so a step there is a
step in the context those binders extend, natively; a plain argument is a port without binders. A frame
declaration `(context Label port)` says that the step contracts in place at that port.

**What a presentation derives with declared frames** (`FramedHolds`). A rule instance that concludes
`a ⇝ b` derives every claim that is `a ⇝ b` placed in a stack of frames of declared ports (`Within`): the
rule contracts at the hole and the rest of the term stays as it is. Its premises are derived in the same
way. A port is declared at an ambient context, as rule occurrences are.

**The theorem** (`holds_iff_framedHolds`). Label some rule occurrences of a presentation as congruences at
ports. A congruence at a port (`CongruenceAt`) is an inference whose instances are exactly a claim at the
port's hole together with the same claim in a frame of the port. Then the presentation derives exactly
what its other occurrences derive with the labelled ports declared. Hence:

* the congruence at a port (`congruence`) is one: from `x ⇝ y` at the hole's context it concludes the
  operator's arguments stepping to the same arguments with `y` at the port (`congruence_congruenceAt`);
* a presentation extended by the congruence at each declared port and context (`withFrames`) derives
  exactly the in-place contraction of its own rules through the declared frames (`withFrames_holds_iff`);
* the transform step of its compiled program, with one transform rule per rule occurrence and per declared
  port and context, answers exactly that contraction (`transform_iff_framedHolds`).

So compiling a congruence rule as a frame declaration that contracts in place, or as a transform rule
with one premise, gives the same step. Nothing is assumed of the rules: they may overlap, have premises,
and have premises at extended contexts, and nothing chooses among them.

**Controls** (`Controls`): a signature with an abstraction, an application and two constants, and the root
rule `c ⇝ d` at every context. With the body of the abstraction and the left argument of the application
declared, the step contracts under the binder (`under_binder`), and the transform step answers it
(`under_binder_answered`). It never contracts at the undeclared right argument (`right_refused`,
`right_unanswered`), which contracts once that port is declared (`right_declared`). Under an abstraction
whose body is not declared it does not contract (`binder_refused`), and it does once the body is declared
(`binder_declared`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FrameDeclarations

open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator instantiate instantiateArgs
  instantiate_generator)
open Mettapedia.OSLF.Binding.IntrinsicScopedLocalCongruence (getArg tabulateArgs replaceArg
  getArg_tabulateArgs tabulateArgs_getArg getArg_replaceArg)
open Mettapedia.GSLT.Compilation.ScopedStepInference (stepArity Claims claim Inference)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {S : Signature}

/-! ## Ports -/

/-- **A port**: an argument position of an operator, where a step may contract below the root. -/
structure Port (S : Signature) where
  sort : S.Srt
  op : S.Op sort
  position : Fin (S.arity op).length

namespace Port

/-- The binders the hole of a port lies under: those of its argument. -/
abbrev binders (p : Port S) : Ctx S := ((S.arity p.op).get p.position).1

/-- The sort of the hole of a port. -/
abbrev holeSort (p : Port S) : S.Srt := ((S.arity p.op).get p.position).2

end Port

/-! ## Arguments -/

section Arguments

variable {T : Signature} {Γ : Ctx T}

theorem replaceArg_replaceArg : ∀ {arity : List (MetaArity T)} (args : Args T arity Γ)
    (position : Fin arity.length) (first second : Term T ((arity.get position).1 ++ Γ) (arity.get position).2),
    replaceArg (replaceArg args position first) position second = replaceArg args position second
  | _ :: _, .cons _ _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, .cons head tail, ⟨n + 1, bound⟩, first, second =>
      congrArg (Args.cons head)
        (replaceArg_replaceArg tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩ first second)

theorem replaceArg_getArg : ∀ {arity : List (MetaArity T)} (args : Args T arity Γ)
    (position : Fin arity.length), replaceArg args position (getArg args position) = args
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons head tail, ⟨n + 1, bound⟩ =>
      congrArg (Args.cons head) (replaceArg_getArg tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩)

end Arguments

section Instantiation

variable {V W : Type} {source : V → MetaArity S} {target : W → MetaArity S}
  (assignment : Assignment source target)

theorem instantiateArgs_tabulateArgs {Γ : Ctx S} : ∀ (arity : List (MetaArity S))
    (entries : (position : Fin arity.length) →
      Term (signature S source) ((arity.get position).1 ++ Γ) (arity.get position).2),
    instantiateArgs assignment (tabulateArgs (S := signature S source) arity entries) =
      tabulateArgs (S := signature S target) arity (fun position => instantiate assignment (entries position))
  | [], _ => rfl
  | _ :: rest, entries =>
      congrArg (Args.cons _) (instantiateArgs_tabulateArgs rest (fun position => entries position.succ))

theorem instantiateArgs_replaceArg {Γ : Ctx S} : ∀ {arity : List (MetaArity S)}
    (args : Args (signature S source) arity Γ) (position : Fin arity.length)
    (replacement : Term (signature S source) ((arity.get position).1 ++ Γ) (arity.get position).2),
    instantiateArgs assignment (replaceArg args position replacement) =
      replaceArg (instantiateArgs assignment args) position (instantiate assignment replacement)
  | _ :: _, .cons _ _, ⟨0, _⟩, _ => rfl
  | _ :: _, .cons _ tail, ⟨n + 1, bound⟩, replacement =>
      congrArg (Args.cons _)
        (instantiateArgs_replaceArg tail ⟨n, Nat.lt_of_succ_lt_succ bound⟩ replacement)

end Instantiation

/-! ## The frame of a port -/

section Frames

variable {V : Type} {declaration : V → MetaArity S}

/-- **The frame of a port around a hole**: the operator with its arguments, the argument at the port
replaced by the hole. The terms may hold metavariables. -/
def plug (p : Port S) {Γ : Ctx S} (args : Args (signature S declaration) (S.arity p.op) Γ)
    (hole : Term (signature S declaration) (p.binders ++ Γ) p.holeSort) :
    Term (signature S declaration) Γ p.sort :=
  .op (.inl p.op) (replaceArg args p.position hole)

/-- The frame does not read what the arguments hold at the port. -/
theorem plug_replaceArg (p : Port S) {Γ : Ctx S} (args : Args (signature S declaration) (S.arity p.op) Γ)
    (first second : Term (signature S declaration) (p.binders ++ Γ) p.holeSort) :
    plug p (replaceArg args p.position first) second = plug p args second :=
  congrArg (Term.op (S := signature S declaration) (Sum.inl p.op))
    (replaceArg_replaceArg args p.position first second)

theorem instantiate_plug {W : Type} {target : W → MetaArity S} (assignment : Assignment declaration target)
    (p : Port S) {Γ : Ctx S} (args : Args (signature S declaration) (S.arity p.op) Γ)
    (hole : Term (signature S declaration) (p.binders ++ Γ) p.holeSort) :
    instantiate assignment (plug p args hole) =
      plug p (instantiateArgs assignment args) (instantiate assignment hole) :=
  congrArg (Term.op (S := signature S target) (Sum.inl p.op))
    (instantiateArgs_replaceArg assignment args p.position hole)

/-- **In declared frames**: `x ⇝ y` is `a ⇝ b` placed in a stack of frames of ports declared at their
ambient contexts. -/
inductive Within (D : Port S → Ctx S → Prop) {Δ : Ctx S} {r : S.Srt}
    (a b : Term (signature S declaration) Δ r) :
    {Γ : Ctx S} → {s : S.Srt} → Term (signature S declaration) Γ s → Term (signature S declaration) Γ s →
      Prop
  | here : Within D a b a b
  | frame (p : Port S) {Γ : Ctx S} (declared : D p Γ)
      (args : Args (signature S declaration) (S.arity p.op) Γ)
      {x y : Term (signature S declaration) (p.binders ++ Γ) p.holeSort} :
      Within D a b x y → Within D a b (plug p args x) (plug p args y)

/-- More declared frames, more places. -/
theorem Within.mono {D D' : Port S → Ctx S → Prop} (sub : ∀ p Γ, D p Γ → D' p Γ) {Δ : Ctx S} {r : S.Srt}
    {a b : Term (signature S declaration) Δ r} {Γ : Ctx S} {s : S.Srt}
    {x y : Term (signature S declaration) Γ s} (within : Within D a b x y) : Within D' a b x y := by
  induction within with
  | here => exact .here
  | frame p declared args _ ih => exact .frame p (sub p _ declared) args ih

end Frames

/-! ## Claims -/

/-- The source of a claim. -/
def sourceOf {B : Frame S} : (J : Claims S B) → Term (signature S B.arity) J.context J.head
  | ⟨_, _, .cons source _⟩ => source

/-- The target of a claim. -/
def targetOf {B : Frame S} : (J : Claims S B) → Term (signature S B.arity) J.context J.head
  | ⟨_, _, .cons _ (.cons target _)⟩ => target

theorem claim_sourceOf_targetOf {B : Frame S} : ∀ J : Claims S B, claim (sourceOf J) (targetOf J) = J
  | ⟨_, _, .cons _ (.cons _ .nil)⟩ => rfl

/-! ## Deriving with declared frames -/

section Framed

variable (G : Presentation (stepArity (S := S))) (D : Port S → Ctx S → Prop)

/-- **What a presentation derives with declared frames**: a rule instance concluding `a ⇝ b` derives every
claim that is `a ⇝ b` in declared frames; the rule contracts in place, at the hole. Its premises are
derived in the same way. -/
inductive FramedHolds {B : Frame S} : Claims S B → Prop
  | fire (site : G.Site) (assignment : Assignment (G.rule site).frame.arity B.arity)
      (premises : ∀ premise ∈ (G.rule site).premises, FramedHolds (premise.instantiate assignment))
      {Δ : Ctx S} {r : S.Srt} {a b : Term (signature S B.arity) Δ r}
      (concludes : (G.rule site).conclusion.instantiate assignment = claim a b)
      {Γ : Ctx S} {s : S.Srt} {x y : Term (signature S B.arity) Γ s}
      (within : Within D a b x y) : FramedHolds (claim x y)

variable {G D}

/-- **A declared frame keeps a derived claim derived.** -/
theorem FramedHolds.frame {B : Frame S} (p : Port S) {Γ : Ctx S} (declared : D p Γ)
    (args : Args (signature S B.arity) (S.arity p.op) Γ)
    {a b : Term (signature S B.arity) (p.binders ++ Γ) p.holeSort}
    (holds : FramedHolds G D (claim a b)) : FramedHolds G D (claim (plug p args a) (plug p args b)) := by
  cases holds with
  | fire site assignment premises concludes within =>
      exact .fire site assignment premises concludes (.frame p declared args within)

/-- More declared frames, more derived claims. -/
theorem FramedHolds.mono {D' : Port S → Ctx S → Prop} (sub : ∀ p Γ, D p Γ → D' p Γ) {B : Frame S}
    {J : Claims S B} (holds : FramedHolds G D J) : FramedHolds G D' J := by
  induction holds with
  | fire site assignment _ concludes within ih => exact .fire site assignment ih concludes (within.mono sub)

theorem FramedHolds.of_rule_eq {H : Presentation (stepArity (S := S))} {B : Frame S} {source : Inference S}
    (site : H.Site) (same : H.rule site = source) (assignment : Assignment source.frame.arity B.arity)
    (premises : ∀ premise ∈ source.premises, FramedHolds H D (premise.instantiate assignment))
    {Δ : Ctx S} {r : S.Srt} {a b : Term (signature S B.arity) Δ r}
    (concludes : source.conclusion.instantiate assignment = claim a b)
    {Γ : Ctx S} {s : S.Srt} {x y : Term (signature S B.arity) Γ s}
    (within : Within D a b x y) : FramedHolds H D (claim x y) := by
  subst same
  exact .fire site assignment premises concludes within

/-- **Deriving with declared frames is carried along every map of presentations.** -/
theorem FramedHolds.map {H : Presentation (stepArity (S := S))} (φ : Presentation.Hom G H) {B : Frame S}
    {J : Claims S B} (holds : FramedHolds G D J) : FramedHolds H D J := by
  induction holds with
  | fire site assignment _ concludes within ih =>
      exact FramedHolds.of_rule_eq (φ.map site) (φ.rule_map site) assignment ih concludes within

end Framed

/-! ## Congruences at ports -/

/-- **An inference that is a congruence at a port**, at an ambient context: at each assignment one of its
premises is a claim at the port's hole and its conclusion is that claim in a frame of the port; and every
frame of the port with a claim at its hole is an instance, all of whose premises are that claim. -/
structure CongruenceAt (inference : Inference S) (p : Port S) (Γ : Ctx S) (B : Frame S) : Prop where
  sound : ∀ assignment : Assignment inference.frame.arity B.arity, ∃ premise ∈ inference.premises,
    ∃ (args : Args (signature S B.arity) (S.arity p.op) Γ)
      (a b : Term (signature S B.arity) (p.binders ++ Γ) p.holeSort),
      premise.instantiate assignment = claim a b ∧
        inference.conclusion.instantiate assignment = claim (plug p args a) (plug p args b)
  complete : ∀ (args : Args (signature S B.arity) (S.arity p.op) Γ)
      (a b : Term (signature S B.arity) (p.binders ++ Γ) p.holeSort),
    ∃ assignment : Assignment inference.frame.arity B.arity,
      (∀ premise ∈ inference.premises, premise.instantiate assignment = claim a b) ∧
        inference.conclusion.instantiate assignment = claim (plug p args a) (plug p args b)

section Labelled

variable (G : Presentation (stepArity (S := S)))

/-- The rule occurrences a labelling of congruences leaves as rules. -/
def rootSites (congruences : G.Site → Option (Port S × Ctx S)) : Set G.Site :=
  {site | congruences site = none}

/-- The ports, at their contexts, that a labelling of congruences declares. -/
def declaredBy (congruences : G.Site → Option (Port S × Ctx S)) (p : Port S) (Γ : Ctx S) : Prop :=
  ∃ site, congruences site = some (p, Γ)

/-- **Congruences are frame declarations.** When the occurrences labelled as congruences at ports are
congruences there, the presentation derives exactly what its other occurrences derive with the labelled
ports declared: each rule contracts in place, at the hole of declared frames. -/
theorem holds_iff_framedHolds {B : Frame S} (congruences : G.Site → Option (Port S × Ctx S))
    (shaped : ∀ site p Γ, congruences site = some (p, Γ) → CongruenceAt (G.rule site) p Γ B)
    (J : Claims S B) :
    G.Holds J ↔ FramedHolds (G.restrict (rootSites G congruences)) (declaredBy G congruences) J := by
  constructor
  · intro holds
    induction holds with
    | rule site assignment _ ih =>
        cases labelled : congruences site with
        | none =>
            rw [← claim_sourceOf_targetOf ((G.rule site).conclusion.instantiate assignment)]
            exact .fire (G := G.restrict (rootSites G congruences)) ⟨site, labelled⟩ assignment ih
              (claim_sourceOf_targetOf _).symm .here
        | some port =>
            obtain ⟨p, Γ⟩ := port
            obtain ⟨premise, member, args, a, b, atPremise, concludes⟩ :=
              (shaped site p Γ labelled).sound assignment
            have hole := ih premise member
            rw [atPremise] at hole
            rw [concludes]
            exact hole.frame p ⟨site, labelled⟩ args
  · intro holds
    induction holds with
    | fire site assignment _ concludes within ih =>
        have rooted : G.Holds (((G.restrict (rootSites G congruences)).rule site).conclusion.instantiate
            assignment) := Presentation.Holds.rule (G := G) site.1 assignment ih
        rw [concludes] at rooted
        induction within with
        | here => exact rooted
        | frame p declared args _ inner =>
            obtain ⟨site', labelled⟩ := declared
            obtain ⟨assignment', atPremises, concludes'⟩ :=
              (shaped site' p _ labelled).complete args _ _
            rw [← concludes']
            exact Presentation.Holds.rule site' assignment' fun premise member => by
              rw [atPremises premise member]
              exact inner

end Labelled

/-! ## The congruence at a port -/

/-- The unknowns of the congruence at a port: each argument of the operator, and the result at the hole. -/
inductive Unknown (n : Nat) where
  | argument (position : Fin n)
  | result

/-- Their arities, at an ambient context: an argument depends on its binders and the ambient variables;
the result is an argument at the port. -/
def unknownArity (p : Port S) (Γ : Ctx S) : Unknown (S.arity p.op).length → MetaArity S
  | .argument position => (((S.arity p.op).get position).1 ++ Γ, ((S.arity p.op).get position).2)
  | .result => (p.binders ++ Γ, p.holeSort)

/-- The declaration frame of the unknowns of the congruence at a port. -/
abbrev unknownFrame (p : Port S) (Γ : Ctx S) : Frame S :=
  ⟨Unknown (S.arity p.op).length, unknownArity p Γ⟩

/-- The arguments of the operator, as unknowns. -/
def unknownArgs (p : Port S) (Γ : Ctx S) : Args (signature S (unknownArity p Γ)) (S.arity p.op) Γ :=
  tabulateArgs (S := signature S (unknownArity p Γ)) (S.arity p.op) fun position =>
    generator (unknownArity p Γ) (.argument position)

/-- The unknown argument at the port. -/
def holeUnknown (p : Port S) (Γ : Ctx S) : Term (signature S (unknownArity p Γ)) (p.binders ++ Γ) p.holeSort :=
  generator (unknownArity p Γ) (.argument p.position)

/-- The unknown result at the port. -/
def resultUnknown (p : Port S) (Γ : Ctx S) :
    Term (signature S (unknownArity p Γ)) (p.binders ++ Γ) p.holeSort :=
  generator (unknownArity p Γ) .result

/-- **The congruence at a port**, at an ambient context: from the claim between the argument at the port
and a result, at the context its binders extend, conclude the claim between the operator's arguments and
the same arguments with the result at the port. -/
def congruence (p : Port S) (Γ : Ctx S) : Inference S where
  frame := unknownFrame p Γ
  premises := [claim (holeUnknown p Γ) (resultUnknown p Γ)]
  conclusion := claim (plug p (unknownArgs p Γ) (holeUnknown p Γ)) (plug p (unknownArgs p Γ) (resultUnknown p Γ))

/-- The source of the congruence's conclusion is the operator applied to its unknown arguments. -/
theorem congruence_source (p : Port S) (Γ : Ctx S) :
    plug p (unknownArgs p Γ) (holeUnknown p Γ) = .op (.inl p.op) (unknownArgs p Γ) := by
  have atPort : holeUnknown p Γ = getArg (unknownArgs p Γ) p.position :=
    (getArg_tabulateArgs (S := signature S (unknownArity p Γ)) (S.arity p.op)
      (fun position => generator (unknownArity p Γ) (.argument position)) p.position).symm
  rw [atPort]
  exact congrArg (Term.op (S := signature S (unknownArity p Γ)) (Sum.inl p.op))
    (replaceArg_getArg (unknownArgs p Γ) p.position)

section Instances

variable {B : Frame S} (p : Port S) (Γ : Ctx S) (assignment : Assignment (unknownArity p Γ) B.arity)

/-- The operator arguments an assignment of the unknowns gives. -/
def assignedArgs : Args (signature S B.arity) (S.arity p.op) Γ :=
  tabulateArgs (S := signature S B.arity) (S.arity p.op) fun position => assignment (.argument position)

theorem instantiate_unknownArgs : instantiateArgs assignment (unknownArgs p Γ) = assignedArgs p Γ assignment :=
  (instantiateArgs_tabulateArgs assignment (S.arity p.op) _).trans
    (congrArg (tabulateArgs (S := signature S B.arity) (S.arity p.op))
      (funext fun _ => instantiate_generator assignment _))

theorem congruence_premise_instance :
    (claim (F := unknownFrame p Γ) (holeUnknown p Γ) (resultUnknown p Γ)).instantiate assignment =
      claim (Γ := p.binders ++ Γ) (sort := p.holeSort) (assignment (.argument p.position)) (assignment .result) :=
  congrArg₂ (fun a b : Term (signature S B.arity) (p.binders ++ Γ) p.holeSort => claim a b)
    (instantiate_generator assignment _) (instantiate_generator assignment _)

theorem congruence_conclusion_instance :
    (congruence p Γ).conclusion.instantiate assignment =
      claim (plug p (assignedArgs p Γ assignment) (assignment (.argument p.position)))
        (plug p (assignedArgs p Γ assignment) (assignment .result)) := by
  have source := instantiate_plug assignment p (unknownArgs p Γ) (holeUnknown p Γ)
  have target := instantiate_plug assignment p (unknownArgs p Γ) (resultUnknown p Γ)
  rw [instantiate_unknownArgs] at source target
  exact congrArg₂ (fun a b : Term (signature S B.arity) Γ p.sort => claim a b)
    (source.trans (congrArg (plug p (assignedArgs p Γ assignment)) (instantiate_generator assignment _)))
    (target.trans (congrArg (plug p (assignedArgs p Γ assignment)) (instantiate_generator assignment _)))

end Instances

/-- The assignment of a frame of the port, a source at its hole and a result. -/
def fill {B : Frame S} (p : Port S) (Γ : Ctx S) (args : Args (signature S B.arity) (S.arity p.op) Γ)
    (a b : Term (signature S B.arity) (p.binders ++ Γ) p.holeSort) : Assignment (unknownArity p Γ) B.arity
  | .argument position => getArg (replaceArg args p.position a) position
  | .result => b

/-- **The congruence at a port is a congruence there**, at every frame of metavariables. -/
theorem congruence_congruenceAt (p : Port S) (Γ : Ctx S) (B : Frame S) :
    CongruenceAt (congruence p Γ) p Γ B where
  sound assignment :=
    ⟨_, List.mem_singleton_self _, assignedArgs p Γ assignment, assignment (.argument p.position),
      assignment .result, congruence_premise_instance p Γ assignment, congruence_conclusion_instance p Γ assignment⟩
  complete args a b := by
    have atPort : fill p Γ args a b (.argument p.position) = a := getArg_replaceArg args p.position a
    have atResult : fill p Γ args a b .result = b := rfl
    have filled : assignedArgs p Γ (fill p Γ args a b) = replaceArg args p.position a :=
      tabulateArgs_getArg (replaceArg args p.position a)
    refine ⟨fill p Γ args a b, fun premise member => ?_, ?_⟩
    · rw [List.mem_singleton.mp member]
      exact (congruence_premise_instance p Γ (fill p Γ args a b)).trans (by rw [atPort, atResult])
    · rw [congruence_conclusion_instance, filled, atPort, atResult, plug_replaceArg, plug_replaceArg]

/-! ## A presentation with declared frames -/

section WithFrames

variable (G : Presentation (stepArity (S := S))) (D : Port S → Ctx S → Prop)

/-- **A presentation with declared frames**, as a presentation: its rule occurrences, and the congruence
at each declared port and context. -/
def withFrames : Presentation (stepArity (S := S)) where
  Site := G.Site ⊕ {declared : Port S × Ctx S // D declared.1 declared.2}
  rule
    | .inl site => G.rule site
    | .inr declared => congruence declared.1.1 declared.1.2

/-- Its occurrences labelled as congruences. -/
def framesOf : (withFrames G D).Site → Option (Port S × Ctx S)
  | .inl _ => none
  | .inr declared => some declared.1

theorem framesOf_shaped {B : Frame S} :
    ∀ site p Γ, framesOf G D site = some (p, Γ) → CongruenceAt ((withFrames G D).rule site) p Γ B
  | .inl _, _, _, labelled => nomatch labelled
  | .inr ⟨(p, Γ), _⟩, _, _, labelled => by
      cases labelled
      exact congruence_congruenceAt p Γ B

theorem declaredBy_framesOf (p : Port S) (Γ : Ctx S) :
    declaredBy (withFrames G D) (framesOf G D) p Γ ↔ D p Γ := by
  constructor
  · rintro ⟨site, labelled⟩
    rcases site with _ | ⟨⟨p', Γ'⟩, declared⟩
    · cases labelled
    · cases labelled
      exact declared
  · intro declared
    exact ⟨.inr ⟨(p, Γ), declared⟩, rfl⟩

/-- The rule occurrences of `G` are the root occurrences of the presentation with frames. -/
def toRoots : Presentation.Hom G ((withFrames G D).restrict (rootSites (withFrames G D) (framesOf G D))) :=
  ⟨fun site => ⟨.inl site, rfl⟩, fun _ => rfl⟩

/-- The root occurrences of the presentation with frames are the rule occurrences of `G`. -/
def ofRoots : Presentation.Hom ((withFrames G D).restrict (rootSites (withFrames G D) (framesOf G D))) G where
  map
    | ⟨.inl site, _⟩ => site
    | ⟨.inr _, root⟩ => nomatch root
  rule_map
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, root⟩ => nomatch root

/-- **A presentation with declared frames derives exactly the in-place contraction of its rules through
the declared frames.** -/
theorem withFrames_holds_iff {B : Frame S} (J : Claims S B) :
    (withFrames G D).Holds J ↔ FramedHolds G D J := by
  rw [holds_iff_framedHolds (withFrames G D) (framesOf G D) (framesOf_shaped G D) J]
  constructor
  · intro holds
    exact (holds.map (ofRoots G D)).mono fun p Γ declared => (declaredBy_framesOf G D p Γ).mp declared
  · intro holds
    exact (holds.map (toRoots G D)).mono fun p Γ declared => (declaredBy_framesOf G D p Γ).mpr declared

/-- **The transform step of the compiled program answers exactly the in-place contraction through the
declared frames**, when every claim is a label. The compiled program has one transform rule per rule
occurrence and one per declared port and context. -/
theorem transform_iff_framedHolds {B : Frame S} {Request Value : Type} [DecidableEq Value]
    (label : Request → Value → Claims S B) (surjective : ∀ J : Claims S B, ∃ q v, label q v = J)
    (q : Request) (v : Value) :
    ((withFrames G D).firings label).calls.leastModel q v ↔ FramedHolds G D (label q v) :=
  (Presentation.transform_iff_holds (withFrames G D) label surjective q v).trans
    (withFrames_holds_iff G D (label q v))

end WithFrames

/-! ## Controls -/

namespace Controls

/-- The operators of the control signature: an abstraction, an application and two constants. -/
inductive Op : Unit → Type where
  | lam : Op ()
  | app : Op ()
  | c : Op ()
  | d : Op ()

/-- The abstraction binds one variable in its body; the application has two arguments. -/
def opArity : {s : Unit} → Op s → List (List Unit × Unit)
  | _, .lam => [([()], ())]
  | _, .app => [([], ()), ([], ())]
  | _, .c => []
  | _, .d => []

/-- The control signature. -/
def sig : Signature := ⟨Unit, Op, opArity⟩

/-- The body of an abstraction, under its binder. -/
def lamBody : Port sig := ⟨(), Op.lam, ⟨0, by decide⟩⟩

/-- The left argument of an application. -/
def appLeft : Port sig := ⟨(), Op.app, ⟨0, by decide⟩⟩

/-- The right argument of an application. -/
def appRight : Port sig := ⟨(), Op.app, ⟨1, by decide⟩⟩

/-- No metavariables. -/
def closed : Frame sig := ⟨Empty, Empty.elim⟩

/-- The terms of the control signature in a context. -/
abbrev Tm (Γ : Ctx sig) : Type := Term (signature sig closed.arity) Γ ()

/-- The constant `c`. -/
def cT {Γ : Ctx sig} : Tm Γ := .op (.inl Op.c) .nil

/-- The constant `d`. -/
def dT {Γ : Ctx sig} : Tm Γ := .op (.inl Op.d) .nil

/-- An abstraction. -/
def lamT {Γ : Ctx sig} (body : Tm (() :: Γ)) : Tm Γ := .op (.inl Op.lam) (.cons body .nil)

/-- An application. -/
def appT {Γ : Ctx sig} (f x : Tm Γ) : Tm Γ := .op (.inl Op.app) (.cons f (.cons x .nil))

/-- The variable an abstraction binds. -/
def x0 {Γ : Ctx sig} : Tm (() :: Γ) := .var .zero

/-- The root rule `c ⇝ d`, at an ambient context: no unknowns and no premises. -/
def contract (Γ : Ctx sig) : Inference sig where
  frame := closed
  premises := []
  conclusion := claim (Γ := Γ) cT dT

/-- The root rule at every context. -/
def roots : Presentation (stepArity (S := sig)) := ⟨Ctx sig, contract⟩

/-- The body of the abstraction and the left argument of the application, at every context. -/
def bodyAndLeft (p : Port sig) (_ : Ctx sig) : Prop := p = lamBody ∨ p = appLeft

/-- The left argument of the application only. -/
def leftOnly (p : Port sig) (_ : Ctx sig) : Prop := p = appLeft

/-- Every port. -/
def allPorts (p : Port sig) (_ : Ctx sig) : Prop := p = lamBody ∨ p = appLeft ∨ p = appRight

/-- The assignment of no unknowns. -/
def noUnknowns : Assignment closed.arity closed.arity := fun unknown => nomatch unknown

/-- The root rule fires at every context, in declared frames. -/
theorem fires (D : Port sig → Ctx sig → Prop) (Γ : Ctx sig) {Γ' : Ctx sig} {x y : Tm Γ'}
    (within : Within D (cT (Γ := Γ)) dT x y) : FramedHolds roots D (B := closed) (claim x y) :=
  .fire (G := roots) Γ noUnknowns (fun _ member => nomatch member) rfl within

/-- **The step contracts under the binder**: `λx. c x ⇝ λx. d x`, at the left argument of the application
in the body of the abstraction. -/
theorem under_binder :
    FramedHolds roots bodyAndLeft (B := closed) (claim (Γ := []) (lamT (appT cT x0)) (lamT (appT dT x0))) :=
  fires bodyAndLeft [()]
    (.frame lamBody (Or.inl rfl) (.cons cT .nil) (.frame appLeft (Or.inr rfl) (.cons cT (.cons x0 .nil)) .here))

/-- Every claim is asked for itself. -/
def ask (J : Claims sig closed) (_ : Unit) : Claims sig closed := J

theorem ask_surjective : ∀ J : Claims sig closed, ∃ q v, ask q v = J := fun J => ⟨J, (), rfl⟩

/-- **The transform step answers the step under the binder.** -/
theorem under_binder_answered :
    ((withFrames roots bodyAndLeft).firings ask).calls.leastModel
      (claim (Γ := []) (lamT (appT cT x0)) (lamT (appT dT x0))) () :=
  (transform_iff_framedHolds roots bodyAndLeft ask ask_surjective _ ()).mpr under_binder

/-- Whether a term is `d`. -/
def isD : {Γ : Ctx sig} → {s : Unit} → Term (signature sig closed.arity) Γ s → Bool
  | _, _, .op (.inl .d) _ => true
  | _, _, _ => false

/-- Whether a term is an application whose right argument is `d`. -/
def rightD : {Γ : Ctx sig} → {s : Unit} → Term (signature sig closed.arity) Γ s → Bool
  | _, _, .op (.inl .app) (.cons _ (.cons right .nil)) => isD right
  | _, _, _ => false

/-- Whether a term is an abstraction whose body is `d`. -/
def bodyD : {Γ : Ctx sig} → {s : Unit} → Term (signature sig closed.arity) Γ s → Bool
  | _, _, .op (.inl .lam) (.cons body .nil) => isD body
  | _, _, _ => false

/-- The body of an abstraction and the left argument of an application leave the right argument of an
application as it is. -/
theorem rightD_within {Γ' Γ : Ctx sig} {s : Unit} {x y : Term (signature sig closed.arity) Γ s}
    (within : Within bodyAndLeft (cT (Γ := Γ')) dT x y) : rightD x = rightD y := by
  induction within with
  | here => rfl
  | frame p declared args _ _ =>
      rcases declared with rfl | rfl
      · rfl
      · match args with
        | .cons _ (.cons _ .nil) => rfl

/-- The left argument of an application leaves the body of an abstraction as it is. -/
theorem bodyD_within {Γ' Γ : Ctx sig} {s : Unit} {x y : Term (signature sig closed.arity) Γ s}
    (within : Within leftOnly (cT (Γ := Γ')) dT x y) : bodyD x = bodyD y := by
  induction within with
  | here => rfl
  | frame p declared _ _ _ =>
      cases declared
      rfl

/-- **It never contracts at the undeclared right argument**: `y c ⇝ y d` is not derived. -/
theorem right_refused :
    ¬ FramedHolds roots bodyAndLeft (B := closed) (claim (Γ := [()]) (appT x0 cT) (appT x0 dT)) := by
  intro holds
  cases holds with
  | fire site assignment _ concludes within =>
      cases concludes
      exact Bool.false_ne_true (rightD_within within)

/-- **The transform step does not answer it.** -/
theorem right_unanswered :
    ¬ ((withFrames roots bodyAndLeft).firings ask).calls.leastModel
      (claim (Γ := [()]) (appT x0 cT) (appT x0 dT)) () :=
  fun answered => right_refused ((transform_iff_framedHolds roots bodyAndLeft ask ask_surjective _ ()).mp answered)

/-- **Declared, the right argument contracts.** -/
theorem right_declared : FramedHolds roots allPorts (B := closed) (claim (Γ := [()]) (appT x0 cT) (appT x0 dT)) :=
  fires allPorts [()] (.frame appRight (Or.inr (Or.inr rfl)) (.cons x0 (.cons x0 .nil)) .here)

/-- **Under an abstraction whose body is not declared, it does not contract**: `λx. c ⇝ λx. d` is not
derived with only the left argument of an application declared. -/
theorem binder_refused : ¬ FramedHolds roots leftOnly (B := closed) (claim (Γ := []) (lamT cT) (lamT dT)) := by
  intro holds
  cases holds with
  | fire site assignment _ concludes within =>
      cases concludes
      exact Bool.false_ne_true (bodyD_within within)

/-- **Declared, the body of the abstraction contracts**, natively under its binder. -/
theorem binder_declared : FramedHolds roots bodyAndLeft (B := closed) (claim (Γ := []) (lamT cT) (lamT dT)) :=
  fires bodyAndLeft [()] (.frame lamBody (Or.inl rfl) (.cons cT .nil) .here)

end Controls

/-! ## Axiom audit -/

#print axioms holds_iff_framedHolds
#print axioms congruence_congruenceAt
#print axioms congruence_source
#print axioms withFrames_holds_iff
#print axioms transform_iff_framedHolds
#print axioms Controls.under_binder
#print axioms Controls.under_binder_answered
#print axioms Controls.right_refused
#print axioms Controls.right_unanswered
#print axioms Controls.right_declared
#print axioms Controls.binder_refused
#print axioms Controls.binder_declared

end Mettapedia.GSLT.Compilation.Correctness.FrameDeclarations
