module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleTranslation
public import Mettapedia.GSLT.LanguageDef.WellSorted

/-!
# Typed occurrences of schematic steps

One declaration may have several formations. A site selects a particular
formation and its resolved term, while its index identifies the written rule. The evidence
records both choices. A premise can request a computed term and match a
structured answer. The recursive child checks the request and its reply at
their respective sorts under the binders opened for this occurrence.

Projection preserves the exact schematic witness, including repeated
citations, matched bindings, and alternatives within a quantified premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)

/-- Endpoint sorts at a particular call. A declared local telescope fixes
both ends. An ordinary call can step between different sorts. -/
inductive CallForm (active : List TypeExpr) : Premise → List TypeExpr → TypeExpr → TypeExpr → Prop where
  | ordinary (l r : Pattern) (scope : List TypeExpr) (a b : TypeExpr) (kept : active <:+ scope) :
      CallForm active (.congruence l r) scope a b
  | localStep (p : ScopedStepPremise) :
      CallForm active (.scopedStep p) (p.binders ++ active) p.resultType p.resultType

/-- An iteration reads its members where the collection was captured.
The body sees the longer of two compatible telescopes, innermost first. -/
def nested (active home : List TypeExpr) : List TypeExpr :=
  if active.length ≤ home.length then home else active

def compatible (active home : List TypeExpr) (depth : Nat) : Prop :=
  home.length = depth ∧ (active <:+ home ∨ home <:+ active)

theorem nested_extends {active home : List TypeExpr} {depth : Nat}
    (h : compatible active home depth) :
    active <:+ nested active home ∧ home <:+ nested active home := by
  rcases h.2 with has | has
  · rw [nested,ite_eq_left has.length_le]
    exact ⟨has,List.suffix_rfl⟩
  · by_cases eq : active.length ≤ home.length
    · have h := has.eq_of_length_le eq
      subst home
      simp [nested]
    · rw [nested,ite_eq_right eq]
      exact ⟨List.suffix_rfl,has⟩

inductive Demand where
  | call (scope : List TypeExpr) (input output : TypeExpr)
  | fresh
  | relation (args : List TypeExpr)
  | each (scope : List TypeExpr) (element : TypeExpr) (body : Demand)
  deriving DecidableEq, Repr

/-- Each metavariable's type is the type of its body inside its declared
dependency telescope. -/
abbrev Context := List (String × List TypeExpr × TypeExpr)

structure Formation where
  input : TypeExpr
  output : TypeExpr
  locals : Context
  premises : List Demand
  deriving DecidableEq, Repr

/-- A formation can resolve a constructor at this particular occurrence.
The source ordinal stays fixed even when different visits use different
operation heads. Ordinary declarations already have their final shape. -/
structure Sites (l : LanguageDef.Source) where
  Site : Type
  index : Site → Fin l.rewrites.length
  formation : Site → Formation
  rule : Site → RewriteRule := fun i => l.rewrites.get (index i)

/-- The original index alone determines the instruction precisely when
no choice at a visit changes the stored syntax. -/
def Sites.direct {l : LanguageDef.Source} (s : Sites l) : Prop :=
  ∀ i, s.rule i = l.rewrites.get (s.index i)

/-- Object formation is a parameter of the operational semantics. Each
child and each quantified member uses it under its own binders. -/
abbrev Typing := List TypeExpr → Pattern → TypeExpr → Prop

/-- Only locals still missing after the last premise need a witness.
A parameter introduced by a premise can remain open until then. -/
def Residual (judge : Typing) (Γ : List TypeExpr) (ctx : Context) (bs : Bindings) : Prop :=
  ∀ x Δ a, (x,Δ,a) ∈ ctx → bs.lookup x = none → ∃ t, judge (Δ ++ Γ) t a

/-- A trace retains each additional value in declaration order. It may
use a free name absent from both endpoints and the matched bindings. -/
inductive Fillers (judge : Typing) (Γ : List TypeExpr) (bs : Bindings) : Context → Type
  | nil : Fillers judge Γ bs []
  | supplied {x Δ a ctx} (found : bs.lookup x ≠ none) (tail : Fillers judge Γ bs ctx) :
      Fillers judge Γ bs ((x,Δ,a) :: ctx)
  | missing {x Δ a ctx} (openSlot : bs.lookup x = none) (value : Pattern)
      (formed : judge (Δ ++ Γ) value a) (tail : Fillers judge Γ bs ctx) :
      Fillers judge Γ bs ((x,Δ,a) :: ctx)

theorem fillers_iff {judge Γ bs ctx} :
    Nonempty (Fillers judge Γ bs ctx) ↔ Residual judge Γ ctx bs := by
  induction ctx with
  | nil => exact ⟨fun _ => by simp [Residual],fun _ => ⟨.nil⟩⟩
  | cons row rest ih =>
    obtain ⟨x,Δ,a⟩ := row
    constructor
    · rintro ⟨w⟩ y Ω b here absent
      cases w with
      | supplied found tail =>
        rcases List.mem_cons.mp here with eq | later
        · cases eq; exact (found absent).elim
        · exact ih.mp ⟨tail⟩ y Ω b later absent
      | missing _ value typed tail =>
        rcases List.mem_cons.mp here with eq | later
        · cases eq; exact ⟨value,typed⟩
        · exact ih.mp ⟨tail⟩ y Ω b later absent
    · intro ok
      obtain ⟨tail⟩ := ih.mpr fun _ _ _ m => ok _ _ _ (List.mem_cons_of_mem _ m)
      by_cases absent : bs.lookup x = none
      · obtain ⟨v,h⟩ := ok x Δ a (by simp) absent
        exact ⟨.missing absent v h tail⟩
      · exact ⟨.supplied absent tail⟩

#print axioms fillers_iff

namespace WithTyping

/-- A captured value can be used only in its declared scope. -/
def Assigned (judge : Typing) (Γ : List TypeExpr)
    (locals : Context) (values : Bindings) : Prop :=
  ∀ x Δ a, (x,Δ,a) ∈ locals → ∀ t, values.lookup x = some t → judge (Δ ++ Γ) t a

variable (env : RelationEnv) (l : LanguageDef.Source) (sites : Sites l) (judge : Typing)

mutual
/-- Evidence for one typed rule occurrence. `i` retains the formation even
if another formation has the same source index. -/
inductive Trace :
    List TypeExpr → TypeExpr → TypeExpr → Pattern → Witness → Pattern → Type
  | rule (i : sites.Site) {Γ : List TypeExpr} {s t : Pattern}
      {initial final : Bindings} {proofs : List Witness}
      (source : judge Γ s (sites.formation i).input)
      (matched : initial ∈ Inputs.schematic.matchLeft (sites.rule i) s)
      (initially : Assigned judge Γ (sites.formation i).locals initial)
      (children : Ports Γ (Inputs.schematic.start (sites.rule i)) (sites.formation i).locals
        initial (sites.rule i).premises (sites.formation i).premises proofs final)
      (made : ruleReduct? (sites.rule i) final .schematic = some t)
      (target : judge Γ t (sites.formation i).output) :
      Trace Γ (sites.formation i).input (sites.formation i).output s
        (.rule (sites.index i).val initial proofs) t

/-- A call retains the exact child and the checked merge into its caller.
Each element of a quantified premise has its own local continuation. -/
inductive Port :
    List TypeExpr → List TypeExpr → Frame → Bindings → Premise → Demand → Witness → Bindings → Type
  | fresh {Γ Ω : List TypeExpr} {atSite : Frame} {before after : Bindings}
      {c : FreshnessCondition}
      (holds : after ∈ Guard.observe (some atSite) env l before (.freshness c)) :
      Port Γ Ω atSite before (.freshness c) .fresh (.base after) after
  | relation {Γ Ω : List TypeExpr} {atSite : Frame} {before after : Bindings}
      {j : String} {args : List Pattern} {types : List TypeExpr}
      (holds : after ∈ Guard.observe (some atSite) env l before (.relationQuery j args))
      (typed : ∃ values, atSite.offer after 0 args = some values ∧
        List.Forall₂ (judge (Ω ++ Γ)) values types) :
      Port Γ Ω atSite before (.relationQuery j args) (.relation types) (.base after) after
  | call {Γ Ω Δ : List TypeExpr} {a b : TypeExpr}
      {atSite : Frame} {s t request reply : Pattern} {before matched after : Bindings}
      {p : Premise} {proof : Witness}
      (endpoints : stepEndpoints p = some (s,t))
      (annotated : CallForm Ω p Δ a b)
      (depth : Δ.length = Inputs.schematic.level atSite p)
      (sent : Inputs.schematic.request? atSite before (Inputs.schematic.level atSite p) s after = some request)
      (child : Trace (Δ ++ Γ) a b request proof reply)
      (received : matched ∈ Inputs.schematic.outputs atSite (Inputs.schematic.level atSite p) t reply
        (Inputs.schematic.enter? before s after))
      (merged : Inputs.schematic.resolve? before s matched after = some after) :
      Port Γ Ω atSite before p (.call Δ a b) (.premiseStep proof reply matched after) after
  | each {Γ Ω Λ : List TypeExpr} {atSite : Frame} {before : Bindings} {k : CollType}
      {c x : String} {a : TypeExpr} {p : Premise} {d : Demand}
      {elements : List Pattern} {proofs : List Witness}
      (lookup : before.lookup c = some (.collection k elements none))
      (shared : compatible Ω Λ ((captureDepth c 0 atSite.sites).getD 0))
      (children : Members Γ (nested Ω Λ) Λ (Inputs.schematic.localSites atSite c x p)
        before x a p d elements proofs) :
      Port Γ Ω atSite before (.forAll c x p) (.each Λ a d) (.forAll proofs) before

inductive Members :
    List TypeExpr → List TypeExpr → List TypeExpr → Frame → Bindings → String → TypeExpr → Premise → Demand →
    List Pattern → List Witness → Type
  | nil {Γ Ω Λ atSite before x a p d} : Members Γ Ω Λ atSite before x a p d [] []
  | cons {Γ Ω Λ atSite before x a p d element elements proof proofs}
      (result : Bindings)
      (typed : judge (Λ ++ Γ) element a)
      (child : Port Γ Ω atSite (bindParameter before x element) p d proof result)
      (tail : Members Γ Ω Λ atSite before x a p d elements proofs) :
      Members Γ Ω Λ atSite before x a p d (element :: elements) (proof :: proofs)

inductive Ports :
    List TypeExpr → Frame → Context → Bindings → List Premise → List Demand →
    List Witness → Bindings → Type
  | nil {Γ atSite locals before} (values : Fillers judge Γ before locals) :
      Ports Γ atSite locals before [] [] [] before
  | cons {Γ atSite locals before after p ps d ds proof proofs}
      (middle : Bindings)
      (head : Port Γ [] atSite before p d proof middle)
      (typed : Assigned judge Γ locals middle)
      (tail : Ports Γ (Inputs.schematic.next atSite) locals middle ps ds proofs after) :
      Ports Γ atSite locals before (p :: ps) (d :: ds) (proof :: proofs) after
end

end WithTyping

/-- Ordinary well-sorted computation takes its formation judgment from
the source language and its free context. -/
abbrev Assigned (l : LanguageDef.Source) (free : FreeTypeContext) :=
  WithTyping.Assigned (HasType l free)

variable (env : RelationEnv) (l : LanguageDef.Source) (sites : Sites l) (free : FreeTypeContext)

abbrev Trace := WithTyping.Trace env l sites (HasType l free)
abbrev Port := WithTyping.Port env l sites (HasType l free)
abbrev Members := WithTyping.Members env l sites (HasType l free)
abbrev Ports := WithTyping.Ports env l sites (HasType l free)

/-- The witness-indexed typed step. A trace records the derivation sites
selected in addition to the indices carried by the reference witness. -/
def Step (Γ : List TypeExpr) (a b : TypeExpr) (s : Pattern) (w : Witness) (t : Pattern) : Prop :=
  Nonempty (Trace env l sites free Γ a b s w t)

variable {env l sites free}

theorem Step.typed {Γ a b s w t} (step : Step env l sites free Γ a b s w t) :
    HasType l free Γ s a ∧ HasType l free Γ t b := by
  obtain ⟨r⟩ := step
  cases r with
  | rule _ source _ _ _ _ target => exact ⟨source,target⟩

theorem WithTyping.Ports.lengths {judge : Typing} {Γ atSite locals before ps ds ws after}
    (r : WithTyping.Ports env l sites judge Γ atSite locals before ps ds ws after) :
    ps.length = ds.length ∧ ps.length = ws.length :=
  match r with
  | .nil _ => ⟨rfl,rfl⟩
  | .cons _ _ _ rest => by
    obtain ⟨p,w⟩ := WithTyping.Ports.lengths rest
    exact ⟨congrArg Nat.succ p,congrArg Nat.succ w⟩
termination_by structural r

theorem Step.site {Γ a b s i initial ws t}
    (step : Step env l sites free Γ a b s (.rule i initial ws) t) :
    ∃ k : sites.Site, (sites.index k).val = i ∧ (sites.formation k).input = a ∧
      (sites.formation k).output = b ∧ (sites.formation k).premises.length = ws.length := by
  obtain ⟨r⟩ := step
  cases r with
  | rule k _ _ _ children _ _ =>
    obtain ⟨p,w⟩ := children.lengths
    exact ⟨k,rfl,rfl,rfl,p.symm.trans w⟩

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences
