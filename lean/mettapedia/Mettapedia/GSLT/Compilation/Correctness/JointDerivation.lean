module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSupply
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls

/-!
# A single derivation for inferences, conversions and reductions

An inference may ask for a computation. A rewrite or a conditional
equation may ask for an inference in the caller's context. Interpret
all three by their least joint closure. The compiler supplies a
finitary signature of calls, including the actual premises used for
conversion. A return tree records a derivation uniquely.

A choice of a judgment to answer a read only identifies a sequent.
Its proof is a child of the call. A model in which that judgment is
false therefore need not validate a circular justification of it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JointDerivation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.TypeTheory.JudgmentDerivation
open ConversionReads (Ports Supply Root Edge)
open RelationReads (Use Available)
open ScopedEquationExecution (Orientation)

inductive Goal (Context Judgment : Type) where
  | claim (j : Judgment)
  | equal (γ : Context) (s t : Pattern)
  | contract (γ : Context) (s : Pattern) (w : Witness) (t : Pattern)
  | step (γ : Context) (s t : Pattern)
  | path (γ : Context) (s t : Pattern)

structure System (Context Judgment Instance Label : Type) where
  language : Context → LanguageDef.Source
  ambient : Context → Engine.RelationEnv
  requests : Context → Use → Judgment → Prop
  origin : Instance → Label
  conclusion : Instance → Judgment
  premises : Instance → List (Goal Context Judgment)

inductive Site (Label : Type) where
  | inference (label : Label)
  | contraction (w : Witness)
  | equation (index : Nat) (side : Orientation)
  | structural
  | reflexive
  | symmetric
  | transitive
  | modulo
  | stationary
  | sequence

namespace System

variable {Context Judgment Instance Label : Type}
variable (G : System Context Judgment Instance Label)

def supply (D : Judgment → Prop) (γ : Context) : Supply where
  language := G.language γ
  ambient := G.ambient γ
  grant u := ∃ j, G.requests γ u j ∧ D j

/-- Each observation in the source is relative to the judgments
available in its own context. -/
def holds (D : Judgment → Prop) : (Goal Context Judgment) → Prop
  | .claim j => D j
  | .equal γ s t => (G.supply D γ).convertible s t
  | .contract γ s w t => (G.supply D γ).contract s w t
  | .step γ s t => (G.supply D γ).step s t
  | .path γ s t => Relation.ReflTransGen (G.supply D γ).step s t

def Model (D : Judgment → Prop) :=
  ∀ i, (∀ q ∈ G.premises i, G.holds D q) → D (G.conclusion i)

def Valid (q : (Goal Context Judgment)) := ∀ D, G.Model D → G.holds D q

def citation (γ : Context) (u : Use) : Option Judgment → Prop
  | none => Available (G.language γ) (G.ambient γ) u
  | some j => G.requests γ u j

structure Links (γ : Context) (p : Ports) where
  choices : List (Option Judgment)
  valid : List.Forall₂ (G.citation γ) p.queries choices

variable {G} {γ : Context} {p : Ports}

def Links.body (l : G.Links γ p) : List (Goal Context Judgment) :=
  (l.choices.filterMap id).map Goal.claim ++ p.equalities.map fun ab => .equal γ ab.1 ab.2

private theorem choices_iff (G : System Context Judgment Instance Label)
    (γ : Context) (D : Judgment → Prop) (us : List Use) :
    (∀ u ∈ us, (G.supply D γ).offers u) ↔
      ∃ cs, List.Forall₂ (G.citation γ) us cs ∧ ∀ j ∈ cs.filterMap id, D j := by
  induction us with
  | nil => exact ⟨fun _ => ⟨[],.nil,by simp⟩,fun _ => by simp⟩
  | cons u us ih =>
    rw [List.forall_mem_cons,ih]
    constructor
    · rintro ⟨one,rest,h,all⟩
      rcases one with localFact | ⟨j,query,ok⟩
      · exact ⟨none :: rest,.cons localFact h,by simpa using all⟩
      · exact ⟨some j :: rest,.cons query h,by simpa using And.intro ok all⟩
    · rintro ⟨cs,h,all⟩
      cases h with
      | @cons _ c _ more given rest =>
        cases c with
        | none => exact ⟨.inl given,more,rest,by simpa using all⟩
        | some j =>
          simp only [List.filterMap_cons,id_eq,List.forall_mem_cons] at all
          exact ⟨.inr ⟨j,given,all.1⟩,more,rest,all.2⟩

theorem links_iff (P : (Goal Context Judgment) → Prop) :
    (∃ l : G.Links γ p, ∀ q ∈ l.body, P q) ↔
      (∀ u ∈ p.queries, (G.supply (fun j => P (.claim j)) γ).offers u) ∧
        ∀ ab ∈ p.equalities, P (.equal γ ab.1 ab.2) := by
  rw [choices_iff]
  simp only [Links.body,List.forall_mem_append,List.forall_mem_map]
  exact ⟨fun ⟨l,h,g⟩ => ⟨⟨l.choices,l.valid,h⟩,g⟩,
    fun ⟨⟨cs,h,ok⟩,g⟩ => ⟨⟨cs,h⟩,ok,g⟩⟩

variable (G)

/-- Administrative constructors are the laws of equality and paths.
An operational constructor has the actual trace and position of the
compiled declaration. -/
inductive Rule : (Goal Context Judgment) → Type where
  | inference (i : Instance) : Rule (.claim (G.conclusion i))
  | equation {γ s t p} (edge : Edge (G.language γ) s t p) (links : G.Links γ p) :
      Rule (.equal γ s t)
  | contraction {γ s w t p} (run : Root (G.language γ) s w t p) (links : G.Links γ p) :
      Rule (.contract γ s w t)
  | reflexive {γ s} : Rule (.equal γ s s)
  | symmetric {γ s t} : Rule (.equal γ t s)
  | transitive {γ s t} (u : Pattern) : Rule (.equal γ s t)
  | modulo {γ s t} (a : Pattern) (w : Witness) (b : Pattern) : Rule (.step γ s t)
  | stationary {γ s} : Rule (.path γ s s)
  | sequence {γ s t} (u : Pattern) : Rule (.path γ s t)

variable {G}

def Rule.body : {q : (Goal Context Judgment)} → G.Rule q → List (Goal Context Judgment)
  | _, .inference i => G.premises i
  | _, .equation _ links => links.body
  | _, .contraction _ links => links.body
  | _, .reflexive | _, .stationary => []
  | .equal γ t s, .symmetric => [.equal γ s t]
  | .equal γ s t, .transitive u => [.equal γ s u,.equal γ u t]
  | .step γ s t, .modulo a w b => [.equal γ s a,.contract γ a w b,.equal γ b t]
  | .path γ s t, .sequence u => [.path γ s u,.step γ u t]

def Rule.site : {q : (Goal Context Judgment)} → G.Rule q → Site Label
  | _, .inference i => .inference (G.origin i)
  | _, .equation (.declared _ i dir ..) _ => .equation i.val dir
  | _, .equation (.structureLaw ..) _ => .structural
  | .contract _ _ w _, .contraction .. => .contraction w
  | _, .reflexive => .reflexive
  | _, .symmetric => .symmetric
  | _, .transitive .. => .transitive
  | _, .modulo .. => .modulo
  | _, .stationary => .stationary
  | _, .sequence .. => .sequence

variable (G)

def signature : Signature where
  Judgment := (Goal Context Judgment)
  Rule := G.Rule
  Premise r := Fin r.body.length
  hypothesis r i := r.body.get i

def layout : JudgmentCalls.Layout G.signature where
  Site := Site Label
  site r := Rule.site r
  count r := (Rule.body r).length
  port _ := Equiv.refl _

def Closed (P : (Goal Context Judgment) → Prop) :=
  ∀ q, ∀ r : G.Rule q, (∀ x ∈ r.body, P x) → P q

private theorem pair {P : (Goal Context Judgment) → Prop} {a b} :
    (∀ x ∈ [a,b], P x) ↔ P a ∧ P b := by simp

theorem sound {D} (model : G.Model D) : G.Closed (G.holds D) := by
  intro q r all
  cases r with
  | inference i => exact model i all
  | @equation γ s t p edge links =>
    exact (G.supply D γ).edge p edge ((links_iff _).mp ⟨links,all⟩)
  | @contraction γ s w t p run links =>
    exact ((G.supply D γ).contract_iff).mpr ⟨p,⟨run⟩,(links_iff _).mp ⟨links,all⟩⟩
  | @reflexive γ s => exact (G.supply D γ).equality.iseqv.refl s
  | @symmetric γ s t =>
    exact (G.supply D γ).equality.iseqv.symm (all _ (List.mem_singleton_self _))
  | @transitive γ s t mid =>
    have both := pair.mp all
    exact (G.supply D γ).equality.iseqv.trans both.1 both.2
  | @modulo γ s t a w b =>
    simp only [Rule.body,List.forall_mem_cons] at all
    exact ((G.supply D γ).step_iff).mpr ⟨a,b,w,all.1,all.2.1,all.2.2.1⟩
  | stationary => exact Relation.ReflTransGen.refl
  | sequence mid =>
    have both := pair.mp all
    exact Relation.ReflTransGen.tail both.1 both.2

section

variable {G} {P : (Goal Context Judgment) → Prop} (closed : G.Closed P)
include closed

theorem Closed.equal {γ s t} (given : G.holds (fun j => P (.claim j)) (.equal γ s t)) :
    P (.equal γ s t) := by
  refine (G.supply (fun j => P (.claim j)) γ).induction (Q := fun a b => P (.equal γ a b))
    ?_ ?_ ?_ ?_ given
  · intro a
    exact closed _ .reflexive (by simp [Rule.body])
  · intro a b h
    exact closed _ .symmetric (by simpa [Rule.body] using h)
  · intro a b c h k
    exact closed _ (.transitive b) (pair.mpr ⟨h,k⟩)
  · intro a b p edge queries conversions
    obtain ⟨links,done⟩ := (links_iff (G := G) (γ := γ) (p := p) P).mpr ⟨queries,conversions⟩
    exact closed _ (.equation edge links) done

theorem Closed.contract {γ s w t} (given : G.holds (fun j => P (.claim j)) (.contract γ s w t)) :
    P (.contract γ s w t) := by
  obtain ⟨p,⟨run⟩,queries,conversions⟩ :=
    ((G.supply (fun j => P (.claim j)) γ).contract_iff (s := s) (w := w) (t := t)).mp given
  have earlier : ∀ ab ∈ p.equalities, P (.equal γ ab.1 ab.2) :=
    fun ab m => closed.equal (conversions ab m)
  obtain ⟨links,done⟩ := (links_iff (G := G) (γ := γ) (p := p) P).mpr ⟨queries,earlier⟩
  exact closed _ (.contraction run links) done

theorem Closed.step {γ s t} (given : G.holds (fun j => P (.claim j)) (.step γ s t)) :
    P (.step γ s t) := by
  obtain ⟨a,b,w,h,r,k⟩ := ((G.supply (fun j => P (.claim j)) γ).step_iff (s := s) (t := t)).mp given
  apply closed _ (.modulo a w b)
  rw [Rule.body,List.forall_mem_cons,pair]
  exact ⟨closed.equal h,closed.contract r,closed.equal k⟩

theorem Closed.complete (q : (Goal Context Judgment)) : G.holds (fun j => P (.claim j)) q → P q := by
  intro h
  cases q with
  | claim => exact h
  | equal => exact closed.equal h
  | contract => exact closed.contract h
  | step => exact closed.step h
  | path γ s t =>
    rw [holds] at h
    induction h with
    | refl => exact closed _ .stationary (by simp [Rule.body])
    | @tail mid _ _ step ih =>
      exact closed _ (.sequence mid) (pair.mpr ⟨ih,closed.step step⟩)

theorem Closed.source : G.Model (fun j => P (.claim j)) :=
  fun i uses => closed _ (.inference i) fun x m => closed.complete x (uses x m)

end

theorem valid_iff (q : (Goal Context Judgment)) : G.Valid q ↔ ∀ P, G.Closed P → P q := by
  constructor
  · exact fun h P closed => closed.complete _ (h _ closed.source)
  · exact fun h D model => h _ (G.sound model)

/-- Both directions quantify over the very same issued goal. -/
theorem answers_iff (q : (Goal Context Judgment)) :
    (∃ tree, JudgmentCalls.returns G.layout q tree) ↔ G.Valid q := by
  refine (JudgmentCalls.answers_iff G.layout q).trans (Iff.trans ?_ (G.valid_iff q).symm)
  constructor
  · rintro ⟨d⟩ P closed
    refine Derivation.rec (motive := fun j _ => P j) ?_ d
    intro j r children ih
    apply closed j r
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ih i
  · intro facts
    apply facts (fun j => Nonempty (Derivation G.signature j))
    exact fun _ r all => ⟨.node r fun i => Classical.choice (all _ (List.get_mem r.body i))⟩

/-- Equality of endpoints never collapses different choices of parents
or different occurrences of the same law. -/
theorem replay_iff (q : (Goal Context Judgment)) (tree : JudgmentCalls.Tree G.signature) :
    JudgmentCalls.returns G.layout q tree ↔ ∃! d : Derivation G.signature q,
      JudgmentCalls.emit G.layout d = tree :=
  JudgmentCalls.returns_iff G.layout q tree

theorem valid_closed : G.Closed G.Valid :=
  fun _ r all D model => G.sound model _ r fun _ m => all _ m D model

def established (j : Judgment) := G.Valid (.claim j)

/-- Each consequence has one finite proof from already established
judgments, even though its definition ranges over all models. -/
theorem valid_at (q : Goal Context Judgment) : G.Valid q ↔ G.holds G.established q :=
  ⟨fun h => h _ G.valid_closed.source, G.valid_closed.complete _⟩

theorem batch_step (γ : Context) (s t : Pattern) :
    (∃ tree, JudgmentCalls.returns G.layout (.step γ s t) tree) ↔
      ∃ b : (G.supply G.established γ).Batch, StepModulo b.provider (G.language γ) s t :=
  (G.answers_iff _).trans (G.valid_at _)

theorem batch_path (γ : Context) (s t : Pattern) :
    (∃ tree, JudgmentCalls.returns G.layout (.path γ s t) tree) ↔
      ∃ b : (G.supply G.established γ).Batch,
        Relation.ReflTransGen (StepModulo b.provider (G.language γ)) s t :=
  (G.answers_iff _).trans ((G.valid_at _).trans (Supply.path_iff _).symm)

end System
end Mettapedia.GSLT.Compilation.Correctness.JointDerivation
