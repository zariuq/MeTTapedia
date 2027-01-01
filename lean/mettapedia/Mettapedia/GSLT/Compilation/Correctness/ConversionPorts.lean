module

public import Mettapedia.GSLT.Compilation.Correctness.ConversionReads

/-!
# The ports of a contraction or an equation

Indices select the authored declarations, even for coincident equations.
The tests of a selected orientation run in the same interpreter as the
premises of a contraction. Their trace determines the ordered reads and
conversion pairs. The availability of those premises characterizes when
the selected operation can be replayed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConversionReads

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Hosting.Premises.CallReturn
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open ScopedEquationExecution (Orientation)
open EquationFirings (Reading)
open RelationReads (Use Available EventAt image reads)
open CallConversion (Block calls)
open EquationClosure (Theory)

structure Ports where
  queries : List Use
  equalities : List Pairing

variable {l : LanguageDef.Source} {env dst : Engine.RelationEnv} {T U : Theory}

def Ports.available (p : Ports) (env : Engine.RelationEnv) (l : LanguageDef.Source) (T : Theory) :=
  (∀ u ∈ p.queries, Available l env u) ∧ (∀ ab ∈ p.equalities, Accepts T ab)

def Ports.nil : Ports := ⟨[],[]⟩

theorem Ports.empty : Ports.nil.available env l T := by simp [Ports.nil,Ports.available]

/-- Every port is used. This object retains the actual events, including
the answer seen at each individual occurrence of a query. -/
structure Trace (l : LanguageDef.Source) (focus : Control CallConversion.RequestAt Response Empty)
    (value : Response) (p : Ports) where
  events : List (EventAt (generated p.equalities) (RelationReads.extend .empty p.queries) l)
  run : Evaluation (calls (generated p.equalities)
    (image (RelationReads.extend .empty p.queries) l)) focus value events
  records : reads events = p.queries
  pairs : changes events = p.equalities

theorem trace_iff {focus value} :
    (∃ h, Evaluation (calls T (image env l)) focus value h) ↔
      ∃ p, Nonempty (Trace l focus value p) ∧ p.available env l T := by
  constructor
  · rintro ⟨events,run⟩
    obtain ⟨other,localRun,q,e⟩ := replay (U := generated (changes events))
      (dst := RelationReads.extend .empty (reads events)) run
      (fun p m => Relation.EqvGen.rel _ _ m)
      (fun _ m => (RelationReads.extend_iff _ _).mpr (.inr m))
    exact ⟨⟨reads events,changes events⟩,⟨⟨other,localRun,q,e⟩⟩,(used run).2,(used run).1⟩
  · rintro ⟨p,⟨t⟩,q,e⟩
    obtain ⟨events,run,_⟩ := replay t.run (U := T) (dst := env)
      (by rw [t.pairs]; exact e) (by rw [t.records]; exact q)
    exact ⟨events,run⟩

abbrev Root (l : LanguageDef.Source) (s : Pattern) (w : Witness) (t : Pattern) (p : Ports) :=
  Trace l (.call (.inl s)) (answer (w,t)) p

theorem root_iff {s w t} :
    StepValid env l s w t (.equational T) ↔
      ∃ p, Nonempty (Root l s w t p) ∧ p.available env l T :=
  RelationReads.executes_iff.symm.trans trace_iff

abbrev BodyTrace (l : LanguageDef.Source) (tests : List Test) (initial final : Bindings) (p : Ports) :=
  Trace l (.run (CallConversion.nested
    (CallFirings.visit perform tests initial fun _ result => .yield (.inr result)))) (.inr final) p

theorem finish_iff {tests initial final} :
    ConditionalExecution.finish T (image env l) tests initial final ↔
      ∃ p, Nonempty (BodyTrace l tests initial final p) ∧ p.available env l T :=
  (body_iff _ _).trans trace_iff

inductive Firing (l : LanguageDef.Source) (depth : Nat) (s t : Pattern) :
    Reading → Ports → Type where
  | plain {domain : EquationFirings.Domain} {code : ToTransform.Code} {p initial final}
      (source : domain.accepts depth s = true) (target : domain.accepts depth t = true)
      (hit : initial ∈ ScopedPatterns.run code.left s)
      (body : BodyTrace l code.tests initial final p)
      (out : ScopedPatterns.emit code.right final = some t) :
      Firing l depth s t (.rule domain code) p
  | direct {mode spec left right tests captured}
      (source : s.isWellScopedAt depth = true) (target : t.isWellScopedAt depth = true)
      (hit : captured ∈ EquationPatterns.collect mode depth [] left s)
      (empty : List.isEmpty tests = true)
      (out : EquationPatterns.instantiate right depth captured = some t) :
      Firing l depth s t (.scoped mode spec left tests right) .nil
  | «scoped» {mode spec left right tests captured final actual p}
      (source : s.isWellScopedAt depth = true) (target : t.isWellScopedAt depth = true)
      (hit : captured ∈ EquationPatterns.collect mode depth [] left s)
      (conditions : List.isEmpty tests = false)
      (body : BodyTrace l tests (EquationClosure.arguments mode captured) final p)
      (merge : EquationClosure.reconcile mode spec depth captured final = some actual)
      (out : EquationPatterns.instantiate right depth actual = some t) :
      Firing l depth s t (.scoped mode spec left tests right) p

theorem fires_iff {d s t reading} :
    ConditionalExecution.fires T (image env l) d s t reading ↔
      ∃ p, Nonempty (Firing l d s t reading p) ∧ p.available env l T := by
  constructor
  · intro step
    cases reading with
    | disabled => contradiction
    | rule =>
      obtain ⟨hs,ht,initial,hit,final,done,out⟩ := step
      obtain ⟨p,⟨body⟩,valid⟩ := finish_iff.mp done
      exact ⟨p,⟨.plain hs ht hit body out⟩,valid⟩
    | «scoped» =>
      obtain ⟨hs,ht,captured,hit,actual,enabled,out⟩ := step
      split at enabled
      next h =>
        subst actual
        exact ⟨.nil,⟨.direct hs ht hit h out⟩,Ports.empty⟩
      next h =>
        obtain ⟨final,done,merged⟩ := enabled
        obtain ⟨p,⟨body⟩,valid⟩ := finish_iff.mp done
        exact ⟨p,⟨.scoped hs ht hit (Bool.eq_false_iff.mpr h) body merged out⟩,valid⟩
  · rintro ⟨p,⟨fire⟩,valid⟩
    cases fire with
    | plain hs ht hit body out => exact ⟨hs,ht,_,hit,_,finish_iff.mpr ⟨_,⟨body⟩,valid⟩,out⟩
    | direct hs ht hit empty out =>
      exact ⟨hs,ht,_,hit,_,by rw [ite_eq_left empty],out⟩
    | «scoped» hs ht hit conditions body merged out =>
      exact ⟨hs,ht,_,hit,_,by
        rw [ite_eq_right (Bool.eq_false_iff.mp conditions)]
        exact ⟨_,finish_iff.mpr ⟨_,⟨body⟩,valid⟩,merged⟩,out⟩

open DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)

/-- An edge identifies the original equation occurrence even when the
two orientations or several evaluated instances have the same endpoints. -/
inductive Edge (l : LanguageDef.Source) : Pattern → Pattern → Ports → Type where
  | structureLaw (c : OneHoleContext) {s t} (law : DerivedInstance l s t) :
      Edge l (c.fill s) (c.fill t) .nil
  | declared (c : OneHoleContext) (i : Fin l.equations.length)
      (side : Orientation) (depth : Nat) {s t p}
      (body : Firing l depth s t (EquationFirings.orient (l.equations.get i) side .schematic) p) :
      Edge l (c.fill s) (c.fill t) p

theorem edge_iff {a b} :
    EquationClosure.Edge .schematic env l T a b ↔
      ∃ p, Nonempty (Edge l a b p) ∧ p.available env l T := by
  constructor
  · intro step
    cases step with
    | apply c arg =>
      rcases arg with h | ⟨e,member,side,d,applied⟩
      · exact ⟨.nil,⟨.structureLaw c h⟩,Ports.empty⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
      have done := (ConditionalExecution.fires_iff T env l .schematic _ side d _ _).mpr applied
      obtain ⟨p,⟨body⟩,available⟩ := fires_iff.mp done
      exact ⟨p,⟨.declared c i side d body⟩,available⟩
  · rintro ⟨p,⟨edge⟩,available⟩
    cases edge with
    | structureLaw c law => exact .apply c (.inl law)
    | declared c i side d body =>
      exact .apply c (.inr ⟨_,List.get_mem _ i,side,d,
        (ConditionalExecution.fires_iff T env l .schematic _ side d _ _).mp
          (fires_iff.mpr ⟨_,⟨body⟩,available⟩)⟩)

end Mettapedia.GSLT.Compilation.Correctness.ConversionReads
