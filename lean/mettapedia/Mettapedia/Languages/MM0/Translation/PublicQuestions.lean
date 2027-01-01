module

public import Mettapedia.Languages.MM0.Translation.FirstOrderUniversality
public import Mettapedia.GSLT.Core.PolicyFamilySufficiency
public import Mettapedia.GSLT.Core.EnumerablePaths
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach
public import Mettapedia.GSLT.Compilation.Hosting.Limits.MayGrade
public import Mettapedia.GSLT.Compilation.FilteredProbeTables
public import Mettapedia.GSLT.LanguageDef.NonEffectiveKernelBoundary

/-!
# Certifying public questions in MM0

A proof asserts a fact about a particular public input. Two conditions
are necessary for an effective readout to serve a family of questions.
All states identified by it must give the same answer to every question,
and the positive answers must be recursively enumerable uniformly in the
question and state. Together they suffice, using one fixed MM0 theory.

The universal encoding describes the computation recognizing a claim.
The terms of the object language may have arbitrary binding structure.
An interpretation of that structure directly by MM0 binders is a
separate problem. There is no bound here on the size of the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Translation.PublicQuestions

open Mettapedia.GSLT (GSLT)
open Mettapedia.GSLT.Core (PolicyFamily)
open Mettapedia.Computability (Coded EnumerableOnCodes CodeComputable₂)
open Mettapedia.GSLT.LanguageDef
open Nat.Partrec (Code)
open Kernel FirstOrderUniversality

/-- A proof of a specified public claim in the fixed universal theory. -/
def Proves (program : Code) (input : ℕ) : Prop :=
  ∃ proof, ProofWitness.check presentation.theory.termSignature
    presentation.theory.definitionSignature presentation.theory.theoremSignature
    [] [] proof (haltsTerm program input) = true

/-- Dovetail all possible preimages and all finite computations on them.
No algorithm for choosing a representative of a fibre is needed. -/
theorem image_re {A : Type} [Primcodable A] {p : A → Prop} (hp : REPred p)
    {f : A → ℕ} (hf : Computable f) : REPred fun n => ∃ a, p a ∧ f a = n := by
  have mapped : Partrec fun a => (Part.assert (p a) fun _ => Part.some ()).map (fun _ => f a) :=
    Partrec.map hp (hf.comp Computable.fst).to₂
  unfold Partrec at mapped
  obtain ⟨c,eval⟩ := Code.exists_code.mp mapped
  have graph (m n : ℕ) :
      n ∈ c.eval m ↔ ∃ a, Encodable.decode (α := A) m = some a ∧ p a ∧ f a = n := by
    rw [eval]
    cases hd : Encodable.decode (α := A) m with
    | none => simp [hd]
    | some a =>
      by_cases yes : p a
      · simp [hd, yes, eq_comm]
      · simp [hd, yes]
  let test (n t : ℕ) := decide (c.evaln t.unpair.1 t.unpair.2 = some n)
  have effective : Computable₂ test :=
    (Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
      (Primrec.option_some.comp Primrec.fst)).decide.to_comp.to₂
  have search : Partrec fun n => Nat.rfind fun t => Part.some (test n t) :=
    Partrec.rfind effective.partrec₂
  refine search.dom_re.of_eq fun n => Nat.rfind_dom.trans ?_
  simp only [test, Part.mem_some_iff, Part.some_dom, implies_true, and_true, eq_comm (a := true), decide_eq_true_eq]
  constructor
  · rintro ⟨t,found⟩
    obtain ⟨a,_,yes,e⟩ := (graph t.unpair.2 n).mp (Code.evaln_sound (Option.mem_def.mpr found))
    exact ⟨a,yes,e⟩
  · rintro ⟨a,yes,rfl⟩
    obtain ⟨k,run⟩ := Code.evaln_complete.mp
      ((graph (Encodable.encode a) (f a)).mpr ⟨a,Encodable.encodek a,yes,rfl⟩)
    exact ⟨Nat.pair k (Encodable.encode a), by rw [Nat.unpair_pair]; exact Option.mem_def.mp run⟩

section Questions

variable {State Query View : Type} [Primcodable State] [Primcodable Query] [Primcodable View]
  (asks : Query → State → Prop) (view : State → View)

def questions : PolicyFamily State where
  Policy := Query
  Result _ := Prop
  decide := asks

/-- Only the question and the public view are available to the verifier. -/
def Certifiable : Prop :=
  ∃ program : Code, ∀ q s, asks q s ↔ Proves program (Encodable.encode (q,view s))

private theorem publish_computable (effective : Computable view) :
    Computable fun qs : Query × State => Encodable.encode (qs.1,view qs.2) :=
  Computable.encode.comp (Computable.fst.pair (effective.comp Computable.snd))

/-- The extension to unreachable views rejects every such view. Existence
of witnesses is uniform in the question, including when there are infinitely
many questions. -/
theorem certifiable_iff (effective : Computable view) :
    Certifiable asks view ↔
      (questions asks).SupportsReadout view ∧ REPred (fun p : Query × State => asks p.1 p.2) := by
  constructor
  · rintro ⟨c,h⟩
    have lifted : REPred fun p : Query × State => Proves c (Encodable.encode (p.1,view p.2)) :=
      Partrec.comp (mm0_halts_re c) (publish_computable view effective)
    exact ⟨⟨⟨fun (q : Query) v => Proves c (Encodable.encode (q,v)),fun q s => propext (h q s).symm⟩⟩,
      lifted.of_eq (fun p => (h p.1 p.2).symm)⟩
  · rintro ⟨⟨run⟩,enum⟩
    obtain ⟨c,exactAt⟩ := mm0_every_re_represented (image_re enum (publish_computable view effective))
    refine ⟨c,fun q s => Iff.trans ?_ (exactAt _)⟩
    constructor
    · exact fun h => ⟨(q,s),h,rfl⟩
    · rintro ⟨⟨q',s'⟩,yes,same⟩
      obtain ⟨rfl,e⟩ := Prod.mk.inj (Encodable.encode_injective same)
      have agrees : asks q' s' = asks q' s :=
        (run.agrees q' s').symm.trans ((congrArg (run.run q') e).trans (run.agrees q' s))
      exact agrees.mp yes

/-- Restricting observations to a computably selected family of questions
cannot destroy certifiability. -/
theorem reindex {Other : Type} [Primcodable Other] (effective : Computable view)
    (ok : Certifiable asks view) {pick : Other → Query} (h : Computable pick) :
    Certifiable (fun q => asks (pick q)) view := by
  obtain ⟨⟨runner⟩,e⟩ := (certifiable_iff asks view effective).mp ok
  exact (certifiable_iff _ view effective).mpr ⟨⟨runner.reindex pick⟩,
    Partrec.comp e ((h.comp Computable.fst).pair Computable.snd)⟩

/-- Positive and negative certificates together characterize decision on
the original inputs, provided the view retains the answers. -/
theorem both_iff (effective : Computable view) :
    Certifiable asks view ∧ Certifiable (fun q s => ¬ asks q s) view ↔
    (questions asks).SupportsReadout view ∧ ComputablePred (fun p : Query × State => asks p.1 p.2) := by
  rw [certifiable_iff _ _ effective, certifiable_iff _ _ effective,
    ComputablePred.computable_iff_re_compl_re']
  constructor
  · exact fun ⟨⟨s,a⟩,_,b⟩ => ⟨s,a,b⟩
  · rintro ⟨⟨r⟩,a,b⟩
    exact ⟨⟨⟨r⟩,a⟩,⟨⟨fun q v => ¬ r.run q v,fun q s => congrArg Not (r.agrees q s)⟩⟩,b⟩

end Questions

/-- A fixed verifier can check the public assertion that an arbitrary
effective finite-witness checker accepts *some* witness. This also covers
partial checkers that diverge on some supplied inputs. -/
theorem of_checker (checker : Code) :
    ∃ c : Code, ∀ n, (∃ w, EffectiveKernelSearch.Accepted checker n w) ↔ Proves c n :=
  mm0_every_re_represented (EffectiveKernelSearch.provability_re checker)

section Relations

variable {A B : Type} [Coded A] [Coded B] (R : A → B → Prop)

/-- This form needs agreement only on actual codes. No inverse to a
coding of scoped terms or states is assumed. -/
theorem enumerable_iff :
    EnumerableOnCodes R ↔ ∃ c : Code, ∀ x y, R x y ↔
      Proves c (Nat.pair (Computability.code x) (Computability.code y)) := by
  constructor
  · rintro ⟨r,enum,agrees⟩
    obtain ⟨c,h⟩ := mm0_every_re_represented
      (show REPred (fun n => r (Nat.unpair n)) from Partrec.comp enum Computable.unpair)
    refine ⟨c,fun x y => (agrees x y).symm.trans ?_⟩
    simpa only [Nat.unpair_pair, Proves] using h (Nat.pair (Computability.code x) (Computability.code y))
  · rintro ⟨c,h⟩
    exact ⟨fun p => Proves c (Nat.pair p.1 p.2),
      Partrec.comp (mm0_halts_re c) Primrec₂.natPair.to_comp,fun x y => (h x y).symm⟩

end Relations

theorem steps_iff (G : GSLT.{0}) [Coded G.Term] :
    GSLT.ComputabilityClasses.EnumerableSteps G ↔ ∃ c : Code, ∀ x y, G.Step x y ↔
      Proves c (Nat.pair (Computability.code x) (Computability.code y)) :=
  enumerable_iff G.Step

open Mettapedia.OSLF.MeTTaIL

/-- The reference-step theorem applies to each fixed language, including
higher-order patterns, whenever its external relation tuples are computable.
It concerns the fixed-input reference step, before quotienting by equations. -/
theorem reference_steps (env : Engine.RelationEnv) (effective : CodeComputable₂ env.tuples)
    (language : Syntax.LanguageDef.Source) :
    ∃ c : Code, ∀ x y, ReferenceStep.Fixed.Step env language x y ↔
      Proves c (Nat.pair (PatternCode.patternCode x) (PatternCode.patternCode y)) :=
  (steps_iff (GSLT.EnumerableSteps.referenceTheory env language)).mp
    (GSLT.EnumerableSteps.referenceSteps_enumerable env effective language)

/-- Certify a *particular* explanation of a reference step. The encoding
includes the premise witnesses and the bindings at each use. -/
theorem reference_witnesses (env : Engine.RelationEnv) (effective : CodeComputable₂ env.tuples)
    (language : Syntax.LanguageDef.Source) :
    ∃ c : Code, ∀ x w y, ReferenceStep.Fixed.StepValid env language x w y ↔
      Proves c (Computability.code (x,w,y)) := by
  obtain ⟨c,h⟩ := (enumerable_iff _).mp
    (GSLT.EnumerableSteps.witnessed_steps_enumerable env effective language)
  exact ⟨c,fun x w y => h x (w,y)⟩

theorem reference_paths (env : Engine.RelationEnv) (effective : CodeComputable₂ env.tuples)
    (language : Syntax.LanguageDef.Source) :
    ∃ c : Code, ∀ x y, Relation.ReflTransGen (ReferenceStep.Fixed.Step env language) x y ↔
      Proves c (Computability.code (x,y)) :=
  (enumerable_iff _).mp (GSLT.EnumerableSteps.reference_paths_enumerable env effective language)

section Compiled

open Mettapedia.GSLT.Compilation Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Syntax (TypeExpr Pattern)

/-- Both one move and any finite number of moves of the emitted directional
program have exact MM0 questions. The checking theory is fixed, the two
codes depend on the language and environment, and neither depends on fuel.
A conclusive negative answer excludes all positive proofs at this endpoint. -/
theorem directional {entry : ModuleProgram.Entry} {ty : TypeExpr} {out : ModuleProgram.Output ty}
    (emitted : DeclaredRewriteRules.compileAt? entry ty = some out)
    (env : Engine.RelationEnv) (effective : CodeComputable₂ env.tuples) :
    ∃ step path : Code, ∀ (bound : List TypeExpr) (free : FreeTypeContext) (s t : Pattern),
      OpenPatternWellSorted entry.language.eraseBinderMetadata free bound ty s →
      ((∃ budget, out.askMove env bound s t budget = .yes) ↔
        Proves step (Computability.code (s,t))) ∧
      (∀ budget, out.askMove env bound s t budget = .no →
        ¬ Proves step (Computability.code (s,t))) ∧
      ((∃ depth fuel, out.reach env bound s t fuel depth = .yes) ↔
        Proves path (Computability.code (s,t))) ∧
      (∀ fuel depth, out.reach env bound s t fuel depth = .no →
        ¬ Proves path (Computability.code (s,t))) := by
  obtain ⟨step,one⟩ := reference_steps env effective entry.language.eraseBinderMetadata
  obtain ⟨path,many⟩ := reference_paths env effective entry.language.eraseBinderMetadata
  refine ⟨step,path,?_⟩
  intro b f s t typed
  have move := DeclaredRewriteRules.eventual_move_iff (t := t) emitted env b typed
  have run := DeclaredRewriteRules.reach_exact (t := t) emitted env b typed
  exact ⟨move.trans (one s t),
    fun _ no pf => DeclaredRewriteRules.move_no_sound emitted env b typed no ((one s t).mpr pf),
    run.1.trans (many s t),fun i j no pf => run.2 i j no ((many s t).mpr pf)⟩

/-- The selected evaluator may use either backend. For an equation-free
source the same public path question works for both, at every legal scope.
The claim is endpoint reachability; the identity of a particular run is
outside this observation. -/
theorem evaluator (out : DerivedEvaluator.Output)
    (env : Engine.RelationEnv) (effective : CodeComputable₂ env.tuples) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) :
    ∃ path : Code, ∀ (b : List TypeExpr),
      (out.installed.backend = .uniform → b ∈ collectionFreeContexts FreeTypeContext.empty) →
      ∀ s t : ObjectTerm out.entry.language.eraseBinderMetadata b (.base out.code.sort),
      ((∃ depth fuel, out.target.reach env b s.val t.val fuel depth = .yes) ↔
        Proves path (Computability.code (s.val,t.val))) ∧
      (∀ fuel depth, out.target.reach env b s.val t.val fuel depth = .no →
        ¬ Proves path (Computability.code (s.val,t.val))) := by
  obtain ⟨path,h⟩ := reference_paths env effective out.entry.language.eraseBinderMetadata
  refine ⟨path,?_⟩
  intro b legal s t
  obtain ⟨yes,no⟩ := DerivedEvaluator.equationFree_reach_exact out env provider free b legal s t
  exact ⟨yes.trans (h s.val t.val),fun i j bad pf => no i j bad ((h s.val t.val).mpr pf)⟩

end Compiled

section Boundary

open Mettapedia.GSLT.Compilation
open Hosting.Limits PartialRecursive RewritingUniversality

/-- This is an actual question put to the generated module. -/
def reportsHalt (out : ModuleProgram.Output judgmentSort) (c : Code) (n : ℕ) : Prop :=
  ∃ fuel, out.askMove Engine.RelationEnv.empty [] (haltsP (codePattern c) (num n)) trueP fuel = .yes

/-- A single finite, accepted module separates two observations. Every
successful move has an MM0 proof using the original code and input.
No effective checker on finite certificates, even one allowed to diverge,
is both sound and complete for absence of these moves. -/
theorem compiled_boundary :
    ∃ out : ModuleProgram.Output judgmentSort,
      ModuleProgram.compileAt [] judgmentModule judgmentSort [] = .ok out ∧
      (∀ c n, reportsHalt out c n ↔ Proves c n) ∧
      ∀ checker : Code, ¬ (∀ c, (∃ w, EffectiveKernelSearch.Accepted checker
        (Encodable.encode c) w) ↔ ¬ reportsHalt out c 0) := by
  obtain ⟨out,compiled,cores,terms,free⟩ := judgment_compiled
  have move (d : Code) (n : ℕ) : reportsHalt out d n ↔ (d.eval n).Dom := by
    let s : SortedRewriting.ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort :=
      ⟨haltsP (codePattern d) (num n), halts_wellSorted terms d n⟩
    let t : SortedRewriting.ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort :=
      ⟨trueP,true_wellSorted terms⟩
    exact (ModuleProgram.askMove_exact compiled _ empty_sortedRows
      (Uniform.EquationRules.Controls.empty_dataRows _) [] closed_legal s t).1.trans
      ((Hosting.SourceSemantics.objectMove_iff_step compiled free _ empty_sortedRows
        closed_legal s t).trans (judgment_step_iff cores d n))
  refine ⟨out,compiled,fun c n => (move c n).trans (mm0_checks_halts_iff c n).symm,?_⟩
  intro checker all
  exact NonEffectiveKernelBoundary.no_effective_complete_nonhalting checker
    (fun c => (all c).trans (not_congr (move c 0)))

/-- The state can be perfectly visible and still ask an unenumerable
question. This GSLT admits a positive edge on evidence of nonhalting. -/
def oracleEdge (_ : Unit) (c : Code) : Prop :=
  GSLT.ComputabilityExamples.operationalTheory.Step (c,false) (c,true)

theorem visible_but_not_certifiable :
    (questions oracleEdge).SupportsReadout id ∧ ¬ Certifiable oracleEdge id := by
  refine ⟨⟨⟨oracleEdge, fun _ _ => rfl⟩⟩,?_⟩
  intro cert
  have all := ((certifiable_iff oracleEdge id Computable.id).mp cert).2
  have re : REPred (fun c => oracleEdge () c) :=
    Partrec.comp all ((Computable.const ()).pair Computable.id)
  refine ComputablePred.halting_problem_not_re 0 (re.of_eq ?_)
  intro c
  exact ⟨fun h => h.2.2.2,fun h => ⟨rfl,rfl,rfl,h⟩⟩

/-- The converse failure. The truth of `q = s` is decidable, but a view
that only keeps parity loses information needed by the equality question. -/
theorem parity_loses_equality :
    ¬ Certifiable (fun q s : ℕ => q = s) (fun s => s % 2) := by
  rintro ⟨c,h⟩
  exact (by decide : (0 : ℕ) ≠ 2) ((h 0 2).mpr ((h 0 0).mp rfl))

/-- The parity question itself survives exactly the same compression. -/
theorem parity_visible :
    Certifiable (fun q s : ℕ => q = s % 2) (fun s => s % 2) := by
  have h : Computable fun s : ℕ => s % 2 :=
    (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)).to_comp
  refine (certifiable_iff _ _ h).mpr ⟨⟨⟨fun q s => q = s,fun _ _ => rfl⟩⟩,?_⟩
  exact (Primrec.eq.comp Primrec.fst
    (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))).computablePred.to_re

end Boundary

section Probes

open Mettapedia.GSLT.Compilation Mettapedia.GSLT.IndexedOperational
open FilteredProbeTables OperationalColimits

/-- Each stage is a finite language that compiles to Transform. But there
is no effective construction of the stages from their indices, and no
effective, exact certificate system for the limiting reachability question. -/
theorem finite_stages_insufficient :
    (∀ width, ∃ schemas, RootRewritesOnTheStep.compile (stage nonhalting width) = .ok schemas) ∧
    ¬ ∃ c : Code, ∀ n, (theory (diagram nonhalting)).MultiStep
        (inject (diagram nonhalting) (n+1) (namedProbe n false))
        (inject (diagram nonhalting) (n+1) (namedProbe n true)) ↔ Proves c n := by
  obtain ⟨finite,bad⟩ := colimit_without_computable_observations
  refine ⟨finite,?_⟩
  rintro ⟨c,h⟩
  exact bad ((mm0_halts_re c).of_eq fun i => (h i).symm)

/-- In contrast, any enumerable family has computable finite positive
tables. The same program describes their union and the MM0 statements. -/
theorem effective_tables (p : ℕ → Prop) :
    REPred p ↔ ∃ c : Code, (∀ n, p n ↔ Proves c n) ∧
      Computable (positives c) ∧ (∀ n, p n ↔ ∃ k, n ∈ positives c k) := by
  constructor
  · intro enum
    obtain ⟨c,h⟩ := mm0_every_re_represented enum
    refine ⟨c,h,positives_computable c,fun n => (h n).trans ((mm0_checks_halts_iff c n).trans ?_)⟩
    rw [Part.dom_iff_mem]
    simp only [mem_positives_iff,Option.isSome_iff_exists,Code.evaln_complete,Option.mem_def]
    exact exists_comm
  · rintro ⟨c,h,_⟩
    exact (mm0_halts_re c).of_eq fun i => (h i).symm

end Probes
end Mettapedia.Languages.MM0.Translation.PublicQuestions
