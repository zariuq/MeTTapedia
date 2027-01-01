module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseReceipts
public import Mettapedia.GSLT.Compilation.Correctness.DirectCallSearch
import Mettapedia.GSLT.Compilation.Correctness.ScopedBinderSteps
import Mettapedia.OSLF.MeTTaIL.DeclaredMatching
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # Exact reference menus with finite private guards

The reference executor can read base facts alongside a child-step program.
An input captured at a constructor's child has smaller height, even after
the earlier premises have extended the binding. A base query uses no
recursive work. This gives a complete finite menu for the combined machine,
without imposing termination on the succession of machine states.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep
open EvaluationPremiseMachine (Request requests? request_fields table)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open private captured_below positive from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

def readable (r : RewriteRule) :=
  (r.bindings.isNone && (requests? r).isSome) || r.premises.all isBase

/-- Constructor rows call on captured children. The other rows may
ask any nonrecursive guards, including at a declared binding site. -/
def admitted (l : LanguageDef.Source) := l.rewrites.all readable

open Correctness Correctness.PresentedCalls
open ScopedPremiseCorrespondence hiding replies
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn
open private covers_match from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
open private canonical from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation

def height (s : Pattern) := sourceHeight s.eraseBinderMetadata

private def available (s : Pattern) (b : Bindings) (q : Request) :=
  ∃ x, b.lookup q.input = some x ∧ height x < height s

/-- A repeated input may have two different binder spellings.
Project only for the decrease proof, keeping the actual captured value. -/
private theorem children {r : RewriteRule} {qs : List Request} {s : Pattern} {b : Bindings}
    (desc : EvaluationPremiseMachine.descending r qs)
    (hit : b ∈ Inputs.schematic.matchLeft r s) : ∀ q ∈ qs, available s b q := by
  obtain ⟨a,selected,same⟩ := BinderProjection.matchAt (r' := r) (s' := s.eraseBinderMetadata)
    rfl s.eraseBinderMetadata_idempotent.symm hit
  have data := desc
  simp only [EvaluationPremiseMachine.descending,Bool.and_eq_true] at data
  obtain ⟨⟨⟨_,fo⟩,left⟩,supplied⟩ := data
  rw [MatchedOccurrences.identical (.inr left) (.inl s.eraseBinderMetadata_hasCanonicalBinderMetadata)] at selected
  have lt := captured_below desc selected (fun _ _ h => h)
  rw [matchRule_eq_matchPattern left] at selected
  intro q hq
  have name := List.contains_iff_mem.mp (List.all_eq_true.mp supplied q hq)
  obtain ⟨v,hv⟩ := covers_match (GeneralFirstOrderProjection.checkFirstOrder_sound fo) selected q.input name
  have projected : (a.lookup q.input).map Pattern.eraseBinderMetadata =
      (b.lookup q.input).map Pattern.eraseBinderMetadata := by rw [←BinderProjection.look,←BinderProjection.look,same]
  obtain ⟨x,found,agree⟩ := BinderProjection.liftSome projected (ScopedInputs.lookup_iff.mpr hv)
  refine ⟨x,found,?_⟩
  have clean := LinearCongruence.canonical_match left s.eraseBinderMetadata_hasCanonicalBinderMetadata
    ((matchRule_eq_matchPattern left _).symm ▸ selected)
  have short := lt q hq
  rw [applyBindings,hv] at short
  unfold height
  rw [←agree, Pattern.eraseBinderMetadata_eq_self_of_canonical (clean _ (List.mem_of_find?_eq_some hv))]
  exact short

variable {size : Nat}

/-- All external relation replies and every freshness outcome may
continue the program. Neither creates a recursive step demand. -/
private theorem base (ask : Replies) (f : Frame)
    (ps : List Premise) (b : Bindings) (valid : ps.all isBase = true)
    (finish : List Witness → Bindings → Continuation)
    (end_ : ∀ ws bs, asked unchanged ask (finish ws bs) = []) :
    asked unchanged ask (RequestInputs.readPorts .schematic f ps b finish) = [] := by
  induction ps generalizing f b finish with
  | nil => exact end_ [] b
  | cons p ps ih =>
    obtain ⟨one,later⟩ := Bool.and_eq_true_iff.mp valid
    rw [RequestInputs.readPorts]
    cases p <;> try contradiction
    · simp only [RequestInputs.readPort,readCall,inspect,asked,requests,List.nil_append,List.flatMap_eq_nil_iff]
      intro resp _
      cases resp
      · rfl
      · exact ih _ _ later _ (fun ws bs => end_ _ bs)
    · simp only [RequestInputs.readPort,readCall,asked,requests,List.nil_append,List.flatMap_eq_nil_iff]
      intro resp _
      cases resp with
      | inr => rfl
      | inl a =>
        cases a with
        | reduced => rfl
        | related => exact ih _ _ later _ (fun ws bs => end_ _ bs)

private theorem child {s : Pattern} (image : Image size) (n : Nat) (call : Stepper)
    (sites : Pattern) (qs : List Request) (b : Bindings) (has : ∀ q ∈ qs, available s b q)
    (finish : List Witness → Bindings → Continuation)
    (end_ : ∀ ws bs, asked unchanged (replies image unchanged [] n call) (finish ws bs) = []) :
    ∀ d ∈ asked unchanged (replies image unchanged [] n call)
      (RequestInputs.readPorts .schematic ⟨sites,none,0⟩ (qs.map Request.premise) b finish),
      ∃ x, d = some x ∧ height x < height s := by
  induction qs generalizing b finish with
  | nil => rw [List.map_nil,RequestInputs.readPorts,end_]; simp
  | cons q qs ih =>
    obtain ⟨x,found,smaller⟩ := has q List.mem_cons_self
    have missing : Inputs.missing b (.fvar q.input) = [] := by
      simp [Inputs.missing,Pattern.freeFvarNames,found]
    have moved := instantiate_source sites b (premise := q.premise) rfl rfl
    rw [applyBindings,ScopedInputs.lookup_iff.mp found] at moved
    intro d mem
    simp only [List.map_cons,RequestInputs.readPorts,Request.premise,RequestInputs.readPort,
      RequestInputs.ask,stepEndpoints,RequestInputs.choose,inspect,missing,asked,requests,
      replies,proposals,List.isEmpty_nil,↓reduceIte,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.nil_append,RequestInputs.send,Inputs.send,
      Inputs.level,Option.any_none,Bool.false_eq_true] at mem moved
    rw [moved] at mem
    rw [asked,requests] at mem
    rcases List.mem_append.mp mem with here | after_
    · exact ⟨x,List.mem_singleton.mp here,smaller⟩
    obtain ⟨resp,_,reached⟩ := List.mem_flatMap.mp after_
    cases resp with
    | inr => cases reached
    | inl reply =>
      cases reply with
      | related => cases reached
      | reduced result =>
        simp only [onReply,inspect,asked,requests,List.nil_append,ScopedPatterns.ReturnPattern.mode_ready,
          ScopedPatterns.reply_mode] at reached
        obtain ⟨supply,_,next⟩ := List.mem_flatMap.mp reached
        cases supply with
        | inl => cases next
        | inr matched =>
          cases merged : Inputs.schematic.combine b matched with
          | none => simp [merged,asked] at next
          | some mid =>
            simp only [merged] at next
            exact ih mid (fun p m => by
              obtain ⟨v,hv,bound⟩ := has p (List.mem_cons_of_mem _ m)
              exact ⟨v,by rw [DeclaredInstantiation.lookup_of_mergeBindingsWith_eq_some merged,hv]; rfl,bound⟩)
              _ (fun ws bs => end_ _ bs) d next

theorem enough_height {l : LanguageDef.Source} (ok : admitted l = true) (env : Engine.RelationEnv)
    (n : Nat) (s : Pattern) (fits : height s ≤ n) :
    PresentedCalls.enough (code env l) unchanged [] n s = true := by
  refine enough_of_descent _ _ _ height (fun x => positive _) ?_ n s fits
  intro t k call d mem
  obtain ⟨a,initial,demand⟩ := List.mem_flatMap.mp mem
  obtain ⟨index,r,b,at_,hit,rfl⟩ := (started env l).mp initial
  unfold RequestInputs.enter at demand
  have finish (ws : List Witness) (bs : Bindings) :
      asked unchanged (replies (code env l) unchanged [] k call)
        (match ruleReduct? r bs .schematic with
         | none => .refuse
         | some u => .yield (answer (.rule index b ws,u))) = [] := by
    split <;> rfl
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r (List.mem_of_getElem? at_)) with recs | guards
  · obtain ⟨plain,found⟩ := Bool.and_eq_true_iff.mp recs
    obtain ⟨qs,req⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨ps,empty | desc⟩ := request_fields req
    · rw [←ps,empty,List.map_nil,RequestInputs.readPorts] at demand
      erw [finish] at demand
      cases demand
    · have ordinary := Option.isNone_iff_eq_none.mp plain
      rw [←ps,Inputs.start,Address.start,ordinary] at demand
      exact child (code env l) k call _ qs b (children desc hit) _ finish d demand
  · erw [base _ _ _ _ guards _ finish] at demand
    cases demand

def menu (env : Engine.RelationEnv) (l : LanguageDef.Source) (s : Pattern) :=
  explore (code env l) unchanged [] (height s) s

theorem menu_iff {l : LanguageDef.Source} (ok : admitted l = true) (env : Engine.RelationEnv) (s t : Pattern) (w : Witness) :
    (w,t) ∈ menu env l s ↔ StepValid env l s w t :=
  exact_at (enough_height ok env _ s le_rfl)

theorem successor_iff {l : LanguageDef.Source} (ok : admitted l = true) (env : Engine.RelationEnv) (s t : Pattern) :
    t ∈ (menu env l s).map Prod.snd ↔ Step env l s t := by
  constructor
  · intro member
    obtain ⟨⟨w,v⟩,inside,rfl⟩ := List.mem_map.mp member
    exact ⟨w,(menu_iff ok env s v w).mp inside⟩
  · rintro ⟨w,step⟩
    exact List.mem_map.mpr ⟨(w,t),(menu_iff ok env s t w).mpr step,rfl⟩

def accepts (h : Physical.Header) (t : Pattern) : Bool :=
  match t with
  | .apply label xs => label == h.label && xs.length == h.arity
  | _ => false

private theorem accepts_iff (h : Physical.Header) (t : Pattern) : accepts h t = true ↔ h.accepts t := by
  cases t <;> simp [accepts,Physical.Header.accepts]

def serves (l : LanguageDef.Source) (links : List Physical.Header) (rel : String) (t : Pattern) :=
  links.any fun h => (rel == Wire.relationName h.sort && accepts h t) &&
    ConstructorEquality.objectAt (ConstructorEquality.Wire.signature l) h.sort t

theorem serves_iff {l : LanguageDef.Source} {links : List Physical.Header} {rel : String} {t : Pattern} :
    serves l links rel t = true ↔
      ∃ h ∈ links, rel = Wire.relationName h.sort ∧ h.accepts t ∧
        ConstructorEquality.Object (ConstructorEquality.Wire.signature l) h.sort t := by
  simp only [serves,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,accepts_iff,ConstructorEquality.objectAt_iff]
  tauto

/-- An independent executable interpretation of the generated guards. The
raw guest evaluator calculates the answer without consulting the native
store. An unrelated or ill-sorted request grants no tuple. -/
def provider (l : LanguageDef.Source) (links : List Physical.Header) : Engine.RelationEnv :=
  ⟨fun rel args => match args with
    | [t] => if serves l links rel t && (EvaluationPremiseMachine.run (table l) t).isEmpty then [[t]] else []
    | _ => []⟩

private theorem empty_iff {l : LanguageDef.Source} (p : Program l) (t : Pattern)
    (clean : t.hasCanonicalBinderMetadata) :
    (EvaluationPremiseMachine.run (table l) t).isEmpty = true ↔ ¬ ∃ v, Step .empty l t v := by
  simp only [←p.reading .empty clean,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,Fixed.Step]
  constructor
  · intro no hex
    obtain ⟨v,w,proof⟩ := hex
    exact no _ ((EvaluationPremiseMachine.run_iff l .empty p.admitted t v w).mpr proof)
  · intro no item mem
    exact no ⟨item.2,item.1,(EvaluationPremiseMachine.run_iff l .empty p.admitted t item.2 item.1).mp mem⟩

theorem provider_exact {l : LanguageDef.Source} (p : Program l) (links : List Physical.Header) (rel : String) (t : Pattern)
    (licensed : serves l links rel t = true) :
    [t] ∈ (provider l links).tuples rel [t] ↔ ¬∃ v, Step .empty l t v := by
  obtain ⟨_,_,_,_,typed⟩ := serves_iff.mp licensed
  simp [provider,licensed,← empty_iff p t (canonical (Installation.typed_ground typed))]

theorem service_implements_provider {p mode packet} (s : Installation.Installed p mode packet)
    (a : Nat → Pattern → Prop) (allowed : ∀ n t, a n t → ∃ h ∈ s.service.links, h.accepts t)
    {t rel n} (licensed : serves p.presentation s.service.links rel t = true)
    (asked : Wire.execute s.service.physical a n (.ask t)) :
    Wire.execute s.service.physical a (n + 3 * sourceHeight t + 2) (.miss t) ↔
      [t] ∈ (provider p.presentation s.service.links).tuples rel [t] := by
  obtain ⟨h,_,_,_,typed⟩ := serves_iff.mp licensed
  rw [provider_exact s.service.program _ _ _ licensed]
  exact s.service.miss_exact a allowed n .empty t (sort := h.sort) typed asked

theorem service_provider_sound {p mode packet} (s : Installation.Installed p mode packet)
    (a : Nat → Pattern → Prop) (allowed : ∀ n t, a n t → ∃ h ∈ s.service.links, h.accepts t)
    {t rel n} (licensed : serves p.presentation s.service.links rel t = true)
    (miss : Wire.execute s.service.physical a n (.miss t)) :
    [t] ∈ (provider p.presentation s.service.links).tuples rel [t] :=
  (provider_exact s.service.program _ _ _ licensed).mpr (s.service.no_premature_miss a allowed n .empty t miss)

/-- The graph observer may use a complete finite reference menu at each
physical state. The whole graph can still be infinite. -/
def successors (p : EvaluationLocalWords.Program) (packet : Wire.Packet) (links : List Physical.Header) (s : Pattern) :=
  ((menu (provider p.presentation links) (Installation.combined p.presentation packet) s).map Prod.snd).toFinset

theorem successors_exact {p mode packet} (s : Installation.Installed p mode packet)
    (good : admitted (Installation.combined p.presentation packet) = true) (start next : Pattern) :
    next ∈ successors p packet s.service.links start ↔
      Step (provider p.presentation s.service.links) (Installation.combined p.presentation packet) start next := by
  simp only [successors,List.mem_toFinset,successor_iff good]


namespace Examples

private def wrap (p : Pattern) : Pattern := .apply "Open" [p]
private def pair (p q : Pattern) : Pattern := .apply "Pair" [p,q]
private def fn (n : String) : Pattern := .lambda (some n) (.bvar 0)
private def project : RewriteRule :=
  ⟨"Project",[],[],wrap (.fvar "x"),.fvar "x",none⟩
private def askBoth : RewriteRule :=
  ⟨"Agree",[],[.congruence (.fvar "x") (.fvar "y")],
    pair (.fvar "x") (.fvar "x"),.fvar "y",none⟩
private def sample := LanguageDef.Source.ofRows "Agreement" [] [] [] [project,askBoth]
private def subject (p : Pattern) := pair (wrap (fn "left")) (wrap p)

/-- The child receives the first capture, including its display name.
Literal comparison of the two written abstractions would lose the step. -/
private theorem alpha :
    admitted sample = true ∧
    (menu .empty sample (subject (fn "right"))).map Prod.snd = [fn "left"] ∧
    stepsAt .empty sample (height (subject (fn "right"))) (subject (fn "right")) = [] ∧
    menu .empty sample (subject (.lambda (some "right") (.fvar "free"))) = [] := by
  decide +kernel

/-- An unknown input can still be searched. It does not justify a
bound by structural descent on the matched term. -/
private theorem missing :
    admitted {sample with rewrites :=
      [{askBoth with premises := [.congruence (.fvar "z") (.fvar "y")]}]} = false := by
  decide +kernel

#print axioms alpha

end Examples

#print axioms menu_iff
#print axioms provider_exact

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
