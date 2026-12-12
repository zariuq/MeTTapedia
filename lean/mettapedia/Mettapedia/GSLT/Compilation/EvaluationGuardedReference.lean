module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseReceipts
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

def readable (r : RewriteRule) := (requests? r).isSome || r.premises.all isBase

/-- All recursive inputs are captured below the current root. The other
rows may ask base queries and make no recursive calls. -/
def admitted (l : LanguageDef) := l.rewrites.all readable

private theorem base_enough (env : Engine.RelationEnv) (l : LanguageDef) (f : Pattern → EvaluationPremiseMachine.Answers)
    (test : Pattern → Bool) (sites : Pattern) (ps : List Premise) (b : Bindings) (base : ps.all isBase = true) :
    premisesEnoughUsing env l f test sites b ps = true := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,tail⟩ := Bool.and_eq_true_iff.mp base
    have once : premiseEnoughUsing test sites b p = true := by
      cases p <;> simp_all [premiseEnoughUsing,isBase]
    simp only [premisesEnoughUsing,once,Bool.true_and,List.all_eq_true]
    intro entry _
    exact ih entry.2 tail

private theorem child_enough (env : Engine.RelationEnv) (l : LanguageDef) (f : Pattern → EvaluationPremiseMachine.Answers)
    (test : Pattern → Bool) (sites : Pattern) (qs : List Request) (initial b : Bindings) (ext : BindingsExtends initial b)
    (calls : ∀ b' : Bindings, BindingsExtends initial b' → ∀ q ∈ qs, test (applyBindings b' (.fvar q.input)) = true) :
    premisesEnoughUsing env l f test sites b (qs.map Request.premise) = true := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih =>
    have input : applyBindingsMoved? sites b (stepDepth sites (.congruence (.fvar q.input) q.target)) (.fvar q.input) =
        some (applyBindings b (.fvar q.input)) :=
      instantiate_source sites b (premise := .congruence (.fvar q.input) q.target) rfl rfl
    simp only [List.map_cons,premisesEnoughUsing,Request.premise,premiseEnoughUsing,isBase,Bool.false_eq_true,
      ↓reduceIte,stepEndpoints,input,Option.all_some,calls b ext q List.mem_cons_self,Bool.true_and,List.all_eq_true]
    intro entry read
    simp only [premiseAtUsing,isBase,Bool.false_eq_true,↓reduceIte,stepEndpoints,input,Option.toList_some,
      List.flatMap_singleton,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff] at read
    obtain ⟨child,_,matched,_,after_,merged,same⟩ := read
    have ok : mergeBindings b matched = some entry.2 := congrArg Prod.snd same ▸ merged
    exact ih entry.2 (fun x v old => mergeBindings_subsumed_left ok (ext x v old))
      (fun z hz child mem => calls z hz child (List.mem_cons_of_mem _ mem))

theorem enough_height {l : LanguageDef} (ok : admitted l = true) (env : Engine.RelationEnv)
    (n : Nat) (s : Pattern) (fits : sourceHeight s ≤ n) : enough env l n s = true := by
  induction n generalizing s with
  | zero => have := positive s; omega
  | succ n ih =>
    simp only [enough,List.all_eq_true]
    intro row member bs matched
    have read := List.all_eq_true.mp ok row member
    rcases Bool.or_eq_true_iff.mp read with requests | base
    · obtain ⟨qs,found⟩ := Option.isSome_iff_exists.mp requests
      obtain ⟨premises,none_ | desc⟩ := request_fields found
      · simp [← premises,none_,premisesEnoughUsing]
      · rw [← premises]
        exact child_enough env l _ _ _ qs bs bs (fun _ _ h => h)
          (fun b ext q mq => ih _ (by have small := captured_below desc matched ext q mq; omega))
    · exact base_enough env l _ _ _ _ bs base

def menu (env : Engine.RelationEnv) (l : LanguageDef) (s : Pattern) :=
  stepsAt env l (sourceHeight s) s

theorem menu_iff {l : LanguageDef} (ok : admitted l = true) (env : Engine.RelationEnv) (s t : Pattern) (w : Witness) :
    (w,t) ∈ menu env l s ↔ StepValid env l s w t :=
  ⟨stepValid_of_mem_stepsAt env l,mem_stepsAt_of_enough (enough_height ok env _ s le_rfl)⟩

theorem successor_iff {l : LanguageDef} (ok : admitted l = true) (env : Engine.RelationEnv) (s t : Pattern) :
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

def serves (l : LanguageDef) (links : List Physical.Header) (rel : String) (t : Pattern) :=
  links.any fun h => (rel == Wire.relationName h.sort && accepts h t) &&
    ConstructorEquality.objectAt (ConstructorEquality.Wire.signature l) h.sort t

theorem serves_iff {l : LanguageDef} {links : List Physical.Header} {rel : String} {t : Pattern} :
    serves l links rel t = true ↔
      ∃ h ∈ links, rel = Wire.relationName h.sort ∧ h.accepts t ∧
        ConstructorEquality.Object (ConstructorEquality.Wire.signature l) h.sort t := by
  simp only [serves,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,accepts_iff,ConstructorEquality.objectAt_iff]
  tauto

/-- An independent executable interpretation of the generated guards. The
raw guest evaluator calculates the answer without consulting the native
store. An unrelated or ill-sorted request grants no tuple. -/
def provider (l : LanguageDef) (links : List Physical.Header) : Engine.RelationEnv :=
  ⟨fun rel args => match args with
    | [t] => if serves l links rel t && (EvaluationPremiseMachine.run (table l) t).isEmpty then [[t]] else []
    | _ => []⟩

private theorem empty_iff {l : LanguageDef} (p : Program l) (t : Pattern) :
    (EvaluationPremiseMachine.run (table l) t).isEmpty = true ↔ ¬ ∃ v, Step .empty l t v := by
  simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,Step]
  constructor
  · intro no hex
    obtain ⟨v,w,proof⟩ := hex
    exact no _ ((EvaluationPremiseMachine.run_iff l .empty p.admitted t v w).mpr proof)
  · intro no item mem
    exact no ⟨item.2,item.1,(EvaluationPremiseMachine.run_iff l .empty p.admitted t item.2 item.1).mp mem⟩

theorem provider_exact {l : LanguageDef} (p : Program l) (links : List Physical.Header) (rel : String) (t : Pattern)
    (licensed : serves l links rel t = true) :
    [t] ∈ (provider l links).tuples rel [t] ↔ ¬∃ v, Step .empty l t v := by
  simp [provider,licensed,← empty_iff p t]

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

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
