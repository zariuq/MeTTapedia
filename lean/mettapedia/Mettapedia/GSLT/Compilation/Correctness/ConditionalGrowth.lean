module

public import Mettapedia.GSLT.Compilation.Correctness.EffectivePaths

/-!
# Transporting conditional computations through language extensions

An extension can add constructors, laws, rules and provider tuples. It
can also reorder the existing rewrite declarations. The proof uses
their supplied occurrence map throughout, including inside the guards
of a law and the local bodies of a quantified premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalGrowth

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted EquationSemantics
open EquationClosure (Below Theory equality level Instance)
open FilteredExecution (Stage)
open IndexedOperational

structure Extension (s t : Stage) where
  terms : s.language.terms ⊆ t.language.terms
  laws : s.language.equations ⊆ t.language.equations
  index : Nat → Nat
  lookup : ∀ i r, s.language.rewrites[i]? = some r → t.language.rewrites[index i]? = some r
  facts : ∀ name args, s.provider.tuples name args ⊆ t.provider.tuples name args
  policy : t.reading = .presentation → s.reading = .presentation

variable {s t : Stage} (f : Extension s t)

namespace Extension

include f

theorem sorted {x k} (h : SortedAt s.language x k) : SortedAt t.language x k := by
  obtain ⟨free,bound,typed⟩ := h
  exact ⟨free,bound,HasType.of_terms_subset f.terms typed⟩

theorem algebra {r k a} (h : AlgebraRule s.language r k a) :
    AlgebraRule t.language r k a := by
  refine ⟨f.terms h.authored,h.declared,h.selfSorted,?_⟩
  intro u e
  obtain ⟨unit,m,good⟩ := h.unitAuthored u e
  exact ⟨unit,f.terms m,good⟩

theorem structural {x y} (h : DerivedInstance s.language x y) :
    DerivedInstance t.language x y := by
  cases h with
  | bagPerm m typed perm => exact .bagPerm (f.terms m) (typed.of_terms_subset f.terms) perm
  | setPerm m typed perm => exact .setPerm (f.terms m) (typed.of_terms_subset f.terms) perm
  | setDedup m typed => exact .setDedup (f.terms m) (typed.of_terms_subset f.terms)
  | flatten rule flat typed => exact .flatten (f.algebra rule) flat (f.sorted typed)
  | singleton rule flat typed => exact .singleton (f.algebra rule) flat (f.sorted typed)
  | unitElim rule unit typed => exact .unitElim (f.algebra rule) unit (f.sorted typed)
  | emptyUnit rule unit typed => exact .emptyUnit (f.algebra rule) unit (f.sorted typed)

mutual
def carry : Witness → Witness
  | .base bs => .base bs
  | .premiseStep w x bs out => .premiseStep (carry w) x bs out
  | .rule i bs ws => .rule (f.index i) bs (carryList ws)
  | .forAll ws => .forAll (carryList ws)

def carryList : List Witness → List Witness
  | [] => []
  | w :: ws => carry w :: carryList ws
end

variable {T U : Theory} (le : Below T U)

include le in
theorem query {bs name args out scope} (seen : PresentedQuery T s.provider s.language bs name args out scope) :
    PresentedQuery U t.provider t.language bs name args out scope := by
  obtain ⟨xs,given,ys,same,more,found,merged⟩ := seen
  exact ⟨xs, Guard.provided_mono f.facts bs name args given,
    ys, (EquationClosure.tuple same).weaken le, more,found,merged⟩

mutual
theorem step (more : Below T U) {a b} (w : Witness)
    (ok : Inputs.StepValid .schematic s.provider s.language a w b (.equational T)) :
    Inputs.StepValid .schematic t.provider t.language a (f.carry w) b (.equational U) := by
  cases ok with
  | equationalRule present seen check write =>
    exact .equationalRule (f.lookup _ _ present) seen (ports more _ check) write
termination_by sizeOf w

theorem port (more : Below T U) {sites initial final p} (w : Witness)
    (ok : Inputs.PremiseValid .schematic s.provider s.language sites initial p w final (.equational T)) :
    Inputs.PremiseValid .schematic t.provider t.language sites initial p (f.carry w) final (.equational U) := by
  cases ok with
  | equationalFreshness fresh => exact .equationalFreshness fresh
  | equationalQuery q => exact .equationalQuery (f.query more q)
  | equationalStep ends moved before inner after matched merged =>
    obtain ⟨shown,same,found⟩ := matched
    exact .equationalStep ends moved (more _ _ before) (step more _ inner) (more _ _ after)
      ⟨shown,more _ _ same,found⟩ merged
  | equationalForAll captured checks => exact .equationalForAll captured (members more _ checks)
termination_by sizeOf w

theorem ports (more : Below T U) {sites initial final ps} (ws : List Witness)
    (ok : Inputs.PremisesValid .schematic s.provider s.language sites initial ps ws final (.equational T)) :
    Inputs.PremisesValid .schematic t.provider t.language sites initial ps (f.carryList ws) final (.equational U) := by
  cases ok with
  | equationalNil => exact .equationalNil _
  | equationalCons head tail => exact .equationalCons (port more _ head) (ports more _ tail)
termination_by sizeOf ws

theorem members (more : Below T U) {sites bs x p xs} (ws : List Witness)
    (ok : Inputs.ForAllValid .schematic s.provider s.language sites bs x p xs ws (.equational T)) :
    Inputs.ForAllValid .schematic t.provider t.language sites bs x p xs (f.carryList ws) (.equational U) := by
  cases ok with
  | equationalNil => exact .equationalNil
  | equationalCons head tail => exact .equationalCons (port more _ head) (members more _ tail)
termination_by sizeOf ws
end

end Extension

namespace Extension

include f

theorem law {T U : Theory} (le : Below T U) {e dir depth a b}
    (ok : Instance .schematic s.provider s.language T e dir depth a b) :
    Instance .schematic t.provider t.language U e dir depth a b := by
  unfold Instance at ok ⊢
  dsimp only at ok ⊢
  split at ok
  next raw =>
    rw [ite_eq_left raw]
    obtain ⟨read,initial,hit,ws,final,valid,out⟩ := ok
    exact ⟨read,initial,hit,_,final,f.ports le ws valid,out⟩
  next nonraw =>
    rw [ite_eq_right nonraw]
    split at ok
    next computed =>
      rw [ite_eq_left computed]
      obtain ⟨src,dst,initial,hit,ws,final,valid,out⟩ := ok
      exact ⟨src,dst,initial,hit,_,final,f.ports le ws valid,out⟩
    rename_i independent
    rw [ite_eq_right independent]
    obtain ⟨spec,decl,allowed,src,dst,captured,hit,actual,guard,out⟩ := ok
    refine ⟨spec,decl,allowed,src,dst,captured,hit,actual,?_,out⟩
    split at guard
    next empty => rw [ite_eq_left empty]; exact guard
    next nonempty =>
      rw [ite_eq_right nonempty]
      obtain ⟨ws,final,valid,write⟩ := guard
      exact ⟨_,final,f.ports le ws valid,write⟩

theorem preserved (n : Nat) :
    Below (level .schematic s.provider s.language n) (level .schematic t.provider t.language n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro x y
    apply Relation.EqvGen.mono
    intro a b edge
    cases edge with
    | apply c arg =>
      rcases arg with h | ⟨e,m,dir,d,p⟩
      · exact .apply c (.inl (f.structural h))
      · exact .apply c (.inr ⟨e,f.laws m,dir,d,f.law ih p⟩)

theorem conversion :
    Below (equality .schematic s.provider s.language) (equality .schematic t.provider t.language) := by
  rintro a b ⟨n,h⟩
  exact ⟨n,f.preserved n a b h⟩

theorem rewrite {x y w}
    (ok : Inputs.StepValid .schematic s.provider s.language x w y
      (ScopedContexts.policy s.provider s.language s.reading)) :
    Inputs.StepValid .schematic t.provider t.language x (f.carry w) y
      (ScopedContexts.policy t.provider t.language t.reading) := by
  cases mode : t.reading with
  | presentation =>
    rw [f.policy mode] at ok
    have old := stepValid_equational_of_presentation (level .schematic s.provider s.language 0) w ok
    exact stepValid_presentation_of_equational
      (theory := level .schematic t.provider t.language 0) (fun _ _ => Iff.rfl) _ (f.step (f.preserved 0) w old)
  | equational =>
    apply f.step f.conversion
    cases sourceMode : s.reading
    · rw [sourceMode] at ok
      exact stepValid_equational_of_presentation _ w ok
    · rw [sourceMode] at ok
      exact ok

end Extension

abbrev theoryAt (s : Stage) := s.source

theorem Extension.proper (f : Extension s t) {x y : Pattern} (step : (theoryAt s).Step x y) :
    (theoryAt t).Step x y := by
  obtain ⟨a,b,left,⟨w,ok⟩,right⟩ := step
  exact ⟨a,b,f.conversion _ _ left,⟨_,f.rewrite ok⟩,f.conversion _ _ right⟩

def Extension.translation (f : Extension s t) : PathTranslation (theoryAt s) (theoryAt t) where
  mapTerm x := x
  mapEquiv h := f.conversion _ _ h
  mapStep h := GSLT.closure_step_of_step (f.proper h)

open _root_.CategoryTheory IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Control.FilteredEvaluationSearch (Probe)

variable {J : Type} [SmallCategory J] (stages : J → Stage)
  (extendsAt : ∀ {i j : J}, (i ⟶ j) → Extension (stages i) (stages j))

/-- The arrows on terms are identities, even when the proof of a rule
changes position. The two functor laws follow without asking the author
to prove coherence of a second presentation of the language. -/
def diagram : J ⥤ PathTheory where
  obj i := ⟨theoryAt (stages i)⟩
  map f := (extendsAt f).translation
  map_id _ := PathTranslation.ext rfl
  map_comp _ _ := PathTranslation.ext rfl

abbrev system := diagram stages extendsAt ⋙ PathTheory.closure

variable [IsFilteredOrEmpty J] (hints : J → List Pattern)

def findPath {i j : J} {probes : Nat → List (Probe i j)} (cover : EffectivePaths.Common probes)
    (x y : Pattern) :
    OpenTypingSearch.Test ((theory (system stages extendsAt)).MultiStep
      (inject (system stages extendsAt) i x) (inject (system stages extendsAt) j y)) := by
  letI : ∀ k, DecidableEq ((system stages extendsAt).obj k).theory.Term :=
    fun _ => inferInstanceAs (DecidableEq Pattern)
  exact EffectivePaths.between (system stages extendsAt)
    (fun k => EffectivePaths.ordinary (stages k) (hints k)) cover x y

def observe {i : J} {visits : Nat → List (EffectivePaths.Visit i)} (cover : EffectivePaths.Covers visits)
    (p : EquationPredicate (theory (system stages extendsAt)))
    (test : ∀ k (y : Pattern), OpenTypingSearch.Test (p.val (inject (system stages extendsAt) k y)))
    (x : Pattern) :
    OpenTypingSearch.Test ((semanticReach (theory (system stages extendsAt)) p).val
      (inject (system stages extendsAt) i x)) :=
  EffectivePaths.observe (system stages extendsAt)
    (fun k => EffectivePaths.ordinary (stages k) (hints k)) cover p test x

#print axioms Extension.preserved
#print axioms Extension.proper
#print axioms findPath
#print axioms observe

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)

def toP : Equation :=
  ⟨"ToP",[],[.congruence (atom "Q") (atom "End")], atom "P",atom "Base",none⟩
def toQ : Equation :=
  ⟨"ToQ",[],[.congruence (atom "P") (atom "End")], atom "Q",atom "Base",none⟩
def finish : RewriteRule := ⟨"Finish",[],[],atom "Base",atom "End",none⟩
def seed : RewriteRule := ⟨"Seed",[],[],atom "P",atom "End",none⟩
def use : RewriteRule :=
  ⟨"Use",[],[.congruence (atom "P") (atom "End")],atom "Start",atom "End",none⟩

abbrev emptyEnv := Engine.RelationEnv.empty
def initial := LanguageDef.Source.ofRows "Mutual" [] [] [toP,toQ] [finish,use]
def extended := LanguageDef.Source.ofRows "WithSeed" [] [] [toP,toQ] [seed,finish,use]
def before : Stage := ⟨initial,emptyEnv,.equational⟩
def after : Stage := ⟨extended,emptyEnv,.equational⟩

/-- Insert at the beginning, so that both old addresses must change. -/
def insertFirst : Extension before after where
  terms := List.Subset.refl _
  laws := List.Subset.refl _
  index := Nat.succ
  lookup _ _ h := h
  facts _ _ := List.Subset.refl _
  policy h := nomatch h

theorem stuck {p : Pattern} (which : p = atom "P" ∨ p = atom "Q") (t : Pattern) :
    ¬ StepWith .presentation emptyEnv initial p t := by
  rintro ⟨w, h⟩
  cases h with
  | @rule _ _ _ r _ _ _ found matched _ _ =>
    have inside : r = finish ∨ r = use := by
      simpa [initial, LanguageDef.Source.ofRows] using List.mem_of_getElem? found
    have none : Inputs.schematic.matchLeft r p = [] := by
      rcases inside with rfl | rfl <;> rcases which with rfl | rfl <;> decide +kernel
    rw [none] at matched
    cases matched

theorem no_guard {p : Pattern} (which : p = atom "P" ∨ p = atom "Q")
    {sites initialBindings ws final} :
    ¬ Inputs.PremisesValid .schematic emptyEnv initial sites initialBindings [.congruence p (atom "End")] ws final := by
  intro h
  cases h with
  | cons first _ =>
    cases first with
    | base bad _ => contradiction
    | step ends read step _ _ =>
      cases Option.some.inj ends
      have unchanged : ∀ bs d result, Inputs.schematic.request? sites bs d p result = some p := by
        intro bs d result
        rcases sites with ⟨_,_ | _⟩ <;> rcases which with rfl | rfl <;> rfl
      have same := Option.some.inj ((unchanged initialBindings _ _).symm.trans read)
      cases same
      exact stuck which _ ⟨_,step⟩

theorem no_instance {T : Theory} (identical : ∀ x y, T.r x y ↔ x = y)
    {e dir depth a b} (given : e ∈ initial.equations) :
    ¬ Instance .schematic emptyEnv initial T e dir depth a b := by
  have possible : e = toP ∨ e = toQ := by
    simpa [initial,LanguageDef.Source.ofRows] using given
  intro r
  have raw : Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw e = true := by
    rcases possible with rfl | rfl <;> decide +kernel
  rw [Instance] at r
  rw [ite_eq_left raw] at r
  obtain ⟨_,bs,_,ws,final,h,_⟩ := r
  have literal := premisesValid_presentation_of_equational identical ws h
  rw [EquationFirings.same_premises] at literal
  rcases possible with rfl | rfl
  · exact no_guard (.inr rfl) literal
  · exact no_guard (.inl rfl) literal

/-- A mutually self-justifying cycle supplies neither equation.
The proof rules out every finite depth. -/
theorem no_seed (x y : Pattern) : (equality .schematic emptyEnv initial).r x y → x = y := by
  apply EquationClosure.least .schematic emptyEnv initial (T := level .schematic emptyEnv initial 0)
  intro a b eq
  change Relation.EqvGen _ a b at eq
  change a = b
  induction eq with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk
  | rel _ _ e =>
    cases e with
    | apply c arg =>
      rcases arg with h | ⟨_,inside,_,_,proof⟩
      · cases h with
        | bagPerm m _ _ | setPerm m _ _ | setDedup m _ => cases m
        | flatten r _ _ | singleton r _ _ | unitElim r _ _ | emptyUnit r _ _ => cases r.authored
      · exact False.elim (no_instance (T := level .schematic emptyEnv initial 0) (fun _ _ => Iff.rfl) inside proof)

theorem q_first : (level .schematic emptyEnv extended 1).r (atom "Q") (atom "Base") := by
  refine .rel _ _ (.apply .hole (s := atom "Q") (t := atom "Base")
    (.inr ⟨toQ,by decide +kernel,.forward,0,?_⟩))
  rw [Instance]
  simp only [show Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw toQ = true by decide +kernel, ite_true]
  refine ⟨by decide +kernel,[],by decide +kernel,
    [.premiseStep (.rule 0 [] []) (atom "End") [] []],[],
    .equationalCons ?_ (.equationalNil _),by decide +kernel⟩
  exact .equationalStep (source := atom "P") (target := atom "End") (redex := atom "P")
    (contractum := atom "End") rfl (by decide +kernel) rfl
    (.equationalRule (rule := seed) (final := []) (by decide +kernel) (by decide +kernel)
      (.equationalNil _) (by decide +kernel)) rfl ⟨_,rfl,by decide +kernel⟩ (by decide +kernel)

theorem p_second : (level .schematic emptyEnv extended 2).r (atom "P") (atom "Base") := by
  refine .rel _ _ (.apply .hole (s := atom "P") (t := atom "Base")
    (.inr ⟨toP,by decide +kernel,.forward,0,?_⟩))
  rw [Instance]
  simp only [show Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw toP = true by decide +kernel, ite_true]
  refine ⟨by decide +kernel,[],by decide +kernel,
    [.premiseStep (.rule 1 [] []) (atom "End") [] []],[],
    .equationalCons ?_ (.equationalNil _),by decide +kernel⟩
  exact .equationalStep (source := atom "Q") (target := atom "End") (contractum := atom "End")
    rfl (by decide +kernel) q_first
    (.equationalRule (rule := finish) (final := []) (by decide +kernel) (by decide +kernel)
      (.equationalNil _) (by decide +kernel)) (.refl _) ⟨_,.refl _,by decide +kernel⟩ (by decide +kernel)

theorem discovery :
    (∀ n, atom "Base" ∉ ConditionalSearch.representatives [] emptyEnv initial n (atom "P")) ∧
    ∃ k, ∀ n ≥ k, atom "Base" ∈ ConditionalSearch.representatives [] emptyEnv extended n (atom "P") := by
  constructor
  · intro n h
    exact (by decide +kernel : atom "P" ≠ atom "Base")
      (no_seed _ _ ((ConditionalSearch.representatives_exact [] emptyEnv initial _).sound n _ h))
  · exact (ConditionalSearch.representatives_exact [] emptyEnv extended _).complete _ ⟨2,p_second⟩

theorem moved :
    Inputs.StepValid .schematic emptyEnv extended (atom "Base") (.rule 1 [] []) (atom "End")
      (.equational (equality .schematic emptyEnv extended)) ∧
    ¬ Inputs.StepValid .schematic emptyEnv extended (atom "Base") (.rule 0 [] []) (atom "End")
      (.equational (equality .schematic emptyEnv extended)) := by
  constructor
  · exact insertFirst.rewrite (x := atom "Base") (y := atom "End") (w := .rule 0 [] [])
      (.equationalRule (rule := finish) (final := []) (by decide +kernel) (by decide +kernel)
        (.equationalNil _) (by decide +kernel))
  · intro bad
    cases bad with
    | equationalRule present seen _ _ =>
      have h := Option.some.inj ((show extended.rewrites[0]? = some seed by decide +kernel).symm.trans present)
      subst_vars
      exact (by decide +kernel : [] ∉ Inputs.schematic.matchLeft seed (atom "Base")) seen

#print axioms no_seed
#print axioms discovery
#print axioms moved

end Examples

end Mettapedia.GSLT.Compilation.Correctness.ConditionalGrowth
