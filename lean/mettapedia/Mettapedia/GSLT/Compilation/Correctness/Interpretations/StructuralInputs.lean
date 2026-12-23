module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ScopedPremises

/-!
# Structural premises are recalculated at each substitution

Neither an equation nor a conversion of the displayed arguments can
supply an inequality or an absence test. In particular a previously
different formal variable does not justify a test after it has been
replaced by the forbidden term.

For a map that renames the constants injectively, keeps nominal labels
and introduces no new nominal occurrences, the test can be transferred
to its new context. The more general criterion is local to the
expressions actually compared.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (Bodies expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Goal Query Branch Tasks Sequent observe structural separated)
open Motion.Guard (instanceAt)

namespace IndCompiler.Contextual.Program

variable {P : Program}

theorem no_structural_grant {x : P.Claim} (negative : structural x.val.goal)
    {use : P.Use} (granted : P.grants x use) : False := by
  rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · have source := P.central granted
    obtain ⟨_,ends⟩ := Bool.and_eq_true_iff.mp granted
    dsimp only at ends
    split at ends
    · obtain rfl := of_decide_eq_true ends
      obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
      rcases k with k | k
      · obtain ⟨_,_,_,_,_,_,child⟩ := P.at_position source
        cases g <;> contradiction
      · obtain ⟨_,_,child⟩ := Option.bind_eq_some_iff.mp source
        cases g <;> contradiction
    · obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
      cases g <;> contradiction
  · obtain ⟨_,_,_,seen,_⟩ := (P.conversion_iff .modulo x law).mp granted
    have := FamilyReading.Receiving.positive_observed (q := x) (by rw [seen]; nofun)
    simp [FamilyReading.Receiving.positive,negative] at this
  · obtain ⟨s,_,served⟩ := (P.provider_iff .modulo x i j ps).mp granted
    obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
    cases g <;> first | contradiction | simp [Service.supports,Service.picks] at served
  · have display := display_iff.mp granted
    obtain ⟨⟨n,Γ,hs,g⟩,_⟩ := r
    obtain ⟨x,ok⟩ := x
    obtain ⟨u,_,_,rfl,_,written,_⟩ := Motion.Display.agrees_sound P.root display
    cases u <;> first | contradiction | (cases g <;> simp [Motion.fields] at written)
  · obtain ⟨_,_,child⟩ := (P.congruence_iff .modulo x r i).mp granted
    obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
    cases g <;> contradiction

theorem structural_advance {D : Query P.root → Prop} {z : Query P.root}
    (go : Motion.Advance P.root D z) (negative : structural z.goal) : separated z := by
  have ordinary : observe z = .ordinary := by
    obtain ⟨n,Γ,hs,g⟩ := z
    cases g <;> first | rfl | contradiction
  rw [Motion.Advance,ordinary] at go
  cases go with
  | source inst =>
    obtain ⟨i,_,_,_,σ,rfl,_⟩ := inst
    change structural ((P.root.atIndex i).conclusion.atSub σ) = true at negative
    rw [Motion.structural_subst,P.root.not_structural] at negative
    contradiction
  | structural _ h _ => exact h
  | _ => contradiction

theorem structural_test {q : P.Claim} (test : structural q.val.goal) :
    P.closed q ↔ separated q.val := by
  refine ⟨fun done => ?_,closed_of_separated⟩
  exact closed_induction (M := fun p => structural p.val.goal → separated p.val)
    (fun p go h => structural_advance (P := P) go h)
    (fun _ _ granted _ h => (no_structural_grant h granted).elim) done test

end IndCompiler.Contextual.Program

namespace FamilyReading.Receiving

variable {n m : Nat} {A B : Program} {a : ActionOf A B}

/-- Both requests retain the same calling substitution. The test is
on the instantiated guard operands, after their local applications. -/
theorem Transfers.guard {g : Goal A.root.judgments m} (test : structural g)
    (commute : ∀ {n} (σ : Assignment m n),
      a.val.goal (instanceAt σ g) = instanceAt (a.val.arguments σ) (a.val.goal g))
    (preserve : ∀ {n} (σ : Assignment m n) (Γ : Context n) hs,
      separated ⟨_,Γ,hs,instanceAt σ g⟩ →
      separated (a.val.sequent ⟨_,Γ,hs,instanceAt σ g⟩)) :
    Transfers a (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)) := by
  intro n σ Γ hs given
  have both : Valid A.root.entry (Sequent.mk n Γ hs (instanceAt σ g)).requirements ∧
      Valid A.root.entry (Sequent.mk n Γ hs (g.atSub σ)).requirements := by
    cases g <;> first | contradiction | exact List.forall_mem_append.mp given.2.1
  let q := Sequent.mk n Γ hs (instanceAt σ g)
  have visible : structural q.goal := by
    cases g <;> first | rfl | contradiction
  obtain ⟨ok,proved,_⟩ := given.2.2 q List.mem_cons_self
  have distinct := preserve σ Γ hs ((Program.structural_test visible).mp proved)
  have formed := a.property.sequent both.1
  have extra := a.property.sequent both.2
  simp only [OpenAction.sequent,commute,a.val.goal_subst] at distinct formed extra
  refine ⟨rfl,?_,?_⟩
  · cases g <;> first | contradiction | exact List.forall_mem_append.mpr ⟨formed,extra⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨formed,Program.closed_of_separated distinct⟩

namespace Renaming

variable {b : Bodies Tower.Head} {ρ : DeclName → DeclName}

/-- The map of parameters under an abstraction is forced by weakening. -/
theorem operand (body : ∀ c, b c = .const (ρ c)) (σ : Assignment m n) (t : Term m) :
    expand b (Motion.Guard.operand σ t) =
      Motion.Guard.operand (fun i => expand b (σ i)) (expand b t) := by
  induction t generalizing n with
  | const c => simp [Motion.Guard.operand,expand,body,liftClosed,rename,subst]
  | app f x left right =>
    have use (u v : Term n) :
        expand b (Motion.Guard.consume u v) =
          Motion.Guard.consume (expand b u) (expand b v) := by
      cases u <;> simp [expand,Motion.Guard.consume,body,liftClosed,rename]
    rw [Motion.Guard.operand,use,left,right,expand,Motion.Guard.operand]
  | lam t ih =>
    rw [Motion.Guard.operand,expand,ih,ConstantExpansion.expand_liftSub,expand,
      Motion.Guard.operand]
  | _ => simp only [Motion.Guard.operand,ConstantExpansion.expand_subst,expand]

theorem sameTerms (body : ∀ c, b c = .const (ρ c)) (t : Term n) :
    expand b t = Tm.mapConst ρ t := by
  induction t <;> simp_all [Tm.mapConst,expand,liftClosed,rename]

theorem instance_image (body : ∀ c, a.val.symbols c = .const (ρ c))
    (σ : Assignment m n) (g : Goal A.root.judgments m) :
    a.val.goal (instanceAt σ g) = instanceAt (a.val.arguments σ) (a.val.goal g) := by
  cases g <;> simp only [instanceAt,OpenAction.goal,OpenAction.endpoint,
    Motion.Endpoint.atSub,Goal.atSub,OpenAction.atSub,ConstantExpansion.expand_subst,
    operand body] <;> rfl

theorem words (body : ∀ c, b c = .const (ρ c))
    (names : ∀ c, Motion.headWords (ρ c) = Motion.headWords c) (t : Term n) :
    Motion.words (expand b t) = Motion.words t := by
  induction t <;> simp_all [expand,Motion.words,liftClosed,rename]

theorem separated_image (body : ∀ c, a.val.symbols c = .const (ρ c))
    (injective : Function.Injective ρ)
    (nominals : ∀ s, (Motion.nominalName? s).isSome →
      ρ (.str .anonymous s) = .str .anonymous s)
    (names : ∀ c, Motion.headWords (ρ c) = Motion.headWords c)
    (q : Query A.root) (ok : separated q) : separated (a.val.sequent q) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | apart t x y =>
    change decide (expand a.val.symbols x ≠ expand a.val.symbols y) = true
    rw [decide_eq_true_iff]
    rw [Motion.separated_iff] at ok
    rw [sameTerms body,sameTerms body]
    exact fun eq => ok (mapConst_injective injective eq)
  | absent left right =>
    obtain ⟨_,v⟩ := left
    cases v with
    | var i =>
      change Motion.absent i right.value = true at ok
      change Motion.absent i (expand a.val.symbols right.value) = true
      unfold Motion.absent at ok ⊢
      rw [decide_eq_true_iff] at ok ⊢
      rw [← ConstantExpansion.expand_rename,← ConstantExpansion.expand_rename,ok]
    | const c =>
      cases c with
      | str baseName s =>
        cases baseName with
        | anonymous =>
          obtain ⟨x,seen,free⟩ := (Option.any_eq_true _ _).mp ok
          have same := nominals s (Option.isSome_iff_exists.mpr ⟨_,seen⟩)
          simp only [OpenAction.sequent,OpenAction.goal,OpenAction.endpoint,expand,body,same,
            liftClosed,rename,separated,words body names,seen,Option.any_some]
          exact free
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

end Renaming

theorem Transfers.renamedTest (a : ActionOf A B) {ρ : DeclName → DeclName}
    (body : ∀ c, a.val.symbols c = .const (ρ c)) (injective : Function.Injective ρ)
    (nominals : ∀ s, (Motion.nominalName? s).isSome → ρ (.str .anonymous s) = .str .anonymous s)
    (names : ∀ c, Motion.headWords (ρ c) = Motion.headWords c)
    {g : Goal A.root.judgments m} (test : structural g) :
    Transfers a (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)) :=
  Transfers.guard test (fun σ => Renaming.instance_image body σ g)
    (fun _ _ _ => Renaming.separated_image body injective nominals names _)

#print axioms Program.structural_test
#print axioms Transfers.guard
#print axioms Transfers.renamedTest

end FamilyReading.Receiving
end Mettapedia.GSLT.Compilation.Correctness
