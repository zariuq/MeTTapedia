module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ScopedPremises
public import Mettapedia.GSLT.Compilation.Correctness.ApartRenaming

/-!
# Structural premises are recalculated at each substitution

A proved equation supplies neither an inequality nor an absence. In
particular a previously different formal variable does not justify a
test after it has been replaced by the forbidden term. An absence is
tested as it stands. An inequality is tested on settled terms and then
holds of all terms that they display.

For a map that renames the constants injectively, keeps the laws of
collections and the nominal labels and introduces no new nominal
occurrences, the test can be transferred to its new context. The more
general criterion is local to the expressions actually compared.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (Bodies expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Goal Query Branch Tasks Sequent observe structural separated)
open Motion.Guard (instanceAt)
open Motion.Display (Related)

namespace IndCompiler.Contextual.Program

variable {P : Program}

private theorem shown_apart {k : Nat} {r q : Query P.root}
    (shown : Motion.Display.agrees P.root k r q) (negative : structural q.goal) :
    ∃ (n : Nat) (Γ : Context n) (hs ks : List (Call P.root.judgments n)) (a b x u y v : Term n),
      r = ⟨n,Γ,hs,.apart a x y⟩ ∧ q = ⟨n,Γ,ks,.apart b u v⟩ ∧ (∀ p, p ∈ hs ↔ p ∈ ks) ∧
        Related P.root a b ∧ Related P.root x u ∧ Related P.root y v := by
  obtain ⟨n,Γ,hs,g⟩ := r
  obtain ⟨h,ks,ps,rfl,facts,written,all⟩ := Motion.Display.agrees_sound P.root shown
  cases h with
  | apart b u v =>
    cases g <;> simp only [Motion.fields,reduceCtorEq,Option.some.injEq] at written
    subst written
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at all
    exact ⟨n,Γ,hs,ks,_,b,_,u,_,v,rfl,rfl,facts,all⟩
  | absent => cases g <;> simp [Motion.fields] at written
  | _ => cases negative

/-- Only a display concludes a structural fact from another fact. That
fact is of the same kind. -/
theorem structural_grant {x : P.Claim} (negative : structural x.val.goal)
    {use : P.Use} (granted : P.grants x use) :
    ∃ (fuel : Nat) (r : P.Claim), use = .inr (.inr (.inl fuel,r)) ∧ Shows r x ∧
      structural r.val.goal := by
  rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · exfalso
    have source := P.central granted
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
  · exfalso
    obtain ⟨_,_,_,seen,_⟩ := (P.conversion_iff .modulo x law).mp granted
    have := FamilyReading.Receiving.positive_observed (q := x) (by rw [seen]; nofun)
    simp [FamilyReading.Receiving.positive,negative] at this
  · exfalso
    obtain ⟨s,_,served⟩ := (P.provider_iff .modulo x i j ps).mp granted
    obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
    cases g <;> first | contradiction | simp [Service.supports,Service.picks] at served
  · have display := display_iff.mp granted
    refine ⟨fuel,r,rfl,⟨fuel,display⟩,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,form,_⟩ := shown_apart display negative
    rw [form]
    rfl
  · exfalso
    obtain ⟨_,_,child⟩ := (P.congruence_iff .modulo x r i).mp granted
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

private theorem shown_twice {s r x : P.Claim} (first : Shows s r) (second : Shows r x)
    (negative : structural x.val.goal) : Shows s x := by
  obtain ⟨i,first⟩ := first
  obtain ⟨j,second⟩ := second
  obtain ⟨n,Γ,hs,ks,a,b,x₁,u,y₁,v,middle,last,facts,ha,hx,hy⟩ := shown_apart second negative
  obtain ⟨n',Γ',hs',ks',a',b',x',u',y',v',start,again,facts',ha',hx',hy'⟩ :=
    shown_apart first (by rw [middle]; rfl)
  rw [middle] at again
  cases again
  obtain ⟨k,ok⟩ := Motion.Display.agrees_complete P.root (Γ := Γ) (g := .apart a' x' y')
    (h := .apart b u v) (fun p => (facts' p).trans (facts p)) rfl (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨ha'.trans ha,hx'.trans hx,hy'.trans hy⟩)
  exact ⟨k,by rw [start,last]; exact ok⟩

/-- An absence is provable if the test holds. An inequality is provable
if the test holds for terms that display its two sides. -/
theorem structural_test {q : P.Claim} (test : structural q.val.goal) :
    P.closed q ↔ separated q.val ∨ ∃ r, Shows r q ∧ separated r.val := by
  constructor
  · intro done
    refine closed_induction (M := fun p => structural p.val.goal →
      separated p.val ∨ ∃ r, Shows r p ∧ separated r.val) ?_ ?_ done test
    · exact fun p go h => .inl (structural_advance (P := P) go h)
    · intro x use granted ready h
      obtain ⟨fuel,r,rfl,shown,next⟩ := structural_grant h granted
      rcases (ready r List.mem_cons_self).2 next with now | ⟨s,before,tested⟩
      · exact .inr ⟨r,shown,now⟩
      · exact .inr ⟨s,shown_twice before shown h,tested⟩
  · rintro (now | ⟨r,shown,tested⟩)
    · exact closed_of_separated now
    · exact closed_of_shows shown (closed_of_separated tested)

/-- An absence is tested as it stands. -/
theorem absence_test {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {x t : Motion.Endpoint n} (typed : Motion.Typed P.root ⟨n,Γ,hs,.absent x t⟩) :
    P.closed ⟨⟨n,Γ,hs,.absent x t⟩,typed⟩ ↔ separated (T := P.root) ⟨n,Γ,hs,.absent x t⟩ := by
  refine (structural_test rfl).trans ⟨?_,.inl⟩
  rintro (now | ⟨r,⟨k,shown⟩,_⟩)
  · exact now
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,form,_⟩ := shown_apart shown rfl
    cases form

/-- An inequality is provable exactly if two settled terms with
different values display its sides. -/
theorem inequality_test {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {a x y : Term n} (typed : Motion.Typed P.root ⟨n,Γ,hs,.apart a x y⟩) :
    P.closed ⟨⟨n,Γ,hs,.apart a x y⟩,typed⟩ ↔
      ∃ b u v, Motion.Typed P.root ⟨n,Γ,hs,.apart b u v⟩ ∧ Related P.root b a ∧
        Related P.root u x ∧ Related P.root v y ∧ Motion.Display.differ P.root u v := by
  refine (structural_test rfl).trans ⟨?_,?_⟩
  · rintro (now | ⟨⟨r,formed⟩,⟨k,shown⟩,tested⟩)
    · exact ⟨a,x,y,typed,.same _,.same _,.same _,now⟩
    · obtain ⟨n',Γ',hs',ks,b,a',u,x',v,y',form,last,_,ha,hx,hy⟩ := shown_apart shown rfl
      cases last
      dsimp only at form
      subst form
      have own := (List.forall_mem_append.mp formed).2
      exact ⟨b,u,v,List.forall_mem_append.mpr ⟨(List.forall_mem_append.mp typed).1,own⟩,
        ha,hx,hy,tested⟩
  · rintro ⟨b,u,v,formed,ha,hx,hy,tested⟩
    obtain ⟨k,shown⟩ := Motion.Display.agrees_complete P.root (Γ := Γ) (g := .apart b u v)
      (h := .apart a x y) (fun p => Iff.rfl (a := p ∈ hs)) rfl (by
        simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
        exact ⟨ha,hx,hy⟩)
    exact .inr ⟨⟨_,formed⟩,⟨k,shown⟩,tested⟩

end IndCompiler.Contextual.Program

namespace FamilyReading.Receiving

variable {n m : Nat} {A B : Program} {a : ActionOf A B}

/-- Both requests retain the same calling substitution. The test is
on the instantiated guard operands, after their local applications. -/
theorem Transfers.guard {g : Goal A.root.judgments m} (test : structural g)
    (commute : ∀ {n} (σ : Assignment m n),
      a.val.goal (instanceAt σ g) = instanceAt (a.val.arguments σ) (a.val.goal g))
    (preserve : ∀ q : A.Claim, structural q.val.goal → A.closed q → B.closed (a.claim q)) :
    Transfers a (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)) := by
  intro n σ Γ hs given
  have both : Valid A.root.entry (Sequent.mk n Γ hs (instanceAt σ g)).requirements ∧
      Valid A.root.entry (Sequent.mk n Γ hs (g.atSub σ)).requirements := by
    cases g <;> first | contradiction | exact List.forall_mem_append.mp given.2.1
  let q := Sequent.mk n Γ hs (instanceAt σ g)
  have visible : structural q.goal := by
    cases g <;> first | rfl | contradiction
  obtain ⟨ok,proved,_⟩ := given.2.2 q List.mem_cons_self
  have kept : Motion.Established B (a.val.sequent q) := ⟨_,preserve ⟨q,ok⟩ visible proved⟩
  have formed := a.property.sequent both.1
  have extra := a.property.sequent both.2
  simp only [q,OpenAction.sequent,commute,a.val.goal_subst] at kept formed extra
  refine ⟨rfl,?_,?_⟩
  · cases g <;> first | contradiction | exact List.forall_mem_append.mpr ⟨formed,extra⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact kept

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
    (kept : Motion.Display.Relabels ρ (fun _ => True) (fun _ => False) (Motion.Display.laws A.root)
      (Motion.Display.laws B.root))
    (sizes : ∀ c, Motion.Display.needs B.root.entry (ρ c) = Motion.Display.needs A.root.entry c)
    (values : Motion.Display.hasValues B.root)
    (nominals : ∀ s, (Motion.nominalName? s).isSome →
      ρ (.str .anonymous s) = .str .anonymous s)
    (names : ∀ c, Motion.headWords (ρ c) = Motion.headWords c)
    (q : Query A.root) (ok : separated q) : separated (a.val.sequent q) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | apart t x y =>
    change Motion.Display.differ B.root (expand a.val.symbols x) (expand a.val.symbols y) = true
    rw [sameTerms body,sameTerms body]
    exact Motion.Display.differ_mapConst kept (fun c _ => sizes c) values
      (Motion.Display.within_all _)
      (Motion.Display.within_all _) (Motion.Display.placed_none _ _)
      (Motion.Display.placed_none _ _) ok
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
            liftClosed,rename,separated,Motion.separatedBy,words body names,seen,Option.any_some]
          exact free
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

end Renaming

/-- A map that renames and preserves displays preserves all provable
inequalities and absences. -/
theorem Transfers.renamedTest (a : ActionOf A B) {ρ : DeclName → DeclName}
    (body : ∀ c, a.val.symbols c = .const (ρ c))
    (kept : Motion.Display.Relabels ρ (fun _ => True) (fun _ => False) (Motion.Display.laws A.root)
      (Motion.Display.laws B.root))
    (sizes : ∀ c, Motion.Display.needs B.root.entry (ρ c) = Motion.Display.needs A.root.entry c)
    (values : Motion.Display.hasValues B.root)
    (display : ∀ x y : A.Claim, Program.Shows y x → Program.Shows (a.claim y) (a.claim x))
    (nominals : ∀ s, (Motion.nominalName? s).isSome → ρ (.str .anonymous s) = .str .anonymous s)
    (names : ∀ c, Motion.headWords (ρ c) = Motion.headWords c)
    {g : Goal A.root.judgments m} (test : structural g) :
    Transfers a (Motion.Guard.ask g) (Motion.Guard.ask (a.val.goal g)) := by
  refine Transfers.guard test (fun σ => Renaming.instance_image body σ g) fun q visible proved => ?_
  have image (r : A.Claim) (ok : separated r.val) : B.closed (a.claim r) :=
    Program.closed_of_separated
      (Renaming.separated_image body kept sizes values nominals names _ ok)
  rcases (Program.structural_test visible).mp proved with now | ⟨r,shown,tested⟩
  · exact image q now
  · exact Program.closed_of_shows (display q r shown) (image r tested)

end FamilyReading.Receiving
end Mettapedia.GSLT.Compilation.Correctness
