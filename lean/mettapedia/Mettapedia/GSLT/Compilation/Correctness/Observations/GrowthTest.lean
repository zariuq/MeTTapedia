module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
public import Mettapedia.GSLT.Compilation.Correctness.Families.ModalQuestions
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Growth that keeps every modal statement

A language grows by new sorts, constructors and rules. A step or a path is
carried along the interpretation. A modal statement can change, because an
added rule can move a state that was at rest. `grows` decides from the
declarations that no old state gains a step. By `modal_of_grows` every modal
statement then has the same truth value before and after, whatever negations
and modalities it contains.

An arrow between two occurrences of one language passes, whatever its rules
are. Any other arrow passes under these conditions.

* It reads every rule as one rule and keeps every name.
* Neither language declares a judgment, an equation, a rule inside terms, a
  service or a law for a collection. Equal states then display each other.
* There is a way back: each added name has a value in old terms, and with these
  values all declarations of the larger language are typed in the first one.
  The search for the values proves nothing. Its result is checked.
* Every rule of the larger language is of one of two kinds. Either a match of
  its left side, or of the end of a premise, looks at an added name, so that no
  old state gets past it. Or its right side consists of old names and of
  parameters that the match and the premises determine, and the way back sends
  the rule to a rule of the first language.

These conditions are sufficient, not necessary. Refused in this form are all
languages with rules inside terms or with equations, premises other than steps
and paths, and an added constructor for whose result the first language has no
term. An arrow that renames is refused too: `Returns.same_term` uses that every
name is kept, and a renaming needs its own form of the retraction theorem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.Growth

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments IndCompiler.Contextual
open FamilyReading.Receiving (ActionOf MapOf Hop DisplayAction Lifts RootTarget DirectRule
  fits oneRule oneRule_fits imageTarget image_premises instantiate openAt action keepsSymbols
  unchanged maps_step)
open FamilyReading.Receiving.Installation (identityAt identity_point ports ports_eq agrees reread
  replace closed preservesRelated)
open Mettapedia.GSLT.FamilyInterpretation (Positive.Preserves Positive.atScale)
open LocalModal (PointFormula satPoint)
open ConservativeGrowth
open ConstantExpansion (constantNames expand expandCtx)
open EmptyRootConversion (develop)
open Motion (Goal Endpoint Query Tasks observe)
open Motion.Display (Related plainTerms)
open Relation (EqvGen ReflTransGen)

/-! ### Old terms and the names in a pattern -/

section Terms

variable {bad : DeclName → Prop} {m n : Nat}

/-- A constant with its arguments. Nothing is computed at the root of such a
term, whatever is put for the variables of the arguments. -/
def headed : {n : Nat} → Term n → Bool
  | _,.const _ => true
  | _,.app f _ => headed f
  | _,_ => false

theorem headed_subst (σ : Assignment m n) {t : Term m} (h : headed t) : headed (subst σ t) := by
  induction t with
  | const => rfl
  | app f _ ih _ => exact ih σ h
  | _ => cases h

theorem develop_app {f x : Term n} (h : headed f) :
    develop (.app f x) = .app (develop f) (develop x) := by
  cases f <;> first | rfl | cases h

theorem headed_develop {t : Term n} (h : headed t) : headed (develop t) := by
  induction t with
  | const => rfl
  | app f x ih _ => rw [develop_app (f := f) h]; exact ih h
  | _ => cases h

/-- A term computes to an old term if a repeated complete development does. -/
theorem reachable_iff {t : Term n} :
    AllFreshReachable bad t ↔ ∃ k, FreshFree bad (develop^[k] t) := by
  have path : ∀ k (t : Term n), ReflTransGen StepMod t (develop^[k] t) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl
    | succ k ih => exact fun t => .head (stepMod_develop (stepMod_refl t)) (ih _)
  exact ⟨fun h => (allFreshReachable_develop h).imp fun _ h => h.1,
    fun ⟨k,h⟩ => ⟨_,h,path k t⟩⟩

theorem fresh_app {f x : Term n} (h : headed f) :
    AllFreshReachable bad (.app f x) ↔ AllFreshReachable bad f ∧ AllFreshReachable bad x := by
  refine ⟨fun r => ?_,fun r => allFreshReachable_app r.1 r.2⟩
  have inside : ∀ k {f x : Term n}, headed f →
      develop^[k] (.app f x) = .app (develop^[k] f) (develop^[k] x) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro f x h
      simp only [Function.iterate_succ_apply,develop_app h]
      exact ih (headed_develop h)
  obtain ⟨k,clean⟩ := reachable_iff.mp r
  rw [inside k h] at clean
  exact ⟨reachable_iff.mpr ⟨k,fun c mem => clean c (List.mem_append_left _ mem)⟩,
    reachable_iff.mpr ⟨k,fun c mem => clean c (List.mem_append_right _ mem)⟩⟩

theorem fresh_lam {b : Term (n+1)} :
    AllFreshReachable bad (.lam b) ↔ AllFreshReachable bad b := by
  refine ⟨fun r => ?_,allFreshReachable_lam⟩
  have inside : ∀ k {b : Term (n+1)}, develop^[k] (.lam b) = .lam (develop^[k] b) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih => intro b; exact ih
  obtain ⟨k,clean⟩ := reachable_iff.mp r
  rw [inside k] at clean
  exact reachable_iff.mpr ⟨k,clean⟩

theorem develop_rename (ρ : Ren m n) (t : Term m) :
    develop (rename ρ t) = rename ρ (develop t) := by
  induction t generalizing n with
  | app f x left right =>
    cases f with
    | lam b =>
      have inner := left (n := n) ρ
      simp only [rename,develop,Tm.lam.injEq] at inner
      simp only [rename,develop,right,inner,rename_inst0]
    | _ => simp_all only [rename,develop]
  | fst p ih => cases p <;> simp_all [rename,develop]
  | snd p ih => cases p <;> simp_all [rename,develop]
  | _ => simp_all [rename,develop]

theorem fresh_rename (ρ : Ren m n) {t : Term m} :
    AllFreshReachable bad (rename ρ t) ↔ AllFreshReachable bad t := by
  have inside : ∀ k {t : Term m}, develop^[k] (rename ρ t) = rename ρ (develop^[k] t) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih => intro t; simp only [Function.iterate_succ_apply,develop_rename,ih]
  simp only [reachable_iff,inside,freshFree_rename]

/-- A function applied to a new variable says as much as the function. -/
theorem fresh_eta {t : Term n} (h : AllFreshReachable bad (.app (rename wk t) (.var 0))) :
    AllFreshReachable bad t := by
  obtain ⟨k,clean⟩ := reachable_iff.mp h
  clear h
  induction k generalizing t with
  | zero =>
    exact allFreshReachable_of_freshFree ((freshFree_rename wk).mp
      fun c mem => clean c (List.mem_append_left _ mem))
  | succ k ih =>
    rw [Function.iterate_succ_apply] at clean
    cases t with
    | lam b =>
      have same : develop (.app (rename wk (.lam b)) (.var 0) : Term (n+1)) = develop b := by
        rw [rename,develop,develop_rename]
        change subst (subst0 (.var 0)) (rename (liftRen wk) (develop b)) = _
        rw [subst_rename]
        exact (subst_ext (fun i => by cases i using Fin.cases <;> rfl) _).trans (subst_ids _)
      rw [same] at clean
      exact fresh_lam.mpr (reachable_iff.mpr ⟨k+1,clean⟩)
    | _ =>
      rw [show ∀ s : Term n, (∀ b, s ≠ .lam b) →
          develop (.app (rename wk s) (.var 0) : Term (n+1)) =
            .app (rename wk (develop s)) (.var 0) by
        intro s other
        rw [← develop_rename]
        cases s <;> first | rfl | exact absurd rfl (other _)] at clean
      · obtain ⟨j,rest⟩ := reachable_iff.mp (ih clean)
        exact reachable_iff.mpr ⟨j+1,rest⟩
      · intro b eq; cases eq

end Terms

section Patterns

open Motion.Binders (lower lower_iff)

variable {bad : DeclName → Prop} {m n : Nat}

/-- Below constructors, `λ x. f x` is read as `f`. A parameter that stands
under a binder is written in the longer form. -/
def eta : {n : Nat} → Term n → Term n
  | _,.app f x => if headed f then .app (eta f) (eta x) else .app f x
  | _,.lam b => match eta b with
    | .app f (.var i) => if i = 0 then (lower f).getD (.lam (.app f (.var i)))
        else .lam (.app f (.var i))
    | b => .lam b
  | _,t => t

theorem headed_eta {t : Term n} (h : headed t) : headed (eta t) := by
  induction t with
  | const => rfl
  | app f x ih _ =>
    rw [eta,ite_eq_left (show headed f = true from h)]
    exact ih h
  | _ => cases h

theorem fresh_subst_eta {t : Term m} (σ : Assignment m n)
    (h : AllFreshReachable bad (subst σ t)) : AllFreshReachable bad (subst σ (eta t)) := by
  induction t generalizing n with
  | app f x left right =>
    rw [eta]
    split
    · rename_i head
      obtain ⟨first,second⟩ := (fresh_app (headed_subst σ head)).mp h
      exact allFreshReachable_app (left σ first) (right σ second)
    · exact h
  | lam b ih =>
    have inner := ih (liftSub σ) (fresh_lam.mp h)
    rw [eta]
    split
    · rename_i f i same
      rw [same] at inner
      split
      · rename_i zero
        subst zero
        cases found : lower f with
        | none => exact fresh_lam.mpr inner
        | some g =>
          obtain rfl := (lower_iff ..).mp found
          refine fresh_eta ?_
          rw [Option.getD_some,← subst_liftSub_wk]
          exact inner
      · exact fresh_lam.mpr inner
    · exact fresh_lam.mpr inner
  | _ => exact h

/-- What a match of the pattern looks at: the names above every parameter
and the parameters below constructors, collections and binders. Nothing is
seen in the arguments of a parameter, because it may forget them. -/
def rigid : {n : Nat} → Term n → List (DeclName ⊕ Fin n)
  | _,.var i => [.inr i]
  | _,.const c => [.inl c]
  | _,.app f x => if headed f then rigid f ++ rigid x else []
  | _,.lam b => (rigid b).filterMap fun
    | .inl c => some (.inl c)
    | .inr i => Fin.cases none (fun j => some (.inr j)) i
  | _,_ => []

/-- An old name, or a parameter with an old value. -/
def Shown (bad : DeclName → Prop) (σ : Assignment m n) : DeclName ⊕ Fin m → Prop
  | .inl c => ¬ bad c
  | .inr i => AllFreshReachable bad (σ i)

theorem rigid_shown {t : Term m} (σ : Assignment m n) (h : AllFreshReachable bad (subst σ t)) :
    ∀ k ∈ rigid t, Shown bad σ k := by
  induction t generalizing n with
  | var i =>
    intro k mem
    obtain rfl := List.mem_singleton.mp mem
    exact h
  | const c =>
    intro k mem
    obtain rfl := List.mem_singleton.mp mem
    exact allFreshReachable_const h
  | app f x left right =>
    intro k mem
    rw [rigid] at mem
    split at mem
    · rename_i head
      obtain ⟨first,second⟩ := (fresh_app (headed_subst σ head)).mp h
      exact (List.mem_append.mp mem).elim (left σ first k) (right σ second k)
    · cases mem
  | lam b ih =>
    intro k mem
    obtain ⟨j,inside,eq⟩ := List.mem_filterMap.mp mem
    have old := ih (liftSub σ) (fresh_lam.mp h) j inside
    cases j with
    | inl c => cases eq; exact old
    | inr i =>
      cases i using Fin.cases with
      | zero => cases eq
      | succ i => cases eq; exact (fresh_rename wk).mp old
  | _ => intro k mem; cases mem

/-- Every name is old and every parameter is known. -/
def settled (old : DeclName → Bool) : {n : Nat} → (Fin n → Bool) → Term n → Bool
  | _,v,.var i => v i
  | _,_,.const c => old c
  | _,v,.app f x => settled old v f && settled old v x
  | _,v,.lam b => settled old (Fin.cases true v) b
  | _,_,_ => false

theorem settled_fresh {old : DeclName → Bool} (sound : ∀ c, old c → ¬ bad c) {v : Fin m → Bool}
    {σ : Assignment m n} (known : ∀ i, v i → AllFreshReachable bad (σ i)) {t : Term m}
    (ok : settled old v t) : AllFreshReachable bad (subst σ t) := by
  induction t generalizing n with
  | var i => exact known i ok
  | const c => exact allFreshReachable_const_intro (sound c ok)
  | app f x left right =>
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
    exact allFreshReachable_app (left known first) (right known second)
  | lam b ih =>
    change settled old (Fin.cases true v) b at ok
    refine allFreshReachable_lam (ih ?_ ok)
    intro i here
    cases i using Fin.cases with
    | zero => exact allFreshReachable_var 0
    | succ i => exact (fresh_rename wk).mpr (known i here)
  | _ => cases ok

end Patterns

/-! ### Programs whose equations are displays -/

section Plain

variable {P : Program}

/-- No judgment is declared, no equation, no rule inside terms and no service,
and no collection has a law. Two states are then equal exactly if one displays
the other. -/
structure Plain (P : Program) : Prop where
  terms : plainTerms P.root
  judgments : P.root.judgments = []
  equations : ∀ (i : P.root.Index) (t x y : Term (P.root.atIndex i).size),
    (P.root.atIndex i).conclusion ≠ .equation t x y
  positions : positions P.source = []
  services : P.services = []

def plain (P : Program) : Bool :=
  plainTerms P.root && P.root.judgments.isEmpty && (positions P.source).isEmpty &&
    P.services.isEmpty && (List.finRange P.root.source.sites.length).all fun i =>
      match (P.root.atIndex i).conclusion with
      | .equation .. => false
      | _ => true

theorem plain_sound (ok : plain P) : Plain P := by
  simp only [plain,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,List.mem_finRange,
    forall_const] at ok
  obtain ⟨⟨⟨⟨terms,judgments⟩,positions⟩,services⟩,rules⟩ := ok
  refine ⟨terms,judgments,fun i t x y eq => ?_,positions,services⟩
  have here := rules i
  rw [eq] at here
  cases here

theorem Plain.alone (h : Plain P) {n : Nat} (hs : List (Call P.root.judgments n)) : hs = [] := by
  cases hs with
  | nil => rfl
  | cons c _ =>
    have none : P.root.judgments.length = 0 := by rw [h.judgments]; rfl
    exact absurd c.index.isLt (by omega)

/-- A step of the theory is an edge of the rules at the same two states. -/
theorem Plain.edge (h : Plain P) {x y : P.State} (go : (displayGraph P).Step x y) :
    P.LocalEdge x y := by
  obtain ⟨q,l,r,seen,inst,left,right⟩ :=
    displayStep_witness_of_no_eq_rules P h.equations h.positions h.services go
  have base : P.LocalEdge l r :=
    ⟨q,(P.view_step q l r).mpr seen,Program.closed_by_instance inst⟩
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  rcases l with ⟨l,hl⟩
  rcases r with ⟨r,hr⟩
  obtain ⟨n,Γ,hs,ks,a,b,ex,el,_,t,v⟩ := left
  obtain ⟨m,Δ,hs',ks',c,d,er,ey,_,t',v'⟩ := right
  dsimp only at ex el er ey seen
  subst ex el er ey
  rcases q with ⟨⟨k,Θ,ls,g⟩,typed⟩
  cases g with
  | step e f =>
    obtain ⟨one,two⟩ := PathPremises.Shape.step.inj seen
    cases one
    cases two
    obtain rfl := h.alone hs
    obtain rfl := h.alone ks
    obtain rfl := h.alone ks'
    exact Program.Alternatives.action (fun _ => Iff.rfl) ⟨.symm t,.symm v⟩ ⟨t',v'⟩ base
  | _ => cases seen

private theorem same_step {q z : Query P.root} {x y : Motion.Point P.root.judgments}
    (one : observe q = .step x y) (two : observe z = .step x y) : q = z := by
  rcases q with ⟨n,Γ,hs,g⟩
  rcases z with ⟨m,Δ,ks,h⟩
  cases g with
  | step a b => cases h with
    | step c d => cases one; cases two; rfl
    | _ => cases two
  | _ => cases one

theorem Plain.closed_step (h : Plain P) {q : P.Claim} {x y : P.State}
    (seen : observe q.val = .step x.val y.val) (go : (displayGraph P).Step x y) :
    P.closed q := by
  obtain ⟨z,step,proof⟩ := h.edge go
  obtain rfl : z = q := Subtype.ext (same_step ((P.view_step z x y).mp step) seen)
  exact proof

theorem Plain.closed_path (h : Plain P) {q : P.Claim} {x y : P.State}
    (seen : observe q.val = .path x.val y.val) (go : (displayGraph P).closure.Step x y) :
    P.closed q := by
  obtain ⟨z,run,same⟩ := go
  have trace : ReflTransGen P.LocalEdge x z :=
    GSLT.MultiStep.rec (S := displayGraph P) (motive := fun s t _ => ReflTransGen P.LocalEdge s t)
      (fun _ => .refl) (fun {_ _ _} p _ ih => .head (h.edge p) ih) run
  have last := (displayEquiv_iff_displayPointRelated_of_no_eq_rules P h.equations h.positions
    h.services).mp same
  rcases q with ⟨⟨n,Γ,hs,g⟩,typed⟩
  cases g with
  | path a b =>
    rcases x with ⟨x,hx⟩
    rcases y with ⟨y,hy⟩
    rcases z with ⟨z,hz⟩
    obtain ⟨one,two⟩ := PathPremises.Shape.path.inj seen
    dsimp only at one two
    subst one two
    obtain ⟨m,Δ,ks,ls,c,d,ez,ey,_,t,v⟩ := last
    dsimp only at ez ey
    subst ez
    cases ey
    obtain rfl := h.alone ks
    obtain rfl := h.alone hs
    let r : P.Claim := ⟨⟨_,Γ,[],.path a c⟩,(Motion.path_points rfl).mpr ⟨hx,hz⟩⟩
    have first : P.closed r := (P.found_iff r).mp (P.path_of_steps r rfl trace)
    refine Program.closed_of_shows ?_ first
    refine Motion.Display.agrees_complete P.root (fun _ => Iff.rfl)
      (ps := [(a.type,a.type),(a.value,a.value),(c.type,b.type),(c.value,b.value)]) rfl ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.same _,.same _,t,v⟩
  | _ => cases seen

end Plain

/-! ### The way back -/

section Return

variable {A B : Program} {a : ActionOf A B} {r : ActionOf B A}
  {OrdPull : Query B.root → Prop}

/-- The name is not declared in the first language. -/
abbrev Added (A : Program) (c : DeclName) : Prop := (rules A.root.entry).constantType c = none

/-- The interpretation keeps every name, and the way back keeps the old ones. -/
structure Returns (a : ActionOf A B) (r : ActionOf B A) : Prop where
  source : Plain A
  target : Plain B
  kept : ∀ c, a.val.symbols c = .const c
  fixed : ∀ c, ¬ Added A c → r.val.symbols c = .const c
  heads : Motion.Display.FixedHeads r.val.symbols

/-- A state of the larger language in old terms: its context is a context of
the first language, and its sort and its value compute to old terms. -/
structure Old (A : Program) {ds : Signature} (u : Motion.Point ds) : Prop where
  context : FormationSensitive.ContextFormation (rules A.root.entry) u.context
  type : AllFreshReachable (Added A) u.endpoint.type
  value : AllFreshReachable (Added A) u.endpoint.value

theorem Old.terms {ds : Signature} {u : Motion.Point ds} (old : Old A u) :
    AllFreshReachable (Added A) u.endpoint.type ∧ AllFreshReachable (Added A) u.endpoint.value :=
  ⟨old.type,old.value⟩

namespace Returns

variable (h : Returns a r)
include h

theorem same_term {n : Nat} (t : Term n) : expand a.val.symbols t = t := by
  rw [show a.val.symbols = Tm.const from funext h.kept]
  exact ConstantExpansion.expand_identity t

theorem same_context {n : Nat} (Γ : Context n) : expandCtx a.val.symbols Γ = Γ := by
  rw [show a.val.symbols = Tm.const from funext h.kept]
  exact OpenAction.identity_ctx Γ

theorem back_term {n : Nat} {Γ : Context n} {t s : Term n}
    (typed : FormationSensitive.Typing (rules A.root.entry) Γ t s) :
    expand r.val.symbols t = t :=
  freshFree_expand_eq h.fixed (freshFree_of_typing typed)

theorem back_context {n : Nat} {Γ : Context n}
    (formed : FormationSensitive.ContextFormation (rules A.root.entry) Γ) :
    expandCtx r.val.symbols Γ = Γ := by
  induction formed with
  | nil => rfl
  | snoc _ sort _ ih =>
    simp only [expandCtx,ih]
    exact congrArg (Ctx.snoc _) (h.back_term sort)

theorem back_state (x : A.State) : r.state (a.state x) = x := by
  rcases x with ⟨⟨n,Γ,hs,t,v⟩,ok⟩
  obtain rfl := h.source.alone hs
  have parts := formed_iff.mp ok
  have sort : ∃ u, FormationSensitive.Typing (rules A.root.entry) Γ t (.head u) := by
    cases parts.2.1 with | snoc _ sort _ => exact ⟨_,sort⟩
  apply Subtype.ext
  change r.val.point (a.val.point ⟨n,Γ,[],⟨t,v⟩⟩) = _
  simp only [OpenAction.point,OpenAction.endpoint,List.map_nil,h.same_context,h.same_term,
    h.back_context parts.2.2.context,h.back_term sort.choose_spec,h.back_term parts.2.2.typing]

/-- An old state is displayed by its image under the way back. -/
theorem decoded {u : B.State} (old : Old A u.val) : DisplayDecodes a u (r.state u) := by
  rcases u with ⟨⟨n,Γ,hs,e⟩,ok⟩
  obtain rfl := h.target.alone hs
  refine ⟨n,Γ,[],[],a.val.endpoint (r.val.endpoint e),e,?_,rfl,fun _ => Iff.rfl,?_,?_⟩
  · change a.val.point (r.val.point ⟨n,Γ,[],e⟩) = _
    simp only [OpenAction.point,List.map_nil,h.same_context,h.back_context old.context]
  · change Related B.root (expand a.val.symbols (expand r.val.symbols e.type)) e.type
    rw [h.same_term]
    exact .computation (allFreshReachable_conv_expand h.fixed old.type)
  · change Related B.root (expand a.val.symbols (expand r.val.symbols e.value)) e.value
    rw [h.same_term]
    exact .computation (allFreshReachable_conv_expand h.fixed old.value)

theorem old {u : B.State} {x : A.State} (shown : DisplayDecodes a u x) : Old A u.val := by
  obtain ⟨sort,value⟩ := allFreshReachable_of_displayDecodes h.kept h.target.terms shown
  refine ⟨?_,sort,value⟩
  rcases x with ⟨⟨m,Δ,ls,e⟩,ok⟩
  rcases u with ⟨u,formed⟩
  obtain ⟨n,Γ,hs,ks,b,c,ex,eu,_⟩ := shown
  dsimp only at eu
  subst eu
  have first : (⟨m,expandCtx a.val.symbols Δ,ls.map a.val.call,a.val.endpoint e⟩ :
      Motion.Point B.root.judgments) = ⟨n,Γ,hs,b⟩ := ex
  rw [h.same_context] at first
  cases first
  exact (formed_iff.mp ok).2.2.context

theorem displayed {u : B.State} {x : A.State} (shown : DisplayDecodes a u x) :
    (displayGraph A).Equiv x (r.state u) := by
  have back : DisplayAction r := ⟨h.heads,fun i => absurd i.isLt (by
    have none : B.root.judgments.length = 0 := by rw [h.target.judgments]; rfl
    omega)⟩
  have moved := displayPointRelated_map (a := r) back h.target.terms shown
  rw [h.back_state] at moved
  exact displayPointRelated_to_displayEquiv moved

/-- A provable step from an old state ends in an old state, and the way back
sends it to a provable step. -/
theorem step {q : B.Claim} {u v : B.State} (seen : observe q.val = .step u.val v.val)
    (pull : Pull a (DisplayDecodes a) OrdPull q.val) (start : Old A u.val) :
    Old A v.val ∧ A.closed (r.claim q) := by
  obtain ⟨y,shown,go⟩ := pull_step seen pull (r.state u) (h.decoded start)
  refine ⟨h.old shown,h.source.closed_step (x := r.state u) (y := r.state v) ?_ ?_⟩
  · rw [ActionOf.shape,seen]; rfl
  · exact (displayGraph A).rewrites_resp_right (sourceStep_to_displayStep go) (h.displayed shown)

theorem path {q : B.Claim} {u v : B.State} (seen : observe q.val = .path u.val v.val)
    (pull : Pull a (DisplayDecodes a) OrdPull q.val) (start : Old A u.val) :
    Old A v.val ∧ A.closed (r.claim q) := by
  obtain ⟨y,shown,z,run,same⟩ := pull_path seen pull (r.state u) (h.decoded start)
  refine ⟨h.old shown,h.source.closed_path (x := r.state u) (y := r.state v) ?_ ⟨z,?_,?_⟩⟩
  · rw [ActionOf.shape,seen]; rfl
  · exact GSLT.MultiStep.rec (S := A.sourceGraph)
      (motive := fun s t _ => (displayGraph A).MultiStep s t)
      (fun _ => .refl _) (fun {_ _ _} p _ ih => .step (sourceStep_to_displayStep p) ih) run
  · exact .trans _ _ _ (sourceEquiv_to_displayEquiv same) (h.displayed shown)

end Returns

end Return

/-! ### Rules read in the order of their premises -/

section Rules

open Motion (PremiseForm rootForm rootForm_branch InstanceAt)

variable {A B : Program} {a : ActionOf A B} {r : ActionOf B A} {ds : Signature} {m n : Nat}

def isOld (A : Program) (c : DeclName) : Bool := ((rules A.root.entry).constantType c).isSome

theorem old_name {c : DeclName} (ok : isOld A c) : ¬ Added A c := by
  intro added
  rw [isOld,added] at ok
  cases ok

/-- What a match of an endpoint looks at. -/
def looksAt (x : Endpoint m) : List (DeclName ⊕ Fin m) :=
  rigid (eta x.type) ++ rigid (eta x.value)

/-- The sort and the value are written with old names and known parameters. -/
def known (A : Program) (K : List (DeclName ⊕ Fin m)) (x : Endpoint m) : Bool :=
  settled (isOld A) (fun i => decide (.inr i ∈ K)) x.type &&
    settled (isOld A) (fun i => decide (.inr i ∈ K)) x.value

/-- A match looks at an added name. No old state gets past it. -/
def needsNew (A : Program) (K : List (DeclName ⊕ Fin m)) : Bool :=
  K.any fun
    | .inl c => !isOld A c
    | .inr _ => false

/-- Only steps and paths, side by side. -/
def flat : PremiseForm ds m → Bool
  | .empty => true
  | .both p q => flat p && flat q
  | .goal (.step ..) | .goal (.path ..) => true
  | _ => false

/-- Read the premises in their order. The start of a step or a path has to be
known. What a match sees of its end is then known for the rest. -/
def follow (A : Program) : PremiseForm ds m → List (DeclName ⊕ Fin m) →
    (List (DeclName ⊕ Fin m) → Bool) → Bool
  | .empty,K,rest => rest K
  | .both p q,K,rest => follow A p K fun K => follow A q K rest
  | .goal (.step x y),K,rest | .goal (.path x y),K,rest =>
    known A K x && (needsNew A (looksAt y) || rest (looksAt y ++ K))
  | _,_,_ => false

/-- Either no old state is displayed by the left side of the rule, or each
result from an old state is old and the way back sends the rule to an instance
of a rule of `A`. -/
def ruleReturns (r : ActionOf B A) (k : Nat) (i : B.root.Index) : Bool :=
  match (B.root.atIndex i).conclusion,rootForm B.root i with
  | .step x y,some p => needsNew A (looksAt x) ||
      flat p && follow A p (looksAt x) fun K => known A K y && oneRule r (fun _ => true) [] k i
  | _,_ => false

variable {σ : Assignment m n} {K : List (DeclName ⊕ Fin m)}

theorem looks_shown {x : Endpoint m} (sort : AllFreshReachable (Added A) (subst σ x.type))
    (value : AllFreshReachable (Added A) (subst σ x.value)) :
    ∀ k ∈ looksAt x, Shown (Added A) σ k := by
  intro k mem
  exact (List.mem_append.mp mem).elim (rigid_shown σ (fresh_subst_eta σ sort) k)
    (rigid_shown σ (fresh_subst_eta σ value) k)

theorem known_old (shown : ∀ k ∈ K, Shown (Added A) σ k) {x : Endpoint m} (ok : known A K x) :
    AllFreshReachable (Added A) (subst σ x.type) ∧
      AllFreshReachable (Added A) (subst σ x.value) := by
  obtain ⟨sort,value⟩ := Bool.and_eq_true_iff.mp ok
  have each : ∀ i, decide (.inr i ∈ K) → AllFreshReachable (Added A) (σ i) :=
    fun i here => shown _ (of_decide_eq_true here)
  exact ⟨settled_fresh (fun _ => old_name) each sort,settled_fresh (fun _ => old_name) each value⟩

theorem not_new (shown : ∀ k ∈ K, Shown (Added A) σ k) : needsNew A K = false := by
  refine Bool.eq_false_iff.mpr fun yes => ?_
  obtain ⟨k,mem,new⟩ := List.any_eq_true.mp yes
  cases k with
  | inl c =>
    have old := shown _ mem
    cases type : (rules A.root.entry).constantType c with
    | none => exact old type
    | some => simp [isOld,type] at new
  | inr => cases new

/-- Along premises that hold, old states lead to old states, and the way back
sends each premise to a theorem of `A`. -/
theorem follow_sound (h : Returns a r) {p : PremiseForm B.root.judgments m} {Γ : Context n}
    {hs : List (Call B.root.judgments n)}
    (formed : FormationSensitive.ContextFormation (rules A.root.entry) Γ)
    (given : Tasks.Holds B.root.entry (ClosedPull a (DisplayDecodes a) fun _ => True)
      (p.branch σ Γ hs)) {rest : List (DeclName ⊕ Fin m) → Bool}
    (ok : follow A p K rest) (shown : ∀ k ∈ K, Shown (Added A) σ k) :
    Tasks.Holds B.root.entry (fun q => ∃ ok, A.closed ⟨r.val.sequent q,ok⟩) (p.branch σ Γ hs) ∧
      ∃ K, rest K ∧ ∀ k ∈ K, Shown (Added A) σ k := by
  induction p with
  | empty => exact ⟨PremiseForm.empty_holds σ Γ hs,K,ok,shown⟩
  | both p q left right =>
    obtain ⟨one,two⟩ := (PremiseForm.both_holds p q σ Γ hs).mp given
    obtain ⟨first,K,ok,shown⟩ := left one ok shown
    obtain ⟨second,last⟩ := right two ok shown
    exact ⟨(PremiseForm.both_holds p q σ Γ hs).mpr ⟨first,second⟩,last⟩
  | goal g =>
    cases g with
    | step x y =>
      obtain ⟨start,next⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨⟨typed,_⟩,pull⟩ := given.2.2 _ List.mem_cons_self
      obtain ⟨sort,value⟩ := known_old shown start
      have ends := (Motion.step_points B.root rfl).mp typed
      obtain ⟨old,closed⟩ := h.step (q := ⟨_,typed⟩) (u := ⟨_,ends.1⟩) (v := ⟨_,ends.2⟩)
        rfl pull ⟨formed,sort,value⟩
      have more := looks_shown (x := y) old.type old.value
      rw [not_new more,Bool.false_or] at next
      refine ⟨⟨given.1,given.2.1,fun q mem => ?_⟩,_,next,List.forall_mem_append.mpr ⟨more,shown⟩⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,closed⟩
    | path x y =>
      obtain ⟨start,next⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨⟨typed,_⟩,pull⟩ := given.2.2 _ List.mem_cons_self
      obtain ⟨sort,value⟩ := known_old shown start
      have ends := (Motion.path_points rfl).mp typed
      obtain ⟨old,closed⟩ := h.path (q := ⟨_,typed⟩) (u := ⟨_,ends.1⟩) (v := ⟨_,ends.2⟩)
        rfl pull ⟨formed,sort,value⟩
      have more := looks_shown (x := y) old.type old.value
      rw [not_new more,Bool.false_or] at next
      refine ⟨⟨given.1,given.2.1,fun q mem => ?_⟩,_,next,List.forall_mem_append.mpr ⟨more,shown⟩⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,closed⟩
    | _ => cases ok
  | _ => cases ok

theorem flat_lifts (E : Query A.root → Prop) {p : PremiseForm B.root.judgments m} (ok : flat p) :
    Lifts r (fun q => E (r.val.sequent q)) E p.branch (p.map r.val).branch := by
  induction p with
  | empty => exact Lifts.together (ps := []) fun _ none => absurd none List.not_mem_nil
  | both p q left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    refine Lifts.together (ps := [p.branch,q.branch])
      (qs := [(p.map r.val).branch,(q.map r.val).branch]) fun s mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self,left one⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,right two⟩
  | goal g =>
    cases g with
    | step x y => exact Lifts.ask (fun σ => r.val.goal_subst σ (.step x y)) fun _ _ _ used => used
    | path x y => exact Lifts.ask (fun σ => r.val.goal_subst σ (.path x y)) fun _ _ _ used => used
    | _ => cases ok
  | _ => cases ok

/-- An old state that a rule of the larger language applies to goes to an old
state, by a rule of the first language. -/
theorem Returns.rule (h : Returns a r) {k : Nat} (all : ∀ i, ruleReturns r k i)
    {q : Query B.root} (typed : Motion.Typed B.root q) {u v : B.State}
    (seen : observe q = .step u.val v.val)
    (inst : InstanceAt B.root (ClosedPull a (DisplayDecodes a) fun _ => True) q)
    (old : Old A u.val) : A.LocalEdge (r.state u) (r.state v) ∧ Old A v.val := by
  obtain ⟨i,n,Γ,hs,σ,rfl,used⟩ := inst
  have ok := all i
  unfold ruleReturns at ok
  split at ok
  · rename_i x y p shape form
    have ends : PathPremises.Shape.step ⟨n,Γ,hs,x.atSub σ⟩ ⟨n,Γ,hs,y.atSub σ⟩ =
        .step u.val v.val := by
      rw [← seen]
      simp only [Motion.applyAt,shape]
      rfl
    obtain ⟨one,two⟩ := PathPremises.Shape.step.inj ends
    rw [← one] at old
    have left := looks_shown (x := x) old.type old.value
    rw [not_new left,Bool.false_or] at ok
    obtain ⟨simple,ok⟩ := Bool.and_eq_true_iff.mp ok
    have premises := used
    simp only [Motion.applyAt,rootForm_branch form] at premises
    obtain ⟨given,K,ok,shown⟩ := follow_sound h old.context
      ⟨premises.1,(List.forall_mem_append.mp premises.2.1).2,premises.2.2⟩ ok left
    obtain ⟨right,single⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨w,good⟩ := oneRule_fits single
    let E : Query A.root → Prop := fun q => ∃ ok, A.closed ⟨q,ok⟩
    let image : DirectRule r i (fun q => E (r.val.sequent q)) E :=
      { imageTarget good with
        premises := image_premises good fun p' source _ => by
          obtain rfl := Option.some.inj (form.symm.trans source)
          exact flat_lifts E simple }
    have moved : InstanceAt A.root E (r.val.sequent
        (Motion.applyAt (B.root.atIndex i) Γ hs σ).result) :=
      image.at_instance Γ hs σ ⟨used.1,used.2.1,by
        simp only [Motion.applyAt,rootForm_branch form]
        exact given.2.2⟩
    refine ⟨⟨r.claim ⟨_,typed⟩,(A.view_step ..).mpr ?_,Program.closed_by_instance moved⟩,?_⟩
    · rw [ActionOf.shape,seen]; rfl
    · obtain ⟨sort,value⟩ := known_old shown right
      rw [← two]
      exact ⟨old.context,sort,value⟩
  · cases ok

/-- No rule of the larger language makes a new step from an old state. -/
theorem Returns.conservative (h : Returns a r) {k : Nat} (all : ∀ i, ruleReturns r k i) :
    ClosedConservativeExtension a (DisplayDecodes a) fun _ => True :=
  conservativeExtension_of_plain_retraction h.kept h.source.judgments h.target.judgments
    h.target.terms h.target.equations h.target.positions h.target.services h.fixed h.heads
    (fun typed _ _ seen inst _ shown =>
      (h.rule all typed (u := ⟨_,_⟩) (v := ⟨_,((Motion.step_points B.root seen).mp typed).2⟩)
        seen inst (h.old shown)).1)
    (fun typed _ _ seen inst _ shown =>
      (h.rule all typed (u := ⟨_,_⟩) (v := ⟨_,((Motion.step_points B.root seen).mp typed).2⟩)
        seen inst (h.old shown)).2.terms)

/-- A modal statement says the same about a state before and after the growth. -/
theorem Returns.modal (h : Returns a r) {k : Nat} (all : ∀ i, ruleReturns r k i)
    (forward : Positive.Preserves a (.one B)) (φ : PointFormula (displayGraph A)) (x : A.State) :
    satPoint (displayGraph A) φ x ↔
      satPoint (displayGraph B) (φ.map a.state) (a.state x) :=
  closedConservative_display_transport_point_iff (h.conservative all)
    (displayDecodesReflects_of_plain_inclusion h.kept h.source.judgments h.target.terms) forward
    ⟨fun _ => ⟨h.kept _,h.kept _⟩,fun i => absurd i.isLt (by
      have none : A.root.judgments.length = 0 := by rw [h.source.judgments]; rfl
      omega)⟩ h.source.terms φ x

end Rules

/-! ### Finding a way back -/

section Search

open Motion.Binders (lower)
open ConstructorNames (collOf? collTyName collNilName collConsName)
open TelescopeAbstraction (closeTerm)
open LanguageDef.DependentSignatures.ConstructorImage (applyAll)

/-- Closed sorts, each with one closed term. -/
abbrev Inhabited := List (Term 0 × Term 0)

def Inhabited.find (found : Inhabited) (sort : Term 0) : Option (Term 0) :=
  (found.find? fun e => decide (e.1 = sort)).map Prod.snd

/-- A closed term of a closed sort. For a function take the argument itself
or a constant function, for a collection the empty one, for a universe an
inhabited sort. Every other sort is looked up. -/
def witness (P : Program) (found : Inhabited) : Nat → Term 0 → Option (Term 0)
  | 0,_ => none
  | k+1,.pi s t => do
    let t ← lower t
    if t = s then return .lam (.var 0) else return .lam (liftClosed (← witness P found k t))
  | _+1,.head u => (program P.root.entry).profiles.findSome? fun e =>
    if e.2.type = .head u ∧ (found.find (.const e.1)).isSome then some (.const e.1) else none
  | _+1,.app (.const c) s => match collOf? collTyName c with
    | some kind => some (.app (.const (collNilName kind)) s)
    | none => found.find (.app (.const c) s)
  | _+1,sort => found.find sort

/-- Values for the arguments of a constructor, in order. A later sort can
depend on an earlier value. -/
def arguments {m : Nat} (find : Term m → Option (Term m)) :
    {n : Nat} → Context n → (Fin n → Option (Term m)) → Option (Assignment n m)
  | _,.nil,_ => some Fin.elim0
  | _,.snoc Γ s,given => do
    let σ ← arguments find Γ fun i => given i.succ
    let v ← (given 0).orElse fun _ => find (subst σ s)
    return Fin.cases v σ

/-- Apply every declared constructor whose arguments have closed values. -/
def inhabit (P : Program) (k : Nat) (found : Inhabited) : Inhabited :=
  (program P.root.entry).profiles.foldl (init := found) fun found e =>
    match arguments (witness P found k) e.2.arguments fun _ => none with
    | none => found
    | some σ =>
      let sort := subst σ e.2.result
      if (found.find sort).isSome then found
      else found ++ [(sort,applyAll σ (.const e.1))]

/-- The values of the variables for which a sort is the given one. -/
def align {m n : Nat} : Term m → Term n → (Fin m → Option (Term n)) →
    Option (Fin m → Option (Term n))
  | .var i,t,σ => match σ i with
    | none => some fun j => if j = i then some t else σ j
    | some u => if u = t then some σ else none
  | .app f x,.app g y,σ => do align x y (← align f g σ)
  | .const c,.const d,σ => if c = d then some σ else none
  | .head u,.head v,σ => if u = v then some σ else none
  | _,_,_ => none

def closed? : {n : Nat} → Term n → Option (Term 0)
  | 0,t => some t
  | _+1,t => lower t >>= closed?

/-- An old term over the arguments of an added name: a closed one, one of
the arguments, or a constructor whose result has the wanted sort. -/
def termOf (P : Program) (found : Inhabited) (k : Nat) {n : Nat} (Γ : Context n) (sort : Term n) :
    Option (Term n) :=
  let given (s : Term n) :=
    ((closed? s).bind fun s => (witness P found k s).map liftClosed) <|>
      ((List.finRange n).find? fun i => decide (Γ.lookup i = s)).map Tm.var
  given sort <|> (program P.root.entry).profiles.findSome? fun e => do
    let σ ← align e.2.result sort fun _ => none
    return applyAll (← arguments given e.2.arguments σ) (.const e.1)

/-- An old name stays. An added one becomes a function of its arguments into
the old terms of its result sort, or keeps its name if none was found. -/
def fill (A B : Program) (found : Inhabited) (k : Nat) (sorts : DeclName → Term 0)
    (c : DeclName) : Term 0 :=
  if isOld A c then .const c else
    match (program B.root.entry).profiles.lookup c with
    | none => .const c
    | some p => match termOf A found k (expandCtx sorts p.arguments) (expand sorts p.result) with
      | none => .const c
      | some t => closeTerm p.arguments t

/-- A typed action on all declared names. The added sorts are filled first,
then the added constructors at the resulting sorts. -/
def wayBack (A B : Program) (k : Nat) : Option (ActionOf B A) :=
  if alone : B.root.judgments.length = 0 then
    let found := (inhabit A k)^[k] []
    let f : MapOf B A := ⟨fill A B found k (fill A B found k .const),
      fun i => absurd i.isLt (by omega)⟩
    if ok : (resolveChecks A.root.entry (OpenAction.checks B.root.signature A.root.signature f)
        k).isSome then
      some ⟨f,OpenAction.checked (by
        obtain ⟨e,read⟩ := Option.isSome_iff_exists.mp ok
        exact (replay_iff _ _).mp ⟨e,resolves _ _ read⟩)⟩
    else none
  else none

end Search

/-! ### Maps that keep every modal statement -/

/-- Every modal statement about a state holds exactly when its image does. -/
def KeepsModalities {A B : Program} (a : ActionOf A B) : Prop :=
  ∀ (φ : PointFormula (displayGraph A)) (x : A.State),
    satPoint (displayGraph A) φ x ↔ satPoint (displayGraph B) (φ.map a.state) (a.state x)

namespace KeepsModalities

variable {A B C : Program}

theorem unit {a : ActionOf A A} (same : a.val = OpenAction.identity A.root.judgments) :
    KeepsModalities a := by
  have fixed : a.state = id := funext fun x => Subtype.ext
    ((congrArg (fun b : MapOf A A => b.point x.val) same).trans (identity_point _))
  intro φ x
  rw [fixed]
  exact iff_of_eq (congrArg (fun ψ => satPoint (displayGraph A) ψ x) φ.map_id.symm)

private theorem composite_point {ds ts us : DependentJudgments.Signature} (f : OpenAction ds ts)
    (g : OpenAction ts us) (x : Motion.Point ds) :
    (f.thenMap g).point x = g.point (f.point x) := by
  have calls : (f.thenMap g).call (n := x.depth) = g.call ∘ f.call :=
    funext (f.composite_call g)
  simp only [OpenAction.point,OpenAction.endpoint,calls,List.map_map]
  simp only [OpenAction.thenMap,ConstantExpansion.expand_andThen]
  exact congrArg (fun Γ => Motion.Point.mk _ Γ _ _) (ConstantExpansion.expandCtx_andThen ..)

theorem join {a : ActionOf A B} {b : ActionOf B C} {c : ActionOf A C} (first : KeepsModalities a)
    (last : KeepsModalities b) (joined : c.val = a.val.thenMap b.val) : KeepsModalities c := by
  have both : c.state = b.state ∘ a.state := funext fun x => Subtype.ext (by
    change c.val.point _ = _
    rw [joined,composite_point]
    rfl)
  intro φ x
  rw [both]
  exact (first φ x).trans ((last _ _).trans (iff_of_eq
    (congrArg (fun ψ => satPoint (displayGraph C) ψ _) (LocalModal.LocalFormula.map_comp _ _ φ))))

/-- Two readings of one presentation have the same steps and equations. -/
theorem reread_graph (A : Program) (f : Motion.Advice) (ok : agrees A f) (x y : A.State) :
    ((displayGraph A).Step x y ↔ (displayGraph (reread A f ok)).Step x y) ∧
      ((displayGraph A).Equiv x y ↔ (displayGraph (reread A f ok)).Equiv x y) := by
  have facts : A.closed = (reread A f ok).closed := funext fun p => propext (closed A f ok p)
  have view : A.view = (reread A f ok).view := by
    funext p
    rcases p with ⟨⟨n,Γ,hs,g⟩,typed⟩
    cases g <;> rfl
  have points : DisplayPointRelated A = DisplayPointRelated (reread A f ok) := by
    funext x y
    refine propext ⟨?_,?_⟩ <;> rintro ⟨n,Γ,hs,ks,e,e',hx,hy,facts,sorts,values⟩
    · exact ⟨n,Γ,hs,ks,e,e',hx,hy,facts,preservesRelated A f ok sorts,
        preservesRelated A f ok values⟩
    · exact ⟨n,Γ,hs,ks,e,e',hx,hy,facts,
        preservesRelated (reread A f ok) A.root.advice A.root.installed sorts,
        preservesRelated (reread A f ok) A.root.advice A.root.installed values⟩
  unfold displayGraph Program.sourceGraph Program.dynamics
  rw [points,facts,view]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- An arrow between two occurrences of one language keeps every statement,
whatever the rules of that language are. -/
theorem identity {a : ActionOf A B} {h : Hop} (read : action h A B = some a.val)
    (yes : identityAt a h) : KeepsModalities a := by
  obtain ⟨⟨⟨_,kept⟩,calls⟩,same⟩ := (by
    simpa only [identityAt,Bool.and_eq_true] using yes :
      ((_ ∧ keepsSymbols a) ∧ ports a) ∧ FamilyReading.Receiving.Installation.same A B)
  have names := unchanged read kept
  obtain ⟨f,ok,rfl⟩ : ∃ f, ∃ ok : agrees A f, B = reread A f ok := ⟨_,_,replace A B same⟩
  have whole : a.val = OpenAction.identity A.root.judgments :=
    OpenAction.ext _ (congrFun names) fun i =>
      ports_eq i _ (of_decide_eq_true (List.all_eq_true.mp calls i (List.mem_finRange i)))
  have states (x : A.State) : a.state x = x := Subtype.ext
    ((congrArg (fun b : MapOf A A => b.point x.val) whole).trans (identity_point _))
  have sides (pol : LocalModal.Polarity) (φ : PointFormula (displayGraph A)) (x : A.State) :
      LocalModal.PointObligations (displayGraph A) (displayGraph (reread A f ok)) a.state pol φ x :=
    ⟨fun x y _ e => by erw [states x,states y]; exact (reread_graph A f ok x y).2.mp e,
      fun x y _ e => (reread_graph A f ok x y).2.mpr (by erw [states x,states y] at e; exact e),
      fun x _ y s => by erw [states x,states y]; exact (reread_graph A f ok x y).1.mp s,
      fun x _ y s => ⟨y,(reread_graph A f ok x y).1.mpr (by erw [states x] at s; exact s),by
        erw [states y]; exact (displayGraph (reread A f ok)).equations.iseqv.refl _⟩⟩
  exact fun φ x => LocalModal.transport_point_iff (sides .pos φ x) (sides .neg φ x)

end KeepsModalities

/-! ### The test -/

section Test

open ConstructorNames (collNilName collConsName)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

variable {A B : Program} {a : ActionOf A B} {h : Hop} {k : Nat}

/-- The way back keeps the old names and the two constructors of every
collection. -/
def keepsOld (r : ActionOf B A) : Bool :=
  ((program A.root.entry).profiles.all fun e => decide (r.val.symbols e.1 = .const e.1)) &&
    [CollType.hashBag,.hashSet,.vec].all fun kind =>
      decide (r.val.symbols (collNilName kind) = .const (collNilName kind)) &&
        decide (r.val.symbols (collConsName kind) = .const (collConsName kind))

/-- The larger language takes no step from an old state that the first one
does not take. The test reads the declarations: the interpretation keeps
every name, both languages are plain, a way back is found, and each rule of
the larger language needs an added name or is sent back to a rule. -/
def conserves (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  openAt a h k && keepsSymbols a && plain A && plain B &&
    (wayBack A B k).any fun r => keepsOld r &&
      (List.finRange B.root.source.sites.length).all (ruleReturns r k)

/-- The two languages are the same, or the second one adds declarations that
no old state can use. -/
def grows (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  identityAt a h || conserves a h k

theorem listed {e : Entry} {c : DeclName} (here : (rules e).constantType c ≠ none) :
    ∃ p, (c,p) ∈ (program e).profiles := by
  change (DependentFormation.extend Tower.rules e.registration.profiles).constantType c ≠ none
    at here
  unfold DependentFormation.extend at here
  dsimp only at here
  cases found : e.registration.profiles.lookup c with
  | none => rw [found] at here; exact absurd rfl here
  | some p =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨p,by change (c,p) ∈ e.registration.profiles; rw [eq]; simp⟩

theorem returns_of_conserves (read : action h A B = some a.val) (yes : conserves a h k) :
    ∃ r : ActionOf B A, Returns a r ∧ ∀ i, ruleReturns r k i := by
  simp only [conserves,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨_,kept⟩,source⟩,target⟩,back⟩ := yes
  obtain ⟨r,_,back⟩ := (Option.any_eq_true _ _).mp back
  obtain ⟨fixed,all⟩ := Bool.and_eq_true_iff.mp back
  obtain ⟨old,heads⟩ := Bool.and_eq_true_iff.mp fixed
  refine ⟨r,⟨plain_sound source,plain_sound target,fun c => congrFun (unchanged read kept) c,
    fun c here => ?_,fun kind => ?_⟩,fun i => List.all_eq_true.mp all i (List.mem_finRange i)⟩
  · obtain ⟨p,mem⟩ := listed here
    exact of_decide_eq_true (List.all_eq_true.mp old _ mem)
  · have both := List.all_eq_true.mp heads kind (by cases kind <;> simp)
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨of_decide_eq_true one,of_decide_eq_true two⟩

/-- Every modal statement about a state keeps its truth value when the
language grows. -/
theorem modal_of_grows (read : action h A B = some a.val) (yes : grows a h k) :
    KeepsModalities a := by
  rcases Bool.or_eq_true_iff.mp yes with same | more
  · exact .identity read same
  · obtain ⟨r,back,all⟩ := returns_of_conserves read more
    have strict : openAt a h k := by
      simp only [conserves,Bool.and_eq_true] at more
      exact more.1.1.1.1
    exact back.modal all (Positive.atScale (maps_step read strict))

end Test

/-! ### Controls -/

namespace Controls

open ConservativeGrowth.Controls.FlatGrowth
open ConstructorNames (collNil collLit)
open FamilyReading (Vertex)

def place : Vertex := ⟨[],⟨"FlatGrowth","Base",.symbol "relations"⟩⟩

/-- The interpretation in which nothing is written. Every name stays itself. -/
def nothing : Hop := ⟨place,place,.symbol "interpret",[],[],[],[]⟩

def verdict (v w : Variant) : Option Bool :=
  (FamilyReading.Receiving.atRank nothing (prog v) (prog w) 12).map fun a => grows a nothing 12

section Verdicts
set_option maxRecDepth 100000

/-- A new constant. -/
theorem idle_accepted : verdict .base .idle = some true := by kernel_reflexivity

/-- A new constructor whose argument is a collection. -/
theorem shared_accepted : verdict .base .shared = some true := by kernel_reflexivity

/-- One language with a rule that chooses a member freely. -/
theorem same_accepted : verdict .loose .loose = some true := by kernel_reflexivity

/-- A new rule on an old bag. -/
theorem loose_refused : verdict .base .loose = some false := by kernel_reflexivity

/-- The rule that chooses a member freely can choose the new constant. By
`looseToLooseIdle_box_fails_displayGraph` no old state displays the result. -/
theorem choice_refused : verdict .loose .looseIdle = some false := by kernel_reflexivity

end Verdicts

private theorem valid_of {e : Entry} {cs : List Check} (ok : (resolveChecks e cs 14).isSome) :
    Valid e cs := by
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp ok
  exact (replay_iff _ _).mp ⟨_,resolves _ _ read⟩

/-- Choose the member `A` for the empty bag. -/
def chosen : Assignment 2 0 := Fin.cases (collNil .hashBag tmT) (Fin.cases tmA Fin.elim0)

theorem chosen_formed : (resolveChecks looseProgram.root.entry
    (Motion.applyAt chooseScheme .nil [] chosen).obligations.checks 14).isSome = true := by
  kernel_reflexivity

/-- With the new rule the empty bag takes in a member. -/
theorem loose_moves :
    looseProgram.sourceGraph.Step (bagEmptyState .loose) (bagAState .loose) := by
  let q : Query looseProgram.root :=
    ⟨0,.nil,[],.step ⟨tmT,tmBag (collNil .hashBag tmT)⟩ ⟨tmT,tmBag (collLit .hashBag tmT [tmA])⟩⟩
  have typed : Motion.Typed looseProgram.root q :=
    (Motion.step_points looseProgram.root rfl).mpr ⟨bagEmpty_formed .loose,bagA_formed .loose⟩
  have done : looseProgram.closed ⟨q,typed⟩ := Program.closed_by_instance
    ⟨⟨3,by decide⟩,0,.nil,[],chosen,rfl,rfl,valid_of chosen_formed,fun _ mem => by cases mem⟩
  exact ⟨_,_,.refl _,⟨⟨q,typed⟩,(looseProgram.view_step _ _ _).mpr rfl,done⟩,.refl _⟩

/-- The empty bag is at rest in the first language and moves in the second.
No interpretation that keeps the names keeps this statement. -/
theorem loose_changes (a : ActionOf baseProgram looseProgram)
    (kept : ∀ c, a.val.symbols c = .const c) : ¬KeepsModalities a := by
  intro keeps
  have rest := (keeps (.box .bot) (bagEmptyState .base)).mp
    fun y moves => (base_bagEmpty_dead_display y moves).elim
  have there : a.state (bagEmptyState .base) = bagEmptyState .loose := Subtype.ext (by
    change a.val.point ⟨0,.nil,[],⟨tmT,tmBag (collNil .hashBag tmT)⟩⟩ = _
    simp only [OpenAction.point,OpenAction.endpoint,funext kept,OpenAction.identity_ctx,
      ConstantExpansion.expand_identity,List.map_nil]
    rfl)
  rw [there] at rest
  exact rest _ (sourceStep_to_displayStep loose_moves)

end Controls

end Mettapedia.GSLT.Compilation.Correctness.Observations.Growth

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.Compilation.Correctness.Observations
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Growth (KeepsModalities)
open IndCompiler.Contextual
open Receiving (Plan ActionOf)

theorem Modal.Question.agree {A B : Program} (m : Modal.Question A) {a : ActionOf A B}
    (keeps : KeepsModalities a) : (m.image a).holds ↔ m.holds := by
  have move := keeps m.body m.focus
  cases sign : m.sign <;> simp only [Question.holds,Question.image,sign]
  · exact move.symm
  · exact not_congr move.symm

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat} {plan : Plan n}
  {D : TypedDiagram r lookup plan}

/-- Each arrow of the route passes the test. -/
def Visit.grows (v : D.Visit) (k : Nat) : Bool :=
  v.via.links.all fun l => Growth.grows l.action l.written k

theorem Visit.modalities (v : D.Visit)
    (each : ∀ l ∈ v.via.links, ∃ k, Growth.grows l.action l.written k) :
    KeepsModalities v.via.action :=
  Reindexing.along _ (M := KeepsModalities) (fun _ => .unit rfl) (fun _ _ f g => f.join g rfl)
    _ _ _ _ _ v.selected fun l mem =>
      let ⟨_,yes⟩ := each l mem
      Growth.modal_of_grows l.read yes

/-- The answer at the receiver is the answer at the origin, whatever the
question. No condition on the formula is left. -/
theorem Observation.agree (o : D.Observation) {k : Nat} (yes : o.visit.grows k) :
    o.ask.holds ↔ o.question.holds :=
  o.question.agree (o.visit.modalities fun l mem => ⟨k,List.all_eq_true.mp yes l mem⟩)

/-- The same for the answers that the local calls of the two languages give. -/
theorem Observation.executes_iff (o : D.Observation) {k : Nat} (yes : o.visit.grows k)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    o.ask.executes W z prior ↔ o.question.executes W z prior :=
  (o.ask.meaning W z prior).trans ((o.agree yes).trans (o.question.meaning W z prior).symm)

end TypedDiagram

#print axioms Growth.modal_of_grows
#print axioms TypedDiagram.Observation.agree
#print axioms TypedDiagram.Observation.executes_iff

end Mettapedia.GSLT.FamilyInterpretation
