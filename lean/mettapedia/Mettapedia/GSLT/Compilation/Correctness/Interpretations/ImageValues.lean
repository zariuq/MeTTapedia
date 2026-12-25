module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ImageCorrespondence
public import Mettapedia.GSLT.Compilation.Correctness.SettledNames
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveConstantInterpretation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Renaming

/-!
# Different values have different images

Each typed term in normal form corresponds to a normal form of its image.
The types are used for this. A constant that goes to a template has a type
that ends in a constant sort, so it never has more arguments than this type
has fields. In a term that can be written it has no fewer, so a template gets
exactly its fields and computes to one of its instances.

So two typed terms display each other as soon as their images do. The terms
may have different types, and may be typed in different contexts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConversionCoherence (StepStar stepStar_implies_conv)
open ConstantExpansion (Bodies TypedInterpretation)
open FormationSensitive (Typing Judgment ContextFormation)
open TypedEquality.StrongNormalization (betaNormal isAbstraction isTuple betaNormal_rename
  ReducesStar RootReflectsRename reducesStar_subst_args)
open TemplateInstances

local notation "expand" => ConstantExpansion.expand

variable {b : Bodies Tower.Head} {T U : Theory} {e : Entry} {L : List CollectionLaw} {m n : Nat}

private theorem both {x y : Bool} (hx : x) (hy : y) : x && y := Bool.and_eq_true_iff.mpr ⟨hx,hy⟩

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

private theorem no {p : Prop} (h : false = true) : p := nomatch h

/-! ### A constant has no more arguments than its type has fields -/

theorem arguments_subst {A : Term m} {s : DeclName} : ∀ {n : Nat} (σ : Sub Tower.Head m n),
    final A = some (.constant s) → arguments (subst σ A) = arguments A := by
  induction A with
  | pi D C _ ih => exact fun σ h => congrArg (· + 1) (ih (liftSub σ) h)
  | app | const => exact fun _ _ => rfl
  | _ => intro _ _ h; cases h

private theorem shape_head {t : Term n} {c : DeclName} (h : headName? t = some c) :
    ∃ k, shape t = some (.constant c k) := by
  induction t with
  | const d =>
    obtain rfl := Option.some.inj h
    exact ⟨0,rfl⟩
  | app f x ih _ =>
    obtain ⟨k,seen⟩ := ih h
    exact ⟨k+1,by simp only [shape,seen,Option.bind_some,Shape.applied]⟩
  | _ => cases h

/-- A type that ends in a constant is a product with this end or is the
constant with arguments. -/
private theorem constant_end {A : Term n} {s : DeclName} (h : final A = some (.constant s)) :
    (∃ D C, A = .pi D C ∧ final C = some (.constant s)) ∨ ∃ k, HasShape (.constant s k) A := by
  cases A with
  | pi D C => exact .inl ⟨D,C,rfl,h⟩
  | const c =>
    obtain rfl := Final.constant.inj (Option.some.inj h)
    exact .inr ⟨0,.of_eq rfl⟩
  | app f x =>
    obtain ⟨c,named,same⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := Final.constant.inj same
    obtain ⟨k,seen⟩ := shape_head (t := .app f x) named
    exact .inr ⟨k,.of_eq seen⟩
  | _ => cases h

/-- What the type of a constant with arguments still asks for. -/
theorem spine_type {c s : DeclName} {A : Term 0} (declared : (rules e).constantType c = some A)
    (ends : final A = some (.constant s)) {Γ : Context n} : ∀ {j : Nat} {σ : Fin j → Term n}
    {B : Term n}, Typing (rules e) Γ (spine (.const c) j σ) B →
      ∃ A', arguments A' + j = arguments A ∧ final A' = some (.constant s) ∧
        TypeAdjustment (rules e) A' B
  | 0, _, B, typing => by
    obtain ⟨A',found,go⟩ := typing.toRaw.constantGeneration
    obtain rfl := Option.some.inj (declared.symm.trans found)
    rw [closed_subst A fun i => i.elim0] at go
    exact ⟨_,arguments_subst _ ends,final_subst _ _ ends,go⟩
  | j+1, σ, B, typing => by
    obtain ⟨D,C,function,_,go,_⟩ := typing.appGeneration
    obtain ⟨A',size,last,above⟩ := spine_type declared ends function
    rcases constant_end last with ⟨D',C',rfl,last⟩ | ⟨k,constant⟩
    · have here : arguments (inst0 (σ 0) C') = arguments C' := arguments_subst _ last
      change arguments C' + 1 + j = _ at size
      exact ⟨inst0 (σ 0) C',by omega,final_subst _ _ last,
        .trans (.conversion ((product_adjust above).2.substitute (subst0 (σ 0)))) go⟩
    · exact nomatch (constant.adjust above).unique (.pi _ _)

/-! ### Normal forms of instances -/

private theorem applyLaws_rename {v : Ren n m} (hv : Function.Injective v) (t : Term n) :
    applyLaws L (rename v t) = rename v (applyLaws L t) := by
  rw [← relabel_variables,← relabel_variables]
  exact (applyLaws_relabel (Relabels.variables L) hv (within_all t)).1

private theorem named_plain {t : Term n} {c : DeclName} (h : headName? t = some c) :
    isAbstraction t = false ∧ isTuple t = false := by cases t <;> first | exact ⟨rfl,rfl⟩ | cases h

/-- An instance that is typed has a normal form in which the part that stays
is still there, with the normal forms of the fields. -/
theorem fits_normal {p : Term m} : ∀ {n : Nat} {ρ : Fin m → Term n}
    {S : Fin m → Term n → Prop} {Γ : Context n} {A : Term n},
    (∀ i v, ReducesStar Tower.rules (ρ i) v → betaNormal v → S i (applyLaws L v)) →
    Judgment (rules e) Γ (subst ρ p) A →
      ∃ v, ReducesStar Tower.rules (subst ρ p) v ∧ betaNormal v ∧ fits L p S (applyLaws L v) ∧
        (firm L p → headName? v = headName? p ∧ headName? (applyLaws L v) = headName? p) := by
  induction p with
  | var i =>
    intro n ρ S Γ A each typed
    obtain ⟨v,steps,normal,_⟩ := typed_reduces typed
    exact ⟨v,steps,normal,each i v steps normal,fun h => nomatch h⟩
  | const c => exact fun _ _ => ⟨.const c,.refl,rfl,fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
  | app f x hf hx =>
    intro n ρ S Γ A each typed
    by_cases hard : firm L f
    · obtain ⟨D,C,function,given,_,_⟩ := typed.typing.appGeneration
      obtain ⟨g,sg,ng,fg,heads⟩ := hf each ⟨typed.context,function⟩
      obtain ⟨y,sy,ny,fy,_⟩ := hx each ⟨typed.context,given⟩
      obtain ⟨one,two⟩ := heads hard
      obtain ⟨c,named,_⟩ := firm.head hard
      have same : applyLaws L (.app g y) = .app (applyLaws L g) (applyLaws L y) :=
        useLaw_plain fun d h => firm.free hard d (two.symm.trans h)
      refine ⟨.app g y,.app sg sy,both (both ng ?_) ny,?_,fun _ => ⟨one,?_⟩⟩
      · rw [(named_plain (one.trans named)).1]
        rfl
      · rw [same]
        exact fun _ => ⟨_,_,rfl,fg,fy⟩
      · rw [same]
        exact two
    · obtain ⟨v,steps,normal,_⟩ := typed_reduces typed
      exact ⟨v,steps,normal,fun h => absurd h hard,fun h => absurd h hard⟩
  | lam q ih =>
    intro n ρ S Γ A each typed
    obtain ⟨D,C,_,formed,_,body,_⟩ := typed.typing.lamGeneration
    obtain ⟨_,_,_,domain,univ,_⟩ := formed.piFormation
    obtain ⟨v,steps,normal,seen,_⟩ := ih (S := under S) (ρ := liftSub ρ) (fun i w red nw => by
      cases i using Fin.cases with
      | zero => trivial
      | succ i =>
        obtain ⟨w,back,rfl⟩ := ReducesStar.rename_inv (R := Tower.rules) RootReflectsRename.empty
          (ρ := wk) (t := ρ i) red
        rw [betaNormal_rename] at nw
        exact ⟨applyLaws L w,applyLaws_rename (Fin.succ_injective n) w,each i w back nw⟩)
      ⟨.snoc typed.context domain univ,body⟩
    exact ⟨.lam v,.lam steps,normal,⟨_,rfl,seen⟩,fun h => nomatch h⟩
  | _ =>
    intro n ρ S Γ A _ typed
    obtain ⟨v,steps,normal,_⟩ := typed_reduces typed
    exact ⟨v,steps,normal,trivial,fun h => nomatch h⟩

/-! ### Each normal term corresponds to a normal form of its image -/

private theorem expand_spine (f : Term n) : ∀ {k : Nat} (σ : Fin k → Term n),
    expand b (spine f k σ) = spine (expand b f) k fun i => expand b (σ i)
  | 0, _ => rfl
  | _+1, σ => congrArg (Tm.app · (expand b (σ 0))) (expand_spine f fun i => σ i.succ)

/-- The laws leave the constant at the head of a function where it is. -/
private theorem applied_head (ok : typedLaws T) (coh : coherent (laws T)) (t : Term n) :
    ∀ {Γ : Context n} {A : Term n}, Typing (rules T.entry) Γ t A → NoSort A →
      headName? (applyLaws (laws T) t) = headName? t := by
  induction t with
  | app g x hg _ =>
    intro Γ A typing other
    rw [applied_app ok coh typing other]
    obtain ⟨D,C,function,_⟩ := typing.appGeneration
    exact hg function (.pi D C)
  | _ => exact fun _ _ => rfl

private theorem declared_known {c : DeclName} {A : Term 0}
    (declared : (rules e).constantType c = some A) : Known e c := by
  change (DependentFormation.extend Tower.rules e.registration.profiles).constantType c = _
    at declared
  unfold DependentFormation.extend at declared
  dsimp only at declared
  cases found : e.registration.profiles.lookup c with
  | none => rw [found] at declared; cases declared
  | some p =>
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
    refine .inl (List.mem_map.mpr ⟨(c,p),?_,rfl⟩)
    change (c,p) ∈ e.registration.profiles
    rw [eq]
    simp

/-- A normal form of the image that corresponds to the term. -/
private def Good (b : Bodies Tower.Head) (T U : Theory) (x : Term n) : Prop :=
  ∃ y, ReducesStar Tower.rules (expand b x) y ∧ betaNormal y ∧
    Sent b T U (applyLaws (laws T) x) (applyLaws (laws U) y) ∧
    (isAbstraction y → isAbstraction x) ∧ (isTuple y → isTuple x)

section Exists

variable {own : DeclName → Prop} (keeps : KeepsValues own b T U)
  (action : TypedInterpretation (rules T.entry) (rules U.entry) b)

include keeps action

private theorem good_template {c : DeclName} {p : Term (needs T.entry c)} (h : Templated b T c p)
    {j : Nat} (size : j = needs T.entry c) {σ : Fin j → Term n} {Γ : Context n} {A : Term n}
    (typed : Judgment (rules T.entry) Γ (spine (.const c) _ σ) A) (each : ∀ i, Good b T U (σ i)) :
    Good b T U (spine (.const c) _ σ) := by
  subst size
  choose y steps normal sent _ _ using each
  have go : ReducesStar Tower.rules (expand b (spine (.const c) _ σ)) (subst y p) := by
    rw [expand_spine]
    exact (opened_steps h.2.2 fun i => expand b (σ i)).trans (reducesStar_subst_args p steps)
  have formed := OperatorSubstitution.preserves (action.judgment typed) go.steps
  obtain ⟨v,more,nv,seen,heads⟩ := fits_normal (L := laws U)
    (S := fun i t => t = applyLaws (laws U) (y i)) (fun i w red _ => by
      rw [betaNormal.steps rfl (normal i) red]) formed
  have whole : ReducesStar Tower.rules _ v := go.trans more
  have free : lawAt (laws T) c = none := by
    cases found : lawAt (laws T) c with
    | none => rfl
    | some o =>
      obtain ⟨mem,rfl⟩ := lawAt_some found
      obtain ⟨_,d,renamed⟩ := keeps.named o mem _ List.mem_cons_self
      exact absurd renamed.2 (h.2.1 d)
  obtain ⟨hard,_⟩ := keeps.shown c p h
  obtain ⟨_,named,_⟩ := firm.head hard
  obtain ⟨plain,single⟩ := named_plain ((heads hard).1.trans named)
  refine ⟨v,whole,nv,?_,fun h => ?_,fun h => ?_⟩
  · have shown := ((displays_applyLaws T (spine (.const c) _ σ)).sent keeps.kept keeps.fixed).symm
    rw [applyLaws_spine free] at shown ⊢
    exact .template rfl h seen sent (shown.trans
      (.trans (.computation (stepStar_implies_conv whole.steps)) (displays_applyLaws U v)))
  · rw [plain] at h
    cases h
  · rw [single] at h
    cases h

omit keeps action in
private theorem no_spine {x : Term n} (none : headName? x = none) {c : DeclName} {j : Nat}
    {σ : Fin j → Term n} (form : x = spine (.const c) j σ) : False := by
  rw [form,headName_spine] at none
  cases none

private theorem good {Γ : Context n} {x A : Term n} (typing : Typing (rules T.entry) Γ x A) :
    ContextFormation (rules T.entry) Γ → betaNormal x → ∀ W k, filled (needs T.entry) W k x →
      (∀ c p j σ, Templated b T c p → x = spine (.const c) j σ → ∀ i, Good b T U (σ i)) ∧
      (k = [] ∨ Plain b x → Good b T U x) := by
  induction typing with
  | headType _ =>
    exact fun _ _ _ _ _ => ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,
      fun _ => ⟨_,.refl,rfl,.head _,fun h => h,fun h => h⟩⟩
  | var _ =>
    exact fun _ _ _ _ _ => ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,
      fun _ => ⟨_,.refl,rfl,.var _,fun h => h,fun h => h⟩⟩
  | @const _ Γ name type u declared formed univ _ =>
    intro context _ W k full
    refine ⟨fun c p j σ _ form => ?_,fun allowed => ?_⟩
    · cases j with
      | zero => exact fun i => i.elim0
      | succ j => cases form
    · have known := declared_known declared
      by_cases plain : ∃ d, b name = .const d
      · obtain ⟨d,same⟩ := plain
        refine ⟨.const d,?_,rfl,.const ⟨known,same⟩,fun h => h,fun h => h⟩
        change ReducesStar Tower.rules (liftClosed (b name)) _
        rw [same]
        exact .refl
      · obtain ⟨p,h⟩ := (keeps.total name known).resolve_left plain
        obtain rfl := allowed.resolve_right fun here => plain (here name rfl)
        have none : needs T.entry name = 0 :=
          Nat.le_zero.mp (of_decide_eq_true (parts full).1)
        exact good_template keeps action h none.symm (σ := fun i => i.elim0)
          ⟨context,.const declared formed univ⟩ fun i => i.elim0
  | piForm _ univ _ _ _ one two =>
    intro context normal W k full
    obtain ⟨y,sy,ny,ty,_⟩ := (one context (parts normal).1 _ [] (parts full).1).2 (.inl rfl)
    obtain ⟨z,sz,nz,tz,_⟩ := (two (.snoc context ‹_› univ) (parts normal).2 _ []
      (parts full).2).2 (.inl rfl)
    exact ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.pi y z,.pi sy sz,
      both ny nz,.pi ty tz,no,no⟩⟩
  | sigmaForm _ univ _ _ _ one two =>
    intro context normal W k full
    obtain ⟨y,sy,ny,ty,_⟩ := (one context (parts normal).1 _ [] (parts full).1).2 (.inl rfl)
    obtain ⟨z,sz,nz,tz,_⟩ := (two (.snoc context ‹_› univ) (parts normal).2 _ []
      (parts full).2).2 (.inl rfl)
    exact ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.sigma y z,.sigma sy sz,
      both ny nz,.sigma ty tz,no,no⟩⟩
  | lamIntro formed _ _ _ body =>
    intro context normal W k full
    obtain ⟨_,_,_,domain,univ,_⟩ := formed.piFormation
    obtain ⟨y,sy,ny,ty,_⟩ := (body (.snoc context domain univ) normal _ [] full).2 (.inl rfl)
    exact ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.lam y,.lam sy,ny,
      .lam ty,fun _ => rfl,no⟩⟩
  | pairIntro _ _ _ _ _ one two =>
    intro context normal W k full
    obtain ⟨y,sy,ny,ty,_⟩ := (one context (parts normal).1 _ [] (parts full).1).2 (.inl rfl)
    obtain ⟨z,sz,nz,tz,_⟩ := (two context (parts normal).2 _ [] (parts full).2).2 (.inl rfl)
    exact ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.pair y z,.pair sy sz,
      both ny nz,.pair ty tz,no,fun _ => rfl⟩⟩
  | fstElim _ ih =>
    intro context normal W k full
    obtain ⟨np,plain⟩ := parts normal
    obtain ⟨y,sy,ny,ty,_,tuple⟩ := (ih context np _ [] full).2 (.inl rfl)
    refine ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.fst y,.fst sy,
      both ny ?_,.fst ty,no,no⟩⟩
    cases seen : isTuple y with
    | false => rfl
    | true => rw [tuple seen] at plain; cases plain
  | sndElim _ ih =>
    intro context normal W k full
    obtain ⟨np,plain⟩ := parts normal
    obtain ⟨y,sy,ny,ty,_,tuple⟩ := (ih context np _ [] full).2 (.inl rfl)
    refine ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.snd y,.snd sy,
      both ny ?_,.snd ty,no,no⟩⟩
    cases seen : isTuple y with
    | false => rfl
    | true => rw [tuple seen] at plain; cases plain
  | idForm _ _ _ _ one two three =>
    intro context normal W k full
    obtain ⟨n₁,n₂⟩ := parts normal
    obtain ⟨n₂,n₃⟩ := parts n₂
    obtain ⟨f₁,f₃⟩ := parts full
    obtain ⟨f₁,f₂⟩ := parts f₁
    obtain ⟨x,sx,nx,tx,_⟩ := (one context n₁ _ [] f₁).2 (.inl rfl)
    obtain ⟨y,sy,ny,ty,_⟩ := (two context n₂ _ [] f₂).2 (.inl rfl)
    obtain ⟨z,sz,nz,tz,_⟩ := (three context n₃ _ [] f₃).2 (.inl rfl)
    exact ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.id x y z,.id sx sy sz,
      both nx (both ny nz),.id tx ty tz,no,no⟩⟩
  | reflIntro _ ih =>
    intro context normal W k full
    obtain ⟨y,sy,ny,ty,_⟩ := (ih context normal _ [] full).2 (.inl rfl)
    exact ⟨fun _ _ _ _ _ form => (no_spine rfl form).elim,fun _ => ⟨.refl y,.refl' sy,ny,
      .refl ty,no,no⟩⟩
  | cumul _ _ ih => exact ih
  | conv _ _ _ _ ih _ => exact ih
  | @appElim _ Γ g a A C function given left right =>
    intro context normal W k full
    obtain ⟨front,na⟩ := parts normal
    obtain ⟨ng,plain⟩ := parts front
    obtain ⟨fg,fa⟩ := parts full
    obtain ⟨inner,goodg⟩ := left context ng W (_ :: k) fg
    have gooda := (right context na W [] fa).2 (.inl rfl)
    have fields : ∀ c p j σ, Templated b T c p → Tm.app g a = spine (.const c) j σ →
        ∀ i, Good b T U (σ i) := by
      intro c p j σ h form
      cases j with
      | zero => cases form
      | succ j =>
        obtain ⟨one,two⟩ := Tm.app.inj form
        refine Fin.forall_fin_succ.mpr ⟨two ▸ gooda,inner c p j _ h one⟩
    refine ⟨fields,fun allowed => ?_⟩
    by_cases renamed : Plain b g
    · obtain ⟨y,sy,ny,ty,open_,_⟩ := goodg (.inr renamed)
      obtain ⟨z,sz,nz,tz,_,_⟩ := gooda
      have last := OperatorSubstitution.preserves (action.judgment ⟨context,given⟩) sz.steps
      refine ⟨.app y z,.app sy sz,both (both ny ?_) nz,?_,no,no⟩
      · cases seen : isAbstraction y with
        | false => rfl
        | true => rw [open_ seen] at plain; cases plain
      · refine Sent.useLaw keeps ty tz (fun c named => renamed c ?_)
          (typed_settled keeps.types.1 keeps.source.2 given na)
          (typed_settled keeps.types.2 keeps.target.2 last.typing nz)
        rw [← applied_head keeps.types.1 keeps.source.2 g function (.pi A C)]
        exact named
    · obtain ⟨c,named,other⟩ : ∃ c, headName? g = some c ∧ ¬ ∃ d, b c = .const d := by
        simpa only [Plain,not_forall,exists_prop] using renamed
      obtain rfl := allowed.resolve_right fun here => renamed here
      obtain ⟨j,σ,form⟩ := exists_spine (x := .app g a) named
      have whole : Typing (rules T.entry) Γ (spine (.const c) j σ) (inst0 a C) := by
        rw [← form]
        exact .appElim function given
      have known : Known T.entry c := by
        have (k : Nat) (τ : Fin k → Term _) : ∀ {B : Term _},
            Typing (rules T.entry) Γ (spine (.const c) k τ) B →
              ∃ A, (rules T.entry).constantType c = some A := by
          induction k with
          | zero =>
            intro B typing
            obtain ⟨A,found,_⟩ := typing.toRaw.constantGeneration
            exact ⟨A,found⟩
          | succ k ih =>
            intro B typing
            obtain ⟨_,_,inner,_⟩ := typing.appGeneration
            exact ih _ inner
        obtain ⟨_,found⟩ := this j σ whole
        exact declared_known found
      obtain ⟨p,h⟩ := (keeps.total c known).resolve_left other
      obtain ⟨B,s,declared,last⟩ := keeps.ends c p h
      obtain ⟨_,size,_,_⟩ := spine_type declared last whole
      obtain ⟨⟨i,given_,front⟩,_⟩ := filled_spine (form ▸ full : filled (needs T.entry) W []
        (spine (.const c) j σ))
      have enough : needs T.entry c ≤ i.length := of_decide_eq_true (parts front).1
      rw [given_,List.length_nil,Nat.zero_add] at enough
      have total : needs T.entry c = arguments B := by
        simp only [needs,declared,Option.map_some,Option.getD_some]
      rw [form]
      exact good_template keeps action h (by omega) ⟨context,whole⟩ (fields c p _ σ h form)

/-- A typed term in normal form corresponds to a normal form of its image, also if its
collections end in variables. -/
theorem image_normal {Γ : Context n} {x A : Term n} (typed : Judgment (rules T.entry) Γ x A)
    (normal : betaNormal x) {W : Fin n → Bool} (full : filled (needs T.entry) W [] x) :
    ∃ y, ReducesStar Tower.rules (expand b x) y ∧ betaNormal y ∧
      Sent b T U (applyLaws (laws T) x) (applyLaws (laws U) y) := by
  obtain ⟨y,steps,ny,sent,_⟩ := (good keeps action typed.typing typed.context normal _ [] full).2
    (.inl rfl)
  exact ⟨y,steps,ny,sent⟩

/-! ### The images decide -/

omit keeps action in
private theorem within_subst {known : DeclName → Prop} {t : Term m} : ∀ {n : Nat}
    {σ : Sub Tower.Head m n}, Within known t → (∀ i, Within known (σ i)) →
      Within known (subst σ t) := by
  induction t with
  | var i => exact fun _ h => h i
  | const | head => exact fun h _ => h
  | app f x hf hx | pair f x hf hx => exact fun h each => ⟨hf h.1 each,hx h.2 each⟩
  | fst x ih | snd x ih | refl x ih => exact fun h each => ih h each
  | id A x y hA hx hy => exact fun h each => ⟨hA h.1 each,hx h.2.1 each,hy h.2.2 each⟩
  | lam q ih =>
    intro n σ h each
    refine ih h fun i => ?_
    cases i using Fin.cases with
    | zero => trivial
    | succ i => exact within_iff.mpr fun c mem => within_iff.mp (each i) c (by
        simpa [liftSub] using mem)
  | pi A B hA hB | sigma A B hA hB =>
    intro n σ h each
    refine ⟨hA h.1 each,hB h.2 fun i => ?_⟩
    cases i using Fin.cases with
    | zero => trivial
    | succ i => exact within_iff.mpr fun c mem => within_iff.mp (each i) c (by
        simpa [liftSub] using mem)

omit keeps action in
private theorem within_step {known : DeclName → Prop} {t u : Term n}
    (step : StepCore Tower.rules.computation Tower.rules.headEq t u) :
    Within known t → Within known u := by
  induction step with
  | betaPi body a =>
    exact fun h => within_subst h.1 (Fin.forall_fin_succ.mpr ⟨h.2,fun _ => trivial⟩)
  | betaSigmaFst => exact fun h => h.1
  | betaSigmaSnd => exact fun h => h.2
  | head => exact fun h => h
  | root bad => exact bad.elim
  | congPiDom _ ih | congSigmaDom _ ih | congAppFun _ ih | congPairFst _ ih =>
    exact fun h => ⟨ih h.1,h.2⟩
  | congPiCod _ ih | congSigmaCod _ ih | congAppArg _ ih | congPairSnd _ ih =>
    exact fun h => ⟨h.1,ih h.2⟩
  | congIdTy _ ih => exact fun h => ⟨ih h.1,h.2⟩
  | congIdLeft _ ih => exact fun h => ⟨h.1,ih h.2.1,h.2.2⟩
  | congIdRight _ ih => exact fun h => ⟨h.1,h.2.1,ih h.2.2⟩
  | congLam _ ih | congFst _ ih | congSnd _ ih | congRefl _ ih => exact ih

omit keeps action in
theorem within_steps {known : DeclName → Prop} {t u : Term n} (steps : StepStar Tower.rules t u)
    (h : Within known t) : Within known u := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact within_step step ih

omit action in
/-- Applying the laws brings no constant that is shared. -/
theorem within_applied {t : Term n} (h : Within own t) :
    Within own (applyLaws (laws T) t) := by
  have all := Relabels.variables (laws T)
  have here : Relabels (fun c => c) own (fun _ => False) (laws T) (laws T) :=
    { injective := fun _ _ _ _ same => same
      empty := fun c _ => all.empty c trivial
      cell := fun c _ => all.cell c trivial
      law := fun c _ => all.law c trivial
      unit := fun c _ => all.unit c trivial
      parts := fun o mem => by
        have each {c : DeclName}
            (inside : c ∈ o.carrier ::
              (ConstantExpansion.constantNames o.element ++ o.unit.toList)) :
            own c := (keeps.named o mem c inside).1
        exact ⟨each List.mem_cons_self,within_iff.mpr fun c inside =>
          each (List.mem_cons_of_mem _ (List.mem_append_left _ inside)),fun u named =>
          each (List.mem_cons_of_mem _ (List.mem_append_right _ (Option.mem_toList.mpr named)))⟩ }
  exact (applyLaws_relabel here (v := idRen) (fun _ _ same => same) h).2

omit action in
/-- A typed term with own constants only computes to a value with own constants only. So has
each term that displays it, once the laws are applied and nothing is left to compute. -/
theorem within_related {Γ : Context n} {x y A : Term n} (typed : Judgment (rules T.entry) Γ x A)
    (within : Within own x) (shown : Related T y x)
    (calm : settled (laws T) (applyLaws (laws T) y)) : Within own (applyLaws (laws T) y) := by
  obtain ⟨v,steps,normal,formed⟩ := typed_reduces typed
  have still := typed_settled keeps.types.1 keeps.source.2 formed.typing normal
  have alike := same_of_related keeps.source.1 keeps.source.2 calm still
    ((displays_applyLaws T y).symm.trans (shown.trans
      (.trans (.computation (stepStar_implies_conv steps.steps)) (displays_applyLaws T v))))
  exact (same_within alike).mpr (within_applied keeps (within_steps steps.steps within))

/-- Two typed terms that can be written display each other as soon as their images do, if
the constants of one of them share their image with no other constant. -/
theorem related_of_images {Γ Δ : Context n} {x y A B : Term n}
    (hx : Judgment (rules T.entry) Γ x A) (hy : Judgment (rules T.entry) Δ y B)
    (fx : written T x) (fy : written T y) (mine : Within own y)
    (same : Related U (expand b x) (expand b y)) : Related T x y := by
  obtain ⟨v,sv,nv,tv⟩ := typed_reduces hx
  obtain ⟨w,sw,nw,tw⟩ := typed_reduces hy
  obtain ⟨t,st,nt,one⟩ := image_normal keeps action tv nv (filled_steps sv.steps fx)
  obtain ⟨u,su,nu,two⟩ := image_normal keeps action tw nw (filled_steps sw.steps fy)
  have left : Related T x (applyLaws (laws T) v) :=
    .trans (.computation (stepStar_implies_conv sv.steps)) (displays_applyLaws T v)
  have right : Related T y (applyLaws (laws T) w) :=
    .trans (.computation (stepStar_implies_conv sw.steps)) (displays_applyLaws T w)
  have ct := typed_settled keeps.types.2 keeps.target.2
    (OperatorSubstitution.preserves (action.judgment tv) st.steps).typing nt
  have cu := typed_settled keeps.types.2 keeps.target.2
    (OperatorSubstitution.preserves (action.judgment tw) su.steps).typing nu
  have image : Related U (applyLaws (laws U) t) (applyLaws (laws U) u) :=
    one.related.symm.trans ((left.sent keeps.kept keeps.fixed).symm.trans
      (same.trans ((right.sent keeps.kept keeps.fixed).trans two.related)))
  have equal := (Values.same_iff ct cu).mp
    (same_of_related keeps.target.1 keeps.target.2 ct cu image)
  exact left.trans ((Sent.injective keeps _ (Nat.lt_succ_self _)
    (within_applied keeps (within_steps sw.steps mine)) one two
    (typed_settled keeps.types.1 keeps.source.2 tv.typing nv)
    (typed_settled keeps.types.1 keeps.source.2 tw.typing nw) ct cu equal).trans right.symm)

end Exists

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
