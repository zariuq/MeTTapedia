module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccess
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyArgumentTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Validity

/-!
# Typing an induction hypothesis at a selected child

A child may be hidden in a dependent pair or lie behind any number of
function arguments. A valid route specifies a position; typing also
requires the inputs to belong to the successive domains at that position.
The result mentions the child and its own indices. The family of results
does not occur in the test on the route.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths

variable {H : Type} {n m : Nat} {R : Rules H} {Γ : Ctx H n}
    {name : DeclName} {arity : Nat} {q : Shape} {t v : Tm H n} {r : Route H n}

inductive Inputs (R : Rules H) (Γ : Ctx H n) : Shape → Tm H n → Tm H n → Route H n → Prop where
  | here {D x} : Inputs R Γ .child D x .here
  | first {a b q s v r} : Inputs R Γ q a (.fst v) r →
      Inputs R Γ (.split q s) (.sigma a b) v (.first r)
  | second {a b q s v r} : Inputs R Γ s (inst0 (.fst v) b) (.snd v) r →
      Inputs R Γ (.split q s) (.sigma a b) v (.second r)
  | atInput {a b q v x r} : HasType R Γ x a →
      Inputs R Γ q (inst0 x b) (.app v x) r →
      Inputs R Γ (.each q) (.pi a b) v (.atInput x r)

theorem Inputs.valid (ok : Inputs R Γ q t v r) : valid q r = true := by
  induction ok <;> simp_all [Paths.valid]

theorem Inputs.substitute {Δ : Ctx H m} {θ : Sub H n m} (ok : Inputs R Γ q t v r)
    (env : CtxMor R Γ Δ θ) :
    Inputs R Δ q (subst θ t) (subst θ v) (r.map θ) := by
  induction ok with
  | here => exact .here
  | first _ ih => exact .first ih
  | second _ ih =>
    apply Inputs.second
    simpa only [subst_inst0, subst] using ih
  | atInput arg _ ih =>
    apply Inputs.atInput (arg.substitute env)
    simpa only [subst_inst0, subst] using ih

theorem Inputs.subject {d x : Tm H n} (ok : Inputs R Γ q t v r)
    (typed : HasType R Γ v t) (hit : follow q t v r = some (d, x)) : HasType R Γ x d := by
  induction ok with
  | here => simp only [follow, Option.some.injEq, Prod.mk.injEq] at hit; obtain ⟨rfl,rfl⟩ := hit; exact typed
  | first _ ih => rw [follow] at hit; exact ih (.fstElim typed) hit
  | second _ ih => rw [follow] at hit; exact ih (.sndElim typed) hit
  | atInput arg _ ih => rw [follow] at hit; exact ih (.appElim typed arg) hit

theorem Inputs.needed (ok : Inputs R Γ q t v r) : q.needed = true := by
  induction ok <;> simp_all [Shape.needed]

private theorem left_type {a b : Option (Tm H n)} {T x : Tm H n}
    (used : a.isSome = true) (built : Mode.hypothesis.collect a b = some T)
    (typed : HasType R Γ x T) : ∃ U, a = some U ∧
      HasType R Γ (if b.isSome then .fst x else x) U := by
  obtain ⟨u, rfl⟩ := Option.isSome_iff_exists.mp used
  refine ⟨u, rfl, ?_⟩
  cases b with
  | none => cases built; exact typed
  | some v => cases built; exact .fstElim typed

private theorem right_type {a b : Option (Tm H n)} {T x : Tm H n}
    (used : b.isSome = true) (built : Mode.hypothesis.collect a b = some T)
    (typed : HasType R Γ x T) : ∃ U, b = some U ∧
      HasType R Γ (if a.isSome then .snd x else x) U := by
  obtain ⟨u, rfl⟩ := Option.isSome_iff_exists.mp used
  refine ⟨u, rfl, ?_⟩
  cases a with
  | none => cases built; exact typed
  | some v =>
    cases built
    change HasType R Γ (.snd x) u
    simpa only [inst0_rename_wk] using HasType.sndElim typed

/-- Reading an arbitrary proof variable requires no recursive
implementation. At a function the query is checked at the current
domain. At a split the right hypothesis is for the child indexed by
the first projection of the original field. -/
theorem Inputs.use {P T h d x : Tm H n} {params : Nat} (ok : Inputs R Γ q t v r)
    (fits : Fits name arity q t)
    (built : bundle name params .hypothesis q t v P = some T)
    (typed : HasType R Γ h T) (hit : follow q t v r = some (d, x)) :
    ∃ result U, access q h r = some result ∧ atChild name params P d x = some U ∧
      HasType R Γ result U := by
  induction ok generalizing T h with
  | here =>
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    exact ⟨h, T, rfl, built, typed⟩
  | @first a b q s v r ok ih =>
    cases fits
    rename_i left right
    have rhs := Fits.substitute name arity right (subst0 (.fst v))
    rw [bundle] at built
    have used := (bundle_some name params .hypothesis left (.fst v) P).trans ok.needed
    obtain ⟨U, read, proof⟩ := left_type used built typed
    rw [follow] at hit
    rw [access, ← bundle_some name params .hypothesis rhs (.snd v) P]
    exact ih left read proof hit
  | @second a b q s v r ok ih =>
    cases fits
    rename_i left right
    have rhs := Fits.substitute name arity right (subst0 (.fst v))
    rw [bundle] at built
    have used := (bundle_some name params .hypothesis rhs (.snd v) P).trans ok.needed
    obtain ⟨U, read, proof⟩ := right_type used built typed
    rw [follow] at hit
    rw [access, ← bundle_some name params .hypothesis left (.fst v) P]
    exact ih rhs read proof hit
  | @atInput a b q v y r arg _ ih =>
    cases fits
    rename_i inner
    rw [bundle] at built
    obtain ⟨U, read, rfl⟩ := Option.map_eq_some_iff.mp built
    have after := bundle_subst name params .hypothesis inner
      (.app (rename wk v) (.var 0)) (rename wk P) (subst0 y)
    rw [read, Option.map_some] at after
    have app : subst (subst0 y) (.app (rename wk v) (.var 0)) = .app v y := by
      change Tm.app (inst0 y (rename wk v)) y = _
      rw [inst0_rename_wk]
    rw [app, show subst (subst0 y) (rename wk P) = P from inst0_rename_wk y P] at after
    rw [access]
    rw [follow] at hit
    exact ih (Fits.substitute name arity inner (subst0 y)) after (.appElim typed arg) hit

/-- Compile a proof accessor before its operand is available. The
codomain is determined by the child in the field, not by inspecting
the syntax of any eventual proof. -/
theorem Inputs.accessor_typed {P T code child : Tm H n} {params : Nat}
    {args : List (Tm H n)} (ok : Inputs R Γ q t v r) (fits : Fits name arity q t)
    (built : bundle name params .hypothesis q t v P = some T)
    (hit : follow q t v r = some (applyArgs (.const name) args, child))
    (made : accessor q r = some code) :
    HasType R Γ code (.pi T (rename wk (.app (applyArgs P (args.drop params)) child))) := by
  let θ : Sub H n (n+1) := renSub wk
  have ctx : CtxRen Γ (.snoc Γ T) wk := fun _ => rfl
  have lift := ok.substitute (CtxRen.toCtxMor ctx)
  have read := natural name arity fits v r θ
  rw [hit, Option.map_some] at read
  have dom := bundle_subst name params .hypothesis fits v P θ
  rw [built, Option.map_some] at dom
  have variableTyped : HasType R (.snoc Γ T) (.var 0) (subst θ T) := by
    rw [show subst θ T = rename wk T from subst_renSub ..]
    exact .var 0
  obtain ⟨body, A, program, output, typing⟩ :=
    lift.use (Fits.substitute name arity fits θ) dom variableTyped read
  unfold accessor at made
  rw [program, Option.map_some] at made
  cases made
  apply HasType.lamIntro
  simp only [subst_applyArgs, subst, atChild_apply, Option.some.injEq] at output
  subst A
  have action : subst θ = rename wk (Head := H) := funext (subst_renSub wk)
  simpa only [action, rename, rename_applyArgs, List.map_drop] using typing

/-- Both views of a selected path. In the formal method it is a
function of the hypothesis. In the computation rule it reduces to
the recursive call at precisely the displayed child. -/
theorem Inputs.realization (ok : Inputs R Γ q t v r) (fits : Fits name arity q t)
    (field : HasType R Γ v t) (params : Nat) (P recurse : Tm H n) :
    ∃ (args : List (Tm H n)) (child T code packed : Tm H n),
      args.length = arity ∧
      follow q t v r = some (applyArgs (.const name) args, child) ∧
      HasType R Γ child (applyArgs (.const name) args) ∧
      bundle name params .hypothesis q t v P = some T ∧
      accessor q r = some code ∧
      HasType R Γ code (.pi T (rename wk (.app (applyArgs P (args.drop params)) child))) ∧
      bundle name params .call q t v recurse = some packed ∧
      Contracts (.app code packed) (.app (applyArgs recurse (args.drop params)) child) := by
  obtain ⟨code, made⟩ := Option.isSome_iff_exists.mp ((accessor_exact q r).trans ok.valid)
  obtain ⟨T, built⟩ := Option.isSome_iff_exists.mp
    ((bundle_some name params .hypothesis fits v P).trans ok.needed)
  obtain ⟨args, child, pack, len, hit, supplied, steps⟩ :=
    accessor_realizes params fits v recurse r made
  exact ⟨args, child, T, code, pack, len, hit, ok.subject field hit, built, made,
    ok.accessor_typed fits built hit made, supplied, steps⟩

/-- The recursive function takes the varying indices in order. At
each recursive occurrence its remaining domain must be the exact
family application, including the fixed parameters. This requirement
uses only the type of the function, not an actual recursive answer. -/
inductive Domains (R : Rules H) (name : DeclName) (params : Nat) :
    {n : Nat} → Ctx H n → Tm H n → Tm H n → Shape → Tm H n → Tm H n → Prop where
  | data {n : Nat} {Γ : Ctx H n} {P F t v} : Domains R name params Γ P F .data t v
  | child {n : Nat} {Γ : Ctx H n} {P F v} (xs : List (Tm H n)) :
      ArgumentTyping R Γ F (xs.drop params)
        (.pi (applyArgs (.const name) xs)
          (.app (rename wk (applyArgs P (xs.drop params))) (.var 0))) →
      Domains R name params Γ P F .child (applyArgs (.const name) xs) v
  | each {n : Nat} {Γ : Ctx H n} {P F a b q v} :
      Domains R name params (.snoc Γ a) (rename wk P) (rename wk F) q b
          (.app (rename wk v) (.var 0)) →
      Domains R name params Γ P F (.each q) (.pi a b) v
  | split {n : Nat} {Γ : Ctx H n} {P F a b q s v} :
      Domains R name params Γ P F q a (.fst v) →
      Domains R name params Γ P F s (inst0 (.fst v) b) (.snd v) →
      Domains R name params Γ P F (.split q s) (.sigma a b) v

inductive Supplies (R : Rules H) (Γ : Ctx H n) : Option (Tm H n) → Option (Tm H n) → Prop where
  | skip : Supplies R Γ none none
  | give {x T} : HasType R Γ x T → Supplies R Γ (some x) (some T)

theorem Supplies.collect {a b A B : Option (Tm H n)} (l : Supplies R Γ a A)
    (r : Supplies R Γ b B) :
    Supplies R Γ (Mode.call.collect a b) (Mode.hypothesis.collect A B) := by
  cases l with
  | skip => exact r
  | @give x U hx =>
    cases r with
    | skip => exact .give hx
    | @give y V hy =>
      have second : HasType R Γ y (inst0 x (rename wk V)) := by rwa [inst0_rename_wk]
      exact .give (.pairIntro hx second)

theorem Domains.supplies {P F recurse : Tm H n} {params : Nat}
    (domains : Domains R name params Γ P F q t v)
    (fn : HasType R Γ recurse F) (field : HasType R Γ v t) :
    Supplies R Γ (bundle name params .call q t v recurse)
      (bundle name params .hypothesis q t v P) := by
  induction domains with
  | data => exact .skip
  | @child _ Δ P _ v xs spineOK =>
    rw [bundle, bundle, atChild_apply, atChild_apply]
    apply Supplies.give
    have result := HasType.appElim (applyArgs_hasType fn spineOK) field
    change HasType R Δ _ (.app (inst0 v (rename wk (applyArgs P (xs.drop params)))) v) at result
    rwa [inst0_rename_wk] at result
  | @each _ Δ _ _ a b _ v _ ih =>
    have lifted : HasType R (.snoc Δ a) (.app (rename wk v) (.var 0)) b := by
      have given := HasType.appElim (field.weaken (extension := a)) (.var 0)
      rwa [TypedEquality.Normalization.inst0_var_rename_liftRen_wk] at given
    rw [bundle, bundle]
    generalize h : bundle _ _ .call _ b _ _ = c
    generalize g : bundle _ _ .hypothesis _ b _ _ = T
    have current := ih fn.weaken lifted
    rw [h, g] at current
    cases current with
    | skip => exact .skip
    | give typed => exact .give (.lamIntro typed)
  | split _ _ ih ik =>
    rw [bundle, bundle]
    exact .collect (ih fn field.fstElim) (ik fn field.sndElim)

private theorem arguments_subst {Δ : Ctx H m} {θ : Sub H n m} (ctx : CtxMor R Γ Δ θ)
    {A B : Tm H n} {xs : List (Tm H n)} (args : ArgumentTyping R Γ A xs B) :
    ArgumentTyping R Δ (subst θ A) (xs.map (subst θ)) (subst θ B) := by
  induction args with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [List.map_cons, subst]
    apply ArgumentTyping.cons (h.substitute ctx)
    rwa [subst_inst0] at ih

theorem Domains.substitute {P F : Tm H n} {params : Nat} {Δ : Ctx H m} {θ : Sub H n m}
    (domains : Domains R name params Γ P F q t v) (ctx : CtxMor R Γ Δ θ) :
    Domains R name params Δ (subst θ P) (subst θ F) q (subst θ t) (subst θ v) := by
  induction domains generalizing m with
  | data => exact .data
  | child xs ok =>
    rw [subst_applyArgs, subst]
    apply Domains.child
    simpa only [subst, subst_liftSub_wk, liftSub_zero, subst_applyArgs, List.map_drop]
      using arguments_subst ctx ok
  | @each _ _ _ _ a _ _ _ _ ih =>
    apply Domains.each
    simpa only [subst_liftSub_wk, subst, liftSub_zero] using ih (ctx.lift a)
  | split _ _ ih ik =>
    apply Domains.split
    · exact ih ctx
    · simpa only [subst_inst0, subst] using ik ctx

theorem Domains.reach {P F d child : Tm H n} {params : Nat} (ok : Inputs R Γ q t v r)
    (domains : Domains R name params Γ P F q t v)
    (hit : follow q t v r = some (d, child)) :
    Domains R name params Γ P F .child d child := by
  induction ok with
  | here =>
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    exact domains
  | first _ ih | second _ ih =>
    cases domains
    rw [follow] at hit
    exact ih (by assumption) hit
  | @atInput a b q v y r arg _ ih =>
    cases domains
    rename_i under
    have env : CtxMor R (.snoc Γ a) Γ (subst0 y) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change HasType R Γ y (inst0 y (rename wk a))
        rwa [inst0_rename_wk]
      · change HasType R Γ (.var j) (inst0 y (rename wk (Γ.lookup j)))
        rw [inst0_rename_wk]
        exact .var _
    have localSlot := under.substitute env
    change Domains _ _ _ _ (inst0 y _) (inst0 y _) _ (inst0 y _)
      (.app (inst0 y (rename wk v)) y) at localSlot
    rw [inst0_rename_wk, inst0_rename_wk, inst0_rename_wk] at localSlot
    rw [follow] at hit
    exact ih localSlot hit

/-- At each typed input route, the compiled accessor on the packaged
recursive hypotheses and the direct recursive call inhabit the same
fibre. Their terms are connected by pure beta and projection steps. -/
theorem typed_realization {P F recurse : Tm H n} {params : Nat}
    (ok : Inputs R Γ q t v r) (fits : Fits name arity q t)
    (domains : Domains R name params Γ P F q t v)
    (fn : HasType R Γ recurse F) (field : HasType R Γ v t) :
    ∃ (args : List (Tm H n)) (child T code packed : Tm H n),
      follow q t v r = some (applyArgs (.const name) args, child) ∧
      bundle name params .hypothesis q t v P = some T ∧
      accessor q r = some code ∧ bundle name params .call q t v recurse = some packed ∧
      HasType R Γ packed T ∧
      HasType R Γ (.app code packed) (.app (applyArgs P (args.drop params)) child) ∧
      HasType R Γ (.app (applyArgs recurse (args.drop params)) child)
        (.app (applyArgs P (args.drop params)) child) ∧
      Contracts (.app code packed) (.app (applyArgs recurse (args.drop params)) child) := by
  obtain ⟨args,x,T,f,b,_,hit,subject,built,made,typed,supplied,steps⟩ :=
    ok.realization fits field params P recurse
  have pair := domains.supplies fn field
  rw [built, supplied] at pair
  cases pair with
  | give packed =>
    have use := typed.appElim packed
    rw [inst0_rename_wk] at use
    refine ⟨args,x,T,f,b,hit,built,made,supplied,packed,use,?_,steps⟩
    have direct := (Domains.reach ok domains hit).supplies fn subject
    rw [bundle, bundle, atChild_apply, atChild_apply] at direct
    cases direct
    assumption

namespace MethodExample

/-- A request returns a fresh index together with a child there.
The request and the returned index need not agree. -/
def query (family : DeclName) : Tm Nat n :=
  .pi (.head 0) (.sigma (.head 0) (.app (.const family) (.var 0)))

def scheme (family : DeclName) : Tm Nat n :=
  .pi (.head 0) (.pi (.app (.const family) (.var 0))
    (.app (.app (.const `Answer) (.var 1)) (.var 0)))

def shape : Shape := .each (.split .data .child)
def route (x : Tm Nat n) : Route Nat n := .atInput x (.second .here)

theorem fits (family : DeclName) : Fits family 1 shape (query (n := n) family) :=
  .each (.split (.data _) (.child [.var 0] rfl))

theorem domains (family : DeclName) {Δ : Ctx Nat n} {f : Tm Nat n} {Q : Rules Nat}
    (hf : HasType Q Δ f (query family)) :
    Domains Q family 0 Δ (.const `Answer) (scheme family) shape (query family) f := by
  apply Domains.each
  apply Domains.split Domains.data
  apply Domains.child [.fst (.app (rename wk f) (.var 0))]
  exact .cons (.fstElim (.appElim hf.weaken (.var 0))) (.nil _)

/-- The selected method is applied to the reply's first projection,
not to the query. There is no induction result for the index itself. -/
theorem at_reply {Δ : Ctx Nat n} {Q : Rules Nat} (family : DeclName)
    {f x recursor : Tm Nat n} (hf : HasType Q Δ f (query family))
    (arg : HasType Q Δ x (.head 0)) (hr : HasType Q Δ recursor (scheme family)) :
    let reply := Tm.app f x
    ∃ b code, bundle family 0 .call shape (query family) f recursor = some b ∧
      accessor shape (route x) = some code ∧
      HasType Q Δ (.app code b) (.app (.app (.const `Answer) (.fst reply)) (.snd reply)) ∧
      Contracts (.app code b) (.app (.app recursor (.fst reply)) (.snd reply)) := by
  let reply := Tm.app f x
  have ok : Inputs Q Δ shape (query family) f (route x) := .atInput arg (.second .here)
  obtain ⟨args, child, T, code, b, reached, _, compiled, pack, _, typed, _, steps⟩ :=
    typed_realization ok (fits family) (domains family hf) hr hf
  have exactReply : follow shape (query family) f (route x) =
      some (.app (.const family) (.fst reply), .snd reply) := by
    simp [follow, shape, query, route, inst0, subst, liftSub, subst0, reply]
  rw [exactReply] at reached
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Option.some.inj reached)
  have read := spine_apply family (.const family) args []
  rw [← same, List.append_nil] at read
  simp [spine] at read
  subst args
  exact ⟨b, code, pack, compiled, typed, steps⟩

private theorem known {Δ : Ctx Nat n} {Q : Rules Nat} {x : DeclName} {A : Tm Nat n}
    (derived : HasType Q Δ (.const x) A) : (Q.constantType x).isSome := by
  generalize eq : Tm.const x = value at derived
  induction derived <;> try contradiction
  case const h => cases eq; simp [h]
  case cumul ih | conv ih => exact ih eq

theorem bad_input {Δ : Ctx Nat n} {Q : Rules Nat} (family : DeclName) (f : Tm Nat n)
    (x : DeclName) (missing : Q.constantType x = none) :
    valid shape (route (n := n) (.const x)) = true ∧
    ¬ Inputs Q Δ shape (query family) f (route (.const x)) := by
  refine ⟨rfl, ?_⟩
  intro path
  cases path with
  | atInput arg _ =>
    have present := known arg
    rw [missing] at present
    contradiction

end MethodExample

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
