module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WeakHead
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution

/-!
# An observation of a dependent call under a declaration frame

Cut the last k applications, not the whole spine. The head can already
be an applied method. Record the domains at the actual arguments,
not the generic type of the head. All the entries still live in one
common context. Neither operation requires closed terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope

variable {H : Type} {n m k : Nat}

inductive Split : Tm H n → Nat → List (Tm H n) → Tm H n → List (Tm H n) → Prop where
  | here (f tail) : Split f 0 tail f tail
  | collect {g x j acc f args} : Split g j (x::acc) f args →
      Split (.app g x) (j+1) acc f args

variable {t f g T U : Tm H n} {xs ys ds es tail : List (Tm H n)}

theorem Split.exact (h : Split t k tail f ys) :
    ∃ xs, xs.length = k ∧ t = appSpine f xs ∧ ys = xs ++ tail := by
  induction h with
  | here => exact ⟨[],rfl,rfl,rfl⟩
  | @collect g x j acc f args _ ih =>
    obtain ⟨xs,rfl,rfl,rfl⟩ := ih
    exact ⟨xs ++ [x], by simp, by rw [appSpine_append]; rfl, by simp⟩

theorem split (f : Tm H n) (xs acc : List (Tm H n)) :
    Split (appSpine f xs) xs.length acc f (xs ++ acc) := by
  induction xs using List.reverseRecOn generalizing acc with
  | nil => exact .here _ _
  | append_singleton ys y ih =>
    rw [appSpine_append, List.append_assoc, List.length_append, List.length_singleton]
    exact .collect (ih _)

theorem split_iff : Split t k [] f xs ↔ xs.length = k ∧ t = appSpine f xs := by
  constructor
  · intro step
    obtain ⟨ys,rfl,rfl,rfl⟩ := step.exact
    simp
  rintro ⟨rfl,rfl⟩
  simpa using split f xs []

theorem Split.unique (p : Split t k tail f xs) (q : Split t k tail g ys) :
    f = g ∧ xs = ys := by
  induction p generalizing g ys with
  | here => cases q; exact ⟨rfl,rfl⟩
  | collect _ ih => cases q with | collect other => exact ih other

theorem Split.substitute (p : Split t k tail f xs) (σ : Sub H n m) :
    Split (subst σ t) k (tail.map (subst σ)) (subst σ f) (xs.map (subst σ)) := by
  induction p with
  | here => exact .here _ _
  | collect _ ih => exact .collect ih

def pack (ds : List (Tm H n)) (T : Tm H n) : Tm H n :=
  ds.foldr (fun A U => .pi A (rename wk U)) T

@[simp] theorem pack_nil (T : Tm H n) : pack [] T = T := rfl
@[simp] theorem pack_cons (A : Tm H n) :
    pack (A::ds) T = .pi A (rename wk (pack ds T)) := rfl

theorem append (ds es : List (Tm H n)) (T : Tm H n) :
    pack (ds ++ es) T = pack ds (pack es T) := by
  simp [pack]

theorem natural (σ : Sub H n m) (ds : List (Tm H n)) (T : Tm H n) :
    subst σ (pack ds T) = pack (ds.map (subst σ)) (subst σ T) := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => simp [subst,ih]

/-- Recover exactly k previously asked domains. A genuinely
dependent product at one of these positions is not a report. -/
def unpack [DecidableEq H] : Nat → Tm H n → Option (List (Tm H n) × Tm H n)
  | 0, t => some ([],t)
  | j+1, .pi A B => do
    let tail := inst0 A B
    if B = rename wk tail then
      let (xs,u) ← unpack j tail
      return (A::xs,u)
    else none
  | _+1, _ => none

theorem unpack_iff [DecidableEq H] :
    unpack k t = some (ds,T) ↔ ds.length = k ∧ t = pack ds T := by
  constructor
  · intro done
    induction k generalizing t ds with
    | zero =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      cases t <;> try contradiction
      rename_i a B
      rw [unpack] at done
      dsimp only at done
      split at done <;> try contradiction
      rename_i shape
      obtain ⟨⟨ys,U⟩,found,finish⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj finish)
      obtain ⟨length,body⟩ := ih found
      rw [List.length_cons,length,pack_cons,← body,← shape]
      exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  induction ds with
  | nil => rfl
  | cons A ds ih => simp [unpack,ih]

/-- Each question is asked after opening every preceding binder
with the supplied term. Discovery can be nondeterministic. -/
inductive Questions (openPi : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (checks : Tm H n → Tm H n → Prop) :
    Tm H n → List (Tm H n) → List (Tm H n) → Tm H n → Prop where
  | done {A} : Questions openPi checks A [] [] A
  | ask {head x rest A B more result} :
      openPi head A B → checks x A →
      Questions openPi checks (inst0 x B) rest more result →
      Questions openPi checks head (x::rest) (A::more) result

variable {openPi : Tm H n → Tm H n → Tm H (n+1) → Prop}
    {checks has : Tm H n → Tm H n → Prop}

theorem Questions.length (p : Questions openPi checks T xs ds U) : ds.length = xs.length := by
  induction p with
  | done => rfl
  | ask _ _ _ ih => exact congrArg Nat.succ ih

theorem Questions.append (p : Questions openPi checks T xs ds U)
    (q : Questions openPi checks U ys es t) :
    Questions openPi checks T (xs ++ ys) (ds ++ es) t := by
  induction p with
  | done => exact q
  | ask h a _ ih => exact .ask h a (ih q)

/-! ## Delaying substitution through a telescope

A written product already supplies its domain and body. Carry the
arguments in an environment and apply them only to the next domain
or final result. A computed product can depend on an earlier argument.
At that boundary expose the instantiated head and start a fresh segment. -/

inductive Delayed (openPi : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (checks : Tm H n → Tm H n → Prop) :
    {m : Nat} → Tm H m → Sub H m n → List (Tm H n) → List (Tm H n) → Tm H n → Prop where
  | done {m : Nat} {A : Tm H m} {σ} : Delayed openPi checks A σ [] [] (subst σ A)
  | product {m : Nat} {A : Tm H m} {B : Tm H (m+1)} {σ x xs ds U} :
      checks x (subst σ A) →
      Delayed openPi checks B (consSub x σ) xs ds U →
      Delayed openPi checks (.pi A B) σ (x::xs) (subst σ A::ds) U
  | compute {m : Nat} {t : Tm H m} {σ A B x xs ds U} :
      (¬ ∃ a b, t = .pi a b) → openPi (subst σ t) A B → checks x A →
      Delayed openPi checks B (subst0 x) xs ds U →
      Delayed openPi checks t σ (x::xs) (A::ds) U

/-- Only observations at admitted operands count. The reader may return
different bodies provided opening them gives exactly the same next type. -/
def ExactAtPi (openPi : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (checks : Tm H n → Tm H n → Prop) : Prop :=
  ∀ A B x C E, checks x C →
    ((∃ D, openPi (.pi A B) C D ∧ inst0 x D = E) ↔ C = A ∧ inst0 x B = E)

theorem delayed_iff (exact : ExactAtPi openPi checks) (body : Tm H m) (σ : Sub H m n) :
    Delayed openPi checks body σ xs ds U ↔ Questions openPi checks (subst σ body) xs ds U := by
  constructor
  · intro run
    induction run with
    | done => exact .done
    | @product j A B ρ x args more R check _ ih =>
      rw [subst_consSub] at ih
      rw [subst]
      obtain ⟨D, step, eq⟩ :=
        (exact (subst ρ A) (subst (liftSub ρ) B) x _ _ check).mpr ⟨rfl, rfl⟩
      exact .ask step check (eq.symm ▸ ih)
    | compute _ step check _ ih => exact .ask step check ih
  · induction xs generalizing m ds body σ with
    | nil =>
      intro run
      cases run
      exact .done
    | cons x xs ih =>
      intro run
      cases run with
      | @ask _ _ _ C D more _ step check rest =>
        by_cases h : ∃ a b, body = .pi a b
        · obtain ⟨a, b, rfl⟩ := h
          rw [subst] at step
          obtain ⟨rfl, eq⟩ := (exact _ _ _ _ _ check).mp ⟨D, step, rfl⟩
          refine .product check (ih _ _ ?_)
          rw [subst_consSub, eq]
          exact rest
        · exact .compute h step check (ih D (subst0 x) rest)

private theorem Questions.last (run : Questions openPi checks T [] [] U) : T = U := by
  cases run
  rfl

private theorem Delayed.last {body : Tm H m} {σ : Sub H m n}
    (run : Delayed openPi checks body σ [] [] U) : subst σ body = U := by
  cases run
  rfl

/-- A single operand detects every failure of the optimization, including
an extra reading of a product that changes only the returned type. -/
theorem all_calls_iff :
    (∀ {m} (body : Tm H m) (σ : Sub H m n) xs ds U,
      Delayed openPi checks body σ xs ds U ↔ Questions openPi checks (subst σ body) xs ds U) ↔
      ExactAtPi openPi checks := by
  refine ⟨fun all A B x C E check => ?_, fun h _ body σ _ _ _ => delayed_iff h body σ⟩
  have one := all (.pi A B) ids [x] [C] E
  rw [subst_ids] at one
  constructor
  · rintro ⟨D, step, rfl⟩
    cases one.mpr (.ask step check .done) with
    | product _ rest =>
      exact ⟨subst_ids _, rest.last⟩
    | compute h => exact (h ⟨_, _, rfl⟩).elim
  · rintro ⟨rfl, rfl⟩
    have single : Delayed openPi checks (.pi C B) ids [x] [C] (inst0 x B) := by
      have start : Delayed openPi checks (.pi C B) ids [x] [subst ids C] (inst0 x B) :=
        .product (by simpa using check) .done
      simpa using start
    cases one.mp single with
    | ask step _ rest =>
      exact ⟨_, step, rest.last⟩

/-- Ordinary weak-head exposure leaves a written product alone. -/
theorem weak_head_exact {R : Rules H} {roles : Roles H} (shape : RootShape R roles) :
    ExactAtPi (fun t A B => WhRed R roles t (.pi A B)) checks := by
  intro A B x C E _
  constructor
  · rintro ⟨D, red, rfl⟩
    have same := WhRed.whnf_unique shape .refl red
      (pi_whnf shape A B) (pi_whnf shape C D)
    cases same
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, .refl, rfl⟩

/-- In contrast, exposing inside a domain can change the question even
when the two domains are convertible. One identity application suffices. -/
theorem reducing_domain_changes_question (R : Rules H) (roles : Roles H)
    {x : Tm H n} {c : DeclName} (accept : checks x (.const c)) :
    ¬ ExactAtPi (fun t A B => ∃ T, t = .pi T B ∧ WhRed R roles T A) checks := by
  intro exact
  let written : Tm H n := .app (.lam (.var 0)) (.const c)
  have step : WhRed R roles written (.const c) :=
    Relation.ReflTransGen.single (.beta (.var 0) (.const c))
  have clash := (exact written (.var 0) x _ (inst0 x (.var 0)) accept).mp
    ⟨.var 0, ⟨written, rfl, step⟩, rfl⟩
  have impossible := clash.1
  simp [written] at impossible

/-! ## Several binders written with one domain

The body can depend on all the inputs. Only the domain is fixed in
the ambient context. The list of supplied values has the newest first. -/

namespace SharedDomain

def under (A : Tm H m) : (j : Nat) → Tm H (m+j)
  | 0 => A
  | j+1 => rename wk (under A j)

def bind (A : Tm H m) : (j : Nat) → Tm H (m+j) → Tm H m
  | 0, body => body
  | j+1, body => bind A j (.pi (under A j) body)

def extend (σ : Sub H m n) : (vs : List (Tm H n)) → Sub H (m+vs.length) n
  | [] => σ
  | v::vs => consSub v (extend σ vs)

theorem unchanged (σ : Sub H m n) (A : Tm H m) (vs : List (Tm H n)) :
    subst (extend σ vs) (under A vs.length) = subst σ A := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simpa only [extend, List.length_cons, under, subst_consSub_rename_wk] using ih

/-- After an arbitrary prefix substitution every supplied operand
faces the same question. The dependent suffix sees them all in order. -/
theorem bind_iff (σ : Sub H m n) (A : Tm H m) (vs : List (Tm H n))
    (body : Tm H (m+vs.length)) :
    Delayed openPi checks (bind A vs.length body) σ (vs.reverse ++ xs) ds U ↔
      (∀ v ∈ vs, checks v (subst σ A)) ∧ ∃ more,
        ds = vs.reverse.map (fun _ => subst σ A) ++ more ∧
        Delayed openPi checks body (extend σ vs) xs more U := by
  induction vs generalizing xs with
  | nil => simp [bind, extend]
  | cons v vs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, bind, ih, List.map_append, List.map_singleton, extend,
      List.forall_mem_cons]
    constructor
    · rintro ⟨prior, rest, eq, run⟩
      cases run with
      | product head tail =>
        rw [unchanged] at head eq
        exact ⟨⟨head, prior⟩, _, eq, tail⟩
      | compute notPi => exact (notPi ⟨_, _, rfl⟩).elim
    · rintro ⟨⟨head, prior⟩, rest, eq, run⟩
      rw [← unchanged σ A vs] at head
      exact ⟨prior, _, by rw [unchanged]; exact eq, .product head run⟩

def fields (Γ : Ctx H m) (A : Tm H m) : (j : Nat) → Ctx H (m+j)
  | 0 => Γ
  | j+1 => .snoc (fields Γ A j) (under A j)

theorem typed_iff {R : Rules H} {Γ : Ctx H m} {Δ : Ctx H n}
    (σ : Sub H m n) (A : Tm H m) (vs : List (Tm H n)) :
    CtxMor R (fields Γ A vs.length) Δ (extend σ vs) ↔
      CtxMor R Γ Δ σ ∧ ∀ v ∈ vs, HasType R Δ v (subst σ A) := by
  induction vs with
  | nil => simp [fields, extend]
  | cons v vs ih =>
    simp only [List.length_cons, fields, extend, List.forall_mem_cons]
    constructor
    · intro full
      have prior : CtxMor R (fields Γ A vs.length) Δ (extend σ vs) := by
        intro i
        simpa only [consSub_succ, Ctx.lookup_snoc_succ, subst_consSub_rename_wk] using full i.succ
      refine ⟨(ih.mp prior).1, ?_, (ih.mp prior).2⟩
      simpa only [consSub_zero, Ctx.lookup_snoc_zero, subst_consSub_rename_wk, unchanged] using full 0
    · rintro ⟨initial, head, rest⟩
      exact (ih.mpr ⟨initial, rest⟩).extend (by rw [unchanged]; exact head)

theorem questions_iff {R : Rules H} {Γ : Ctx H m} {Δ : Ctx H n}
    (σ : Sub H m n) (A : Tm H m) (vs : List (Tm H n)) (body : Tm H (m+vs.length))
    (initial : CtxMor R Γ Δ σ) (exact : ExactAtPi openPi (HasType R Δ)) :
    Questions openPi (HasType R Δ) (subst σ (bind A vs.length body)) (vs.reverse ++ xs) ds U ↔
      CtxMor R (fields Γ A vs.length) Δ (extend σ vs) ∧ ∃ more,
        ds = vs.reverse.map (fun _ => subst σ A) ++ more ∧
        Questions openPi (HasType R Δ) (subst (extend σ vs) body) xs more U := by
  simp only [← delayed_iff exact, bind_iff, typed_iff, initial, true_and]

/-- Weakening is the only spelling that preserves the written domain
at every typed input. The generic variable in the extended context
already tests necessity. -/
theorem preserves_iff (R : Rules H) (Γ : Ctx H m) (A : Tm H m) (B : Tm H (m+1)) :
    (∀ {k} (Δ : Ctx H k) (σ : Sub H m k), CtxMor R Γ Δ σ →
      ∀ v, HasType R Δ v (subst σ A) → subst (consSub v σ) B = subst σ A) ↔
      B = rename wk A := by
  constructor
  · intro preserve
    have var : HasType R (.snoc Γ A) (.var 0) (subst projection A) := by
      simpa only [subst_projection, Ctx.lookup_snoc_zero] using
        (HasType.var (R := R) (Γ := .snoc Γ A) (0 : Fin (m+1)))
    have eq := preserve _ _ (CtxMor.projectionTyped R Γ A) _ var
    have eta : consSub (.var 0) projection = (ids : Sub H (m+1) (m+1)) :=
      consSub_eta ids
    rwa [eta, subst_ids, subst_projection] at eq
  · rintro rfl _ _ σ _ v _
    exact subst_consSub_rename_wk v σ A

/-- Copying index zero under a new binder reads the value just
supplied. Weakening reads the ambient type, even if it is open. -/
theorem capture_iff (σ : Sub H (m+1) n) (v : Tm H n) :
    subst (extend σ [v]) (under (.var 0) 1) =
      subst (extend σ [v]) (.var 0) ↔ σ 0 = v := by
  change subst (extend σ [v]) (under (.var 0) [v].length) = _ ↔ _
  rw [unchanged]
  rfl

#print axioms questions_iff
#print axioms preserves_iff
#print axioms capture_iff

end SharedDomain

def Observe (has : Tm H n → Tm H n → Prop)
    (openPi : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (checks : Tm H n → Tm H n → Prop) (t : Tm H n) (k : Nat) (f report : Tm H n) :=
  ∃ xs A ds V, Split t k [] f xs ∧ has f A ∧ Questions openPi checks A xs ds V ∧ report = pack ds V

/-- Exact recovery, in both directions. The original chosen domains,
not some other convertible domains, must be the ones in this result. -/
theorem observe_iff [DecidableEq H] :
    Observe has openPi checks t k f U ↔
      ∃ xs A ds V, xs.length = k ∧ t = appSpine f xs ∧ has f A ∧
        Questions openPi checks A xs ds V ∧ unpack k U = some (ds,V) := by
  constructor
  · rintro ⟨args,A,qs,V,splitAt,typed,path,rfl⟩
    obtain ⟨len,rfl⟩ := split_iff.mp splitAt
    exact ⟨_,_,_,_,len,rfl,typed,path,unpack_iff.mpr ⟨path.length.trans len,rfl⟩⟩
  rintro ⟨args,A,qs,V,len,rfl,typed,path,report⟩
  exact ⟨_,_,_,_,split_iff.mpr ⟨len,rfl⟩,typed,path,(unpack_iff.mp report).2⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope
