module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Toolkit

/-!
# The support of data, and binding a fresh name

The first layer of a separation theory for constraint stores.

* **Support** (`support`, `storeSupport`): the names occurring in a datum, and in a store.
* **Congruence** (`instantiate_congr`): instantiating a datum depends only on what the assignment does on
  its support.
* **Support of a store** (`storeSupport`, `models_congr`): solving a store depends only on its names.
* **Stores over disjoint names merge** (`solvable_append_disjoint`): a solvable store and a store
  solved by closed data, with no name in common, are solvable together.
* **Data without names are closed terms** (`exists_include`), so a solvable store without names holds
  literally, under every assignment (`models_nameFree`).
* **The freshness law** (`solvable_bind_fresh`, `reads_bind_fresh_iff`, `entailsEq_bind_fresh_iff`):
  binding a first-order name that occurs neither in a store nor in a datum to that datum keeps the
  store solvable, leaves the readings of every datum not mentioning the name unchanged, and entails no
  new equation between such data. A computation that names a fresh result, such as a `let` of a
  variable, a `new` handle or a filled cell, therefore cannot constrain anything it did not mention.
* **Principal solutions extend by fresh bindings** (`principal_bind_fresh`, `principal_freshBindings`):
  binding a fresh name to a datum keeps a principal solution principal, with the name bound to the
  datum's instance. Fresh bindings may interleave trivial equations `(a, a)`, which keep a principal
  solution too (`principal_append_trivial`), and bindings under one head symbol, `(f x) = (f d)`, which
  are solved exactly when `x = d` is (`models_wrapped_iff`, `principal_wrapped_iff`). Fresh bindings
  after fresh bindings are fresh (`FreshBindings.append`). What these bindings guarantee is semantic: the
  extension keeps principal solutions (`KeepsPrincipal`, `FreshBindings.keepsPrincipal`), a property
  that composes (`KeepsPrincipal.append`).
* **Existence suffices** (`principal_factors`): every principal solution of an extended store factors
  through every principal solution of the store, so keeping a principal solution asks for no transport
  of a particular one.
* **One-parameter names have no principal solutions in general** (`hoStore_no_principal`): `F(a) = a`
  is solved by `F` as the projection (`readF_projection`) and by `F` as the constant `a`
  (`readF_constant`), and by no solution more general than both. So a solvable extension need not keep a
  principal solution (`not_keepsPrincipal_ho`): `KeepsPrincipal` does not follow from solvability once
  one-parameter names occur.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.StoreSupport

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit

variable {S : Signature} {V : Type} {source : V → MetaArity S}

mutual

/-- **The names occurring in a term.** -/
def support : {Γ : Ctx S} → {sort : S.Srt} → Term (signature S source) Γ sort → Set V
  | _, _, .var _ => ∅
  | _, _, .op (.inl _) arguments => supportArgs arguments
  | _, _, .op (.inr (.mk identity)) arguments => insert identity (supportArgs arguments)

/-- The names occurring in a list of arguments. -/
def supportArgs : {arities : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (signature S source) arities Γ → Set V
  | _, _, .nil => ∅
  | _, _, .cons head tail => support head ∪ supportArgs tail

end

variable {W : Type} {target : W → MetaArity S}

mutual

/-- **Congruence**: instantiation depends only on the assignment on the support. -/
theorem instantiate_congr (σ τ : Assignment source target) :
    ∀ {Γ : Ctx S} {sort : S.Srt} (term : Term (signature S source) Γ sort),
      (∀ x ∈ support term, σ x = τ x) → instantiate σ term = instantiate τ term
  | _, _, .var _, _ => rfl
  | _, _, .op (.inl original) arguments, agree => by
      simp only [instantiate, instantiateArgs_congr σ τ arguments agree]
  | _, _, .op (.inr (.mk identity)) arguments, agree => by
      have rest : ∀ x ∈ supportArgs arguments, σ x = τ x := fun x member =>
        agree x (Set.mem_insert_of_mem _ member)
      simp only [instantiate, instantiateArgs_congr σ τ arguments rest, agree identity (Set.mem_insert _ _)]

theorem instantiateArgs_congr (σ τ : Assignment source target) :
    ∀ {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S} (arguments : Args (signature S source) arities Γ),
      (∀ x ∈ supportArgs arguments, σ x = τ x) → instantiateArgs σ arguments = instantiateArgs τ arguments
  | _, _, .nil, _ => rfl
  | _, _, .cons head tail, agree => by
      have first : ∀ x ∈ support head, σ x = τ x := fun x member => agree x (Or.inl member)
      have rest : ∀ x ∈ supportArgs tail, σ x = τ x := fun x member => agree x (Or.inr member)
      simp only [instantiateArgs, instantiate_congr σ τ head first, instantiateArgs_congr σ τ tail rest]

end

/-! ## The support of a store -/

section Stores

variable {κ : Keys S} {Γ : Ctx S} {star : S.Srt}

/-- **The names occurring in a store.** -/
def storeSupport (store : List (Constraint κ Γ star)) : Set (Name κ) :=
  {x | ∃ e ∈ store, x ∈ support e.1 ∨ x ∈ support e.2}

theorem storeSupport_append (one two : List (Constraint κ Γ star)) :
    storeSupport (one ++ two) = storeSupport one ∪ storeSupport two := by
  ext x
  simp only [storeSupport, List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨e, member | member, occurs⟩
    · exact Or.inl ⟨e, member, occurs⟩
    · exact Or.inr ⟨e, member, occurs⟩
  · rintro (⟨e, member, occurs⟩ | ⟨e, member, occurs⟩)
    · exact ⟨e, Or.inl member, occurs⟩
    · exact ⟨e, Or.inr member, occurs⟩

/-- **Solving a store depends only on its support.** -/
theorem models_congr {X : Type} {target : X → MetaArity S} (σ τ : Assignment (fam κ) target)
    {store : List (Constraint κ Γ star)} (agree : ∀ x ∈ storeSupport store, σ x = τ x) :
    Models σ store ↔ Models τ store := by
  have sides : ∀ e ∈ store, instantiate σ e.1 = instantiate τ e.1 ∧ instantiate σ e.2 = instantiate τ e.2 :=
    fun e member => ⟨instantiate_congr σ τ e.1 fun x occurs => agree x ⟨e, member, Or.inl occurs⟩,
      instantiate_congr σ τ e.2 fun x occurs => agree x ⟨e, member, Or.inr occurs⟩⟩
  constructor
  · intro solved e member
    rw [← (sides e member).1, ← (sides e member).2]
    exact solved e member
  · intro solved e member
    rw [(sides e member).1, (sides e member).2]
    exact solved e member

end Stores

/-! ## Stores over disjoint names merge -/

/-- **Stores over disjoint names merge**: a solvable store and a store solved by closed data, with no
name in common, are solvable together. -/
theorem solvable_append_disjoint {A C : List (Constraint mkeys [] ())} (live : Solvable A)
    (σC : Assignment (fam mkeys) noNames) (solvedC : Models σC C)
    (disjoint : ∀ x ∈ storeSupport C, x ∉ storeSupport A) : Solvable (A ++ C) := by
  classical
  obtain ⟨X, target, σA, solvedA⟩ := live
  let lift : Assignment noNames target := fun e => e.elim
  let τ : Assignment (fam mkeys) target := fun x =>
    if x ∈ storeSupport C then instantiate lift (σC x) else σA x
  refine ⟨X, target, τ, (models_append τ A C).mpr ⟨?_, ?_⟩⟩
  · exact (models_congr τ σA fun x occurs => ite_eq_right fun inC => disjoint x inC occurs).mpr solvedA
  · have agree : Models (fun x => instantiate lift (σC x)) C := by
      intro e member
      rw [← instantiate_comp σC lift, ← instantiate_comp σC lift, solvedC e member]
    exact (models_congr τ _ fun x occurs => ite_eq_left occurs).mpr agree

/-! ## The support of MeTTa data -/

section Data

theorem support_foD (scopes site : List ℕ) (index : ℕ) :
    support (foD scopes site index) = {fo scopes site index} := by
  show insert (fo scopes site index) (∅ : Set (Name mkeys)) = _
  exact (Set.singleton_def _).symm

theorem support_sym (name : String) : support (sym name) = (∅ : Set (Name mkeys)) := rfl

theorem support_tupleArgs : ∀ ts : List MData,
    supportArgs (tupleArgs ts) = {x : Name mkeys | ∃ t ∈ ts, x ∈ support t}
  | [] => by
      ext x
      simp [tupleArgs, supportArgs]
  | t :: ts => by
      ext x
      show x ∈ support t ∪ supportArgs (tupleArgs ts) ↔ _
      rw [support_tupleArgs ts]
      simp

theorem support_tuple (ts : List MData) :
    support (tuple ts) = {x : Name mkeys | ∃ t ∈ ts, x ∈ support t} :=
  support_tupleArgs ts

mutual

/-- **Closed data mention no names.** -/
theorem support_include {V : Type} {source : V → MetaArity S} :
    ∀ {Γ : Ctx S} {sort : S.Srt} (g : Term S Γ sort), support (Rigid.includeTerm source g) = (∅ : Set V)
  | _, _, .var _ => rfl
  | _, _, .op _ arguments => supportArgs_include arguments

theorem supportArgs_include {V : Type} {source : V → MetaArity S} :
    ∀ {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S} (arguments : Args S arities Γ),
      supportArgs (Rigid.includeArgs source arguments) = (∅ : Set V)
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      show support (Rigid.includeTerm source head) ∪ supportArgs (Rigid.includeArgs source tail) = _
      rw [support_include head, supportArgs_include tail, Set.empty_union]

end

theorem support_incl (g : MClosed) : support (Rigid.includeTerm (fam mkeys) g) = (∅ : Set (Name mkeys)) :=
  support_include g

end Data

/-- The suffix of a solvable store is solvable. -/
theorem solvable_of_append_right {K L : List (Constraint mkeys [] ())} (live : Solvable (K ++ L)) :
    Solvable L := by
  obtain ⟨X, target, σ, solved⟩ := live
  exact ⟨X, target, σ, ((models_append σ K L).mp solved).2⟩

/-- **A solvable store between constraints solved by closed data**, with no name in common, keeps the
whole solvable. -/
theorem solvable_around {P L R : List (Constraint mkeys [] ())} (live : Solvable L)
    (σC : Assignment (fam mkeys) noNames) (solvedC : Models σC (P ++ R))
    (disjoint : ∀ x ∈ storeSupport (P ++ R), x ∉ storeSupport L) : Solvable (P ++ L ++ R) := by
  obtain ⟨X, target, τ, solved⟩ := solvable_append_disjoint live σC solvedC disjoint
  refine ⟨X, target, τ, fun e member => solved e ?_⟩
  simp only [List.mem_append] at member ⊢
  tauto

/-! ## Data without names are closed terms -/

section NameFree

mutual

/-- **Data mentioning no names are closed terms**, included. -/
theorem exists_include {V : Type} {source : V → MetaArity S} :
    ∀ {Γ : Ctx S} {sort : S.Srt} (t : Term (signature S source) Γ sort), support t = ∅ →
      ∃ g : Term S Γ sort, t = Rigid.includeTerm source g
  | _, _, .var i, _ => ⟨.var i, rfl⟩
  | _, _, .op (.inl o) arguments, empty => by
      obtain ⟨gs, rfl⟩ := exists_includeArgs arguments empty
      exact ⟨.op o gs, rfl⟩
  | _, _, .op (.inr (.mk x)) arguments, empty => absurd empty (Set.insert_nonempty x _).ne_empty

theorem exists_includeArgs {V : Type} {source : V → MetaArity S} :
    ∀ {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S} (arguments : Args (signature S source) arities Γ),
      supportArgs arguments = ∅ → ∃ gs : Args S arities Γ, arguments = Rigid.includeArgs source gs
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | _, _, .cons head tail, empty => by
      obtain ⟨first, rest⟩ := Set.union_empty_iff.mp empty
      obtain ⟨g, rfl⟩ := exists_include head first
      obtain ⟨gs, rfl⟩ := exists_includeArgs tail rest
      exact ⟨.cons g gs, rfl⟩

end

/-- **An equation between data without names holds literally once some solution makes it hold.** -/
theorem eq_of_solved_nameFree {a b : MData} (namesA : support a = ∅) (namesB : support b = ∅)
    {X : Type} {target : X → MetaArity MSig} {σ : Assignment (fam mkeys) target}
    (solved : instantiate σ a = instantiate σ b) : a = b := by
  obtain ⟨a', rfl⟩ := exists_include a namesA
  obtain ⟨b', rfl⟩ := exists_include b namesB
  rw [Rigid.instantiate_include, Rigid.instantiate_include] at solved
  rw [Rigid.include_injective _ _ _ solved]

/-- A solvable store without names holds literally: every assignment solves it. -/
theorem models_nameFree {L : List (Constraint mkeys [] ())} (noNames : storeSupport L = ∅) (live : Solvable L)
    {X : Type} {target : X → MetaArity MSig} (τ : Assignment (fam mkeys) target) : Models τ L := by
  obtain ⟨Y, target', σ, solved⟩ := live
  intro e member
  have namesA : support e.1 = ∅ := Set.eq_empty_of_forall_notMem fun x occurs =>
    (Set.eq_empty_iff_forall_notMem.mp noNames) x ⟨e, member, Or.inl occurs⟩
  have namesB : support e.2 = ∅ := Set.eq_empty_of_forall_notMem fun x occurs =>
    (Set.eq_empty_iff_forall_notMem.mp noNames) x ⟨e, member, Or.inr occurs⟩
  rw [eq_of_solved_nameFree namesA namesB (solved e member)]

end NameFree

/-! ## Binding a fresh first-order name -/

section Fresh

variable {scopes site : List ℕ} {index : ℕ}

/-- Rebind one first-order name of a solution. -/
def rebind {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (scopes site : List ℕ) (index : ℕ) (v : Term (signature MSig target) [] ()) :
    Assignment (fam mkeys) target :=
  Function.update σ (fo scopes site index) v

theorem rebind_self {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (v : Term (signature MSig target) [] ()) :
    instantiate (rebind σ scopes site index v) (foD scopes site index) = v := by
  rw [instantiate_foD]
  exact Function.update_self _ _ _

theorem rebind_away {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (v : Term (signature MSig target) [] ()) {d : MData} (fresh : fo scopes site index ∉ support d) :
    instantiate (rebind σ scopes site index v) d = instantiate σ d :=
  instantiate_congr _ _ d fun x occurs =>
    Function.update_of_ne (fun (same : x = fo scopes site index) => fresh (same ▸ occurs)) _ _

theorem models_rebind {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (v : Term (signature MSig target) [] ()) {K : List (Constraint mkeys [] ())}
    (fresh : fo scopes site index ∉ storeSupport K) :
    Models (rebind σ scopes site index v) K ↔ Models σ K :=
  models_congr _ _ fun x occurs =>
    Function.update_of_ne (fun (same : x = fo scopes site index) => fresh (same ▸ occurs)) _ _

/-- **Binding a fresh name keeps the store solvable**: if a first-order name occurs neither in a
store nor in a datum, equating it with the datum keeps a solvable store solvable. -/
theorem solvable_bind_fresh {K : List (Constraint mkeys [] ())} {d : MData}
    (freshK : fo scopes site index ∉ storeSupport K) (freshD : fo scopes site index ∉ support d)
    (live : Solvable K) : Solvable (K ++ [(foD scopes site index, d)]) := by
  obtain ⟨X, target, σ, solved⟩ := live
  refine ⟨X, target, rebind σ scopes site index (instantiate σ d), ?_⟩
  rw [models_append]
  refine ⟨(models_rebind σ _ freshK).mpr solved, ?_⟩
  intro e member
  rw [List.mem_singleton] at member
  subst member
  rw [rebind_self, rebind_away σ _ freshD]

/-- **Binding a fresh name is conservative**: if a first-order name occurs neither in a store nor in a
datum, equating it with the datum leaves every reading of every datum not mentioning the name
unchanged. -/
theorem reads_bind_fresh_iff {K : List (Constraint mkeys [] ())} {d t : MData} {g : MClosed}
    (freshK : fo scopes site index ∉ storeSupport K) (freshD : fo scopes site index ∉ support d)
    (freshT : fo scopes site index ∉ support t) :
    Reads (K ++ [(foD scopes site index, d)]) t g ↔ Reads K t g := by
  constructor
  · rintro ⟨X, target, σ, solved, reading⟩
    exact ⟨X, target, σ, ((models_append σ K _).mp solved).1, reading⟩
  · rintro ⟨X, target, σ, solved, reading⟩
    refine ⟨X, target, rebind σ scopes site index (instantiate σ d), ?_, ?_⟩
    · rw [models_append]
      refine ⟨(models_rebind σ _ freshK).mpr solved, ?_⟩
      intro e member
      rw [List.mem_singleton] at member
      subst member
      rw [rebind_self, rebind_away σ _ freshD]
    · rw [rebind_away σ _ freshT, reading]

/-- **Binding a fresh name entails nothing new** about data not mentioning it. -/
theorem entailsEq_bind_fresh_iff {K : List (Constraint mkeys [] ())} {d a b : MData}
    (freshK : fo scopes site index ∉ storeSupport K) (freshD : fo scopes site index ∉ support d)
    (freshA : fo scopes site index ∉ support a) (freshB : fo scopes site index ∉ support b) :
    EntailsEq (K ++ [(foD scopes site index, d)]) a b ↔ EntailsEq K a b := by
  constructor
  · intro entailed X target σ solved
    have both : Models (rebind σ scopes site index (instantiate σ d)) (K ++ [(foD scopes site index, d)]) := by
      rw [models_append]
      refine ⟨(models_rebind σ _ freshK).mpr solved, ?_⟩
      intro e member
      rw [List.mem_singleton] at member
      subst member
      rw [rebind_self, rebind_away σ _ freshD]
    have equal := entailed target _ both
    rwa [rebind_away σ _ freshA, rebind_away σ _ freshB] at equal
  · intro entailed X target σ solved
    exact entailed target σ ((models_append σ K _).mp solved).1

/-! ## Principal solutions extend by fresh bindings -/

/-- **A principal solution extends by a fresh binding**: binding a first-order name that occurs neither
in a store nor in a datum keeps a principal solution principal, with the name bound to the datum's
instance. -/
theorem principal_bind_fresh {K : List (Constraint mkeys [] ())} {θ : Assignment (fam mkeys) (fam mkeys)}
    {scopes site : List ℕ} {index : ℕ} {d : MData} (principal : Principal K θ)
    (freshK : fo scopes site index ∉ storeSupport K) (freshD : fo scopes site index ∉ support d) :
    Principal (K ++ [(foD scopes site index, d)]) (rebind θ scopes site index (instantiate θ d)) := by
  refine ⟨?_, ?_⟩
  · rw [models_append]
    refine ⟨(models_rebind θ _ freshK).mpr principal.1, ?_⟩
    intro e member
    rw [List.mem_singleton] at member
    subst member
    rw [rebind_self, rebind_away θ _ freshD]
  · intro X target σ solved name
    have solvedK := ((models_append σ K _).mp solved).1
    have bound := ((models_append σ K _).mp solved).2 (foD scopes site index, d) (List.mem_singleton_self _)
    by_cases same : name = fo scopes site index
    · subst same
      show instantiate σ (Function.update θ (fo scopes site index) (instantiate θ d) (fo scopes site index)) = _
      rw [Function.update_self, instantiate_comp θ σ d,
        instantiate_congr _ σ d fun y _ => principal.2 target σ solvedK y]
      have bound' : instantiate σ (foD scopes site index) = instantiate σ d := bound
      rw [instantiate_foD] at bound'
      exact bound'.symm
    · show instantiate σ (Function.update θ (fo scopes site index) (instantiate θ d) name) = _
      rw [Function.update_of_ne same]
      exact principal.2 target σ solvedK name

/-- **Fresh bindings**: a list of bindings, each of a first-order name fresh for the store before it to a
datum not mentioning it. -/
inductive FreshBindings (K : List (Constraint mkeys [] ())) : List (Constraint mkeys [] ()) → Prop
  | nil : FreshBindings K []
  | snoc {L : List (Constraint mkeys [] ())} {scopes site : List ℕ} {index : ℕ} {d : MData} :
      FreshBindings K L → fo scopes site index ∉ storeSupport (K ++ L) → fo scopes site index ∉ support d →
      FreshBindings K (L ++ [(foD scopes site index, d)])
  | same {L : List (Constraint mkeys [] ())} {a : MData} : FreshBindings K L → FreshBindings K (L ++ [(a, a)])
  | wrapped {L : List (Constraint mkeys [] ())} {f : String} {scopes site : List ℕ} {index : ℕ} {d : MData} :
      FreshBindings K L → fo scopes site index ∉ storeSupport (K ++ L) → fo scopes site index ∉ support d →
      FreshBindings K (L ++ [(tuple [sym f, foD scopes site index], tuple [sym f, d])])

/-- **An equation under one head symbol is solved exactly when its arguments are equal.** -/
theorem models_wrapped_iff {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (K : List (Constraint mkeys [] ())) (f : String) (a b : MData) :
    Models σ (K ++ [(tuple [sym f, a], tuple [sym f, b])]) ↔ Models σ (K ++ [(a, b)]) := by
  rw [models_append, models_append]
  refine and_congr_right fun _ => ⟨fun h e member => ?_, fun h e member => ?_⟩
  · rw [List.mem_singleton] at member
    subst member
    have same : tupleAt [instantiate σ (sym f), instantiate σ a] = tupleAt [instantiate σ (sym f), instantiate σ b] :=
      h _ (List.mem_singleton_self _)
    exact (tuple2_inj same).2
  · rw [List.mem_singleton] at member
    subst member
    show tupleAt [instantiate σ (sym f), instantiate σ a] = tupleAt [instantiate σ (sym f), instantiate σ b]
    rw [h _ (List.mem_singleton_self _)]

theorem principal_wrapped_iff {K : List (Constraint mkeys [] ())} {θ : Assignment (fam mkeys) (fam mkeys)}
    (f : String) (a b : MData) :
    Principal (K ++ [(tuple [sym f, a], tuple [sym f, b])]) θ ↔ Principal (K ++ [(a, b)]) θ := by
  constructor
  · rintro ⟨models, universal⟩
    exact ⟨(models_wrapped_iff θ K f a b).mp models,
      fun target σ solved => universal target σ ((models_wrapped_iff σ K f a b).mpr solved)⟩
  · rintro ⟨models, universal⟩
    exact ⟨(models_wrapped_iff θ K f a b).mpr models,
      fun target σ solved => universal target σ ((models_wrapped_iff σ K f a b).mp solved)⟩

/-- **A trivial equation keeps a principal solution.** -/
theorem principal_append_trivial {K : List (Constraint mkeys [] ())} {θ : Assignment (fam mkeys) (fam mkeys)}
    (principal : Principal K θ) (a : MData) : Principal (K ++ [(a, a)]) θ := by
  refine ⟨(models_append θ K _).mpr ⟨principal.1, fun e member => ?_⟩, fun target σ solved =>
    principal.2 target σ ((models_append σ K _).mp solved).1⟩
  rw [List.mem_singleton] at member
  subst member
  rfl

/-- **A principal solution extends by fresh bindings.** -/
theorem principal_freshBindings {K L : List (Constraint mkeys [] ())} {θ : Assignment (fam mkeys) (fam mkeys)}
    (principal : Principal K θ) (fresh : FreshBindings K L) : ∃ θ', Principal (K ++ L) θ' := by
  induction fresh with
  | nil => exact ⟨θ, by rw [List.append_nil]; exact principal⟩
  | snoc _ freshK freshD ih =>
      obtain ⟨θ', principal'⟩ := ih
      exact ⟨_, by rw [← List.append_assoc]; exact principal_bind_fresh principal' freshK freshD⟩
  | same _ ih =>
      obtain ⟨θ', principal'⟩ := ih
      exact ⟨θ', by rw [← List.append_assoc]; exact principal_append_trivial principal' _⟩
  | wrapped _ freshK freshD ih =>
      obtain ⟨θ', principal'⟩ := ih
      exact ⟨_, by rw [← List.append_assoc, principal_wrapped_iff]; exact principal_bind_fresh principal' freshK freshD⟩

/-- **Fresh bindings compose**: fresh bindings after fresh bindings are fresh. -/
theorem FreshBindings.append {K L₁ L₂ : List (Constraint mkeys [] ())} (first : FreshBindings K L₁)
    (second : FreshBindings (K ++ L₁) L₂) : FreshBindings K (L₁ ++ L₂) := by
  induction second with
  | nil => rw [List.append_nil]; exact first
  | snoc _ freshK freshD ih =>
      rw [← List.append_assoc]
      exact .snoc ih (by rw [← List.append_assoc]; exact freshK) freshD
  | same _ ih =>
      rw [← List.append_assoc]
      exact .same ih
  | wrapped _ freshK freshD ih =>
      rw [← List.append_assoc]
      exact .wrapped ih (by rw [← List.append_assoc]; exact freshK) freshD

/-! ## Extensions that keep principal solutions -/

/-- **An extension keeps principal solutions**: every principal solution of `K` extends to a principal
solution of `K ++ L`. -/
def KeepsPrincipal (K L : List (Constraint mkeys [] ())) : Prop :=
  ∀ θ : Assignment (fam mkeys) (fam mkeys), Principal K θ → ∃ θ', Principal (K ++ L) θ'

theorem KeepsPrincipal.nil {K : List (Constraint mkeys [] ())} : KeepsPrincipal K [] :=
  fun θ principal => ⟨θ, by rw [List.append_nil]; exact principal⟩

/-- Extensions that keep principal solutions compose. -/
theorem KeepsPrincipal.append {K L₁ L₂ : List (Constraint mkeys [] ())} (first : KeepsPrincipal K L₁)
    (second : KeepsPrincipal (K ++ L₁) L₂) : KeepsPrincipal K (L₁ ++ L₂) := fun θ principal => by
  obtain ⟨θ₁, principal₁⟩ := first θ principal
  obtain ⟨θ₂, principal₂⟩ := second θ₁ principal₁
  exact ⟨θ₂, by rw [← List.append_assoc]; exact principal₂⟩

/-- Fresh bindings keep principal solutions. -/
theorem FreshBindings.keepsPrincipal {K L : List (Constraint mkeys [] ())} (fresh : FreshBindings K L) :
    KeepsPrincipal K L :=
  fun _ principal => principal_freshBindings principal fresh

end Fresh

/-! ## Existence of principal solutions, and one-parameter names -/

section PrincipalExistence

/-- **Every principal solution of an extended store is an instance of every principal solution of the
store**: keeping a principal solution (`KeepsPrincipal`) asks only for existence, and any principal
solution `θ'` of `K ++ L` already factors through any principal solution `θ` of `K`, with `θ'` itself as
the factor. -/
theorem principal_factors {K L : List (Constraint mkeys [] ())} {θ θ' : Assignment (fam mkeys) (fam mkeys)}
    (old : Principal K θ) (new : Principal (K ++ L) θ') : ∀ name, instantiate θ' (θ name) = θ' name :=
  old.2 _ θ' ((models_append θ' K L).mp new.1).1

/-- The empty store has the identity as a principal solution. -/
theorem principal_generator : Principal ([] : List (Constraint mkeys [] ())) (generator (fam mkeys)) :=
  ⟨fun _ member => (by cases member), fun _ σ _ name => instantiate_generator σ name⟩

/-- The equation `F(a) = a`, for the one-parameter name `F`. -/
def hoStore : List (Constraint mkeys [] ()) := [(hoD [] [32] 0 (sym "a"), sym "a")]

open Classical in
/-- The assignment reading `F` as `body`, and every other name as the constant `b`. -/
noncomputable def readF (body : Term (signature MSig (fam mkeys)) [()] ()) : Assignment (fam mkeys) (fam mkeys) :=
  Function.update (fun _ => symAt "b") (ho [] [32] 0) body

theorem readF_F (body : Term (signature MSig (fam mkeys)) [()] ()) : readF body (ho [] [32] 0) = body :=
  Function.update_self _ _ _

/-- `F` read as the projection solves `F(a) = a`. -/
theorem readF_projection : Models (readF bv) hoStore := by
  intro c member
  rw [hoStore, List.mem_singleton] at member
  subst member
  show instantiate (readF bv) (hoD [] [32] 0 (sym "a")) = instantiate (readF bv) (sym "a")
  rw [instantiate_hoD, readF_F]
  rfl

/-- `F` read as the constant `a` solves `F(a) = a` too. -/
theorem readF_constant : Models (readF (symAt "a")) hoStore := by
  intro c member
  rw [hoStore, List.mem_singleton] at member
  subst member
  show instantiate (readF (symAt "a")) (hoD [] [32] 0 (sym "a")) = instantiate (readF (symAt "a")) (sym "a")
  rw [instantiate_hoD, readF_F]
  rfl

/-- **`F(a) = a` has no principal solution**: it is solved by `F` as the projection and by `F` as the
constant `a`, and no solution is more general than both. -/
theorem hoStore_no_principal (θ : Assignment (fam mkeys) (fam mkeys)) : ¬ Principal hoStore θ := by
  intro principal
  have solves : instantiate θ (hoD [] [32] 0 (sym "a")) = instantiate θ (sym "a") :=
    principal.1 _ (List.mem_singleton_self _)
  have one := principal.2 (fam mkeys) (readF bv) readF_projection (ho [] [32] 0)
  have two := principal.2 (fam mkeys) (readF (symAt "a")) readF_constant (ho [] [32] 0)
  rw [readF_F] at one two
  rw [instantiate_hoD] at solves
  generalize θ (ho [] [32] 0) = t at solves one two
  rcases t with v | ⟨o, args⟩
  · cases two
  · rcases o with o | ⟨x⟩
    · cases one
    · cases solves

/-- **A live extension need not keep a principal solution once one-parameter names occur**: the empty
store has a principal solution, and `F(a) = a` is solvable beside it, but has none. So `KeepsPrincipal`
is not implied by solvability; for first-order names it would follow from the existence of most general
unifiers. -/
theorem not_keepsPrincipal_ho : Solvable (([] : List (Constraint mkeys [] ())) ++ hoStore) ∧
    ¬ KeepsPrincipal [] hoStore := by
  refine ⟨⟨_, fam mkeys, readF bv, readF_projection⟩, fun keeps => ?_⟩
  obtain ⟨θ', principal⟩ := keeps (generator (fam mkeys)) principal_generator
  exact hoStore_no_principal θ' principal

end PrincipalExistence

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.StoreSupport
