module

public import Mettapedia.GSLT.Dedukti.TypingUpToConversion

/-!
# What the left side of a rewrite rule says

If an instance of the left side of a rewrite rule has a type, then the variables have the types that their places ask
for, and where two types meet they are convertible. These are the facts of the left side (`PatternFact`). A rule keeps
types if its right side has the type of the left one wherever the facts hold (`RuleForm.Keeps`).

This file has the small steps by which facts are found, simplified and used. They are stated for a typing with certain
laws (`RuleTypingLaws`), since they are used for two of them: for the typing that only compares types, and for the
typing of the λΠ-calculus. Two theories take part. What a file has said so far is `told`, and the terms are typed in
`used`, which can have more rules.

A fact below a binder can be said without the variable: `f x : B` for a new `x : A` is `f : Π x : A. B`
(`PatternFact.holds_applied`), and a fact that does not mention the variable needs no variable
(`PatternFact.of_inserted`). This is where typing has to allow that a variable that does not occur is left out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx ctxLookup)

/-! ## Convertible with further arguments -/

/-- **Two terms are convertible once they have `k` arguments.** -/
def ConvApplied (theory : Theory) : Nat → Term → Term → Prop
  | 0, v, w => Conv theory v w
  | k + 1, v, w => ConvApplied theory k (.app (lift 1 0 v) (.var 0)) (.app (lift 1 0 w) (.var 0))

namespace ConvApplied
variable {theory : Theory} {k : Nat} {v w w' : Term}

theorem mono {less more : Theory} (contained : less.Extends more) : ∀ {k : Nat} {v w : Term},
    ConvApplied less k v w → ConvApplied more k v w
  | 0, _, _, same => Conv.mono contained same
  | k + 1, v, w, same =>
      mono (k := k) (v := .app (lift 1 0 v) (.var 0)) (w := .app (lift 1 0 w) (.var 0)) contained same

theorem instantiate (closed : theory.ClosedBodies) : ∀ {k : Nat} {v w : Term} (σ : Nat → Term),
    ConvApplied theory k v w → ConvApplied theory k (inst σ v) (inst σ w)
  | 0, _, _, σ, same => Conv.instantiate closed σ 0 same
  | k + 1, v, w, σ, same => by
      have below := instantiate closed (k := k) (v := .app (lift 1 0 v) (.var 0)) (w := .app (lift 1 0 w) (.var 0))
        (underBinder σ) same
      have applied (t : Term) :
          inst (underBinder σ) (.app (lift 1 0 t) (.var 0)) = .app (lift 1 0 (inst σ t)) (.var 0) :=
        congrArg (Term.app · _) (inst_underBinder_lift σ t)
      rwa [applied, applied] at below

theorem of_inserted (closed : theory.ClosedBodies) {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ')
    (same : ConvApplied theory k (inst σ v) (inst σ w)) : ConvApplied theory k v w := by
  obtain ⟨κ, undone⟩ := inserted.undone
  have back := same.instantiate closed κ
  rwa [inst_undone undone, inst_undone undone] at back

theorem right (closed : theory.ClosedBodies) : ∀ {k : Nat} {v w w' : Term},
    ConvApplied theory k v w → Conv theory w w' → ConvApplied theory k v w'
  | 0, _, _, _, same, next => .trans _ _ _ same next
  | k + 1, v, w, w', same, next =>
      right (k := k) (v := .app (lift 1 0 v) (.var 0)) (w := .app (lift 1 0 w) (.var 0))
        (w' := .app (lift 1 0 w') (.var 0)) closed same (Conv.app (next.lift closed 1 0) (.refl _))
end ConvApplied

/-! ## Facts -/

/-- **What the left side of a rewrite rule says of an instance.** -/
inductive PatternFact where
  | nothing
  | both (F G : PatternFact)
  /-- The term `e` has the type `A`. -/
  | has (e A : Term)
  /-- The terms `v` and `w` are convertible once they have `k` arguments. -/
  | gives (k : Nat) (v w : Term)
  /-- The terms `a` and `b` are convertible. -/
  | are (a b : Term)
  /-- `F`, for a new variable of the type `D`. -/
  | each (D : Term) (F : PatternFact)

theorem underBinder_comp (σ τ : Nat → Term) :
    (fun i => inst (underBinder σ) (underBinder τ i)) = underBinder fun i => inst σ (τ i) := by
  funext i
  cases i with
  | zero => exact inst_var _ 0
  | succ i => exact inst_underBinder_lift σ (τ i)

theorem underBinder_var : underBinder Term.var = Term.var := by
  funext i
  cases i <;> rfl

namespace PatternFact

/-- An instance of a fact. -/
def inst (σ : Nat → Term) : PatternFact → PatternFact
  | nothing => nothing
  | both F G => both (F.inst σ) (G.inst σ)
  | has e A => has (Dedukti.inst σ e) (Dedukti.inst σ A)
  | gives k v w => gives k (Dedukti.inst σ v) (Dedukti.inst σ w)
  | are a b => are (Dedukti.inst σ a) (Dedukti.inst σ b)
  | each D F => each (Dedukti.inst σ D) (F.inst (underBinder σ))

theorem inst_inst (F : PatternFact) : ∀ σ τ : Nat → Term,
    (F.inst τ).inst σ = F.inst fun i => Dedukti.inst σ (τ i) := by
  induction F with
  | nothing => exact fun _ _ => rfl
  | both _ _ first second => exact fun σ τ => congrArg₂ both (first σ τ) (second σ τ)
  | has e A => exact fun σ τ => congrArg₂ has (Dedukti.inst_inst σ τ e) (Dedukti.inst_inst σ τ A)
  | gives k v w => exact fun σ τ => congrArg₂ (gives k) (Dedukti.inst_inst σ τ v) (Dedukti.inst_inst σ τ w)
  | are a b => exact fun σ τ => congrArg₂ are (Dedukti.inst_inst σ τ a) (Dedukti.inst_inst σ τ b)
  | each D F ih =>
      exact fun σ τ => congrArg₂ each (Dedukti.inst_inst σ τ D)
        ((ih _ _).trans (congrArg F.inst (underBinder_comp σ τ)))

theorem inst_self (F : PatternFact) : F.inst .var = F := by
  induction F with
  | nothing => rfl
  | both _ _ first second => exact congrArg₂ both first second
  | has e A => exact congrArg₂ has (Dedukti.inst_self e) (Dedukti.inst_self A)
  | gives k v w => exact congrArg₂ (gives k) (Dedukti.inst_self v) (Dedukti.inst_self w)
  | are a b => exact congrArg₂ are (Dedukti.inst_self a) (Dedukti.inst_self b)
  | each D F ih => exact congrArg₂ each (Dedukti.inst_self D) ((congrArg F.inst underBinder_var).trans ih)
end PatternFact

/-! ## Rules -/

/-- **A rewrite rule with its variables.** A variable stands for any term, and in a guarded rule it stands for a term
that is convertible with the given one. -/
inductive RuleForm where
  | arrow (p q : Term)
  | variable (R : RuleForm)
  | guarded (t : Term) (R : RuleForm)

namespace RuleForm

/-- An instance of a rule: the variables of the rule stay. -/
def inst (σ : Nat → Term) : RuleForm → RuleForm
  | arrow p q => arrow (Dedukti.inst σ p) (Dedukti.inst σ q)
  | «variable» R => «variable» (R.inst (underBinder σ))
  | guarded t R => guarded (Dedukti.inst σ t) (R.inst (underBinder σ))

theorem inst_inst (R : RuleForm) : ∀ σ τ : Nat → Term, (R.inst τ).inst σ = R.inst fun i => Dedukti.inst σ (τ i) := by
  induction R with
  | arrow p q => exact fun σ τ => congrArg₂ arrow (Dedukti.inst_inst σ τ p) (Dedukti.inst_inst σ τ q)
  | «variable» R ih =>
      exact fun σ τ => congrArg «variable» ((ih _ _).trans (congrArg R.inst (underBinder_comp σ τ)))
  | guarded t R ih =>
      exact fun σ τ => congrArg₂ guarded (Dedukti.inst_inst σ τ t)
        ((ih _ _).trans (congrArg R.inst (underBinder_comp σ τ)))

theorem inst_self (R : RuleForm) : R.inst .var = R := by
  induction R with
  | arrow p q => exact congrArg₂ arrow (Dedukti.inst_self p) (Dedukti.inst_self q)
  | «variable» R ih => exact congrArg «variable» ((congrArg R.inst underBinder_var).trans ih)
  | guarded t R ih => exact congrArg₂ guarded (Dedukti.inst_self t) ((congrArg R.inst underBinder_var).trans ih)
end RuleForm

/-! ## The laws -/

/-- **The entries of a context are types**, for the typing `Ty`. -/
inductive TypedEntries (Ty : Ctx → Term → Term → Prop) : Ctx → Prop where
  | nil : TypedEntries Ty []
  | cons {Δ : Ctx} {A : Term} : TypedEntries Ty Δ → Ty Δ A (.srt .type) → TypedEntries Ty (A :: Δ)

/-- **A term that is headed by a variable or by one of the constants `static`.** -/
inductive RigidHead (static : String → Prop) : Term → Prop where
  | con {c : String} : static c → RigidHead static (.con c)
  | var (i : Nat) : RigidHead static (.var i)
  | app {f : Term} (a : Term) : RigidHead static f → RigidHead static (.app f a)

/-- **The laws of a typing in which the facts of a left side are true.** The theory `told` is what has been said so far,
and `used` is the theory in which the terms are typed. Two applications of a constant from `static` are convertible
only if their parts are. The entries of a context are types where a law needs it. -/
structure RuleTypingLaws (told used : Theory) (static : String → Prop) where
  /-- In this context the term has the type, up to the conversion of `told`. -/
  Ty : Ctx → Term → Term → Prop
  contained : told.Extends used
  closed : used.ClosedBodies
  products : used.InjectiveProducts
  applications {f g a b : Term} : RigidHead static f → RigidHead static g → Conv used (.app f a) (.app g b) →
    Conv used f g ∧ Conv used a b
  type (Δ : Ctx) : Ty Δ (.srt .type) (.srt .kind)
  first (A : Term) (Δ : Ctx) : Ty (A :: Δ) (.var 0) (lift 1 0 A)
  constant {c : String} {A : Term} (Δ : Ctx) : told.constType c = some A → Ty Δ (.con c) A
  pi {Δ : Ctx} {A B : Term} {s : Srt} : TypedEntries Ty Δ → Ty Δ A (.srt .type) → Ty (A :: Δ) B (.srt s) →
    Ty Δ (.pi A B) (.srt s)
  lam {Δ : Ctx} {A t B : Term} {s : Srt} : TypedEntries Ty Δ → Ty Δ A (.srt .type) → Ty (A :: Δ) t B →
    Ty (A :: Δ) B (.srt s) → Ty Δ (.lam A t) (.pi A B)
  app {Δ : Ctx} {f a A B : Term} : TypedEntries Ty Δ → Ty Δ f (.pi A B) → Ty Δ a A → Ty Δ (.app f a) (subst0 a B)
  /-- A convertible type is a type of the term, if it is a type. -/
  conv {Δ : Ctx} {t A B : Term} {s : Srt} : TypedEntries Ty Δ → Ty Δ t A → Conv used A B → Ty Δ B (.srt s) → Ty Δ t B
  /-- What `told` makes convertible with a type is not asked. -/
  convert {Δ : Ctx} {t A B : Term} : Ty Δ t A → Conv told A B → Ty Δ t B
  rename {σ : Nat → Term} {Δ Δ' : Ctx} {t A : Term} : Moved σ Δ Δ' → Ty Δ t A → Ty Δ' (inst σ t) (inst σ A)
  strengthen {σ : Nat → Term} {Δ Δ' : Ctx} {t A : Term} : Inserted σ Δ Δ' → TypedEntries Ty Δ' →
    Ty Δ' (inst σ t) (inst σ A) → Ty Δ t A
  app_inv {Δ : Ctx} {f a T : Term} : TypedEntries Ty Δ → Ty Δ (.app f a) T → ∃ A B, Ty Δ f (.pi A B) ∧ Ty Δ a A
  argument {Δ : Ctx} {f a A A' B : Term} : TypedEntries Ty Δ → Ty Δ f (.pi A B) → Ty Δ a A' → Conv used A' A → Ty Δ a A
  lam_inv {Δ : Ctx} {D t B : Term} : TypedEntries Ty Δ → Ty Δ (.lam D t) (.pi D B) →
    Ty Δ D (.srt .type) ∧ Ty (D :: Δ) t B
  unique {Δ : Ctx} {t A B : Term} : TypedEntries Ty Δ → Ty Δ t A → Ty Δ t B → Conv used A B
  /-- A term whose application to a new variable has a type has a product as its type. -/
  applied {Δ : Ctx} {D f A : Term} : TypedEntries Ty (D :: Δ) → Ty (D :: Δ) (.app (lift 1 0 f) (.var 0)) A →
    Ty Δ f (.pi D A)

variable {told used : Theory} {static : String → Prop} (L : RuleTypingLaws told used static) {Δ : Ctx}

namespace RuleTypingLaws

/-- The entries of a context are types. -/
abbrev Entries (Δ : Ctx) : Prop := TypedEntries L.Ty Δ

variable {L}

theorem entries_of_inserted {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') :
    L.Entries Δ' → L.Entries Δ := by
  induction inserted with
  | here D Δ => exact fun | .cons behind _ => behind
  | under A inserted ih => exact fun | .cons behind typed => .cons (ih behind) (L.strengthen inserted behind typed)

/-- Two entries can change places, if the type of the first one does not mention the second one. -/
theorem entries_exchanged {D E : Term} (entries : L.Entries (lift 1 0 E :: D :: Δ)) :
    L.Entries (lift 1 0 D :: E :: Δ) := by
  obtain _ | ⟨_ | ⟨behind, second⟩, first⟩ := entries
  have first' : L.Ty Δ E (.srt .type) := L.strengthen (.here D Δ) (.cons behind second)
    (by rw [inst_raised, inst_raised]; exact first)
  have second' := L.rename (.insert E Δ) second
  rw [inst_raised, inst_raised] at second'
  exact .cons (.cons behind first') second'
end RuleTypingLaws

/-! ## Facts that hold -/

namespace PatternFact

/-- **The fact holds in a context.** -/
def Holds : Ctx → PatternFact → Prop
  | _, nothing => True
  | Δ, both F G => Holds Δ F ∧ Holds Δ G
  | Δ, has e A => L.Entries Δ ∧ L.Ty Δ e A
  | _, gives k v w => ConvApplied used k v w
  | _, are a b => Conv used a b
  | Δ, each D F => Holds (D :: Δ) F

variable {L}

/-- A fact still holds after its variables are renamed. -/
theorem Holds.rename {F : PatternFact} : ∀ {σ : Nat → Term} {Δ Δ' : Ctx}, F.Holds L Δ → Moved σ Δ Δ' →
    (L.Entries Δ → L.Entries Δ') → (F.inst σ).Holds L Δ' := by
  induction F with
  | nothing => exact fun _ _ _ => trivial
  | both _ _ first second => exact fun holds moved entries =>
      ⟨first holds.1 moved entries, second holds.2 moved entries⟩
  | has e A => exact fun holds moved entries => ⟨entries holds.1, L.rename moved holds.2⟩
  | gives k v w => exact fun {σ _ _} holds _ _ => ConvApplied.instantiate L.closed σ holds
  | are a b => exact fun {σ _ _} holds _ _ => Conv.instantiate L.closed σ 0 holds
  | each D F ih =>
      intro σ Δ Δ' holds moved entries
      refine ih holds (moved.under D) fun all => ?_
      obtain _ | ⟨behind, typed⟩ := all
      exact .cons (entries behind) (L.rename moved typed)

/-- **A fact that does not mention a variable needs no variable.** -/
theorem of_inserted {F : PatternFact} : ∀ {σ : Nat → Term} {Δ Δ' : Ctx}, Inserted σ Δ Δ' →
    (F.inst σ).Holds L Δ' → F.Holds L Δ := by
  induction F with
  | nothing => exact fun _ _ => trivial
  | both _ _ first second => exact fun inserted holds => ⟨first inserted holds.1, second inserted holds.2⟩
  | has e A => exact fun inserted holds =>
      ⟨RuleTypingLaws.entries_of_inserted inserted holds.1, L.strengthen inserted holds.1 holds.2⟩
  | gives k v w => exact fun inserted holds => ConvApplied.of_inserted L.closed inserted holds
  | are a b => exact fun inserted holds => Conv.of_inserted L.closed inserted holds
  | each D F ih => exact fun inserted holds => ih (inserted.under D) holds

theorem of_raised {D : Term} {F : PatternFact} (holds : (F.inst raised).Holds L (D :: Δ)) : F.Holds L Δ :=
  of_inserted (.here D Δ) holds

/-- `f x : A` for a new `x : D` is `f : Π x : D. A`. -/
theorem holds_applied {D f A : Term} (holds : (has (.app (lift 1 0 f) (.var 0)) A).Holds L (D :: Δ)) :
    (has f (.pi D A)).Holds L Δ :=
  ⟨RuleTypingLaws.entries_of_inserted (.here D Δ) holds.1, L.applied holds.1 holds.2⟩

/-- The application of a function to a new variable. -/
theorem conv_applied (theory : Theory) (D t : Term) : Conv theory (.app (lift 1 0 (.lam D t)) (.var 0)) t := by
  have computed := Conv.beta (theory := theory) (lift 1 0 D) (lift 1 1 t) (.var 0)
  rwa [subst0_var_lift] at computed

theorem holds_given {D f w : Term} {k : Nat} (holds : (gives k (.app (lift 1 0 f) (.var 0)) w).Holds L (D :: Δ)) :
    (gives (k + 1) f (.lam D w)).Holds L Δ :=
  ConvApplied.right (k := k) L.closed holds (.symm _ _ (conv_applied used D w))

theorem holds_same {D a b : Term} (holds : (are a b).Holds L (D :: Δ)) :
    (are (.lam D a) (.lam D b)).Holds L Δ := Conv.lam (.refl _) holds

/-- The variables of two binders can change places, if the type of the inner one does not mention the outer one. -/
theorem holds_exchanged {D E : Term} {F : PatternFact} (holds : (each (lift 1 0 E) F).Holds L (D :: Δ)) :
    (F.inst exchanged).Holds L (lift 1 0 D :: E :: Δ) :=
  Holds.rename holds (.exchange D E Δ) RuleTypingLaws.entries_exchanged
end PatternFact

/-! ## Convertible terms -/

section Convertible
variable {L}

theorem conv_parts_pi {A B C D : Term} {F G H : PatternFact} (domains : Conv used A C → F.Holds L Δ)
    (codomains : Conv used B D → G.Holds L (A :: Δ)) (closes : G.Holds L (A :: Δ) → H.Holds L Δ)
    (same : Conv used (.pi A B) (.pi C D)) : (F.both H).Holds L Δ :=
  ⟨domains (L.products same).1, closes (codomains (L.products same).2)⟩

/-- The bodies of two convertible functions are convertible, whatever the types of their variables are. -/
theorem conv_bodies (closed : used.ClosedBodies) {A s C t : Term} (same : Conv used (.lam A s) (.lam C t)) :
    Conv used s t :=
  .trans _ _ _ (.trans _ _ _ (.symm _ _ (PatternFact.conv_applied used A s))
    (Conv.app (same.lift closed 1 0) (.refl _))) (PatternFact.conv_applied used C t)

theorem conv_parts_lam {A s C t : Term} {G H : PatternFact} (bodies : Conv used s t → G.Holds L (A :: Δ))
    (closes : G.Holds L (A :: Δ) → H.Holds L Δ) (same : Conv used (.lam A s) (.lam C t)) : H.Holds L Δ :=
  closes (bodies (conv_bodies L.closed same))

theorem conv_parts_app {f a g b : Term} {F G : PatternFact} (left : RigidHead static f) (right : RigidHead static g)
    (functions : Conv used f g → F.Holds L Δ) (arguments : Conv used a b → G.Holds L Δ)
    (same : Conv used (.app f a) (.app g b)) : (F.both G).Holds L Δ :=
  ⟨functions (L.applications left right same).1, arguments (L.applications left right same).2⟩

theorem conv_expanded (closed : used.ClosedBodies) {k : Nat} {v D t u : Term}
    (inner : ConvApplied used k (.app (lift 1 0 v) (.var 0)) t → Conv used u t)
    (same : ConvApplied used (k + 1) v (.lam D t)) : Conv used (.lam D u) (.lam D t) :=
  Conv.lam (.refl _) (inner (ConvApplied.right (k := k) (v := .app (lift 1 0 v) (.var 0)) closed same
    (PatternFact.conv_applied used D t)))
end Convertible

/-! ## The left side -/

section LeftSide
variable {L}

/-- The parts of an application that has a type. -/
theorem typed_pattern_app {f a P A B T : Term} {F G : PatternFact} (entries : L.Entries Δ)
    (function : ∀ T, L.Ty Δ f T → L.Ty Δ f P ∧ F.Holds L Δ) (head : Conv told P (.pi A B))
    (argument : L.Ty Δ a A → G.Holds L Δ) (typed : L.Ty Δ (.app f a) T) :
    L.Ty Δ (.app f a) (subst0 a B) ∧ (F.both G).Holds L Δ := by
  obtain ⟨A', B', first, second⟩ := L.app_inv entries typed
  obtain ⟨known, facts⟩ := function _ first
  have product := L.convert known head
  have second' := L.argument entries product second (L.products (L.unique entries first product)).1
  exact ⟨L.app entries product second', facts, argument second'⟩

theorem typed_pattern_lam {D t A B : Term} {F G : PatternFact} (entries : L.Entries Δ) (head : Conv told A (.pi D B))
    (body : L.Entries (D :: Δ) → L.Ty (D :: Δ) t B → F.Holds L (D :: Δ)) (closes : F.Holds L (D :: Δ) → G.Holds L Δ)
    (typed : L.Ty Δ (.lam D t) A) : G.Holds L Δ :=
  have ⟨domain, inner⟩ := L.lam_inv entries (L.convert typed head)
  closes (body (.cons entries domain) inner)

/-- Where the type of a pattern is known in two ways, the two types are convertible. -/
theorem typed_pattern_other {q A B : Term} {F : PatternFact} (entries : L.Entries Δ)
    (known : ∀ T, L.Ty Δ q T → L.Ty Δ q B ∧ F.Holds L Δ) (typed : L.Ty Δ q A) : (F.both (.are B A)).Holds L Δ :=
  ⟨(known A typed).2, L.unique entries (known A typed).1 typed⟩
end LeftSide

/-! ## Rules that keep types -/

namespace RuleForm

/-- **The rule keeps types** in a context: for all terms that its variables can stand for, if the left side has a type,
then the two sides have a type in common. -/
def Keeps (Δ : Ctx) : RuleForm → (Nat → Term) → Prop
  | arrow p q, σ => ∀ T, L.Entries Δ → L.Ty Δ (Dedukti.inst σ p) T →
      ∃ B, L.Ty Δ (Dedukti.inst σ p) B ∧ L.Ty Δ (Dedukti.inst σ q) B
  | «variable» R, σ => ∀ a, Keeps Δ R (consAssignment a σ)
  | guarded t R, σ => ∀ a, Conv used a (Dedukti.inst σ t) → Keeps Δ R (consAssignment a σ)

theorem consAssignment_comp (a : Term) (σ τ : Nat → Term) :
    (fun i => Dedukti.inst (consAssignment a σ) (underBinder τ i)) =
      consAssignment a fun i => Dedukti.inst σ (τ i) := by
  funext i
  cases i with
  | zero => exact inst_var _ 0
  | succ i => exact inst_cons_lift a σ (τ i)

theorem keeps_inst (R : RuleForm) : ∀ σ τ : Nat → Term,
    (R.inst τ).Keeps L Δ σ ↔ R.Keeps L Δ fun i => Dedukti.inst σ (τ i) := by
  induction R with
  | arrow p q =>
      intro σ τ
      simp only [inst, Keeps, Dedukti.inst_inst]
  | «variable» R ih =>
      intro σ τ
      refine forall_congr' fun a => (ih _ _).trans ?_
      rw [consAssignment_comp]
  | guarded t R ih =>
      intro σ τ
      refine forall_congr' fun a => ?_
      rw [Dedukti.inst_inst]
      refine imp_congr_right fun _ => (ih _ _).trans ?_
      rw [consAssignment_comp]
end RuleForm

end Mettapedia.GSLT.Dedukti
