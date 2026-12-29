module

public import Mettapedia.OSLF.Syntax.FieldInduction

/-!
# Revising field scopes

An operator can occur in an open, admitted term precisely when
each of its reset fields has a body over its own local binders.
For the remaining fields there is always a large enough outer
context. This determines exactly when one policy preserves all
the terms admitted by another. It does not imply preservation of
context-sensitive observations or of a particular derivation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes

open ArgumentSlots

variable {S : Signature} {P Q : Policy S} {Γ : Ctx S} {s : S.Srt}

/-- Sibling reset obligations cannot be solved by ambient variables. -/
def Supplies (P : Policy S) (op : S.Op s) : Type :=
  ∀ a (i : Var (S.arity op) a), P op (ordinal i) = true →
    Scoped P (a.1 ++ []) a.2

abbrev Live (P : Policy S) (op : S.Op s) := Nonempty (Supplies P op)

theorem live_of_fields {op : S.Op s} (xs : Fields P Γ op) : Live P op := by
  constructor
  intro a i h
  have t := xs a i
  rw [h] at t
  exact t

/-- An independent outer variable for each port, including repeats. -/
def witnessVar {K : Type} : ∀ {xs : List (List K × K)} {a},
    Var xs a → Var (xs.map Prod.snd) a.2
  | _, _, .zero => .zero
  | _, _, .succ i => .succ (witnessVar i)

theorem hidden_weaken (bs : Ctx S) (x : Var Γ s) :
    under shut bs s (weakenVar bs x) = false := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

abbrev TestCtx (op : S.Op s) := (S.arity op).map Prod.snd

def probe (bs : Ctx S) (x : Var Γ s) (cut : Bool)
    (solve : cut = true → Scoped P (bs ++ []) s) :
    Scoped P (bs ++ Base Γ cut) s := by
  cases cut with
  | false => exact Scoped.var (weakenVar bs x)
  | true => exact solve rfl

def probes {op : S.Op s} (h : Supplies P op) : Fields P (TestCtx op) op :=
  fun a i => probe a.1 (witnessVar i) _ (h a i)

theorem live_iff (P : Policy S) (op : S.Op s) :
    Live P op ↔ ∃ Δ, Nonempty (Fields P Δ op) :=
  ⟨fun ⟨h⟩ => ⟨_, ⟨probes h⟩⟩, fun ⟨_, ⟨xs⟩⟩ => live_of_fields xs⟩

/-- No live operator acquires a newly hidden field. -/
def Compatible (P Q : Policy S) : Prop :=
  ∀ {s} (op : S.Op s), Live P op → ∀ a (i : Var (S.arity op) a),
    Q op (ordinal i) = true → P op (ordinal i) = true

def Preserves (P Q : Policy S) : Prop :=
  ∀ {Γ : Ctx S} {s} (t : Term S Γ s), check P full t = true → check Q full t = true

theorem probe_shut (bs : Ctx S) (x : Var Γ s) (cut : Bool)
    (solve : cut = true → Scoped P (bs ++ []) s)
    (ok : check Q (under shut bs) (store (Γ := Γ) cut bs (probe bs x cut solve)).val = true) :
    cut = true := by
  cases cut with
  | true => rfl
  | false =>
    change under shut bs s (weakenVar bs x) = true at ok
    rw [hidden_weaken] at ok
    contradiction

theorem of_probes (h : ∀ {s} (op : S.Op s), Live P op →
    ∃ ys : Supplies P op, check Q full (node op (probes ys)).val = true) :
    Compatible P Q := by
  intro s op used a i cut
  obtain ⟨live, good⟩ := h op used
  change checkArgs Q full (Q op) (pack (probes live)) = true at good
  have one := (check_fields _ _).mp good a i
  change Q op (ordinal i) = true at cut
  rw [ite_eq_left cut, pack, get_tabulate] at one
  exact probe_shut (Q := Q) a.1 (witnessVar i) _ (live a i) one

theorem under_mono {p q : Access Γ} (h : ∀ a x, p a x = true → q a x = true)
    (c d : Bool) (safe : d = true → c = true) (bs : Ctx S) :
    ∀ a x, under (if c then shut else p) bs a x = true →
      under (if d then shut else q) bs a x = true := by
  induction bs with
  | nil =>
    cases c with
    | true => intro a x allow; cases allow
    | false =>
      cases d with
      | false => exact h
      | true => cases safe rfl
  | cons _ _ ih =>
    intro a x allow
    cases x with
    | zero => rfl
    | succ y => exact ih a y allow

mutual
theorem compatible_ok (h : Compatible P Q) :
    ∀ {Γ : Ctx S} {p q : Access Γ}, (∀ a x, p a x = true → q a x = true) →
    ∀ {s} (t : Term S Γ s), check P p t = true → check Q q t = true
  | _, _, _, rel, _, .var x, ok => rel _ x ok
  | Γ, p, _, rel, s, .op op ts, ok => by
    have widen : Maps p full (S := S) (fun _ x => x) := fun _ _ _ => rfl
    have yes : checkArgs P full (P op) ts = true := by
      have valid := mapArgs_ok (P := P) widen (P op) ts ok
      rw [renameArgs_id] at valid
      exact valid
    exact compatible_args h rel (P op) (Q op)
      (h op (live_of_fields (unpack op ts yes))) ts ok

theorem compatible_args (h : Compatible P Q) :
    ∀ {Γ : Ctx S} {p q : Access Γ}, (∀ a x, p a x = true → q a x = true) →
    ∀ {as : List (MetaArity S)} (c d : Fin as.length → Bool),
    (∀ a (i : Var as a), d (ordinal i) = true → c (ordinal i) = true) →
    ∀ (ts : Args S as Γ), checkArgs P p c ts = true → checkArgs Q q d ts = true
  | _, _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, rel, (bs, _) :: _, c, d, safe, .cons head tail, ok => by
    simp only [checkArgs, Bool.and_eq_true] at ok ⊢
    exact ⟨compatible_ok h (under_mono rel _ _ (safe _ .zero) bs) head ok.1,
      compatible_args h rel _ _ (fun a i => safe a (.succ i)) tail ok.2⟩
end

theorem preserves_iff : Preserves P Q ↔ Compatible P Q := by
  constructor
  · intro h
    apply of_probes
    rintro s op ⟨ys⟩
    exact ⟨ys, h _ (node op (probes ys)).property⟩
  · intro h Γ s t
    exact compatible_ok h (fun _ _ allow => allow) t

/-- One successful probe per live constructor suffices. The bodies
chosen for the already sealed ports need not be canonical. -/
theorem probes_iff :
    Preserves P Q ↔ ∀ {s} (op : S.Op s), Live P op →
      ∃ ys : Supplies P op, check Q full (node op (probes ys)).val = true := by
  constructor
  · rintro h s op ⟨ys⟩
    exact ⟨ys, h _ (node op (probes ys)).property⟩
  · exact fun h => preserves_iff.mpr (of_probes h)

/-- The conservative inclusion keeps the original syntax. Renaming
and simultaneous substitution commute with it, including under cuts. -/
def carry (h : Preserves P Q) (t : Scoped P Γ s) : Scoped Q Γ s :=
  ⟨t.val, h t.val t.property⟩

theorem carry_injective (h : Preserves P Q) :
    Function.Injective (carry (Γ := Γ) (s := s) h) :=
  fun _ _ e => Subtype.ext (congrArg (fun t : Scoped Q Γ s => t.val) e)

theorem carry_reindex {Δ : Ctx S} (h : Preserves P Q) (ρ : Ren S Γ Δ)
    (t : Scoped P Γ s) :
    carry h (Scoped.reindex ρ t) = Scoped.reindex ρ (carry h t) := by
  apply Subtype.ext
  rfl

theorem carry_replace {Δ : Ctx S} (h : Preserves P Q)
    (σ : ∀ a, Var Γ a → Scoped P Δ a) (t : Scoped P Γ s) :
    carry h (Scoped.replace σ t) =
      Scoped.replace (fun a x => carry h (σ a x)) (carry h t) := by
  apply Subtype.ext
  rfl

/-- A witness using constructors alone, without any variables, even
locally bound ones. This is sufficient, not necessary, for a body. -/
inductive Ground (S : Signature) : S.Srt → Type where
  | make {s : S.Srt} (op : S.Op s)
      (children : ∀ a, Var (S.arity op) a → Ground S a.2) : Ground S s

def Ground.realize (P : Policy S) (Γ : Ctx S) : ∀ {s}, Ground S s → Scoped P Γ s
  | _, .make op children =>
    node op (fun a i => Ground.realize P _ (children a i))

def groundSupply (P : Policy S) (op : S.Op s)
    (bodies : ∀ a (i : Var (S.arity op) a), P op (ordinal i) = true → Ground S a.2) :
    Supplies P op := fun a i cut => (bodies a i cut).realize P _

theorem preserves_iff_ground (w : ∀ s, Ground S s) :
    Preserves P Q ↔ ∀ {s} (op : S.Op s) a (i : Var (S.arity op) a),
      Q op (ordinal i) = true → P op (ordinal i) = true := by
  rw [preserves_iff]
  constructor
  · intro h s op
    exact h op ⟨groundSupply P op (fun a _ _ => w a.2)⟩
  · intro h s op _
    exact h op

/- The key sort has variables but no constructor. Hiding an additional
payload is harmless if the key already has to be closed. Hiding just
the payload in the open version is observable, even under a binder. -/
namespace Vault

inductive K where | key | term
inductive Op : K → Type where
  | lit : Op .term
  | pair : Op .term
  | lock : Op .term

abbrev sig : Signature where
  Srt := K
  Op := Op
  arity op := match op with
    | .lit => []
    | .pair => [([], .term), ([], .term)]
    | .lock => [([], .key), ([.term], .term)]

def policy (key payload : Bool) : Policy sig
  | _, Op.lock, i => if i.val = 0 then key else payload
  | _, _, _ => false

theorem locked (b : Bool) : ¬ Live (policy true b) (s := K.term) Op.lock := by
  rintro ⟨make⟩
  have t := (make _ .zero rfl).val
  change Term sig [] K.key at t
  cases t with
  | var x => cases x
  | op op _ => cases op

theorem harmless : Preserves (policy true false) (policy true true) := by
  apply preserves_iff.mpr
  intro s op live
  cases op with
  | lock => exact (locked _ live).elim
  | lit | pair => exact fun _ _ h => h

theorem observable : ¬ Preserves (policy false false) (policy false true) := by
  let t : Term sig [K.key, K.term] K.term :=
    .op Op.lock (.cons (.var .zero) (.cons (.var (.succ (.succ .zero))) .nil))
  intro h
  have no := h t rfl
  change false = true at no
  contradiction

end Vault

end Mettapedia.OSLF.Binding.FieldScopes
