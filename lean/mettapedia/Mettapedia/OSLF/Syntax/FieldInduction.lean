module

public import Mettapedia.OSLF.Syntax.FieldScopes
public import Mettapedia.OSLF.Syntax.BindingArgumentSlots

/-!
# Induction with the context of each field

The recursive arguments of a constructor are the actual occurrences
in its binding signature. A reset position contributes a hypothesis
at the local prefix alone. Mutually recursive sorts use the same
eliminator. No fresh inhabitant of a hidden sort is required.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes

open ArgumentSlots

variable {S : Signature} {P : Policy S} {Γ : Ctx S} {s : S.Srt}

def ordinal {K : Type} : {xs : List K} → {a : K} → Var xs a → Fin xs.length
  | _, _, .zero => 0
  | _, _, .succ i => (ordinal i).succ

abbrev Base {K : Type} (Γ : List K) (reset : Bool) : List K := if reset then [] else Γ

/-- An admitted field as stored inside the outer term. -/
abbrev Stored (P : Policy S) (Γ bs : Ctx S) (s : S.Srt) (reset : Bool) :=
  {t : Term S (bs ++ Γ) s // check P (under (if reset then shut else full) bs) t = true}

def store (reset : Bool) (bs : Ctx S) :
    Scoped P (bs ++ Base Γ reset) s → Stored P Γ bs s reset := by
  cases reset with
  | false =>
    intro t
    exact ⟨t.val, by simpa only [Bool.false_eq_true, ↓reduceIte, under_full] using t.property⟩
  | true =>
    intro t
    refine ⟨rename (liftRen (emptyRen S Γ) bs) t.val, ?_⟩
    have ok : Maps full shut (emptyRen S Γ) := fun _ x _ => nomatch x
    have lifted : Maps (under full bs) (under shut bs) (liftRen (emptyRen S Γ) bs) :=
      ok.underScope false bs
    rw [under_full] at lifted
    exact map_ok lifted _ t.property

theorem recover {bs : Ctx S} (t : Stored P Γ bs s true) :
    ∃ b, strengthenT ((emptyCut S Γ).liftS bs) t.val = some b ∧ check P full b = true := by
  obtain ⟨b, ⟨eq, ok⟩, _⟩ := (sealed_iff P bs t.val).mp t.property
  exact ⟨b, (strengthenT_eq_some_iff _ _ _).mpr eq, ok⟩

theorem found {bs : Ctx S} (t : Stored P Γ bs s true) :
    (strengthenT ((emptyCut S Γ).liftS bs) t.val).isSome := by
  obtain ⟨_, eq, _⟩ := recover t
  rw [eq]; rfl

def openField (reset : Bool) (bs : Ctx S) :
    Stored P Γ bs s reset → Scoped P (bs ++ Base Γ reset) s := by
  cases reset with
  | false =>
    intro t
    have ok : check P (under full bs) t.val = true := t.property
    rw [under_full] at ok
    exact ⟨t.val, ok⟩
  | true =>
    intro t
    let x := strengthenT ((emptyCut S Γ).liftS bs) t.val
    refine ⟨x.get (found t), ?_⟩
    obtain ⟨b, h, ok⟩ := recover t
    have eq : x.get (found t) = b := Option.some.inj ((Option.some_get (found t)).trans h)
    exact eq.symm ▸ ok

theorem store_open (c : Bool) (bs : Ctx S) (t : Stored P Γ bs s c) :
    store (Γ := Γ) c bs (openField c bs t) = t := by
  cases c with
  | false => rfl
  | true =>
    apply Subtype.ext
    exact rename_strengthenT ((emptyCut S Γ).liftS bs) _ _ (Option.some_get (found t)).symm

theorem open_store (c : Bool) (bs : Ctx S) (t : Scoped P (bs ++ Base Γ c) s) :
    openField c bs (store (Γ := Γ) c bs t) = t := by
  cases c with
  | false => rfl
  | true =>
    apply Subtype.ext
    have eq := Option.some_get (found (store (Γ := Γ) true bs t))
    exact Option.some.inj (eq.trans (strengthenT_rename ((emptyCut S Γ).liftS bs) t.val))

theorem size_open (c : Bool) (bs : Ctx S) (t : Stored P Γ bs s c) :
    termSize (openField c bs t).val = termSize t.val := by
  have eq := congrArg (fun z => termSize z.val) (store_open c bs t)
  cases c with
  | false => rfl
  | true => exact (termSize_rename (liftRen (emptyRen S Γ) bs) _).symm.trans eq

variable {as : List (MetaArity S)}

theorem check_fields_at (p : Access Γ) : ∀ {as : List (MetaArity S)}
    (ts : Args S as Γ) (cut : Fin as.length → Bool),
    checkArgs P p cut ts = true ↔
      ∀ a (j : Var as a),
        check P (under (if cut (ordinal j) then shut else p) a.1) (get ts a j) = true
  | _, .nil, _ => ⟨(fun _ _ i => nomatch i), fun _ => rfl⟩
  | _ :: _, .cons t ts, cut => by
    rw [checkArgs, Bool.and_eq_true, check_fields_at p ts]
    constructor
    · rintro ⟨ok, rest⟩ _ i
      cases i with
      | zero => exact ok
      | succ j => exact rest _ j
    · intro h
      exact ⟨h _ .zero, fun _ j => h _ (.succ j)⟩

theorem check_fields {as : List (MetaArity S)}
    (ts : Args S as Γ) (cut : Fin as.length → Bool) :
    checkArgs P full cut ts = true ↔
      ∀ a (j : Var as a),
        check P (under (if cut (ordinal j) then shut else full) a.1) (get ts a j) = true :=
  check_fields_at full ts cut

theorem size_field : ∀ {as : List (MetaArity S)} (ts : Args S as Γ)
    (a : MetaArity S) (i : Var as a), termSize (get ts a i) ≤ argsSize ts
  | _, .nil, _, i => nomatch i
  | _, .cons _ _, _, .zero => Nat.le_add_right _ _
  | _, .cons _ ts, a, .succ j => (size_field ts a j).trans (Nat.le_add_left _ _)

abbrev Fields (P : Policy S) (Γ : Ctx S) {s} (op : S.Op s) :=
  ∀ (a : MetaArity S) (i : Var (S.arity op) a),
    Scoped P (a.1 ++ Base Γ (P op (ordinal i))) a.2

def pack {op : S.Op s} (fields : Fields P Γ op) : Args S (S.arity op) Γ :=
  tabulate (S.arity op) (fun a i => (store (Γ := Γ) (P op (ordinal i)) a.1 (fields a i)).val)

theorem packed {op : S.Op s} (fields : Fields P Γ op) :
    checkArgs P full (P op) (pack fields) = true := by
  apply (check_fields _ _).mpr
  intro a i
  rw [pack, get_tabulate]
  exact (store (Γ := Γ) (P op (ordinal i)) a.1 (fields a i)).property

def node (op : S.Op s) (fields : Fields P Γ op) : Scoped P Γ s :=
  ⟨.op op (pack fields), packed fields⟩

def unpack (op : S.Op s) (ts : Args S (S.arity op) Γ)
    (ok : checkArgs P full (P op) ts = true) : Fields P Γ op :=
  fun a i => openField (P op (ordinal i)) a.1
    ⟨get ts a i, (check_fields _ _).mp ok a i⟩

theorem pack_unpack (op : S.Op s) (ts : Args S (S.arity op) Γ)
    (ok : checkArgs P full (P op) ts = true) : pack (unpack op ts ok) = ts := by
  apply ArgumentSlots.ext
  intro a i
  rw [pack, get_tabulate, unpack, store_open]

theorem unpack_pack {op : S.Op s} (fields : Fields P Γ op) :
    unpack op (pack fields) (packed fields) = fields := by
  funext a i
  unfold unpack
  refine Eq.trans (congrArg (openField (P op (ordinal i)) a.1) ?_) (open_store _ _ (fields a i))
  exact Subtype.ext (get_tabulate _ _ _ _)

theorem node_unpack (op : S.Op s) (ts : Args S (S.arity op) Γ)
    (ok : checkArgs P full (P op) ts = true) :
    node op (unpack op ts ok) = (⟨.op op ts, ok⟩ : Scoped P Γ s) :=
  Subtype.ext (congrArg (Term.op op) (pack_unpack op ts ok))

theorem smaller (op : S.Op s) (ts : Args S (S.arity op) Γ)
    (ok : checkArgs P full (P op) ts = true) (a : MetaArity S) (i : Var (S.arity op) a) :
    termSize (unpack op ts ok a i).val < termSize (.op op ts) := by
  rw [unpack, size_open, termSize]
  exact Nat.lt_succ_of_le (size_field ts a i)

universe u

variable (M : ∀ {Γ : Ctx S} {s : S.Srt}, Scoped P Γ s → Sort u)
  (atVar : ∀ {Γ : Ctx S} {s} (x : Var Γ s), M (Scoped.var x))
  (atOp : ∀ {Γ : Ctx S} {s} (op : S.Op s) (xs : Fields P Γ op),
    (∀ a i, M (xs a i)) → M (node op xs))

/-- Dependent elimination. The motive can inspect both the current
context and the whole admitted term. -/
@[elab_as_elim]
def eliminate : ∀ {Γ : Ctx S} {s} (t : Scoped P Γ s), M t
  | _, _, ⟨.var x, _⟩ => atVar x
  | _, _, ⟨.op op ts, h⟩ =>
    (node_unpack (P := P) op ts h) ▸
      atOp op (unpack op ts h) (fun a i => eliminate (unpack op ts h a i))
termination_by _ _ t => termSize t.val
decreasing_by exact smaller _ _ _ _ _

@[simp] theorem eliminate_var (x : Var Γ s) :
    eliminate M atVar atOp (Scoped.var x) = atVar x := by
  unfold Scoped.var
  rw [eliminate.eq_def]

@[simp] theorem eliminate_node (op : S.Op s) (xs : Fields P Γ op) :
    eliminate M atVar atOp (node op xs) =
      atOp op xs (fun a i => eliminate M atVar atOp (xs a i)) := by
  have same {ys : Fields P Γ op} (h : ys = xs)
      (eq : node op ys = node op xs) :
      (eq ▸ atOp op ys (fun a i => eliminate M atVar atOp (ys a i)) : M (node op xs)) =
      atOp op xs (fun a i => eliminate M atVar atOp (xs a i)) := by
    subst ys
    rfl
  unfold node
  rw [eliminate.eq_def]
  exact same (unpack_pack xs) (node_unpack op _ (packed xs))

/-- The two clauses determine the entire interpretation, even for
sort- and term-dependent outputs. -/
theorem unique (other : ∀ {Γ : Ctx S} {s} (t : Scoped P Γ s), M t)
    (var_eq : ∀ {Γ : Ctx S} {s} (x : Var Γ s), other (Scoped.var x) = atVar x)
    (op_eq : ∀ {Γ : Ctx S} {s} (op : S.Op s) (xs : Fields P Γ op),
      other (node op xs) = atOp op xs (fun a i => other (xs a i)))
    (t : Scoped P Γ s) : other t = eliminate M atVar atOp t := by
  refine eliminate (fun t => other t = eliminate M atVar atOp t) ?_ ?_ t
  · intro _ _ x
    exact (var_eq x).trans (eliminate_var _ _ _ x).symm
  · intro _ _ op xs ih
    rw [op_eq, eliminate_node]
    exact congrArg (atOp op xs) (funext fun a => funext (ih a))

end Mettapedia.OSLF.Binding.FieldScopes
