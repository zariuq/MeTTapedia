module

public import Mettapedia.OSLF.Syntax.Strengthening

/-!
# Recover a binding term from two observations

A proof of transport supplies an equality between two indices. Its argument
and its goal tell us the two instances of a missing family. In the free term
algebra of **any binding signature**, these observations at distinct indices
determine the whole family, including which repeated occurrences to replace.

More generally, several variables can vary at once. The pair of observations
must distinguish the variables. If every changed variable has the same size
on the left, its two images cannot be mistaken for an operator applied to
smaller observations. Unchanged variables must still denote variables.

These hypotheses are about syntax. After quotienting by equations a proposed
family still needs comparison at its two instances in the intended theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RecoverFamily

open Mettapedia.OSLF.Binding

variable {S : Signature} {Γ Δ : Ctx S} {c s : S.Srt} {n : Nat}

/-- A sufficient condition for two substitutions to distinguish all terms. -/
structure Separating (σ τ : Sub S Γ Δ) (n : Nat) : Prop where
  joint : ∀ s (u v : Var Γ s), σ s u = σ s v → τ s u = τ s v → u = v
  image : ∀ s (u : Var Γ s), (∃ w, σ s u = .var w ∧ τ s u = .var w) ∨
    (σ s u ≠ τ s u ∧ termSize (σ s u) = n)

variable {σ τ : Sub S Γ Δ}

theorem probes {x y : Term S Γ c} (hne : x ≠ y) :
    Separating (extend x) (extend y) (termSize x) where
  joint := by
    intro s u v h k
    cases u <;> cases v <;> simp only [extend, Term.var.injEq] at h k
    · rfl
    · exact (hne (h.trans k.symm)).elim
    · exact (hne (h.symm.trans k)).elim
    · exact congrArg Var.succ h
  image := by
    intro s u
    cases u with
    | zero => exact Or.inr ⟨hne, rfl⟩
    | succ w => exact Or.inl ⟨w, rfl, rfl⟩

private theorem fresh_ne {x : Term S Γ c} :
    (Term.var .zero : Term S (c :: Γ) c) ≠ weaken x := by
  intro h
  have e := congrArg holeCount h
  rw [holeCount_hole, holeCount_weaken] at e
  contradiction

theorem Separating.lift (p : Separating σ τ n) (bs : Ctx S) :
    Separating (liftSub σ bs) (liftSub τ bs) n := by
  induction bs with
  | nil => exact p
  | cons b bs ih =>
    constructor
    · intro s u v h k
      cases u <;> cases v <;> simp only [liftSub] at h k
      · rfl
      · exact (fresh_ne h).elim
      · exact (fresh_ne h.symm).elim
      · exact congrArg Var.succ (ih.joint _ _ _
          (rename_injective (Strengthener.ofWeaken S b) h)
          (rename_injective (Strengthener.ofWeaken S b) k))
    · intro s u
      cases u with
      | zero => exact Or.inl ⟨.zero, rfl, rfl⟩
      | succ w =>
        simp only [liftSub]
        rcases ih.image s w with ⟨v, l, r⟩ | ⟨diff, size⟩
        · rw [l, r]
          exact Or.inl ⟨.succ v, rfl, rfl⟩
        · exact Or.inr ⟨fun h => diff (rename_injective (Strengthener.ofWeaken S b) h),
            (termSize_rename _ _).trans size⟩

mutual
/-- A difference must include an entire changed image. -/
theorem size_of_change : ∀ {Γ Δ : Ctx S} {σ τ : Sub S Γ Δ}, Separating σ τ n →
    ∀ {s : S.Srt} (t : Term S Γ s), bind σ t ≠ bind τ t → n ≤ termSize (bind σ t)
  | _, _, _, _, p, _, .var u, h => by
    rcases p.image _ u with ⟨_, l, r⟩ | ⟨_, size⟩
    · exact (h (l.trans r.symm)).elim
    · exact size.ge
  | _, _, _, _, p, _, .op _ as, h => by
    exact Nat.le_succ_of_le (args_size_of_change p as (fun e => h (congrArg _ e)))

theorem args_size_of_change : ∀ {Γ Δ : Ctx S} {σ τ : Sub S Γ Δ}, Separating σ τ n →
    ∀ {ks} (as : Args S ks Γ), bindArgs σ as ≠ bindArgs τ as → n ≤ argsSize (bindArgs σ as)
  | _, _, _, _, _, _, .nil, h => (h rfl).elim
  | _, _, σ, τ, p, _, .cons (bs := bs) t ts, h => by
    simp only [bindArgs, argsSize] at *
    by_cases same : bind (liftSub σ bs) t = bind (liftSub τ bs) t
    · rw [same] at h
      exact Nat.le_add_left_of_le (args_size_of_change p ts (fun e => h (congrArg _ e)))
    · exact Nat.le_add_right_of_le (size_of_change (p.lift bs) t same)
end

variable [DecidableEq S.Srt]

def positions (s : S.Srt) : (Γ : Ctx S) → List (Var Γ s)
  | [] => []
  | b :: Γ =>
    let tail := (positions s Γ).map (fun v => Var.succ (t := b) v)
    if h : b = s then (h ▸ @Var.zero _ Γ b : Var (b :: Γ) s) :: tail else tail

private theorem covers : ∀ {Γ : Ctx S} (v : Var Γ s), v ∈ positions s Γ
  | _, .zero => by simp [positions]
  | _, .succ (t := b) w => by
    have mem := List.mem_map_of_mem (f := fun v => Var.succ (t := b) v) (covers w)
    simp only [positions]
    split
    · exact List.mem_cons_of_mem _ mem
    · exact mem

variable [∀ s, DecidableEq (S.Op s)]

def lookup (σ τ : Sub S Γ Δ) (a b : Term S Δ s) : Option (Var Γ s) :=
  (positions s Γ).find? fun v => decide (σ s v = a ∧ τ s v = b)

private theorem variable_found (p : Separating σ τ n) (v : Var Γ s) :
    lookup σ τ (σ s v) (τ s v) = some v := by
  unfold lookup
  cases h : List.find? .. with
  | none => exact (List.find?_eq_none.mp h v (covers v) (by simp)).elim
  | some w =>
    have ok := List.find?_some h
    have eq := of_decide_eq_true ok
    rw [p.joint s w v eq.1 eq.2]

private theorem operator_missed (p : Separating σ τ n) (o : S.Op s)
    (as : Args S (S.arity o) Γ) :
    lookup σ τ (.op o (bindArgs σ as)) (.op o (bindArgs τ as)) = none := by
  refine List.find?_eq_none.mpr ?_
  intro v _ h
  obtain ⟨l, r⟩ := of_decide_eq_true h
  rcases p.image _ v with ⟨_, f, _⟩ | ⟨diff, size⟩
  · rw [l] at f
    contradiction
  · rw [l, r] at diff
    have lt := args_size_of_change p as (fun e => diff (congrArg _ e))
    rw [l, termSize] at size
    omega

mutual
/-- Look first for a variable with exactly this pair of images. Otherwise
both heads have to agree and their arguments are read in the lifted scopes. -/
def propose {Γ Δ : Ctx S} (σ τ : Sub S Γ Δ) {s : S.Srt} (a b : Term S Δ s) :
    Option (Term S Γ s) :=
  match lookup σ τ a b with
  | some v => some (.var v)
  | none =>
    match a, b with
    | .op o l, .op p r =>
      if h : p = o then
        (proposeArgs σ τ l (h ▸ r)).map (.op o)
      else none
    | _, _ => none
termination_by structural a

def proposeArgs {Γ Δ : Ctx S} (σ τ : Sub S Γ Δ) {ks} (a b : Args S ks Δ) :
    Option (Args S ks Γ) :=
  match a, b with
  | .nil, .nil => some .nil
  | .cons (bs := bs) l ls, .cons r rs => do
    let x ← propose (liftSub σ bs) (liftSub τ bs) l r
    let xs ← proposeArgs σ τ ls rs
    pure (.cons x xs)
termination_by structural a
end

mutual
theorem reconstruct : ∀ {Γ Δ : Ctx S} {σ τ : Sub S Γ Δ}, Separating σ τ n →
    ∀ {s : S.Srt} (t : Term S Γ s), propose σ τ (bind σ t) (bind τ t) = some t
  | _, _, _, _, p, _, .var v => by rw [OSLF.Binding.bind, OSLF.Binding.bind, propose.eq_def, variable_found p]
  | _, _, _, _, p, _, .op o as => by
    rw [OSLF.Binding.bind, OSLF.Binding.bind, propose, operator_missed p]
    simp [reconstructArgs p as]

theorem reconstructArgs : ∀ {Γ Δ : Ctx S} {σ τ : Sub S Γ Δ}, Separating σ τ n →
    ∀ {ks} (as : Args S ks Γ), proposeArgs σ τ (bindArgs σ as) (bindArgs τ as) = some as
  | _, _, _, _, _, _, .nil => by rw [bindArgs, bindArgs, proposeArgs]
  | _, _, _, _, p, _, .cons (bs := bs) t ts => by
    rw [bindArgs, bindArgs, proposeArgs, reconstruct (p.lift bs) t, reconstructArgs p ts]
    rfl
end

private theorem identified (σ τ : Sub S Γ Δ) {a b : Term S Δ s} {v : Var Γ s}
    (h : lookup σ τ a b = some v) : σ s v = a ∧ τ s v = b := by
  unfold lookup at h
  have yes := List.find?_some h
  exact of_decide_eq_true yes

mutual
/-- Each returned term explains both observations, even for substitutions
that are insufficient to ensure uniqueness. -/
theorem explains : ∀ {Γ Δ : Ctx S} (σ τ : Sub S Γ Δ) {s : S.Srt}
    (a b : Term S Δ s) {t : Term S Γ s}, propose σ τ a b = some t →
      bind σ t = a ∧ bind τ t = b
  | _, _, σ, τ, _, .var u, b, _, ok => by
    rw [propose.eq_def] at ok
    cases h : lookup σ τ (.var u) b with
    | none => simp [h] at ok
    | some v =>
      simp only [h, Option.some.injEq] at ok
      subst_vars
      exact identified σ τ h
  | _, _, σ, τ, _, .op o l, b, _, ok => by
    rw [propose.eq_def] at ok
    cases h : lookup σ τ (.op o l) b with
    | some v =>
      simp only [h, Option.some.injEq] at ok
      subst_vars
      exact identified σ τ h
    | none =>
      cases b with
      | var => simp [h] at ok
      | op p r =>
        by_cases e : p = o
        · subst p
          simp [h] at ok
          obtain ⟨xs, built, rfl⟩ := ok
          obtain ⟨hl, hr⟩ := explainsArgs σ τ l r built
          simp only [OSLF.Binding.bind, hl, hr, and_self]
        · simp [h, e] at ok

theorem explainsArgs : ∀ {Γ Δ : Ctx S} (σ τ : Sub S Γ Δ) {ks}
    (a b : Args S ks Δ) {ts : Args S ks Γ}, proposeArgs σ τ a b = some ts →
      bindArgs σ ts = a ∧ bindArgs τ ts = b
  | _, _, _, _, _, .nil, .nil, _, ok => by
    simp [proposeArgs] at ok
    subst_vars
    exact ⟨rfl, rfl⟩
  | _, _, σ, τ, _, .cons (bs := bs) a as, .cons b bs', _, ok => by
    cases x : propose (liftSub σ bs) (liftSub τ bs) a b with
    | none => simp [proposeArgs, x] at ok
    | some t =>
      cases y : proposeArgs σ τ as bs' with
      | none => simp [proposeArgs, x, y] at ok
      | some ts =>
        simp [proposeArgs, x, y] at ok
        subst_vars
        obtain ⟨ha, hb⟩ := explains (liftSub σ bs) (liftSub τ bs) a b x
        obtain ⟨has, hbs⟩ := explainsArgs σ τ as bs' y
        simp only [bindArgs, ha, hb, has, hbs, and_self]
end

theorem propose_iff (p : Separating σ τ n) (a b : Term S Δ s) (t : Term S Γ s) :
    propose σ τ a b = some t ↔ bind σ t = a ∧ bind τ t = b :=
  ⟨explains σ τ a b, fun ⟨l,r⟩ => l ▸ r ▸ reconstruct p t⟩

/-- Two distinct samples determine a unique open family. This includes
families that repeat the parameter, ignore it, or use it under binders. -/
theorem recover_iff {x y : Term S Γ c} (hne : x ≠ y)
    (a b : Term S Γ s) (K : Term S (c :: Γ) s) :
    propose (extend x) (extend y) a b = some K ↔ inst K x = a ∧ inst K y = b :=
  propose_iff (probes hne) a b K

theorem unique {x y : Term S Γ c} (hne : x ≠ y)
    {K L : Term S (c :: Γ) s} (l : inst K x = inst L x) (r : inst K y = inst L y) :
    K = L := by
  exact Option.some.inj (((recover_iff hne _ _ K).mpr ⟨l,r⟩).symm.trans
    ((recover_iff hne _ _ L).mpr ⟨rfl,rfl⟩))

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
/-- A single observation cannot distinguish the identity context from
the constant context holding that very observation. -/
theorem one_insufficient (x : Term S Γ c) :
    ∃ K L : Term S (c :: Γ) c, K ≠ L ∧ inst K x = inst L x :=
  ⟨.var .zero, weaken x, fresh_ne, (inst_hole x).trans (inst_weaken x x).symm⟩


/-- Exact boundary for recovering *all* families. If the observations
collapse, an algorithm cannot choose a unique family in general. -/
theorem separates_iff (x y : Term S Γ c) :
    (∀ (s : S.Srt) (K L : Term S (c :: Γ) s),
      inst K x = inst L x → inst K y = inst L y → K = L) ↔ x ≠ y := by
  constructor
  · intro all eq
    subst y
    obtain ⟨K,L,ne,h⟩ := one_insufficient x
    exact ne (all _ K L h h)
  · exact fun h _ _ _ l r => unique h l r

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
theorem substitute_instance (ρ : Sub S Γ Δ) (K : Term S (c :: Γ) s) (x : Term S Γ c) :
    bind ρ (inst K x) = inst (bind (liftSub ρ [c]) K) (bind ρ x) := by
  unfold inst
  rw [bind_comp, bind_comp]
  congr 1
  funext t v
  cases v with
  | zero => rfl
  | succ v => exact (inst_weaken (ρ _ v) (bind ρ x)).symm

/-- After a substitution, reuse the recovered family by applying the
lifted substitution. Its uniqueness survives exactly while the probes
remain distinct. The premise can be tested in the new context. -/
theorem recover_after (ρ : Sub S Γ Δ) {x y : Term S Γ c} (hne : bind ρ x ≠ bind ρ y)
    {a b : Term S Γ s} {K : Term S (c :: Γ) s}
    (found : propose (extend x) (extend y) a b = some K) :
    propose (extend (bind ρ x)) (extend (bind ρ y)) (bind ρ a) (bind ρ b) =
      some (bind (liftSub ρ [c]) K) := by
  obtain ⟨rfl,rfl⟩ := explains _ _ _ _ found
  exact (recover_iff hne _ _ _).mpr
    ⟨(substitute_instance ρ K x).symm, (substitute_instance ρ K y).symm⟩

/-- Forgetting the evidence that the two instances have the requested
values leaves exactly the domain of successful searches. -/
theorem succeeds_iff {x y : Term S Γ c} (hne : x ≠ y) (a b : Term S Γ s) :
    (propose (extend x) (extend y) a b).isSome = true ↔
      ∃ K : Term S (c :: Γ) s, inst K x = a ∧ inst K y = b := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => recover_iff hne _ _ _

/-! ## From syntax to substitution-respecting operations

The two inputs need only be distinct *now*. Recovering the argument
lets us apply it with new inputs in future contexts, even after a
substitution identifies the original inputs. Arbitrary functions on
the underlying set have no such guarantee.
-/

section Families

/-- A family can be used after instantiating the ambient assumptions.
Its action must commute with every subsequent substitution. -/
structure Family (S : Signature) (Γ : Ctx S) (c s : S.Srt) where
  act : {Δ : Ctx S} → Sub S Γ Δ → Term S Δ c → Term S Δ s
  natural : ∀ {Δ Θ : Ctx S} (ρ : Sub S Γ Δ) (x : Term S Δ c) (ν : Sub S Δ Θ),
    bind ν (act ρ x) = act (fun t v => bind ν (ρ t v)) (bind ν x)

def supply (ρ : Sub S Γ Δ) (x : Term S Δ c) : Sub S (c :: Γ) Δ
  | _, .zero => x
  | _, .succ v => ρ _ v

def interpret (K : Term S (c :: Γ) s) : Family S Γ c s where
  act ρ x := bind (supply ρ x) K
  natural := by
    intro Δ Θ ρ x ν
    rw [bind_comp]
    congr 1
    funext t v
    cases v <;> rfl

/-- Ask the operation at the fresh argument in the extended context. -/
def Family.code (F : Family S Γ c s) : Term S (c :: Γ) s :=
  F.act (fun _ v => .var (.succ v)) (.var .zero)

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
theorem Family.apply_code (F : Family S Γ c s) (ρ : Sub S Γ Δ) (x : Term S Δ c) :
    bind (supply ρ x) F.code = F.act ρ x := by
  unfold Family.code
  rw [F.natural]
  rfl

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
theorem code_interpret (K : Term S (c :: Γ) s) : (interpret K).code = K := by
  have e : supply (fun t (v : Var Γ t) => Term.var (Var.succ (t := c) v))
      (.var .zero : Term S (c :: Γ) c) = (fun _ v => .var v) := by
    funext t v
    cases v <;> rfl
  change bind (supply _ _) K = K
  rw [e, bind_id]

def Family.here (F : Family S Γ c s) (x : Term S Γ c) : Term S Γ s :=
  F.act (fun _ v => .var v) x

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
theorem Family.instance_eq (F : Family S Γ c s) (x : Term S Γ c) :
    inst F.code x = F.here x := by
  have e : extend x = supply (fun _ v => .var v) x := by
    funext t v
    cases v <;> rfl
  rw [inst, e, F.apply_code]
  rfl

/-- A proof-producing consumer may ask for the operation at a fresh variable
even if the producer only disclosed these two old observations. -/
theorem read_code (F : Family S Γ c s) {x y : Term S Γ c} (hne : x ≠ y) :
    propose (extend x) (extend y) (F.here x) (F.here y) = some F.code :=
  (recover_iff hne _ _ _).mpr ⟨F.instance_eq x, F.instance_eq y⟩

theorem two_determine_all (F G : Family S Γ c s) {x y : Term S Γ c} (hne : x ≠ y) :
    (F.here x = G.here x ∧ F.here y = G.here y) ↔
      ∀ {Θ : Ctx S} (ρ : Sub S Γ Θ) (z : Term S Θ c), F.act ρ z = G.act ρ z := by
  constructor
  · rintro ⟨a,b⟩ Θ ρ z
    have read := read_code F hne
    rw [a, b, read_code G hne] at read
    rw [← F.apply_code, ← G.apply_code, Option.some.inj read]
  · intro all
    exact ⟨all _ x, all _ y⟩

/-- For arbitrary set functions, even distinct probes can miss a difference.
Altering just the third value is impossible for a pair of natural operations. -/
theorem forget_naturality {x y z : Term S Γ c} (hne : x ≠ y) (l : z ≠ x) (r : z ≠ y) :
    ∃ f g : Term S Γ c → Term S Γ c,
      f x = g x ∧ f y = g y ∧ f z ≠ g z ∧
      ¬ ∃ F G : Family S Γ c c, F.here = f ∧ G.here = g := by
  let f : Term S Γ c → Term S Γ c := fun _ => x
  let g : Term S Γ c → Term S Γ c := fun u => if u = z then y else x
  have a : f x = g x := by simp [f, g, Ne.symm l]
  have b : f y = g y := by simp [f, g, Ne.symm r]
  have d : f z ≠ g z := by simp [f, g, hne]
  refine ⟨f,g,a,b,d,?_⟩
  rintro ⟨F,G,h,k⟩
  have eq : F.here z = G.here z :=
    (two_determine_all F G hne).mp (by rw [h, k]; exact ⟨a, b⟩) (fun _ v => .var v) z
  exact d (by rw [← h, ← k]; exact eq)

end Families

end Mettapedia.GSLT.Compilation.Correctness.RecoverFamily
