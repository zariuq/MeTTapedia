module

public import Mettapedia.GSLT.LanguageDef.SchemeSubstitution
public import Mettapedia.GSLT.LanguageDef.ABTHeadMapping

/-!
# Trees and schemes of a sort

A signature declares for each operation its arguments and the sort of the whole. An argument stands below variables of
declared sorts, and it has a declared sort. All these sorts are schemes, and they may contain the other arguments. So
`app` can take two types `A` and `B`, a term of sort `Tm (arrow A B)` and a term of sort `Tm A`, and give a term of
sort `Tm B`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {P K N : Type}

/-! ## Signatures -/

/-- What can stand for an unknown: a tree of a sort, below variables of given sorts. The innermost variable comes first,
and its sort may contain the variables after it. All sorts may contain the other unknowns. -/
structure Declaration (K N : Type) where
  binders : List (Term (K ⊕ N))
  sort : Term (K ⊕ N)

/-- A signature declares the arguments of each operation, and the sort of the whole. In all these sorts the arguments
are the unknowns. -/
structure Signature (K : Type) where
  places : K → Nat
  argument : (k : K) → Fin (places k) → Declaration K (Fin (places k))
  result : (k : K) → Term (K ⊕ Fin (places k))

/-- How many variables each argument of an operation binds. -/
def Signature.binders (S : Signature K) (k : K) : List Nat := List.ofFn fun i => (S.argument k i).binders.length

/-- The sorts of variables, with values for the unknowns. -/
def scope (operation : P → K) (value : N → Term K) : List (Term (P ⊕ N)) → List (Term K)
  | [] => []
  | b :: bs => fill operation value bs.length b :: scope operation value bs

/-- The tree at a place in a list of fields. -/
def child (fields : Fields K) (i : Nat) : Term K := (children fields)[i]?.getD (.idx 0)

/-- **The tree has the sort**, below variables of given sorts. -/
inductive HasSort (S : Signature K) : List (Term K) → Term K → Term K → Prop
  | idx {Γ : List (Term K)} {i : Nat} {A : Term K} : Γ[i]? = some A →
      HasSort S Γ (.idx i) (Term.lift 0 (i + 1) A)
  | node {Γ : List (Term K)} (k : K) {fields : Fields K} : bound fields = S.binders k →
      (∀ i : Fin (S.places k), HasSort S
        (scope id (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders ++ Γ)
        (child fields i)
        (fill id (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders.length (S.argument k i).sort)) →
      HasSort S Γ (.node k fields) (fill id (fun j : Fin (S.places k) => child fields j) 0 (S.result k))

/-! ### Signatures whose sorts are schemes -/

/-- Each sort stands below the variables after it. -/
def closedScope : List (Term K) → Bool
  | [] => true
  | b :: bs => Term.supportedAt bs.length b && closedScope bs

/-- The sorts of a declaration conform to the signature. -/
def Declaration.conforms (S : Signature K) (arity : N → Nat) (d : Declaration K N) : Bool :=
  d.binders.all (Term.conforms (bindings S.binders arity)) && Term.conforms (bindings S.binders arity) d.sort

/-- The sorts of a declaration contain only the variables that they stand below. -/
def Declaration.closed (d : Declaration K N) : Bool :=
  closedScope d.binders && Term.supportedAt d.binders.length d.sort

/-- How many variables the arguments of an operation bind. -/
def Signature.arity (S : Signature K) (k : K) (i : Fin (S.places k)) : Nat := (S.argument k i).binders.length

/-- All sorts of a signature conform to it, and contain only the variables that they stand below. -/
structure Signature.Regular (S : Signature K) : Prop where
  arguments : ∀ k i, (S.argument k i).conforms S (S.arity k) = true ∧ (S.argument k i).closed = true
  result : ∀ k, Term.conforms (bindings S.binders (S.arity k)) (S.result k) = true ∧
    Term.supportedAt 0 (S.result k) = true

/-! ## The arguments of a node -/

theorem getElem?_children_substitute (σ : Nat → Term K) : ∀ (fields : Fields K) (i : Nat),
    (children (substituteFields σ fields))[i]? =
      (children fields)[i]?.map (Term.substituteMany (underBinders ((bound fields)[i]?.getD 0) σ))
  | .nil, _ => rfl
  | .cons b t rest, 0 => by rw [substitute_fields_cons]; rfl
  | .cons b t rest, i + 1 => by
      rw [substitute_fields_cons, children, children, bound, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, getElem?_children_substitute σ rest i]

theorem getElem?_children_fill (operation : P → K) (value : N → Term K) (depth : Nat) : ∀ (fields : Fields (P ⊕ N))
    (i : Nat), (children (fillFields operation value depth fields))[i]? =
      (children fields)[i]?.map (fill operation value (depth + (bound fields)[i]?.getD 0))
  | .nil, _ => rfl
  | .cons b t rest, 0 => rfl
  | .cons b t rest, i + 1 => by
      rw [fillFields, children, children, bound, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, getElem?_children_fill operation value depth rest i]

section Arguments
variable {S : Signature K} {k : K}

theorem bound_at {fields : Fields P} (known : bound fields = S.binders k) (i : Fin (S.places k)) :
    (bound fields)[(i : Nat)]?.getD 0 = S.arity k i := by
  rw [known, Signature.binders, List.getElem?_ofFn]
  simp [Signature.arity]

theorem place_inside {fields : Fields P} (known : bound fields = S.binders k) (i : Fin (S.places k)) :
    (i : Nat) < (children fields).length := by
  rw [length_children, known, Signature.binders, List.length_ofFn]
  exact i.isLt

theorem child_of_length {fields : Fields P} {i : Nat} (inside : i < (children fields).length) :
    child fields i = (children fields)[i] := by
  rw [child, List.getElem?_eq_getElem inside, Option.getD_some]

theorem child_substitute (σ : Nat → Term K) {fields : Fields K} (known : bound fields = S.binders k)
    (i : Fin (S.places k)) :
    child (substituteFields σ fields) i = Term.substituteMany (underBinders (S.arity k i) σ) (child fields i) := by
  rw [child, getElem?_children_substitute, bound_at known, List.getElem?_eq_getElem (place_inside known i),
    Option.map_some, Option.getD_some, child_of_length (place_inside known i)]

theorem child_fillFields (operation : P → K) (value : N → Term K) (depth : Nat) {fields : Fields (P ⊕ N)}
    (known : bound fields = S.binders k) (i : Fin (S.places k)) :
    child (fillFields operation value depth fields) i =
      fill operation value (depth + S.arity k i) (child fields i) := by
  rw [child, getElem?_children_fill, bound_at known, List.getElem?_eq_getElem (place_inside known i),
    Option.map_some, Option.getD_some, child_of_length (place_inside known i)]

end Arguments

/-! ## Scopes -/

theorem length_scope (operation : P → K) (value : N → Term K) : ∀ bs : List (Term (P ⊕ N)),
    (scope operation value bs).length = bs.length
  | [] => rfl
  | _ :: bs => by rw [scope, List.length_cons, List.length_cons, length_scope operation value bs]

theorem getElem?_scope (operation : P → K) (value : N → Term K) : ∀ (bs : List (Term (P ⊕ N))) (i : Nat),
    (scope operation value bs)[i]? = bs[i]?.map (fill operation value (bs.length - (i + 1)))
  | [], _ => rfl
  | b :: bs, 0 => by simp [scope]
  | b :: bs, i + 1 => by
      rw [scope, List.getElem?_cons_succ, List.getElem?_cons_succ,
        getElem?_scope operation value bs i, List.length_cons]
      congr 2
      omega

/-! ## Substitution keeps sorts -/

section Transport
variable {S : Signature K}

/-- What the arguments of a node become, and with them the sorts that contain them. -/
theorem fill_child_substitute {k : K} {fields : Fields K} (known : bound fields = S.binders k)
    (σ : Nat → Term K) {depth : Nat} {scheme : Term (K ⊕ Fin (S.places k))}
    (conform : Term.conforms (bindings S.binders (S.arity k)) scheme = true)
    (closed : Term.supportedAt depth scheme = true) :
    fill id (fun j : Fin (S.places k) => child (substituteFields σ fields) j) depth scheme =
      Term.substituteMany (underBinders depth σ)
        (fill id (fun j : Fin (S.places k) => child fields j) depth scheme) := by
  rw [substitute_fill id _ σ depth scheme conform closed]
  congr 1
  funext i
  exact child_substitute σ known i

/-- A relation between substitutions and the sorts before and after it, that is kept below one more variable. -/
theorem under_scope {related : (Nat → Term K) → List (Term K) → List (Term K) → Prop}
    (under : ∀ {σ Γ Δ}, related σ Γ Δ → ∀ A, related (underBinders 1 σ) (A :: Γ) (Term.substituteMany σ A :: Δ))
    {k : K} {fields : Fields K} (known : bound fields = S.binders k) {σ : Nat → Term K}
    {Γ Δ : List (Term K)} (here : related σ Γ Δ) : ∀ bs : List (Term (K ⊕ Fin (S.places k))),
      bs.all (Term.conforms (bindings S.binders (S.arity k))) = true → closedScope bs = true →
      related (underBinders bs.length σ) (scope id (fun j : Fin (S.places k) => child fields j) bs ++ Γ)
        (scope id (fun j : Fin (S.places k) => child (substituteFields σ fields) j) bs ++ Δ)
  | [], _, _ => by rw [List.length_nil, underBinders_zero]; exact here
  | b :: bs, conform, closed => by
      rw [List.all_cons] at conform
      rw [closedScope] at closed
      have rest := under_scope under known here bs
        (Bool.and_eq_true_iff.mp conform).2 (Bool.and_eq_true_iff.mp closed).2
      have next := under rest (fill id (fun j : Fin (S.places k) => child fields j) bs.length b)
      rw [underBinders_underBinders, ← fill_child_substitute known σ
        (Bool.and_eq_true_iff.mp conform).1 (Bool.and_eq_true_iff.mp closed).1] at next
      exact next

/-- **A change of the variables keeps sorts**, if it does so for the variables themselves. -/
theorem HasSort.transport (regular : S.Regular) {related : (Nat → Term K) → List (Term K) → List (Term K) → Prop}
    (atVariable : ∀ {σ Γ Δ i A}, related σ Γ Δ → Γ[i]? = some A →
      HasSort S Δ (σ i) (Term.substituteMany σ (Term.lift 0 (i + 1) A)))
    (under : ∀ {σ Γ Δ}, related σ Γ Δ → ∀ A, related (underBinders 1 σ) (A :: Γ) (Term.substituteMany σ A :: Δ))
    {Γ : List (Term K)} {t A : Term K} (formed : HasSort S Γ t A) :
    ∀ {σ Δ}, related σ Γ Δ → HasSort S Δ (Term.substituteMany σ t) (Term.substituteMany σ A) := by
  induction formed with
  | idx found =>
      intro σ Δ here
      rw [Term.substituteMany_idx]
      exact atVariable here found
  | @node Γ k fields known arguments answers =>
      intro σ Δ here
      have known' : bound (substituteFields σ fields) = S.binders k := (bound_substitute σ fields).trans known
      have result := fill_child_substitute known σ (regular.result k).1 (regular.result k).2
      rw [underBinders_zero] at result
      rw [substitute_node, ← result]
      refine .node k known' fun i => ?_
      obtain ⟨conform, closed⟩ := regular.arguments k i
      have conform := Bool.and_eq_true_iff.mp conform
      have closed := Bool.and_eq_true_iff.mp closed
      rw [child_substitute σ known i, fill_child_substitute known σ conform.2 closed.2]
      exact answers i (under_scope under known here _ conform.1 closed.1)

/-- Each variable becomes a variable of the same sort. -/
def Moves (σ : Nat → Term K) (Γ Δ : List (Term K)) : Prop :=
  ∀ i A, Γ[i]? = some A → ∃ j B, σ i = .idx j ∧ Δ[j]? = some B ∧
    Term.lift 0 (j + 1) B = Term.substituteMany σ (Term.lift 0 (i + 1) A)

theorem Moves.under {σ : Nat → Term K} {Γ Δ : List (Term K)} (here : Moves σ Γ Δ) (A : Term K) :
    Moves (underBinders 1 σ) (A :: Γ) (Term.substituteMany σ A :: Δ) := by
  intro i B found
  cases i with
  | zero =>
      obtain rfl := Option.some.inj found
      exact ⟨0, _, underBinders_below σ Nat.one_pos, rfl, (substitute_lift 1 σ A).symm⟩
  | succ i =>
      obtain ⟨j, C, place, found', sort⟩ := here i B found
      refine ⟨j + 1, C, ?_, found', ?_⟩
      · rw [underBinders_above σ (by omega), Nat.add_sub_cancel, place, lift_idx]
      · rw [← lift_lift, sort, ← substitute_lift, lift_lift]

theorem HasSort.move (regular : S.Regular) {Γ Δ : List (Term K)} {t A : Term K} (formed : HasSort S Γ t A)
    {σ : Nat → Term K} (moves : Moves σ Γ Δ) :
    HasSort S Δ (Term.substituteMany σ t) (Term.substituteMany σ A) :=
  formed.transport regular (related := Moves)
    (fun moves found => by
      obtain ⟨j, B, place, found', sort⟩ := moves _ _ found
      rw [place, ← sort]
      exact .idx found')
    Moves.under moves

theorem moves_past (Δ Γ : List (Term K)) : Moves (fun i => .idx (Δ.length + i)) Γ (Δ ++ Γ) := by
  intro i A found
  refine ⟨Δ.length + i, A, rfl, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, found]
  · rw [Term.substituteMany_renaming, ← lift_zero_eq_renameMany, lift_lift]
    congr 1
    omega

/-- A tree keeps its sort below further variables. -/
theorem HasSort.weaken (regular : S.Regular) (Δ : List (Term K)) {Γ : List (Term K)} {t A : Term K}
    (formed : HasSort S Γ t A) : HasSort S (Δ ++ Γ) (Term.lift 0 Δ.length t) (Term.lift 0 Δ.length A) := by
  have moved := formed.move regular (moves_past Δ Γ)
  rwa [Term.substituteMany_renaming, Term.substituteMany_renaming, ← lift_zero_eq_renameMany,
    ← lift_zero_eq_renameMany] at moved

/-- Each variable is replaced by a tree of its sort. -/
def Replaces (S : Signature K) (σ : Nat → Term K) (Γ Δ : List (Term K)) : Prop :=
  ∀ i A, Γ[i]? = some A → HasSort S Δ (σ i) (Term.substituteMany σ (Term.lift 0 (i + 1) A))

/-- **Substitution keeps sorts.** -/
theorem HasSort.substitute (regular : S.Regular) {Γ Δ : List (Term K)} {t A : Term K} (formed : HasSort S Γ t A)
    {σ : Nat → Term K} (replaces : Replaces S σ Γ Δ) :
    HasSort S Δ (Term.substituteMany σ t) (Term.substituteMany σ A) :=
  formed.transport regular (related := Replaces S) (fun replaces found => replaces _ _ found)
    (fun {σ Γ Δ} here A i B found => by
      cases i with
      | zero =>
          obtain rfl := Option.some.inj found
          rw [underBinders_below σ Nat.one_pos, substitute_lift 1 σ A]
          exact .idx rfl
      | succ i =>
          rw [underBinders_above σ (by omega), Nat.add_sub_cancel, ← lift_lift, substitute_lift]
          exact (here i B found).weaken regular [Term.substituteMany σ A])
    replaces

/-! ### Variables with other names -/

/-- What a change of variables does below one more variable. -/
def below (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

theorem below_injective {ρ : Nat → Nat} (injective : Function.Injective ρ) : Function.Injective (below ρ)
  | 0, 0, _ => rfl
  | 0, _ + 1, same | _ + 1, 0, same => nomatch same
  | _ + 1, _ + 1, same => congrArg _ (injective (Nat.succ.inj same))

theorem underBinders_one_renaming (ρ : Nat → Nat) :
    underBinders 1 (fun i => (.idx (ρ i) : Term K)) = fun i => .idx (below ρ i) := by
  funext i
  cases i with
  | zero => exact underBinders_below _ Nat.one_pos
  | succ i => rw [underBinders_above _ (by omega), Nat.add_sub_cancel, lift_idx, below]

/-- The sorts below other names are the sorts before, for the variables that have a name before. -/
def Reflects (ρ : Nat → Nat) (Γ Δ : List (Term K)) : Prop :=
  ∀ i B, Δ[ρ i]? = some B → ∃ A, Γ[i]? = some A ∧
    Term.lift 0 (ρ i + 1) B = Term.renameMany ρ (Term.lift 0 (i + 1) A)

theorem Reflects.below {ρ : Nat → Nat} {Γ Δ : List (Term K)} (here : Reflects ρ Γ Δ) (A : Term K) :
    Reflects (below ρ) (A :: Γ) (Term.renameMany ρ A :: Δ) := by
  have lifted (t : Term K) : Term.renameMany (Scheme.below ρ) (Term.lift 0 1 t) =
    Term.lift 0 1 (Term.renameMany ρ t) := by
    rw [← Term.substituteMany_renaming, ← Term.substituteMany_renaming, ← underBinders_one_renaming, substitute_lift]
  intro i B found
  cases i with
  | zero =>
      obtain rfl := Option.some.inj found
      exact ⟨A, rfl, (lifted A).symm⟩
  | succ i =>
      obtain ⟨C, found', sort⟩ := here i B found
      exact ⟨C, found', by rw [Scheme.below, ← lift_lift, sort, ← lifted, lift_lift]⟩

/-- **A tree with other names has a sort only if it had one before.** -/
theorem HasSort.reflect (regular : S.Regular) {Δ : List (Term K)} {t' B : Term K} (formed : HasSort S Δ t' B) :
    ∀ {ρ : Nat → Nat} {t : Term K} {Γ : List (Term K)}, t' = Term.renameMany ρ t →
      Function.Injective ρ → Reflects ρ Γ Δ →
      ∃ A, B = Term.renameMany ρ A ∧ HasSort S Γ t A := by
  induction formed with
  | @idx Δ j B found =>
      intro ρ t Γ same injective here
      cases t with
      | node k fields => rw [← Term.substituteMany_renaming, substitute_node] at same; cases same
      | idx i =>
          rw [Term.renameMany_idx] at same
          cases same
          obtain ⟨A, found', sort⟩ := here i B found
          exact ⟨_, sort, .idx found'⟩
  | @node Δ k fields' known' _ answers =>
      intro ρ t Γ same injective here
      cases t with
      | idx i => rw [Term.renameMany_idx] at same; cases same
      | node k' fields =>
          rw [← Term.substituteMany_renaming, substitute_node] at same
          injection same with same fieldsSame
          subst same fieldsSame
          have known : bound fields = S.binders k := (bound_substitute _ fields).symm.trans known'
          have result := fill_child_substitute known (fun i => .idx (ρ i)) (regular.result k).1 (regular.result k).2
          rw [underBinders_zero, Term.substituteMany_renaming] at result
          refine ⟨_, result, .node k known fun i => ?_⟩
          obtain ⟨conform, closed⟩ := regular.arguments k i
          have conform := Bool.and_eq_true_iff.mp conform
          have closed := Bool.and_eq_true_iff.mp closed
          obtain ⟨ρ', names, injective', reflects⟩ := under_scope
            (related := fun σ Γ Δ => ∃ ρ : Nat → Nat, σ = (fun i => .idx (ρ i)) ∧ Function.Injective ρ ∧ Reflects ρ Γ Δ)
            (fun ⟨ρ, names, injective, here⟩ A => ⟨Scheme.below ρ, by rw [names, underBinders_one_renaming],
              below_injective injective, by
                have := here.below A
                rwa [names, Term.substituteMany_renaming]⟩)
            known ⟨ρ, rfl, injective, here⟩ _ conform.1 closed.1
          obtain ⟨A, sort, formed⟩ := answers i (ρ := ρ') (t := child fields i)
            (by rw [child_substitute _ known i, Signature.arity, names, Term.substituteMany_renaming])
              injective' reflects
          rw [fill_child_substitute known _ conform.2 closed.2, names, Term.substituteMany_renaming] at sort
          rwa [← (Term.renameMany_leftInverse _ _ (Function.leftInverse_invFun injective')).injective sort] at formed

end Transport

/-! ## Schemes of a sort -/

/-- **The scheme has the sort**, below variables of given sorts, when the unknowns stand for what is declared for them.
An unknown stands at trees of the sorts of its variables. -/
inductive SchemeHasSort (S : Signature K) (D : N → Declaration K N) :
    List (Term (K ⊕ N)) → Term (K ⊕ N) → Term (K ⊕ N) → Prop
  | idx {Ξ : List (Term (K ⊕ N))} {i : Nat} {A : Term (K ⊕ N)} : Ξ[i]? = some A →
      SchemeHasSort S D Ξ (.idx i) (Term.lift 0 (i + 1) A)
  | operation {Ξ : List (Term (K ⊕ N))} (k : K) {fields : Fields (K ⊕ N)} : bound fields = S.binders k →
      (∀ i : Fin (S.places k), SchemeHasSort S D
        (scope Sum.inl (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders ++ Ξ) (child fields i)
        (fill Sum.inl (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders.length
          (S.argument k i).sort)) →
      SchemeHasSort S D Ξ (.node (.inl k) fields)
        (fill Sum.inl (fun j : Fin (S.places k) => child fields j) 0 (S.result k))
  | unknown {Ξ : List (Term (K ⊕ N))} (n : N) {fields : Fields (K ⊕ N)} :
      bound fields = List.replicate (D n).binders.length 0 →
      (∀ (i : Nat) (A : Term (K ⊕ N)), (D n).binders[i]? = some A → SchemeHasSort S D Ξ (child fields i)
        (Term.substituteMany (supplied Ξ.length (children fields)) (Term.lift 0 (i + 1) A))) →
      SchemeHasSort S D Ξ (.node (.inr n) fields)
        (Term.substituteMany (supplied Ξ.length (children fields)) (D n).sort)

/-- **The value of an unknown is what is declared for it.** -/
def FormedAs (S : Signature K) (Γ : List (Term K)) (D : N → Declaration K N) (v : N → Term K) (n : N) : Prop :=
  HasSort S (scope id v (D n).binders ++ Γ) (v n) (fill id v (D n).binders.length (D n).sort)

section Schemes
variable {S : Signature K} {D : N → Declaration K N}

/-- How many variables the values of the unknowns stand below. -/
def arities (D : N → Declaration K N) (n : N) : Nat := (D n).binders.length

theorem conforms_fields {signature : K → List Nat} : ∀ {expected : List Nat} {fields : Fields K},
    bound fields = expected →
    (∀ t ∈ children fields, Term.conforms signature t = true) → Term.Fields.conforms signature expected fields = true
  | _, .nil, rfl, _ => rfl
  | _, .cons b t rest, rfl, known => by
      rw [bound, Term.Fields.conforms, known t (List.mem_cons_self ..),
        conforms_fields rfl fun u mem => known u (List.mem_cons_of_mem _ mem)]
      simp

theorem conforms_child {signature : K → List Nat} {fields : Fields K}
    (known : ∀ t ∈ children fields, Term.conforms signature t = true) (i : Nat) :
    Term.conforms signature (child fields i) = true := by
  rw [child]
  cases found : (children fields)[i]? with
  | none => rfl
  | some t => exact known t (List.mem_of_getElem? found)

/-- A scheme with a sort conforms to the signature. -/
theorem SchemeHasSort.conforms {Ξ : List (Term (K ⊕ N))} {s A : Term (K ⊕ N)} (formed : SchemeHasSort S D Ξ s A) :
    Term.conforms (bindings S.binders (arities D)) s = true := by
  induction formed with
  | idx _ => rfl
  | @operation Ξ k fields known _ answers =>
      refine conforms_fields known fun t mem => ?_
      obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
      have place : i < S.places k := by
        rwa [length_children, known, Signature.binders, List.length_ofFn] at inside
      rw [← child_of_length inside]
      exact answers ⟨i, place⟩
  | @unknown Ξ n fields known _ answers =>
      refine conforms_fields known fun t mem => ?_
      obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
      have place : i < (D n).binders.length := by
        rwa [length_children, known, List.length_replicate] at inside
      rw [← child_of_length inside]
      exact answers i _ (List.getElem?_eq_getElem place)

/-! ### Instances of sorts -/

/-- The sorts in a scope conform to the signature. -/
def ScopeConforms (S : Signature K) (D : N → Declaration K N) (Ξ : List (Term (K ⊕ N))) : Prop :=
  ∀ A ∈ Ξ, Term.conforms (bindings S.binders (arities D)) A = true

/-- The sort of a variable, seen from below all variables. -/
theorem fill_sort {signature : K → List Nat} {arity : N → Nat} {v : N → Term K} {Ξ : List (Term (K ⊕ N))}
    (conform : ∀ A ∈ Ξ, Term.conforms (bindings signature arity) A = true) {i : Nat} {A : Term (K ⊕ N)}
    (found : Ξ[i]? = some A) :
    fill id v Ξ.length (Term.lift 0 (i + 1) A) = Term.lift 0 (i + 1) (fill id v (Ξ.length - (i + 1)) A) := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [← fill_lift id v (Ξ.length - (i + 1)) (i + 1) A (conform A (List.mem_of_getElem? found))]
  congr 1
  omega

/-- The sort of a variable of the scope, with values for the unknowns. -/
theorem getElem?_scope_append {v : N → Term K} {Ξ : List (Term (K ⊕ N))}
    {Γ : List (Term K)} {i : Nat} {A : Term (K ⊕ N)}
    (found : Ξ[i]? = some A) :
    (scope id v Ξ ++ Γ)[i]? = some (fill id v (Ξ.length - (i + 1)) A) := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [List.getElem?_append_left (by rwa [length_scope]), getElem?_scope, found, Option.map_some]

/-- A variable of the surroundings. -/
theorem getElem?_surroundings {v : N → Term K} {Ξ : List (Term (K ⊕ N))} {Γ : List (Term K)} (i : Nat) :
    (scope id v Ξ ++ Γ)[Ξ.length + i]? = Γ[i]? := by
  rw [List.getElem?_append_right (by rw [length_scope]; omega), length_scope, Nat.add_sub_cancel_left]

section Operation
variable {k : K} {fields : Fields (K ⊕ N)} (known : bound fields = S.binders k)
  (conform : ∀ t ∈ children fields, Term.conforms (bindings S.binders (arities D)) t = true) (v : N → Term K)
include known conform

/-- What an instance makes of a sort that contains the arguments. -/
theorem fill_child_fill (around depth : Nat) {scheme : Term (K ⊕ Fin (S.places k))}
    (proper : Term.conforms (bindings S.binders (S.arity k)) scheme = true) :
    fill id v (around + depth) (fill Sum.inl (fun j : Fin (S.places k) => child fields j) depth scheme) =
      fill id (fun j : Fin (S.places k) => child (fillFields id v around fields) j) depth scheme := by
  have twice := fill_fill (inner := S.binders) (uses := S.arity k) (id : K → K) (id : K → K)
    (fun j : Fin (S.places k) => child fields j) v around depth
      (fun j => conforms_child conform j) (fun _ => rfl) scheme proper
  refine Eq.trans twice ?_
  congr 1
  funext j
  exact (child_fillFields id v around known j).symm

theorem scope_child_fill (Ξ : List (Term (K ⊕ N))) : ∀ bs : List (Term (K ⊕ Fin (S.places k))),
    bs.all (Term.conforms (bindings S.binders (S.arity k))) = true →
      scope id v (scope Sum.inl (fun j : Fin (S.places k) => child fields j) bs ++ Ξ) =
        scope id (fun j : Fin (S.places k) => child (fillFields id v Ξ.length fields) j) bs ++ scope id v Ξ
  | [], _ => rfl
  | b :: bs, proper => by
      rw [List.all_cons] at proper
      rw [scope, List.cons_append, scope, scope, List.cons_append,
        scope_child_fill Ξ bs (Bool.and_eq_true_iff.mp proper).2,
        List.length_append, length_scope, Nat.add_comm, fill_child_fill known conform v Ξ.length bs.length
          (Bool.and_eq_true_iff.mp proper).1]

end Operation

/-- What an instance makes of a sort that contains the variables of an unknown. -/
theorem fill_at_children {n : N} {fields : Fields (K ⊕ N)}
    (conform : ∀ t ∈ children fields, Term.conforms (bindings S.binders (arities D)) t = true)
    (known : bound fields = List.replicate (D n).binders.length 0) (v : N → Term K) (depth : Nat)
    {scheme : Term (K ⊕ N)} (proper : Term.conforms (bindings S.binders (arities D)) scheme = true) :
    fill id v depth (Term.substituteMany (supplied depth (children fields)) scheme) =
      Term.substituteMany (supplied depth (children (fillFields id v depth fields)))
        (fill id v (D n).binders.length scheme) := by
  have once := fill_supplied id v 0 depth conform scheme proper
  rw [Nat.zero_add, Nat.zero_add] at once
  rw [once, children_fill id v depth known, length_children, known, List.length_replicate]

/-! ### An instance has the sort of its scheme -/

theorem scopeConforms_append (regular : S.Regular) {Ξ : List (Term (K ⊕ N))} (scopes : ScopeConforms S D Ξ) {k : K}
    {fields : Fields (K ⊕ N)}
    (conform : ∀ t ∈ children fields, Term.conforms (bindings S.binders (arities D)) t = true)
    (i : Fin (S.places k)) : ScopeConforms S D
      (scope Sum.inl (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders ++ Ξ) := by
  intro A mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨j, found⟩ := List.getElem?_of_mem mem
    rw [getElem?_scope, Option.map_eq_some_iff] at found
    obtain ⟨B, found, rfl⟩ := found
    exact conforms_fill (operations := S.binders) (arity := S.arity k) (operation := Sum.inl) (fun _ => rfl)
      (fun j => conforms_child conform j) _ B
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (regular.arguments k i).1).1 B (List.mem_of_getElem? found))
  · exact scopes A mem

theorem SchemeHasSort.fields_conform {Ξ : List (Term (K ⊕ N))} {h : K ⊕ N} {fields : Fields (K ⊕ N)} {A : Term (K ⊕ N)}
    (formed : SchemeHasSort S D Ξ (.node h fields) A) :
    ∀ t ∈ children fields, Term.conforms (bindings S.binders (arities D)) t = true :=
  conforms_children formed.conforms

theorem heads_child {fields : Fields (K ⊕ N)} : ∀ {i : Nat} {t : Term (K ⊕ N)}, (children fields)[i]? = some t →
    ∀ h ∈ heads t, h ∈ headsFields fields := by
  induction fields using Fields.rec (motive_1 := fun _ => True) with
  | idx => trivial
  | node => trivial
  | nil => intro i t found; cases found
  | cons b u rest _ later =>
      intro i t found h mem
      rw [headsFields, List.mem_append]
      cases i with
      | zero => obtain rfl := Option.some.inj found; exact .inl mem
      | succ i => exact .inr (later (i := i) found h mem)

/-- **An instance has the sort that its scheme has**, if the values are what is declared for the unknowns in the
scheme. -/
theorem SchemeHasSort.instance_formed (regular : S.Regular) (declared : ∀ n, (D n).conforms S (arities D) = true)
    {Γ : List (Term K)} {v : N → Term K} {Ξ : List (Term (K ⊕ N))} {s A : Term (K ⊕ N)}
    (formed : SchemeHasSort S D Ξ s A) : ScopeConforms S D Ξ → (∀ n, .inr n ∈ heads s → FormedAs S Γ D v n) →
      HasSort S (scope id v Ξ ++ Γ) (fill id v Ξ.length s) (fill id v Ξ.length A) := by
  induction formed with
  | @idx Ξ i A found =>
      intro scopes _
      rw [fill, fill_sort scopes found]
      exact .idx (getElem?_scope_append found)
  | @operation Ξ k fields known arguments answers =>
      intro scopes values
      have conform := (SchemeHasSort.operation k known arguments).fields_conform
      have result := fill_child_fill known conform v Ξ.length 0 (regular.result k).1
      rw [Nat.add_zero] at result
      rw [fill, result]
      refine .node k ((bound_fill id v Ξ.length fields).trans known) fun i => ?_
      have proper := Bool.and_eq_true_iff.mp (regular.arguments k i).1
      have found : (children fields)[(i : Nat)]? = some (child fields i) := by
        rw [child_of_length (place_inside known i), List.getElem?_eq_getElem]
      have answer := answers i (scopeConforms_append regular scopes conform i) fun n mem =>
        values n (List.mem_cons_of_mem _ (heads_child found _ mem))
      rw [scope_child_fill known conform v Ξ _ proper.1,
        List.append_assoc, List.length_append, length_scope, Nat.add_comm,
        fill_child_fill known conform v Ξ.length _ proper.2] at answer
      rw [child_fillFields id v Ξ.length known i]
      exact answer
  | @unknown Ξ n fields known arguments answers =>
      intro scopes values
      have conform := (SchemeHasSort.unknown n known arguments).fields_conform
      have declaration := Bool.and_eq_true_iff.mp (declared n)
      have plain := (bound_fill id v Ξ.length fields).trans known
      have count : (children (fillFields id v Ξ.length fields)).length = (D n).binders.length := by
        rw [length_children, plain, List.length_replicate]
      rw [fill, fill_at_children conform known v Ξ.length declaration.2]
      refine HasSort.substitute regular (values n (List.mem_cons_self ..)) fun i B found => ?_
      by_cases inside : i < (D n).binders.length
      · have here := List.getElem?_eq_getElem inside
        rw [getElem?_scope_append here] at found
        cases found
        have proper := List.all_eq_true.mp declaration.1 _ (List.getElem_mem inside)
        have place : i < (children fields).length := by rwa [length_children, known, List.length_replicate]
        have at_ : (children fields)[i]? = some (child fields i) := by
          rw [child_of_length place, List.getElem?_eq_getElem]
        have answer := answers i _ here scopes fun m mem =>
          values m (List.mem_cons_of_mem _ (heads_child at_ _ mem))
        rw [fill_at_children conform known v Ξ.length (by rw [Term.conforms_lift]; exact proper),
          fill_sort (fun A mem => List.all_eq_true.mp declaration.1 A mem) here] at answer
        rw [supplied_below (by omega)]
        have same : (children (fillFields id v Ξ.length fields))[i]'(by omega) =
            fill id v Ξ.length (child fields i) := by
          have := children_fill id v Ξ.length known
          simp only [this, List.getElem_map, child_of_length place]
        rw [same]
        exact answer
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt inside)
        rw [getElem?_surroundings] at found
        rw [supplied_above (by omega), count, Nat.add_sub_cancel_left]
        have sort : Term.substituteMany (supplied Ξ.length (children (fillFields id v Ξ.length fields)))
            (Term.lift 0 ((D n).binders.length + j + 1) B) = Term.lift 0 (j + Ξ.length + 1) B := by
          rw [lift_zero_eq_renameMany, Term.substituteMany_rename,
            lift_zero_eq_renameMany, ← Term.substituteMany_renaming]
          congr 1
          funext l
          rw [supplied_above (by omega), count]
          congr 1
          omega
        rw [sort]
        exact .idx (by rw [Nat.add_comm, getElem?_surroundings, found])

/-! ### An instance with the sort of its scheme shows the sorts of the values -/

/-- What a tree with a sort says about its arguments. -/
theorem HasSort.arguments {Γ : List (Term K)} {k : K} {fields : Fields K} {A : Term K}
    (formed : HasSort S Γ (.node k fields) A) : bound fields = S.binders k ∧
      ∀ i : Fin (S.places k), HasSort S
        (scope id (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders ++ Γ)
        (child fields i)
        (fill id (fun j : Fin (S.places k) => child fields j) (S.argument k i).binders.length
          (S.argument k i).sort) := by
  cases formed with
  | node _ known arguments => exact ⟨known, arguments⟩

theorem SchemeHasSort.sort_of_idx {Ξ : List (Term (K ⊕ N))} {i : Nat} {A : Term (K ⊕ N)}
    (formed : SchemeHasSort S D Ξ (.idx i) A) : ∃ B, Ξ[i]? = some B ∧ A = Term.lift 0 (i + 1) B := by
  cases formed with
  | idx found => exact ⟨_, found, rfl⟩

theorem children_of_variables : ∀ {fields : Fields (K ⊕ N)} {is : List Nat}, variables? fields = some is →
    children fields = is.map Term.idx
  | .nil, _, found => by obtain rfl := Option.some.inj found; rfl
  | .cons 0 (.idx i) rest, is, found => by
      simp only [variables?, Option.map_eq_some_iff] at found
      obtain ⟨js, tail, rfl⟩ := found
      rw [children, children_of_variables tail, List.map_cons]
  | .cons 0 (.node _ _) _, _, found => by simp [variables?] at found
  | .cons (_ + 1) _ _, _, found => by simp [variables?] at found

/-- A head that an instance determines stands in one of the arguments. -/
theorem rigid_child {depth : Nat} {h : K ⊕ N} : ∀ {fields : Fields (K ⊕ N)}, h ∈ rigidFields depth fields →
    ∃ (i : Nat) (t : Term (K ⊕ N)), (children fields)[i]? = some t ∧ h ∈ rigid (depth + (bound fields)[i]?.getD 0) t
  | .nil, mem => nomatch mem
  | .cons b t rest, mem => by
      rw [rigidFields, List.mem_append] at mem
      rcases mem with mem | mem
      · exact ⟨0, t, rfl, mem⟩
      · obtain ⟨i, u, found, mem⟩ := rigid_child mem
        exact ⟨i + 1, u, found, mem⟩

/-- **The values that an instance determines are what is declared for their unknowns**, if the instance has the sort of
the scheme. -/
theorem SchemeHasSort.values_formed (regular : S.Regular) (declared : ∀ n, (D n).conforms S (arities D) = true)
    {Γ : List (Term K)} {v : N → Term K} {Ξ : List (Term (K ⊕ N))} {s A : Term (K ⊕ N)}
    (formed : SchemeHasSort S D Ξ s A) : ScopeConforms S D Ξ →
      HasSort S (scope id v Ξ ++ Γ) (fill id v Ξ.length s) (fill id v Ξ.length A) →
        ∀ n, .inr n ∈ rigid Ξ.length s → FormedAs S Γ D v n := by
  induction formed with
  | idx _ => intro _ _ n mem; cases mem
  | @operation Ξ k fields known arguments answers =>
      intro scopes whole n mem
      have conform := (SchemeHasSort.operation k known arguments).fields_conform
      rw [fill, id_eq] at whole
      obtain ⟨_, parts⟩ := whole.arguments
      rw [rigid, List.mem_cons] at mem
      obtain ⟨i, t, found, mem⟩ := rigid_child (mem.resolve_left (nomatch ·))
      have inside : i < S.places k := by
        have := (List.getElem?_eq_some_iff.mp found).1
        rwa [length_children, known, Signature.binders, List.length_ofFn] at this
      have proper := Bool.and_eq_true_iff.mp (regular.arguments k ⟨i, inside⟩).1
      have part := parts ⟨i, inside⟩
      rw [child_fillFields id v Ξ.length known ⟨i, inside⟩, ← fill_child_fill known conform v Ξ.length _ proper.2,
        ← List.append_assoc, ← scope_child_fill known conform v Ξ _ proper.1] at part
      refine answers ⟨i, inside⟩ (scopeConforms_append regular scopes conform ⟨i, inside⟩) ?_ n ?_
      · rw [List.length_append, length_scope, Nat.add_comm]
        exact part
      · have here : t = child fields i := by rw [child, found, Option.getD_some]
        rw [bound_at known ⟨i, inside⟩, here] at mem
        rw [List.length_append, length_scope, Nat.add_comm]
        exact mem
  | @unknown Ξ n fields known arguments _ =>
      intro scopes whole m mem
      have conform := (SchemeHasSort.unknown n known arguments).fields_conform
      have declaration := Bool.and_eq_true_iff.mp (declared n)
      rw [rigid] at mem
      split at mem
      case isFalse => cases mem
      case isTrue pattern =>
      obtain rfl : m = n := Sum.inr.inj (List.mem_singleton.mp mem)
      unfold distinct at pattern
      split at pattern
      case h_2 => cases pattern
      case h_1 is found =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pattern
      have plain := children_of_variables found
      have count : is.length = (D m).binders.length := by
        rw [← List.length_replicate (n := (D m).binders.length) (a := 0), ← known,
          ← length_children, plain, List.length_map]
      have named (t : Term K) :
          Term.substituteMany (supplied Ξ.length (children (fillFields id v Ξ.length fields))) t =
            Term.renameMany (position Ξ.length is) t := by
        rw [children_variables id v Ξ.length fields is found, supplied_variables, Term.substituteMany_renaming]
      rw [fill, named, fill_at_children conform known v Ξ.length declaration.2, named] at whole
      have injective := position_injective pattern.1 pattern.2
      obtain ⟨A, sort, formed⟩ := whole.reflect regular (Γ := scope id v (D m).binders ++ Γ) rfl injective
        fun i B place => by
          by_cases inside : i < (D m).binders.length
          · have here := List.getElem?_eq_getElem inside
            have proper := List.all_eq_true.mp declaration.1 _ (List.getElem_mem inside)
            have name : position Ξ.length is i = is[i] := by
              rw [position, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have argument := arguments i _ here
            have atPlace : child fields i = .idx is[i] := by
              rw [child, plain, List.getElem?_map,
                List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]
            rw [atPlace] at argument
            obtain ⟨C, known', sort⟩ := argument.sort_of_idx
            have filled := congrArg (fill id v Ξ.length) sort
            rw [fill_at_children conform known v Ξ.length (by rw [Term.conforms_lift]; exact proper), named,
              fill_sort (fun A mem => List.all_eq_true.mp declaration.1 A mem) here, fill_sort scopes known'] at filled
            rw [name, getElem?_scope_append known'] at place
            cases place
            exact ⟨_, getElem?_scope_append here, by rw [name, filled]⟩
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt inside)
            have name (l : Nat) : position Ξ.length is ((D m).binders.length + l) = Ξ.length + l := by
              rw [position, List.getElem?_eq_none (by omega), Option.getD_none]
              omega
            rw [name, getElem?_surroundings] at place
            refine ⟨B, by rw [getElem?_surroundings, place], ?_⟩
            rw [name, lift_zero_eq_renameMany, lift_zero_eq_renameMany, Term.renameMany_comp]
            congr 1
            funext l
            rw [show (D m).binders.length + j + 1 + l = (D m).binders.length + (j + 1 + l) by omega, name]
            omega
      rw [← (Term.renameMany_leftInverse _ _ (Function.leftInverse_invFun injective)).injective sort] at formed
      exact formed

end Schemes

/-! ## The sort of a scheme is computed -/

/-- A tree has one sort. -/
theorem HasSort.unique {S : Signature K} {Γ : List (Term K)} {t A B : Term K} (first : HasSort S Γ t A)
    (second : HasSort S Γ t B) : A = B := by
  cases first with
  | idx found => cases second with | idx found' => rw [Option.some.inj (found.symm.trans found')]
  | node => cases second; rfl

section Computing
variable [DecidableEq K] [DecidableEq N] (S : Signature K) (D : N → Declaration K N)

mutual
/-- The sort of a scheme, if it has one. -/
def sort? (Ξ : List (Term (K ⊕ N))) : Term (K ⊕ N) → Option (Term (K ⊕ N))
  | .idx i => Ξ[i]?.map (Term.lift 0 (i + 1))
  | .node (.inl k) fields =>
      if operationArguments Ξ k fields 0 fields then
        some (fill Sum.inl (fun j : Fin (S.places k) => child fields j) 0 (S.result k)) else none
  | .node (.inr n) fields =>
      if unknownArguments Ξ n fields (D n).binders 0 fields then
        some (Term.substituteMany (supplied Ξ.length (children fields)) (D n).sort) else none

/-- The arguments of an operation from the place `i` on have their sorts. -/
def operationArguments (Ξ : List (Term (K ⊕ N))) (k : K) (fields : Fields (K ⊕ N)) (i : Nat) : Fields (K ⊕ N) → Bool
  | .nil => decide (i = S.places k)
  | .cons b t rest =>
      if inside : i < S.places k then
        decide (b = S.arity k ⟨i, inside⟩) &&
          decide (sort?
            (scope Sum.inl (fun j : Fin (S.places k) => child fields j) (S.argument k ⟨i, inside⟩).binders ++ Ξ) t =
            some (fill Sum.inl (fun j : Fin (S.places k) => child fields j) (S.argument k ⟨i, inside⟩).binders.length
              (S.argument k ⟨i, inside⟩).sort)) &&
          operationArguments Ξ k fields (i + 1) rest
      else false

/-- The arguments of an unknown from the place `i` on have their sorts. -/
def unknownArguments (Ξ : List (Term (K ⊕ N))) (n : N) (fields : Fields (K ⊕ N))
    (sorts : List (Term (K ⊕ N))) (i : Nat) :
    Fields (K ⊕ N) → Bool
  | .nil => sorts.isEmpty
  | .cons b t rest => match sorts with
      | [] => false
      | A :: sorts => decide (b = 0) &&
          decide (sort? Ξ t =
            some (Term.substituteMany (supplied Ξ.length (children fields)) (Term.lift 0 (i + 1) A))) &&
          unknownArguments Ξ n fields sorts (i + 1) rest
end

mutual
theorem hasSort_of_sort? (Ξ : List (Term (K ⊕ N))) (s A : Term (K ⊕ N)) (computed : sort? S D Ξ s = some A) :
    SchemeHasSort S D Ξ s A := by
  match s with
  | .idx i =>
      rw [sort?, Option.map_eq_some_iff] at computed
      obtain ⟨B, found, rfl⟩ := computed
      exact .idx found
  | .node (.inl k) fields =>
      rw [sort?] at computed
      split at computed
      case isFalse => cases computed
      case isTrue known =>
      cases computed
      obtain ⟨binds, arguments⟩ := hasSort_of_operationArguments Ξ k fields 0 fields known
      refine .operation k (by rw [binds, List.drop_zero]) fun i => ?_
      have inside := place_inside (S := S) (k := k) (fields := fields) (by rw [binds, List.drop_zero]) i
      have here := arguments i (by rw [Nat.zero_add]; exact i.isLt) _ (List.getElem?_eq_getElem inside)
      simp only [Nat.zero_add] at here
      rw [child_of_length inside]
      exact here
  | .node (.inr n) fields =>
      rw [sort?] at computed
      split at computed
      case isFalse => cases computed
      case isTrue known =>
      cases computed
      obtain ⟨binds, arguments⟩ := hasSort_of_unknownArguments Ξ n fields (D n).binders 0 fields known
      refine .unknown n binds fun i B found => ?_
      have inside : i < (children fields).length := by
        rw [length_children, binds, List.length_replicate]
        exact (List.getElem?_eq_some_iff.mp found).1
      have here := arguments i B _ found (List.getElem?_eq_getElem inside)
      rw [Nat.zero_add] at here
      rw [child_of_length inside]
      exact here

theorem hasSort_of_operationArguments (Ξ : List (Term (K ⊕ N))) (k : K) (fields : Fields (K ⊕ N)) (i : Nat)
    (rest : Fields (K ⊕ N)) (computed : operationArguments S D Ξ k fields i rest = true) :
    bound rest = (S.binders k).drop i ∧ ∀ (j : Nat) (inside : i + j < S.places k) (t : Term (K ⊕ N)),
      (children rest)[j]? = some t → SchemeHasSort S D
        (scope Sum.inl (fun l : Fin (S.places k) => child fields l) (S.argument k ⟨i + j, inside⟩).binders ++ Ξ) t
        (fill Sum.inl (fun l : Fin (S.places k) => child fields l) (S.argument k ⟨i + j, inside⟩).binders.length
          (S.argument k ⟨i + j, inside⟩).sort) := by
  match rest with
  | .nil =>
      rw [operationArguments, decide_eq_true_eq] at computed
      refine ⟨?_, fun j _ t found => nomatch found⟩
      rw [computed, List.drop_eq_nil_of_le (by rw [Signature.binders, List.length_ofFn])]
      rfl
  | .cons b t rest =>
      rw [operationArguments] at computed
      split at computed
      case isFalse => cases computed
      case isTrue inside =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at computed
      obtain ⟨⟨binds, first⟩, others⟩ := computed
      obtain ⟨binds', later⟩ := hasSort_of_operationArguments Ξ k fields (i + 1) rest others
      refine ⟨?_, fun j inside' u found => ?_⟩
      · have place : i < (S.binders k).length := by rwa [Signature.binders, List.length_ofFn]
        rw [bound, binds', List.drop_eq_getElem_cons place]
        congr 1
        simp only [Signature.binders, List.getElem_ofFn]
        exact binds
      · cases j with
        | zero =>
            obtain rfl := Option.some.inj found
            exact hasSort_of_sort? _ _ _ first
        | succ j =>
            have here := later j (by omega) u found
            simp only [show i + 1 + j = i + (j + 1) by omega] at here
            exact here

theorem hasSort_of_unknownArguments (Ξ : List (Term (K ⊕ N))) (n : N) (fields : Fields (K ⊕ N))
    (sorts : List (Term (K ⊕ N))) (i : Nat) (rest : Fields (K ⊕ N))
    (computed : unknownArguments S D Ξ n fields sorts i rest = true) :
    bound rest = List.replicate sorts.length 0 ∧ ∀ (j : Nat) (A t : Term (K ⊕ N)), sorts[j]? = some A →
      (children rest)[j]? = some t → SchemeHasSort S D Ξ t
        (Term.substituteMany (supplied Ξ.length (children fields)) (Term.lift 0 (i + j + 1) A)) := by
  match rest, sorts with
  | .nil, sorts =>
      rw [unknownArguments, List.isEmpty_iff] at computed
      subst computed
      exact ⟨rfl, fun j A t found => nomatch found⟩
  | .cons b t rest, [] => rw [unknownArguments] at computed; cases computed
  | .cons b t rest, A :: sorts =>
      rw [unknownArguments] at computed
      simp only [Bool.and_eq_true, decide_eq_true_eq] at computed
      obtain ⟨⟨rfl, first⟩, others⟩ := computed
      obtain ⟨binds, later⟩ := hasSort_of_unknownArguments Ξ n fields sorts (i + 1) rest others
      refine ⟨by rw [bound, binds, List.length_cons, List.replicate_succ], fun j B u found found' => ?_⟩
      cases j with
      | zero =>
          obtain rfl := Option.some.inj found
          obtain rfl := Option.some.inj found'
          exact hasSort_of_sort? _ _ _ first
      | succ j =>
          have here := later j B u found found'
          rw [show i + 1 + j + 1 = i + (j + 1) + 1 by omega] at here
          exact here
end

variable {S D}

theorem operationArguments_of {Ξ : List (Term (K ⊕ N))} {k : K} {fields : Fields (K ⊕ N)} : ∀ {i : Nat}
    {rest : Fields (K ⊕ N)}, bound rest = (S.binders k).drop i → i ≤ S.places k →
      (∀ (j : Nat) (inside : i + j < S.places k) (t : Term (K ⊕ N)), (children rest)[j]? = some t → sort? S D
        (scope Sum.inl (fun l : Fin (S.places k) => child fields l) (S.argument k ⟨i + j, inside⟩).binders ++ Ξ) t =
          some (fill Sum.inl (fun l : Fin (S.places k) => child fields l) (S.argument k ⟨i + j, inside⟩).binders.length
            (S.argument k ⟨i + j, inside⟩).sort)) → operationArguments S D Ξ k fields i rest = true
  | i, .nil, binds, upTo, _ => by
      have none := congrArg List.length binds
      rw [bound, List.length_nil, List.length_drop, Signature.binders, List.length_ofFn] at none
      rw [operationArguments, decide_eq_true_eq]
      omega
  | i, .cons b t rest, binds, upTo, sorts => by
      have some_ := congrArg List.length binds
      rw [bound, List.length_cons, List.length_drop, Signature.binders, List.length_ofFn] at some_
      have inside : i < S.places k := by omega
      have place : i < (S.binders k).length := by rwa [Signature.binders, List.length_ofFn]
      rw [bound, List.drop_eq_getElem_cons place] at binds
      obtain ⟨here, later⟩ := List.cons.inj binds
      have first : b = S.arity k ⟨i, inside⟩ := by
        rw [here]
        simp only [Signature.binders, List.getElem_ofFn]
        rfl
      rw [operationArguments, dite_eq_left inside,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      refine ⟨⟨first, sorts 0 inside t rfl⟩, operationArguments_of later inside fun j inside' u found => ?_⟩
      have := sorts (j + 1) (by omega) u found
      simp only [show i + (j + 1) = i + 1 + j by omega] at this
      exact this

theorem unknownArguments_of {Ξ : List (Term (K ⊕ N))} {n : N} {fields : Fields (K ⊕ N)} : ∀ {i : Nat}
    {sorts : List (Term (K ⊕ N))} {rest : Fields (K ⊕ N)}, bound rest = List.replicate sorts.length 0 →
      (∀ (j : Nat) (A t : Term (K ⊕ N)), sorts[j]? = some A → (children rest)[j]? = some t → sort? S D Ξ t =
        some (Term.substituteMany (supplied Ξ.length (children fields)) (Term.lift 0 (i + j + 1) A))) →
      unknownArguments S D Ξ n fields sorts i rest = true
  | _, [], .nil, _, _ => rfl
  | _, [], .cons .., binds, _ => nomatch binds
  | _, _ :: _, .nil, binds, _ => nomatch binds
  | i, A :: sorts, .cons b t rest, binds, known => by
      rw [bound, List.length_cons, List.replicate_succ] at binds
      obtain ⟨here, later⟩ := List.cons.inj binds
      rw [unknownArguments, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      refine ⟨⟨here, known 0 A t rfl rfl⟩, unknownArguments_of later fun j B u found found' => ?_⟩
      rw [show i + 1 + j + 1 = i + (j + 1) + 1 by omega]
      exact known (j + 1) B u found found'

/-- **The computed sort is the sort.** So it can be decided from the text of a scheme whether it has a sort. -/
theorem sort?_iff {Ξ : List (Term (K ⊕ N))} {s A : Term (K ⊕ N)} :
    sort? S D Ξ s = some A ↔ SchemeHasSort S D Ξ s A := by
  refine ⟨hasSort_of_sort? S D Ξ s A, fun formed => ?_⟩
  induction formed with
  | idx found => rw [sort?, found, Option.map_some]
  | @operation Ξ k fields known _ answers =>
      rw [sort?, ite_eq_left (operationArguments_of
        (by rw [known, List.drop_zero]) (Nat.zero_le _) fun j inside t found => ?_)]
      have here := answers ⟨j, by omega⟩
      rw [child, found, Option.getD_some] at here
      simp only [Nat.zero_add]
      exact here
  | @unknown Ξ n fields known _ answers =>
      rw [sort?, ite_eq_left (unknownArguments_of known fun j A t found found' => ?_)]
      have here := answers j A found
      rw [child, found', Option.getD_some] at here
      rw [Nat.zero_add]
      exact here

instance {Ξ : List (Term (K ⊕ N))} {s A : Term (K ⊕ N)} : Decidable (SchemeHasSort S D Ξ s A) :=
  decidable_of_iff _ sort?_iff

end Computing

/-! ### Trees are schemes without unknowns -/

section Trees
variable {L : Type}

theorem bound_mapHeads (change : K → L) : ∀ fields : Fields K, bound (mapFieldHeads change fields) = bound fields
  | .nil => rfl
  | .cons b t rest => by rw [mapFieldHeads, bound, bound, bound_mapHeads change rest]

theorem children_mapHeads (change : K → L) : ∀ fields : Fields K,
    children (mapFieldHeads change fields) = (children fields).map (mapHeads change)
  | .nil => rfl
  | .cons b t rest => by rw [mapFieldHeads, children, children, List.map_cons, children_mapHeads change rest]

theorem child_mapHeads (change : K → L) (fields : Fields K) (i : Nat) :
    child (mapFieldHeads change fields) i = mapHeads change (child fields i) := by
  rw [child, child, children_mapHeads, List.getElem?_map]
  cases (children fields)[i]? <;> rfl

theorem mapHeads_supplied (change : K → L) (depth : Nat) (arguments : List (Term K)) (i : Nat) :
    mapHeads change (supplied depth arguments i) = supplied depth (arguments.map (mapHeads change)) i := by
  rw [supplied, supplied, List.getElem?_map, List.length_map]
  cases arguments[i]? <;> rfl

mutual
/-- A change of the operations of an instance. -/
theorem mapHeads_instance (change : K → L) (operation : P → K) (value : N → Term K) (depth : Nat)
    (scheme : Term (P ⊕ N)) :
    mapHeads change (fill operation value depth scheme) =
      fill (change ∘ operation) (fun n => mapHeads change (value n)) depth scheme := by
  match scheme with
  | .idx i => rfl
  | .node (.inl p) fields => rw [fill, fill, mapHeads, mapFieldHeads_instance change operation value depth fields]; rfl
  | .node (.inr n) fields =>
      rw [fill, fill, mapHeads_substitute, ← mapFieldHeads_instance change operation value depth fields, children_mapHeads]
      congr 1
      funext i
      exact mapHeads_supplied change depth _ i

theorem mapFieldHeads_instance (change : K → L) (operation : P → K) (value : N → Term K) (depth : Nat)
    (fields : Fields (P ⊕ N)) :
    mapFieldHeads change (fillFields operation value depth fields) =
      fillFields (change ∘ operation) (fun n => mapHeads change (value n)) depth fields := by
  match fields with
  | .nil => rfl
  | .cons b t rest =>
      rw [fillFields, fillFields, mapFieldHeads, mapHeads_instance change operation value (depth + b) t,
        mapFieldHeads_instance change operation value depth rest]
end

theorem map_scope (change : K → L) (operation : P → K) (value : N → Term K) : ∀ bs : List (Term (P ⊕ N)),
    (scope operation value bs).map (mapHeads change) =
      scope (change ∘ operation) (fun n => mapHeads change (value n)) bs
  | [] => rfl
  | b :: bs => by rw [scope, scope, List.map_cons, map_scope change operation value bs, mapHeads_instance]

variable {S : Signature K} {D : N → Declaration K N}

/-- **A tree has a sort if it has it as a scheme.** -/
theorem hasSort_iff_scheme {Γ : List (Term K)} {t A : Term K} : HasSort S Γ t A ↔
    SchemeHasSort S D (Γ.map (mapHeads Sum.inl)) (mapHeads Sum.inl t) (mapHeads Sum.inl A) := by
  have injective : Function.Injective (mapHeads (Sum.inl : K → K ⊕ N)) := mapHeads_injective _ Sum.inl_injective
  constructor
  · intro formed
    induction formed with
    | @idx Γ i A found =>
        rw [mapHeads_lift]
        exact .idx (by rw [List.getElem?_map, found, Option.map_some])
    | @node Γ k fields known _ answers =>
        have result := mapHeads_instance (Sum.inl : K → K ⊕ N) id
          (fun j : Fin (S.places k) => child fields j) 0 (S.result k)
        simp only [← child_mapHeads] at result
        rw [result]
        refine .operation k ((bound_mapHeads _ fields).trans known) fun i => ?_
        have here := answers i
        rw [List.map_append, map_scope, mapHeads_instance] at here
        simp only [← child_mapHeads] at here
        exact here
  · suffices ∀ {Ξ s B}, SchemeHasSort S D Ξ s B → ∀ {Γ t}, Ξ = Γ.map (mapHeads Sum.inl) → s = mapHeads Sum.inl t →
        ∃ A, B = mapHeads Sum.inl A ∧ HasSort S Γ t A by
      intro formed
      obtain ⟨B, same, formed⟩ := this formed rfl rfl
      rwa [injective same]
    intro Ξ s B formed
    induction formed with
    | @idx Ξ i B found =>
        rintro Γ t rfl same
        cases t with
        | node k fields => cases same
        | idx j =>
            cases same
            rw [List.getElem?_map, Option.map_eq_some_iff] at found
            obtain ⟨A, found, rfl⟩ := found
            exact ⟨_, (mapHeads_lift _ _ _ A).symm, .idx found⟩
    | unknown n _ _ _ =>
        rintro Γ t rfl same
        cases t <;> cases same
    | @operation Ξ k fields known _ answers =>
        rintro Γ t rfl same
        cases t with
        | idx => cases same
        | node k' fields' =>
            cases same
            have result := mapHeads_instance (Sum.inl : K → K ⊕ N) id
              (fun j : Fin (S.places k) => child fields' j) 0 (S.result k)
            simp only [← child_mapHeads] at result
            refine ⟨_, result.symm, .node k ((bound_mapHeads _ fields').symm.trans known) fun i => ?_⟩
            obtain ⟨A, sort, formed⟩ := answers i
              (Γ := scope id (fun j : Fin (S.places k) => child fields' j) (S.argument k i).binders ++ Γ)
               (t := child fields' i)
              (by rw [List.map_append, map_scope]; simp only [← child_mapHeads]; rfl) (child_mapHeads _ fields' i)
            have expected := mapHeads_instance (Sum.inl : K → K ⊕ N) id (fun j : Fin (S.places k) => child fields' j)
              (S.argument k i).binders.length (S.argument k i).sort
            simp only [← child_mapHeads] at expected
            rwa [← injective (expected.trans sort)] at formed

/-- So this can be decided as well. -/
instance [DecidableEq K] {Γ : List (Term K)} {t A : Term K} : Decidable (HasSort S Γ t A) :=
  decidable_of_iff _ (hasSort_iff_scheme (D := fun n : Empty => n.elim)).symm

end Trees

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
