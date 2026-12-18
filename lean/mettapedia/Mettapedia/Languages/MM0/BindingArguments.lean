module

public import Mettapedia.Languages.MM0.GSLTCompleteness
public import Mettapedia.GSLT.LanguageDef.BindingLayout

/-!
# Recovering literal MM0 binding arguments

A bound formal belongs to an operator occurrence. It can govern zero, one,
or several argument scopes. The reader already collects it once by slot.
Keeping that collection along with the regular arguments suffices to recover
the exact input, including names with no dependent argument. Disjointness
sees those names and also dependencies of regular variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.BindingArguments

open Kernel GSLTPresentation GSLTCompleteness
open Mettapedia.GSLT.LanguageDef (BindingLayout)

variable {T : Theory} {td : TermDecl} {pos : Nat} {bs : Context} {args : List Preterm}
  {bound : List (Nat × Nat × MM0Sort T)} {regular : List (Finset Nat × Preterm)}

/-- Inverting the two collections on actual input. The recursive call can
still look up names in the original slot table, including under shadowing. -/
theorem interleave_collect
    (hb : collectBoundArgs T pos bs args = some bound)
    (hr : collectRegularArgs td bs args = some regular) :
    interleaveArgs bound pos bs (regular.map Prod.snd) = args ∧
    ∀ a, a ∈ args ↔ (∃ p ∈ bound, a = .var p.2.1) ∨ ∃ p ∈ regular, a = p.2 := by
  suffices go : ∀ table : List (Nat × Nat × MM0Sort T),
      (∀ k, pos ≤ k → table.lookup k = bound.lookup k) →
      interleaveArgs table pos bs (regular.map Prod.snd) = args ∧
      ∀ a, a ∈ args ↔ (∃ p ∈ bound, a = .var p.2.1) ∨ ∃ p ∈ regular, a = p.2 from
    go bound (fun _ _ => rfl)
  induction bs generalizing pos args bound regular with
  | nil =>
      cases args with
      | nil => cases hb; cases hr; simp [interleaveArgs]
      | cons => cases hb
  | cons b bs ih =>
      intro table agrees
      cases args with
      | nil => cases b <;> cases hb
      | cons a args =>
          cases b with
          | bound s =>
              cases a with
              | term | app => cases hb
              | var i =>
                  simp only [collectBoundArgs, Bind.bind, Option.bind] at hb
                  cases hm : mkSort? T s with
                  | none => simp [hm] at hb
                  | some ms =>
                      cases ht : collectBoundArgs T (pos+1) bs args with
                      | none => simp [hm, ht] at hb
                      | some tail =>
                          simp only [hm, ht, Option.some.injEq] at hb
                          subst bound
                          have here : table.lookup pos = some (i, ms) := by
                            rw [agrees pos le_rfl]; simp
                          obtain ⟨eq, mem⟩ := ih ht hr table (fun k hk => by
                            rw [agrees k (by omega)]
                            simp only [List.lookup_cons, beq_false_of_ne (show k ≠ pos by omega)])
                          exact ⟨by simp [interleaveArgs, here, eq], fun a => by
                            simp [mem a, or_assoc]⟩
          | regular s deps =>
              simp only [collectRegularArgs, Bind.bind, Option.bind] at hr
              cases ht : collectRegularArgs td bs args with
              | none => simp [ht] at hr
              | some tail =>
                  simp only [ht, Option.some.injEq] at hr
                  subst regular
                  obtain ⟨eq, mem⟩ := ih hb ht table (fun k hk => agrees k (by omega))
                  exact ⟨by simp [interleaveArgs, eq], fun a => by
                    simp [mem a, or_left_comm]⟩

/-- The kernel's dependency test decomposes over the two collections.
Using only free names of the native term would omit the first disjunct. -/
theorem hasVar_iff (hb : collectBoundArgs T pos bs args = some bound)
    (hr : collectRegularArgs td bs args = some regular) (ctx : Context) (i id : Nat) :
    Preterm.HasVar ctx i (.applyArgs (.term id) args) ↔
      (∃ p ∈ bound, Preterm.HasVar ctx i (.var p.2.1)) ∨
      ∃ p ∈ regular, Preterm.HasVar ctx i p.2 := by
  rw [Preterm.hasVar_applyArgs_iff]
  have mem := (interleave_collect hb hr).2
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · cases h
    · rcases (mem a).mp ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact .inl ⟨p, hp, h⟩
      · exact .inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact .inr ⟨_, (mem _).mpr (.inl ⟨p, hp, rfl⟩), h⟩
    · exact .inr ⟨_, (mem _).mpr (.inr ⟨p, hp, rfl⟩), h⟩

/-- Each position of an argument's scope comes from its designated
operator slot, with the original name and sort. -/
theorem scope_slots {ss : List (MM0Sort T)} {ks : List Nat} {xs : List (Nat × MM0Sort T)}
    (h : buildBinderList bound ss ks = some xs) :
    List.Forall₂ (fun k x => bound.lookup k = some x) ks xs := by
  induction ss generalizing ks xs with
  | nil => cases ks <;> cases h; exact .nil
  | cons s ss ih =>
      cases ks with
      | nil => cases h
      | cons k ks =>
          simp only [buildBinderList, Bind.bind, Option.bind] at h
          cases hf : bound.lookup k with
          | none => simp [hf] at h
          | some p =>
              obtain ⟨i, t⟩ := p
              by_cases e : t = s
              · subst t
                cases hr : buildBinderList bound ss ks with
                | none => simp [hf, hr] at h
                | some ys =>
                    simp [hf, hr] at h
                    subst xs
                    exact .cons hf (ih hr)
              · simp [hf, e] at h

/-- Two distinct argument scopes cannot assign different names to the
same formal, even if they list that formal at different positions. -/
theorem shared_slot {ss ts : List (MM0Sort T)} {ks ls : List Nat}
    {xs ys : List (Nat × MM0Sort T)} {k : Nat} {x y : Nat × MM0Sort T}
    (hx : buildBinderList bound ss ks = some xs) (hy : buildBinderList bound ts ls = some ys)
    (px : (k, x) ∈ ks.zip xs) (py : (k, y) ∈ ls.zip ys) : x = y :=
  Option.some.inj ((List.forall₂_zip (scope_slots hx) px).symm.trans
    (List.forall₂_zip (scope_slots hy) py))

/-- Every bound slot is represented in some regular argument scope. -/
def covered (d : TermDecl) : Bool :=
  (boundPositions d.arguments).all fun k =>
    (regularDeps d.arguments).any fun deps => (boundDeps d.arguments deps).contains k

/-- The ordered names induced on one regular argument. -/
def scope {V : Type} (d : TermDecl) (names : Nat → V) (deps : Finset Nat) : List V :=
  (boundDeps d.arguments deps).map names

/-- MM0 keeps the indices of bound slots in the mixed context. An
occurrence records both the regular argument and its ordered dependency
position. Repeated scopes do not conflate argument occurrences. -/
abbrev BoundSlot (d : TermDecl) := {k : Nat // k ∈ boundPositions d.arguments}

abbrev Dependency (d : TermDecl) :=
  Σ i : Fin (regularDeps d.arguments).length,
    Fin (boundDeps d.arguments ((regularDeps d.arguments).get i)).length

def select (d : TermDecl) (u : Dependency d) : BoundSlot d :=
  let ks := boundDeps d.arguments ((regularDeps d.arguments).get u.1)
  ⟨ks.get u.2, (List.mem_filter.mp (ks.get_mem u.2)).1⟩

theorem covered_iff_surjective (d : TermDecl) :
    covered d = true ↔ Function.Surjective (select d) := by
  constructor
  · intro h k
    obtain ⟨ds, mem, inside⟩ := List.any_eq_true.mp (List.all_eq_true.mp h k.val k.property)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.contains_iff_mem.mp inside)
    exact ⟨⟨i,j⟩, Subtype.ext hj⟩
  · intro onto
    apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨⟨i,j⟩, eq⟩ := onto ⟨k,hk⟩
    refine List.any_eq_true.mpr ⟨_, (regularDeps d.arguments).get_mem i, ?_⟩
    exact List.contains_iff_mem.mpr (List.mem_iff_get.mpr ⟨j, congrArg Subtype.val eq⟩)

/-- The general slot-recovery criterion, specialized to the ordered
dependency occurrences of an MM0 declaration. -/
theorem slot_recovery (d : TermDecl) : covered d = true ↔
    Function.Injective (fun f : BoundSlot d → Nat => f ∘ select d) :=
  (covered_iff_surjective d).trans (BindingLayout.recoverable_iff (select d)).symm

theorem scopes_agree_iff {V : Type} {d : TermDecl} {f g : Nat → V} :
    (∀ ds ∈ regularDeps d.arguments, scope d f ds = scope d g ds) ↔
    ∀ u, f (select d u).val = g (select d u).val := by
  constructor
  · rintro same ⟨i,j⟩
    exact List.map_inj_left.mp (same _ ((regularDeps d.arguments).get_mem i))
      _ (List.get_mem _ j)
  · intro agree ds mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    apply List.map_congr_left
    intro k hk
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hk
    exact agree ⟨i,j⟩

theorem agree_on_slots {V : Type} {d : TermDecl} (h : covered d = true)
    {f g : Nat → V} (same : ∀ ds ∈ regularDeps d.arguments, scope d f ds = scope d g ds)
    (k : Nat) (hk : k ∈ boundPositions d.arguments) : f k = g k := by
  obtain ⟨u, hu⟩ := (covered_iff_surjective d).mp h ⟨k,hk⟩
  have he := (scopes_agree_iff.mp same) u
  rw [hu] at he
  exact he

/-- Even globally distinct names detect a missing position. -/
theorem covered_iff (d : TermDecl) :
    covered d = true ↔
      ∀ π ρ : Equiv.Perm Nat,
        (∀ ds ∈ regularDeps d.arguments, scope d π ds = scope d ρ ds) →
        ∀ k ∈ boundPositions d.arguments, π k = ρ k := by
  have exactSlots := BindingLayout.recoverable_on_permutations (select d) Subtype.val
    Subtype.val_injective d.arguments.length
    (fun p => (List.mem_range.mp (List.mem_filter.mp p.property).1).ne)
  rw [covered_iff_surjective, exactSlots]
  refine forall_congr' fun π => forall_congr' fun ρ =>
    imp_congr (scopes_agree_iff (d := d) (f := π) (g := ρ)).symm ?_
  exact ⟨fun h k hk => h ⟨k,hk⟩, fun h k => h k.val k.property⟩

/-- With coverage, equal projected scopes and identical regular payloads
recover the entire named spine, including the original argument order. -/
theorem recover_args {args' : List Preterm} {bound' : List (Nat × Nat × MM0Sort T)}
    (hc : covered td = true)
    (hb : collectBoundArgs T 0 td.arguments args = some bound)
    (hb' : collectBoundArgs T 0 td.arguments args' = some bound')
    (hr : collectRegularArgs td td.arguments args = some regular)
    (hr' : collectRegularArgs td td.arguments args' = some regular)
    (same : ∀ ds ∈ regularDeps td.arguments,
      scope td (fun i => bound.lookup i) ds = scope td (fun i => bound'.lookup i) ds) :
    args = args' := by
  have he : ∀ k, bound.lookup k = bound'.lookup k := by
    intro k
    by_cases h : k ∈ boundPositions td.arguments
    · exact agree_on_slots hc same k h
    have absent {as : List Preterm} {tab : List (Nat × Nat × MM0Sort T)}
        (ht : collectBoundArgs T 0 td.arguments as = some tab) : tab.lookup k = none := by
      cases hl : tab.lookup k with
      | none => rfl
      | some p =>
          obtain ⟨x, ms⟩ := p
          obtain ⟨_, hk, _⟩ := collectBoundArgs_lookup_args ht hl
          rw [Nat.sub_zero] at hk
          have lt := List.getElem?_eq_some_iff.mp hk
          exact (h (List.mem_filter.mpr ⟨List.mem_range.mpr lt.choose,
            by simp [Context.isBound, hk]⟩)).elim
    exact (absent hb).trans (absent hb').symm
  have back (pos : Nat) (ds : Context) (rs : List Preterm) :
      interleaveArgs bound pos ds rs = interleaveArgs bound' pos ds rs := by
    induction ds generalizing pos rs with
    | nil => rfl
    | cons b ds ih =>
        cases b with
        | bound => simp only [interleaveArgs, he, ih]
        | regular => cases rs <;> simp only [interleaveArgs, ih]
  exact (interleave_collect hb hr).1.symm.trans
    ((back _ _ _).trans (interleave_collect hb' hr').1)

namespace Vacuous

/-- The operator `vac {x : expr} : expr` binds a slot with no dependents. -/
def vac : TermDecl := ⟨[.bound 0], 0, ∅⟩

def table : Theory where
  sorts := [(0, {})]
  terms := [(0, vac)]

def context : Context := [.bound 0, .bound 0]
def app (x : Nat) := Preterm.applyArgs (.term 0) [.var x]

theorem admissible : tableWF table = true ∧ binderSortsNonFree table = true ∧
    termArity? table vac = some [] := by decide +kernel

theorem typed (i : Nat) (hi : context[i]? = some (.bound 0)) :
    Preterm.HasType table.termSignature context (app i) [] 0 :=
  hasType_applyArgs_of_fits (td := vac) (tid := 0) rfl (.cons (.bound hi) .nil)

theorem same_alpha : AlphaEq table context (app 0) (app 1) := by
  refine .term (td := vac) (tid := 0) rfl rfl rfl ?_ ?_
  · intro p s h
    cases p with
    | zero =>
        simp [vac] at h
        subst s
        exact ⟨0, 1, rfl, rfl, rfl, rfl⟩
    | succ p => simp [vac] at h
  · intro p s deps a b pairs h
    cases p <;> simp [vac] at h

/-- Even on typed inputs the disjoint-variable test cannot factor through
the alpha quotient. There are no argument binders on which to keep the name. -/
theorem distinguishes :
    Preterm.HasType table.termSignature context (app 0) [] 0 ∧
    Preterm.HasType table.termSignature context (app 1) [] 0 ∧
    AlphaEq table context (app 0) (app 1) ∧
    Preterm.HasVar context 0 (app 0) ∧ ¬ Preterm.HasVar context 0 (app 1) := by
  refine ⟨typed 0 rfl, typed 1 rfl, same_alpha, .argument (.bound rfl), ?_⟩
  intro h
  cases h with
  | function h => cases h
  | argument h => simp [Preterm.hasVar_var_iff, context] at h

end Vacuous

end Mettapedia.Languages.MM0.BindingArguments
