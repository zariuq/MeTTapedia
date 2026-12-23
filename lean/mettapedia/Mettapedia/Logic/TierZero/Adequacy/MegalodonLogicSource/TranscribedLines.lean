module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.NamedOperations
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.OnlyReadings

/-!
# Lines of the page that state what an environment stores

`Transcribes` relates a line without premises to a definition or a known theorem of an environment. An equation is the
definition of an operation when the kernel computes the name of the operation from its left side, and the definition
from its right side, each abstracted over the unknowns of the line. A theorem is a known one when the kernel computes
the known proposition from the line's, with a quantifier for each unknown. All this is for any sorts in place of the
sort parameters.

Such a line holds in every simply typed logic of the environment (`Transcribes.valid`). A set of sequents of the page
that has the core's inferences, those of equality and such lines for all definitions and known theorems of the
environment has what the environment stores (`stores_of_lines`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm weakenCtx)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open GuardedPremises (Query Facts)
open FamilyFormation (Reading Equality)

variable {ks : List (Parametric.Scheme H Constructor)} {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
  {d : Nat} {environment : Environment} {names : List Name}

/-- **A line states what the environment stores**: the definition of the operation `k`, or the known theorem `h`. -/
inductive Transcribes (environment : Environment) (names : List Name) :
    Reading (extension ks rs) → Fin ks.length ⊕ Name → Prop
  | definition {params : List String} (E : ParametricSource.Environment (extension ks rs) (Parameter params))
      {a : Parametric.Ty H (Parameter params)} (l r : T (ParametricSource.frame E) [] a) (k : Fin ks.length) (q : Tm)
      (fuel : Nat) (distinct : params.Nodup) (length : params.length = (ks.get k).names.length)
      (body : (Head.named (names.getD k "")).body? environment = some (typeLams params.length q))
      (left : ∀ {d : Nat} (σ : Parameter params → Srt d) (Ω : List (Srt d)),
        Tm.normalize fuel (write (calls names) (closedSide (noNames ks (Params d)) E σ Ω l)) =
          some (typeApps (.named (names.getD k "")) (types (chosen σ))))
      (right : ∀ {d : Nat} (σ : Parameter params → Srt d) (Ω : List (Srt d)),
        Tm.normalize fuel (write (calls names) (closedSide (noNames ks (Params d)) E σ Ω r)) =
          some (putTypes (types (chosen σ)).reverse q))
      (plain : ∀ {d : Nat} (σ : Parameter params → Srt d) (Ω : List (Srt d)), (∀ x, PlainSort (σ x)) →
        Plain (closedSide (noNames ks (Params d)) E σ Ω l) ∧ Plain (closedSide (noNames ks (Params d)) E σ Ω r)) :
      Transcribes environment names (equational E l r) (.inl k)
  | known {params : List String} (E : ParametricSource.Environment (extension ks rs) (Parameter params))
      (p : T (ParametricSource.frame E) [] prop) (h : Name) (q : Tm) (fuel : Nat) (distinct : params.Nodup)
      (found : environment.lookupKnown? h = some (typeAlls params.length q))
      (typed : inferTerm environment params.length [] q = some .prop)
      (statement : ∀ {d : Nat} (σ : Parameter params → Srt d) (Ω : List (Srt d)),
        Tm.normalize fuel (write (calls names) (closedStatement (noNames ks (Params d)) E σ Ω p)) =
          some (putTypes (types (chosen σ)).reverse q))
      (plain : ∀ {d : Nat} (σ : Parameter params → Srt d) (Ω : List (Srt d)), (∀ x, PlainSort (σ x)) →
        Plain (closedStatement (noNames ks (Params d)) E σ Ω p)) :
      Transcribes environment names (axiomatic E p) (.inr h)

theorem types_eq (as : List (Srt d)) : types as = (as.map kind).map reify := (List.map_map (l := as)).symm

theorem types_reverse (as : List (Srt d)) : (types as).reverse = ((as.map kind).reverse).map reify := by
  rw [types_eq, List.map_reverse]

/-! ## Plain sides

The sorts in a side of a line are computed once, with a type variable for each sort parameter. -/

section
variable {params : List String}

/-- Each sort parameter as a type variable of its own. -/
def ownSorts (params : List String) : Parameter params → Srt params.length :=
  fun x => .param (.inl ⟨params.idxOf x.val, List.idxOf_lt_length_iff.mpr x.prop⟩)

/-- The types at which a term uses the operations of the page. -/
def typesIn {n : Nat} {s : Srt n} (t : T (noNames ks (Params n)) [] s) : List Tp :=
  ((sortsIn t).getD []).map fun a => reify (kind a)

theorem plain_of_types {Γ : List (Srt d)} {s : Srt d} {t : T (noNames ks (Params d)) Γ s}
    {σ : Parameter params → Srt d} (plain : ∀ x, PlainSort (σ x)) (ys : List Tp)
    (same : sortsIn t = some (ys.map (sortAt (chosen σ)))) : Plain t :=
  ⟨_, same, fun a mem => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp mem
    exact plain_sortAt (plain_chosen.mp plain) y⟩

variable (E : ParametricSource.Environment (extension ks rs) (Parameter params)) {σ : Parameter params → Srt d}
  {Ω : List (Srt d)}

theorem plain_side {a : Parametric.Ty H (Parameter params)} {t : T (ParametricSource.frame E) [] a}
    (plain : ∀ x, PlainSort (σ x)) (same : sortsIn (closedSide (noNames ks (Params d)) E σ Ω t) =
      some ((typesIn (closedSide (noNames ks (Params params.length)) E (ownSorts params) [] t)).map
        (sortAt (chosen σ)))) : Plain (closedSide (noNames ks (Params d)) E σ Ω t) := plain_of_types plain _ same

theorem plain_statement {p : T (ParametricSource.frame E) [] prop} (plain : ∀ x, PlainSort (σ x))
    (same : sortsIn (closedStatement (noNames ks (Params d)) E σ Ω p) =
      some ((typesIn (closedStatement (noNames ks (Params params.length)) E (ownSorts params) [] p)).map
        (sortAt (chosen σ)))) : Plain (closedStatement (noNames ks (Params d)) E σ Ω p) := plain_of_types plain _ same
end

/-! ## From the line to the kernel -/

section
variable {Δ : Ctx (Fin d ⊕ Nat)} {a b : Simple d}

theorem Alike.of_conv {m m' : STerm environment Δ a} (conv : BetaEtaConv m m') : Alike m m' := expand_conv conv

/-- Terms that are convertible to terms with the same value have the same value. -/
theorem Alike.of_only {m₁ m₂ : STerm environment Δ a} {n₁ n₂ : STerm environment Δ b} (same : Alike n₁ n₂)
    (one : ∃ m' : STerm environment Δ a, (⟨a, m'⟩ : Σ a, STerm environment Δ a) = ⟨b, n₁⟩ ∧ BetaEtaConv m₁ m')
    (two : ∃ m' : STerm environment Δ a, (⟨a, m'⟩ : Σ a, STerm environment Δ a) = ⟨b, n₂⟩ ∧ BetaEtaConv m₂ m') :
    Alike m₁ m₂ := by
  obtain ⟨_, first, conv⟩ := one
  obtain ⟨_, second, conv'⟩ := two
  cases first
  cases second
  exact (Alike.of_conv conv).trans (same.trans (Alike.of_conv conv').symm)
end

/-- A known proposition is one at all types for its type variables. -/
theorem exists_known (checked : Checked environment) {n : Nat} {q : Tm}
    (typed : inferTerm environment n [] q = some .prop) {σ : List (Simple d)} (length : σ.length = n) :
    ∃ s : ClosedTerm (Constant environment) .prop, Reads environment σ [] q s :=
  exists_reading_proposition checked.types typed length .nil

/-- **Such a line holds in every simply typed logic of the environment.** -/
theorem Transcribes.valid (dictionary : Dictionary environment ks names) (checked : Checked environment)
    {C : GuardedPremises.Interpretation (noNames ks (Params d))} {r : Reading (extension ks rs)}
    {label : Fin ks.length ⊕ Name} (line : Transcribes environment names r label) {E : Sequents environment d}
    (theory : Theory environment E) :
    r.Holds (noNames ks (Params d)) C (Valid E (constantsAt dictionary.named)) := by
  have agree := codes_calls (d := d) dictionary.named
  have pure := fun y => (agree y).1
  cases line with
  | @definition params S a l r k q fuel distinct length body left right plain =>
    refine equational_valid S theory pure l r fun σ Ω => ?_
    obtain ⟨τ, same⟩ := exists_chosen (d := d) (ts := chosen σ) (ks.get k).distinct (by simp [chosen, length])
    let c := constantAt dictionary.named k τ
    have kinds : c.types = (chosen σ).map kind := congrArg (List.map kind) same
    obtain ⟨s, reads⟩ := Constant.exists_definition checked c body
    have size : params.length = c.types.length := by
      rw [kinds, List.length_map, chosen, List.length_map, List.length_attach]
    rw [size] at reads
    have opened := reads_typeLams reads
    rw [List.append_nil] at opened
    have one := codes_write agree (closedSide (noNames ks (Params d)) S σ Ω l)
    have two := codes_write agree (closedSide (noNames ks (Params d)) S σ Ω r)
    refine Alike.of_only (n₁ := .const c) (n₂ := weakenCtx _ s) ?_
      ((only_constant c (by rw [types_eq, kinds])).converts one.1 one.2 (left σ Ω))
      ((only_putTypes opened (by rw [types_reverse, kinds])).converts two.1 two.2 (right σ Ω))
    rw [Alike, expand_definition checked body (by rw [size]; exact reads) _]
    exact .refl _
  | @known params S p h q fuel distinct found typed statement plain =>
    refine axiomatic_valid S theory pure p fun σ Ω hs => ?_
    have size : (((chosen σ).map kind).reverse).length = params.length := by
      rw [List.length_reverse, List.length_map, chosen, List.length_map, List.length_attach]
    obtain ⟨s, reads⟩ := exists_known checked typed size
    have one := codes_write agree (closedStatement (noNames ks (Params d)) S σ Ω p)
    obtain ⟨m, same, conv⟩ := (only_putTypes (Δ := Ω.map kind) reads (types_reverse _)).converts
      (a := .prop) one.1 one.2 (statement σ Ω)
    cases same
    exact theory.conversion one.1 (theory.known (by rw [size]; exact found) reads) (expand_conv conv).symm

/-! ## From the kernel to the line -/

section
variable {D : Query Judged (noNames ks (Params d)) → Prop} {κ : Written (noNames ks (Params d)) environment}
  {Γ : List (Srt d)} {Δ : Ctx (Fin d ⊕ Nat)}

/-- Equal terms of the page have equal simply typed terms, which their normal forms determine. -/
theorem same_onPage (closed : Closed D) (equality : Equality (js := judgments) D) (context : Γ = Δ.map sort)
    {s : Srt d} {l r : T (noNames ks (Params d)) Γ s} (same : Same D l r) {u v u' v' : Tm} (left : Shown D κ l u)
    (right : Shown D κ r v) {fuel : Nat} (one : Tm.normalize fuel u = some u') (two : Tm.normalize fuel v = some v')
    {a : Simple d} {m n : STerm environment Δ a} (first : Only u' m) (second : Only v' n) :
    Same D (onPage κ m) (onPage κ n) := by
  subst context
  obtain ⟨α, m', l', rfl, eq, codes, equal⟩ := left Δ rfl
  cases eq
  obtain ⟨n', codes', equal'⟩ := right.at
  obtain ⟨_, same₁, conv₁⟩ := first.converts codes.1 codes.2 one
  obtain ⟨_, same₂, conv₂⟩ := second.converts codes'.1 codes'.2 two
  cases same₁
  cases same₂
  exact .trans equality (.symm equality (converted closed equality κ conv₁)) (.trans equality (.symm equality equal)
    (.trans equality same (.trans equality equal' (converted closed equality κ conv₂))))

/-- A proposition of the page and its simply typed term are theorems together. -/
theorem proved_onPage (closed : Closed D) (equality : Equality (js := judgments) D) (context : Γ = Δ.map sort)
    {p : T (noNames ks (Params d)) Γ prop} (holds : ∀ hs, D ⟨Γ, hs, «theorem» p⟩) {u v : Tm} (shown : Shown D κ p u)
    {fuel : Nat} (normal : Tm.normalize fuel u = some v) {m : STerm environment Δ .prop} (only : Only v m)
    (hs : Facts Judged (noNames ks (Params d)) (Δ.map sort)) : D ⟨Δ.map sort, hs, «theorem» (onPage κ m)⟩ := by
  subst context
  obtain ⟨m', codes, equal⟩ := Shown.at (α := .prop) shown
  obtain ⟨_, same, conv⟩ := only.converts codes.1 codes.2 normal
  cases same
  exact closed.conversion hs _ _ (holds hs)
    (equality.trans (equal hs) (converted closed equality κ conv hs))
end

theorem exists_line {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, R x y
  | [], [], .nil, _, mem => nomatch mem
  | _ :: _, _ :: _, .cons one _, _, .head _ => ⟨_, .head _, one⟩
  | _ :: _, _ :: _, .cons _ rest, _, .tail _ mem => by
    obtain ⟨x, member, related⟩ := exists_line rest mem
    exact ⟨x, .tail _ member, related⟩

theorem lookupKnown_mem {h : Name} {p : Tm} (found : environment.lookupKnown? h = some p) :
    ∃ t ∈ environment.known, t.name = h := by
  suffices all : ∀ ts : List KnownDecl, lookupKnownList? ts h = some p → ∃ t ∈ ts, t.name = h from all _ found
  intro ts
  induction ts with
  | nil => intro found; cases found
  | cons u ts ih =>
    intro found
    simp only [lookupKnownList?] at found
    split at found
    · rename_i same
      exact ⟨u, .head _, eq_of_beq same⟩
    · obtain ⟨t, member, same⟩ := ih found
      exact ⟨t, .tail _ member, same⟩

/-- **The lines of a page for all definitions and known theorems of an environment give what the environment stores**,
in every set of sequents that has them, the inferences of the core and those of equality. -/
theorem stores_of_lines (dictionary : Dictionary environment ks names) (checked : Checked environment)
    {lines : List (Reading (extension ks rs))} {labels : List (Fin ks.length ⊕ Name)}
    (transcribed : List.Forall₂ (Transcribes environment names) lines labels)
    (definitions : ∀ k : Fin ks.length,
      ((Head.named (names.getD k "")).body? environment).isSome = true → .inl k ∈ labels)
    (theorems : ∀ t ∈ environment.known, .inr t.name ∈ labels)
    {C : GuardedPremises.Interpretation (noNames ks (Params d))} {D : Query Judged (noNames ks (Params d)) → Prop}
    (closed : Closed D) (equality : Equality (js := judgments) D)
    (holds : ∀ r ∈ lines, r.Holds (noNames ks (Params d)) C D) : Stores environment D (operationOf dictionary) where
  closed := closed
  equality := equality
  definition {a} c {t r} Δ body reads := by
    obtain ⟨k, τ, plain, head, kinds, -⟩ := exists_operation dictionary c
    rw [head] at body
    obtain ⟨line, member, transcribes⟩ := exists_line transcribed (definitions k (body ▸ rfl))
    cases transcribes with
    | @definition params S _ l r k q fuel distinct length body' left right plains =>
      obtain rfl := Option.some.inj (body'.symm.trans body)
      obtain ⟨σ, same⟩ := exists_chosen (d := d) (ts := chosen τ) distinct (by simp [chosen, length])
      have plain : ∀ x, PlainSort (σ x) := plain_chosen.mpr (same ▸ plain_chosen.mp plain)
      rw [← same] at kinds
      have size : params.length = c.types.length := by
        rw [kinds, List.length_map, chosen, List.length_map, List.length_attach]
      rw [size] at reads
      have opened := reads_typeLams reads
      rw [List.append_nil] at opened
      have constant := only_constant (Δ := Δ) c (ts := types (chosen σ)) (by rw [types_eq, kinds])
      rw [head] at constant
      have symbols := shown_operations dictionary equality
      exact same_onPage closed equality rfl ((equational_iff S closed equality l _).mp (holds _ member) σ (Δ.map sort))
        (shown equality closed symbols _ (plains σ _ plain).1) (shown equality closed symbols _ (plains σ _ plain).2)
        (left σ _) (right σ _) constant (only_putTypes opened (by rw [types_reverse, kinds]))
  known {h q₀ σ₀ s} Δ hs found reads := by
    obtain ⟨t, stored, rfl⟩ := lookupKnown_mem found
    obtain ⟨line, member, transcribes⟩ := exists_line transcribed (theorems t stored)
    cases transcribes with
    | @known params S p _ q fuel distinct found' typed statement plains =>
      obtain ⟨_, reads'⟩ :=
        exists_known (d := d) checked typed (List.length_replicate (n := params.length) (a := .prop))
      obtain ⟨length, rfl⟩ := typeAlls_injective reads'.ne_typeAll reads.ne_typeAll
        (Option.some.inj (found'.symm.trans found))
      obtain ⟨σ, same⟩ := exists_chosen (d := d) (ts := σ₀.reverse.map sort) distinct (by simp [length])
      have plain : ∀ x, PlainSort (σ x) := plain_chosen.mpr fun a mem => by
        rw [same] at mem
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp mem
        exact ⟨b, rfl⟩
      exact proved_onPage closed equality rfl
        ((axiomatic_iff S closed equality p).mp (holds _ member) σ (Δ.map sort))
        (shown equality closed (shown_operations dictionary equality) _ (plains σ _ plain)) (statement σ _)
        (only_putTypes reads (by rw [types_reverse, same, map_kind_sort, List.reverse_reverse])) hs

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
