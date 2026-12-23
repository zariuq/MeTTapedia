module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Evaluation
public import Mettapedia.Languages.MM0.Kernel.FirstOrderTheories

/-!
# The values of the terms of a table, and conversion

A primitive term applied to arguments has as its value the term itself, applied to the values of its regular
arguments, each below binders for the bound variables that it may depend on. A defined term has the value of
its body. `symbolValue` computes this from the list of definitions, the newest first.

`converts_eval`: **expressions that MM0 converts into each other have the same value.** The conversion is the
relation of the checker's kernel: congruence, and unfolding a definition with dummy variables that are fresh
for the arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.Preterm
  (applyArgs HasType FitsBinder Occurs HasVar SymbolsWithin Substitutes)
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.GSLTPresentation
  (boundPositions regularPositions boundDeps mem_boundPositions_iff mem_regularPositions_iff mem_boundDeps_iff)

/-! ## The value of a term -/

/-- New variables for the variables `ds`, at depth `n`. -/
def opened (ds : List Nat) (n : Nat) : Stack := ds.zipIdx.map fun p => (p.1, level (n + p.2))

@[simp] theorem keys_opened (ds : List Nat) (n : Nat) : keys (opened ds n) = ds := by
  simp [keys, opened, Function.comp_def]

/-- `k` binders around a term. -/
def abstractions : Nat → Nameless → Nameless
  | 0, t => t
  | k + 1, t => .abs (abstractions k t)

/-- The argument at position `u`, below binders for the bound variables that it may depend on. -/
def argumentValue (arguments : Context) (cs : Nat → Closure) (n u : Nat) : Nameless :=
  abstractions (needs arguments u).length
    (cs u (opened (needs arguments u) n) (n + (needs arguments u).length))

/-- The value of a primitive term. -/
def primitive (arguments : Context) (f : Nat) (cs : Nat → Closure) : Value := fun n =>
  ((regularPositions arguments).map (argumentValue arguments cs n)).foldl .app (.symbol f)

/-- The arguments of a term as the variables of its body; other variables of the body are looked up. -/
def formals (arguments : Context) (cs : Nat → Closure) (x : Nat) : Closure :=
  if x < arguments.length then cs x else lookup x

/-- The declared arguments of a term. -/
def argumentsOf (signature : TermSignature) (f : Nat) : Context := ((signature f).map TermDecl.arguments).getD []

theorem argumentsOf_eq {signature : TermSignature} {f : Nat} {d : TermDecl} (known : signature f = some d) :
    argumentsOf signature f = d.arguments := by simp [argumentsOf, known]

/-- **The value of a term**, from the values of its arguments and the definitions, the newest first. -/
def symbolValue (signature : TermSignature) :
    List (Nat × Definition.Body) → Nat → (Nat → Closure) → Value
  | [], f, cs => primitive (argumentsOf signature f) f cs
  | (g, body) :: older, f, cs =>
      if f = g then eval (symbolValue signature older) (formals (argumentsOf signature f) cs) body.expression [] []
      else symbolValue signature older f cs

theorem regular_proper {ctx : Context} {u n : Nat} (regular : u ∈ regularPositions ctx) :
    Proper ctx (opened (needs ctx u) n) := by
  obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp regular
  intro y hy t deps' other
  rw [keys_opened, needs_regular known, mem_boundDeps_iff] at hy
  obtain ⟨⟨t', bound⟩, _⟩ := hy
  simp [bound] at other

theorem primitive_congr {arguments : Context} {f : Nat} {cs cs' : Nat → Closure}
    (agree : Agree arguments cs cs') : primitive arguments f cs = primitive arguments f cs' := by
  funext n
  refine congrArg (fun l => List.foldl Nameless.app (.symbol f) l) (List.map_congr_left fun u regular => ?_)
  obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp regular
  refine congrArg (abstractions _) (congrFun ?_ _)
  exact agree u (List.getElem?_eq_some_iff.mp known).1 _ (regular_proper regular) (by simp)

/-! ## Definitions in layers -/

/-- Every defined term is newer than the terms in the bodies that were there before it, and does not occur in
its own body. -/
inductive Layered : List (Nat × Definition.Body) → Prop
  | nil : Layered []
  | cons {f : Nat} {body : Definition.Body} {older : List (Nat × Definition.Body)} : Layered older →
      (∀ p ∈ (f, body) :: older, SymbolsWithin (· ≠ f) p.2.expression) → Layered ((f, body) :: older)

theorem symbolsWithin_and {P Q : Nat → Prop} {e : Preterm} (h : SymbolsWithin P e) (h' : SymbolsWithin Q e) :
    SymbolsWithin (fun f => P f ∧ Q f) e := by
  induction e with
  | var => trivial
  | term f => exact ⟨h, h'⟩
  | app g a hg ha => exact ⟨hg h.1 h'.1, ha h.2 h'.2⟩

theorem symbolsWithin_all {P : Nat → Prop} (all : ∀ f, P f) : ∀ e : Preterm, SymbolsWithin P e
  | .var _ => trivial
  | .term f => all f
  | .app g a => ⟨symbolsWithin_all all g, symbolsWithin_all all a⟩

theorem lookup_mem {α : Type} {l : List (Nat × α)} {f : Nat} {a : α} (h : l.lookup f = some a) : (f, a) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨g, b⟩ := p
    by_cases same : f = g
    · subst same
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      exact List.mem_cons.mpr (.inl (by rw [h]))
    · have : (f == g) = false := by simpa using same
      simp only [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **Induction over the terms of a table**: a defined term comes after the terms in its body. -/
theorem layered_induction {defs : List (Nat × Definition.Body)} (layered : Layered defs) {P : Nat → Prop}
    (step : ∀ f, (∀ body, defs.lookup f = some body → SymbolsWithin P body.expression) → P f) : ∀ f, P f := by
  induction layered generalizing P with
  | nil => exact fun f => step f fun body h => by simp at h
  | @cons g b older _ fresh ih =>
    have others : ∀ f, f ≠ g → P f := by
      refine ih (P := fun f => f ≠ g → P f) fun f given ne => step f fun body h => ?_
      have : (f == g) = false := by simpa using ne
      simp only [List.lookup_cons, this] at h
      exact (symbolsWithin_and (given body h) (fresh (f, body) (List.mem_cons_of_mem _ (lookup_mem h)))).mono
        fun _ h => h.1 h.2
    intro f
    by_cases same : f = g
    · subst same
      refine step f fun body h => ?_
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      exact h ▸ (fresh (f, b) (List.mem_cons_self ..)).mono others
    · exact others f same

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)}

theorem symbolValue_primitive {f : Nat} (none : defs.lookup f = none) (cs : Nat → Closure) :
    symbolValue signature defs f cs = primitive (argumentsOf signature f) f cs := by
  induction defs with
  | nil => rfl
  | cons p defs ih =>
    obtain ⟨g, b⟩ := p
    by_cases same : f = g
    · simp [same] at none
    · have : (f == g) = false := by simpa using same
      simp only [List.lookup_cons, this] at none
      rw [symbolValue, ite_eq_right same, ih none]

theorem symbolValue_defined (layered : Layered defs) {f : Nat} {body : Definition.Body}
    (known : defs.lookup f = some body) (cs : Nat → Closure) :
    symbolValue signature defs f cs =
      eval (symbolValue signature defs) (formals (argumentsOf signature f) cs) body.expression [] [] := by
  induction layered generalizing f cs body with
  | nil => simp at known
  | @cons g b older _ fresh ih =>
    have skip : ∀ h, h ≠ g → symbolValue signature older h = symbolValue signature ((g, b) :: older) h :=
      fun h ne => funext fun cs => by rw [symbolValue, ite_eq_right ne]
    by_cases same : f = g
    · subst same
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at known
      subst known
      rw [symbolValue, ite_eq_left rfl, eval_symbols skip (fresh _ (List.mem_cons_self ..))]
    · have : (f == g) = false := by simpa using same
      simp only [List.lookup_cons, this] at known
      rw [symbolValue, ite_eq_right same, ih known,
        eval_symbols skip (fresh (f, body) (List.mem_cons_of_mem _ (lookup_mem known)))]
end

/-! ## What the checker guarantees for definitions -/

/-- The definitions of a table come in layers, and each body is an expression of its declared sort that uses no
variable of its declaration outside its scope. -/
structure Defined (signature : TermSignature) (defs : List (Nat × Definition.Body)) : Prop where
  layered : Layered defs
  below : ∀ {f d}, signature f = some d → ∀ {u s : Nat} {deps : Finset Nat},
    d.arguments[u]? = some (.regular s deps) → ∀ y ∈ deps, y < d.arguments.length
  body : ∀ {f body}, defs.lookup f = some body → ∃ d, signature f = some d ∧
    HasType signature (body.context d) body.expression [] d.resultSort ∧
    Scoped signature (body.context d) [] body.expression

section
variable {d : TermDecl} {body : Definition.Body} {u : Nat}

theorem context_left (h : u < d.arguments.length) : (body.context d)[u]? = d.arguments[u]? :=
  List.getElem?_append_left h

theorem context_right (h : d.arguments.length ≤ u) {b : Binder} (known : (body.context d)[u]? = some b) :
    ∃ s, b = .bound s ∧ body.dummies[u - d.arguments.length]? = some s := by
  rw [Definition.Body.context, List.getElem?_append_right h, List.getElem?_map] at known
  cases found : body.dummies[u - d.arguments.length]? with
  | none => simp [found] at known
  | some s => exact ⟨s, by simpa [found, eq_comm] using known, rfl⟩

/-- Later variables do not change the bound variables among given ones. -/
theorem boundDeps_append {ctx rest : Context} {deps : Finset Nat} (below : ∀ y ∈ deps, y < ctx.length) :
    boundDeps (ctx ++ rest) deps = boundDeps ctx deps := by
  simp only [boundDeps, boundPositions, List.length_append, List.range_add, List.filter_append]
  have first : ((List.range ctx.length).filter (Context.isBound (ctx ++ rest))) =
      (List.range ctx.length).filter (Context.isBound ctx) := by
    refine List.filter_congr fun i hi => ?_
    simp [Context.isBound, List.getElem?_append_left (List.mem_range.mp hi)]
  rw [first]
  refine (congrArg _ (List.filter_eq_nil_iff.mpr fun y hy => ?_)).trans (List.append_nil _)
  obtain ⟨hy, _⟩ := List.mem_filter.mp hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  simp only [decide_eq_true_eq]
  exact fun h => absurd (below _ h) (by omega)

theorem needs_append {ctx rest : Context} {x : Nat} (h : x < ctx.length)
    (below : ∀ s deps, ctx[x]? = some (.regular s deps) → ∀ y ∈ deps, y < ctx.length) :
    needs (ctx ++ rest) x = needs ctx x := by
  have same : (ctx ++ rest)[x]? = ctx[x]? := List.getElem?_append_left h
  cases known : ctx[x]? with
  | none => simp [needs, same, known]
  | some b =>
    cases b with
    | bound s => simp [needs, same, known]
    | regular s deps => simp [needs, same, known, boundDeps_append (below s deps known)]
end

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)}

/-- The value of a term depends on its arguments only where these are used. -/
theorem respects (defined : Defined signature defs) : ∀ f, Respects signature (symbolValue signature defs) f := by
  refine layered_induction defined.layered fun f given d known cs cs' agree => ?_
  cases found : defs.lookup f with
  | none =>
    rw [symbolValue_primitive found, symbolValue_primitive found, argumentsOf_eq known]
    exact primitive_congr agree
  | some body =>
    obtain ⟨d', known', _, within⟩ := defined.body found
    obtain rfl := Option.some.inj (known.symm.trans known')
    rw [symbolValue_defined defined.layered found, symbolValue_defined defined.layered found, argumentsOf_eq known]
    refine eval_congr within (given body found) (fun x b hx L proper bound => ?_) Proper.nil (by simp)
    unfold formals
    split
    · next inside =>
      refine agree x inside L (fun y hy s deps regular => proper y hy s deps ?_) fun y hy => bound y ?_
      · rw [context_left (List.getElem?_eq_some_iff.mp regular).1, regular]
      · rwa [Definition.Body.context, needs_append inside fun s deps h => defined.below known h]
    · rfl
end

/-! ## Conversion -/

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)} {ctx : Context} {κ : Nat → Closure}

theorem FitsBinder.typed {a : Preterm} {b : Binder} (fit : FitsBinder signature ctx a b) :
    HasType signature ctx a [] b.sort := by
  cases fit with
  | bound known => exact .var known
  | regular typed => exact typed

/-- **Unfolding a definition does not change the value.** -/
theorem unfolds_eval (defined : Defined signature defs) (faithful : Faithful ctx κ) {f : Nat} {d : TermDecl}
    {args : List Preterm} {images : List Nat} {result : Preterm} (known : signature f = some d)
    (h : Definition.Unfolds signature (fun i => defs.lookup i) ctx f args images result) (L : Stack) :
    eval (symbolValue signature defs) κ (applyArgs (.term f) args) [] L =
      eval (symbolValue signature defs) κ result [] L := by
  cases h with
  | @intro d' body _ known' found fits fresh substituted =>
  obtain rfl := Option.some.inj (known.symm.trans known')
  obtain ⟨d', known', typed, within⟩ := defined.body found
  obtain rfl := Option.some.inj (known.symm.trans known')
  have after := eval_substitute (S := symbolValue signature defs) (κ := κ) L typed substituted []
  rw [enter_nil, List.nil_append] at after
  rw [eval_spine, symbolValue_defined defined.layered found, argumentsOf_eq known, after]
  refine eval_congr within (symbolsWithin_all (respects defined) _) (fun x b hx M _ bound => ?_)
    Proper.nil (by simp)
  have len : args.length = d.arguments.length := fits.length_eq
  have count : body.dummies.length = images.length := fresh.length_eq
  have left : ∀ u, u < d.arguments.length →
      Substitution.ofList (Definition.substitutionValues args images) u = args[u]? := fun u hu =>
    List.getElem?_append_left (len ▸ hu)
  have right : ∀ u, d.arguments.length ≤ u →
      Substitution.ofList (Definition.substitutionValues args images) u =
        (images[u - d.arguments.length]?).map .var := fun u hu =>
    (List.getElem?_append_right (len ▸ hu)).trans (by rw [List.getElem?_map, len])
  unfold formals
  split
  · next inside =>
    obtain ⟨a, ha, fit⟩ := forall₂_right fits (List.getElem?_eq_getElem inside)
    rw [closures_at ha, left x inside, ha]
    refine eval_local faithful (FitsBinder.typed fit) fun y s _ has => lookup_enter L fun u _ => ?_
    by_cases hu : u < d.arguments.length
    · rw [left u hu, namesOf]
    · rw [right u (Nat.le_of_not_lt hu), namesOf, List.getElem?_eq_none (len ▸ Nat.le_of_not_lt hu)]
      cases image : images[u - d.arguments.length]? with
      | none => simp
      | some z =>
        simp only [Option.bind_none, Option.map_some, Option.bind_some, nameOf, Option.some.injEq, reduceCtorEq,
          false_iff]
        rintro rfl
        exact fresh.excludes_arguments z (List.mem_of_getElem? image) a (List.mem_of_getElem? ha) has
  · next outside =>
    obtain ⟨s, rfl, dummy⟩ := context_right (Nat.le_of_not_lt outside) hx
    obtain ⟨z, image⟩ : ∃ z, images[x - d.arguments.length]? = some z :=
      ⟨_, List.getElem?_eq_getElem (count ▸ (List.getElem?_eq_some_iff.mp dummy).1)⟩
    have boundImage : ctx[z]? = some (.bound s) := by
      have typed := fresh.typed signature
      obtain ⟨b, hb, fit⟩ := forall₂_left typed (u := x - d.arguments.length) (a := .var z) (by simp [image])
      rw [List.getElem?_map, dummy] at hb
      obtain rfl := Option.some.inj hb
      cases fit; assumption
    rw [right x (Nat.le_of_not_lt outside), image]
    show lookup x M = κ z _
    rw [faithful.bound boundImage]
    refine (lookup_enter_at L (bound x (by simp [needs_bound hx])) fun u _ => ?_).symm
    by_cases hu : u < d.arguments.length
    · obtain ⟨a, ha, fit⟩ := forall₂_right fits (List.getElem?_eq_getElem hu)
      rw [left u hu, ha, Option.bind_some]
      refine ⟨fun same => ?_, fun same => absurd hu (same ▸ outside)⟩
      cases a with
      | var y =>
        simp only [nameOf, Option.some.injEq] at same
        subst same
        exact absurd (.bound boundImage)
          (fresh.excludes_arguments y (List.mem_of_getElem? image) _ (List.mem_of_getElem? ha))
      | term => simp [nameOf] at same
      | app => simp [nameOf] at same
    · rw [right u (Nat.le_of_not_lt hu)]
      constructor
      · intro same
        cases image' : images[u - d.arguments.length]? with
        | none => simp [image'] at same
        | some z' =>
          simp only [image', Option.map_some, Option.bind_some, nameOf, Option.some.injEq] at same
          subst same
          have := (fresh.distinct.getElem?_inj (List.getElem?_eq_some_iff.mp image').1).mp
            (image'.trans image.symm)
          omega
      · rintro rfl
        simp [image, nameOf]

mutual
/-- **Expressions that MM0 converts into each other have the same value.** -/
theorem converts_eval (defined : Defined signature defs) (faithful : Faithful ctx κ) {l r : Preterm} {s : Nat} :
    Converts signature (fun i => defs.lookup i) ctx l r s → ∀ L, Proper ctx L →
      eval (symbolValue signature defs) κ l [] L = eval (symbolValue signature defs) κ r [] L
  | .refl _ => fun _ _ => rfl
  | .symm h => fun L proper => (converts_eval defined faithful h L proper).symm
  | .trans h h' => fun L proper =>
      (converts_eval defined faithful h L proper).trans (converts_eval defined faithful h' L proper)
  | .unfold known h _ => fun L _ => unfolds_eval defined faithful known h L
  | .congruence (left := left) (right := right) known h => fun L proper => by
    obtain ⟨fits, fits', same⟩ := convertsArgs_eval defined faithful h
    rw [eval_spine, eval_spine]
    refine respects defined _ _ known _ _ fun u hu M properM _ => ?_
    have names : enter (namesOf left) M = enter (namesOf right) M := by
      refine enter_congr fun v hv => ?_
      rcases forall₂_at fits v with ⟨no, none⟩ | ⟨a, b, ha, hb, fit⟩
      · rcases forall₂_at fits' v with ⟨no', _⟩ | ⟨_, _, _, some, _⟩
        · simp [namesOf, no, no']
        · simp [none] at some
      · obtain ⟨a', ha', fit'⟩ := forall₂_right fits' hb
        cases fit with
        | regular _ => exact absurd hb (properM v hv _ _)
        | @bound y t found =>
          cases fit' with
          | @bound y' _ found' =>
            have eq := same v _ _ ha ha' [(y, fun _ => .symbol 0)] fun z hz s deps => by
              simp only [keys_cons, keys_nil, List.mem_singleton] at hz
              simp [hz, found]
            simp only [eval, faithful.bound found, faithful.bound found', lookup_cons, lookup_nil, ite_true] at eq
            by_cases hy : y' = y
            · simp [namesOf, ha, ha', hy]
            · rw [ite_eq_right hy] at eq
              exact absurd (congrFun eq 0) (by simp)
    obtain ⟨a, ha, _⟩ := forall₂_right fits (List.getElem?_eq_getElem hu)
    obtain ⟨a', ha', _⟩ := forall₂_right fits' (List.getElem?_eq_getElem hu)
    rw [closures_at ha, closures_at ha', ← names]
    exact same u a a' ha ha' _ ((properM.enter fits).append proper)

theorem convertsArgs_eval (defined : Defined signature defs) (faithful : Faithful ctx κ)
    {ls rs : List Preterm} {bs : Context} :
    ConvertsArgs signature (fun i => defs.lookup i) ctx ls rs bs →
      List.Forall₂ (FitsBinder signature ctx) ls bs ∧ List.Forall₂ (FitsBinder signature ctx) rs bs ∧
        ∀ (u : Nat) (l r : Preterm), ls[u]? = some l → rs[u]? = some r → ∀ L, Proper ctx L →
          eval (symbolValue signature defs) κ l [] L = eval (symbolValue signature defs) κ r [] L
  | .nil => ⟨.nil, .nil, fun _ _ _ h => by simp at h⟩
  | .cons fit fit' h hs => by
    obtain ⟨fits, fits', same⟩ := convertsArgs_eval defined faithful hs
    refine ⟨.cons fit fits, .cons fit' fits', fun u l r hl hr => ?_⟩
    cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl hr
      exact hl ▸ hr ▸ converts_eval defined faithful h
    | succ u => exact same u l r (by simpa using hl) (by simpa using hr)
end
end

/-! ## Admitted tables -/

section
open FreeVariables (Contributions Images BoundImage)
variable {signature : TermSignature} {ctx : Context}

theorem contributions_at {full : Context} {args : List Preterm} {rest : Context} {frees : List (Finset Nat)}
    {result : Finset Nat} (h : Contributions ctx full args rest frees result) {u s : Nat} {deps : Finset Nat}
    (known : rest[u]? = some (.regular s deps)) : ∃ free bound, frees[u]? = some free ∧
      Images ctx full args deps bound ∧ ∀ y ∈ free, y ∈ bound ∨ y ∈ result := by
  induction h generalizing u with
  | nil => simp at known
  | bound _ ih => cases u with
    | zero => simp at known
    | succ u => simpa using ih (by simpa using known)
  | @regular s' deps' free bound result rest frees images _ ih => cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at known
      obtain ⟨rfl, rfl⟩ := known
      refine ⟨free, bound, rfl, images, fun y hy => ?_⟩
      by_cases inside : y ∈ bound
      · exact .inl inside
      · exact .inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, inside⟩))
    | succ u =>
      obtain ⟨free, bound, h, images, within⟩ := ih (by simpa using known)
      exact ⟨free, bound, by simpa using h, images, fun y hy =>
        (within y hy).imp_right (Finset.mem_union_right _)⟩

/-- The scope of an expression, from the free variables that the checker computes. -/
theorem scoped_of_free {g : Preterm} {as : List Preterm} {frees : List (Finset Nat)} {result : Finset Nat}
    (h : Preterm.FreeSpine signature ctx g as frees result)
    (given : List.Forall₂ (fun a free => ∀ X : List Nat, (∀ y ∈ free, y ∈ X) → Scoped signature ctx X a) as frees)
    (X : List Nat) (within : ∀ y ∈ result, y ∈ X) : Scoped signature ctx X (applyArgs g as) := by
  induction h generalizing X with
  | @var x free supports =>
    cases supports with
    | bound known =>
      refine .var known fun y hy => ?_
      rw [needs_bound known, List.mem_singleton] at hy
      exact hy ▸ within _ (Finset.mem_singleton_self _)
    | regular known =>
      refine .var known fun y hy => ?_
      rw [needs_regular known, mem_boundDeps_iff] at hy
      exact within y hy.2
  | @term f d args frees contributed returned known fits contributes _ =>
    refine .term known fits fun u a s deps ha hd => ?_
    obtain ⟨free, bound, hfree, images, inside⟩ := contributions_at contributes hd
    obtain ⟨free', hfree', scope⟩ := forall₂_left given ha
    obtain rfl := Option.some.inj (hfree.symm.trans hfree')
    refine scope _ fun y hy => List.mem_append.mpr ((inside y hy).imp (fun hy => ?_) fun hy =>
      within y (Finset.mem_union_left _ hy))
    obtain ⟨v, hv, ⟨formal, argument, _⟩⟩ := (images.members y).mp hy
    exact List.mem_filterMap.mpr ⟨v, (mem_boundDeps_iff _ _ _).mpr ⟨⟨_, formal⟩, hv⟩,
      by simp [namesOf, argument, nameOf]⟩
  | app _ _ ih ih' => exact ih' (.cons (fun X hX => ih .nil X hX) given) X within
end

section
open Theory (Runs Step)

private theorem runs_layered {T T' : Theory} {admissions : List Admission} (runs : Runs T admissions T')
    (h : Layered T.definitions ∧
      ∀ p ∈ T.definitions, SymbolsWithin (fun g => T.termSignature g ≠ none) p.2.expression) :
    Layered T'.definitions ∧
      ∀ p ∈ T'.definitions, SymbolsWithin (fun g => T'.termSignature g ≠ none) p.2.expression := by
  induction runs with
  | nil => exact h
  | @cons T middle T' head tail step _ ih =>
    refine ih ?_
    have keep : ∀ g, T.termSignature g ≠ none → middle.termSignature g ≠ none := fun g hg => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hg
      rw [step.extends.terms g d hd]
      simp
    cases step with
    | intro authorized =>
      cases authorized with
      | sort _ => exact h
      | term _ _ => exact ⟨h.1, fun p hp => (h.2 p hp).mono keep⟩
      | axiomDecl _ _ => exact h
      | theoremDecl _ _ _ _ => exact h
      | @definition f d body fresh _ _ admitted =>
        refine ⟨.cons h.1 fun p hp => ?_, fun p hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact admitted.typed.symbols_ne fresh
          · exact (h.2 p hp).mono fun g hg same => hg (by rw [same]; exact fresh)
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact admitted.typed.symbolsDeclared.mono keep
          · exact (h.2 p hp).mono keep

/-- **The definitions of an admitted table** satisfy what is used here, if no term declares that its result
depends on a bound argument. -/
theorem runs_defined {T : Theory} {admissions : List Admission} (runs : Runs {} admissions T)
    (independent : ∀ {f d}, T.termSignature f = some d → d.dependencies = ∅) :
    Defined T.termSignature T.definitions where
  layered := (runs_layered runs ⟨.nil, fun _ h => by cases h⟩).1
  below := fun {_ _} known {_ _ _} hu y hy => by
    obtain ⟨_, deps⟩ := GSLTPresentation.context_wf_getElem?
      ((runs.wellFormed Theory.empty_wellFormed).terms _ _ known).context hu
    obtain ⟨_, _, found⟩ := deps _ _ rfl y hy
    exact (List.getElem?_eq_some_iff.mp found).1
  body := fun {f body} found => by
    obtain ⟨d, known, admitted⟩ := (runs.wellFormed Theory.empty_wellFormed).definitions f body found
    obtain ⟨free, computed, within⟩ := admitted.free
    refine ⟨d, known, admitted.typed, scoped_of_free computed .nil [] fun y hy => ?_⟩
    exact absurd (within hy) (by simp [independent known])
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
