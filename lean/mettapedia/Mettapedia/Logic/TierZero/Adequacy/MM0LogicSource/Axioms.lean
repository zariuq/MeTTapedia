module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Assignment

/-!
# The axioms of a specification hold in MM0

An instance of an axiom on the page is matched by an application of the axiom in MM0. The bound variables of
the axiom get the positions of `Places`, and its regular variables get expressions with the values of what
the page supplies (`supplies_exist`). The condition on disjoint variables is met because the terms of the
page do not mention the variables of the parameters. A premise of the page says that MM0 proves an expression
with the value of the hypothesis, hence the hypothesis itself (`premises_proved`). So the conclusion is
proved, and it has the value of the conclusion of the page (`valid_axiom`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open GuardedPremises (Query Facts)

variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  {L : Layout T.termSignature cs V} {ctx arguments : Context} {hyps : List Preterm} {parameters : List Nat}
  {Ω : List (Ty H V)}

/-- The regular variables of a context as themselves. -/
abbrev plain (ctx : Context) : Names (Fin (regularPositions ctx).length) :=
  distinctNames fun i => (regularPositions ctx)[i.val]

variable (L) in
/-- **An expression for a regular variable of an axiom**: it has the value of what the page supplies, and it does not
mention the positions of the bound variables on which the regular variable does not depend. -/
structure Supplies (θ : Supply L arguments (contextNames L ctx) Ω) (w : (a : Ty H V) → Var Ω a → Nat) (z : Nat → Nat)
    (i : Fin (regularPositions arguments).length) (c : Context) (g : Preterm) : Prop where
  typed : HasType T.termSignature c g [] (unknowns arguments i).2
  value : ∀ (E : Nat → Preterm) (M M' : Stack), Proper arguments M' →
    (∀ y ∈ scopeOf arguments (regularPositions arguments)[i.val], y ∈ keys M') →
      eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) g []
          (enter (namesOf (assigned arguments z E)) M' ++ M) =
        supplied L (symbolValue T.termSignature T.definitions) (plain ctx) θ (along w M) i
          ((scopeOf arguments (regularPositions arguments)[i.val]).map fun y => lookup y M')
  avoids : ∀ y ∈ boundPositions arguments, y ∉ scopeOf arguments (regularPositions arguments)[i.val] →
    ¬ HasVar c (z y) g

theorem Supplies.extended {θ : Supply L arguments (contextNames L ctx) Ω} {w : (a : Ty H V) → Var Ω a → Nat}
    {z : Nat → Nat} {i : Fin (regularPositions arguments).length} {c c' : Context} {g : Preterm}
    (more : Extended (DummyAllowedVal T) c c') (h : Supplies L θ w z i c g) : Supplies L θ w z i c' g :=
  ⟨more.typed h.typed, h.value, fun y hy free occurs => h.avoids y hy free ((more.hasVar_iff h.typed _).mp occurs)⟩

theorem supplies_exist (defined : Defined T.termSignature T.definitions) (ground : GroundRegular ctx)
    (binders : BinderSorts T) (θ : Supply L arguments (contextNames L ctx) Ω)
    {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω} (disjoint : Disjoint L θ κ)
    {w : (a : Ty H V) → Var Ω a → Nat} {ctx' ctx'' : Context} (fits : Fits L w ctx') {z : Nat → Nat} {start : Nat}
    (places : Places L arguments parameters κ w start ctx'' z) (ext : Extended (DummyAllowedVal T) ctx ctx'')
    (more : Extended (DummyAllowedVal T) ctx' ctx'')
    (i : Fin (regularPositions arguments).length) (c : Context) (longer : Extended (DummyAllowedVal T) ctx'' c) :
    ∃ c', Extended (DummyAllowedVal T) c c' ∧ ∃ g, Supplies L θ w z i c' g := by
  let scope := scopeOf arguments (regularPositions arguments)[i.val]
  let bs := (unknowns arguments i).1.map L.map.sortMap
  have length : bs.length = scope.length := by simp [bs, scope, argumentArity]
  have in_scope : ∀ j < bs.length, scope.getD j 0 ∈ scope := fun j hj => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (length ▸ hj), List.getElem_mem]
  have bound : ∀ {y}, y ∈ scope → y ∈ boundPositions arguments := fun hy =>
    (mem_boundPositions_iff _ _).mpr ⟨_, bound_of_scope hy⟩
  let w' : (a : Ty H V) → Var (bs ++ Ω) a → Nat := front bs (fun j => z (scope.getD j 0)) w
  let bad : (a : Ty H V) → Var (bs ++ Ω) a → Prop := fun a v => ∃ s₀ v₀,
    (⟨L.srt s₀, weakenVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) bs (κ s₀ v₀)⟩ :
      Σ a, Var (bs ++ Ω) a) = ⟨a, v⟩
  have reused : ∀ {y s} (v : Var Ω (L.srt s)), y ∈ boundPositions arguments → z y = w _ v →
      bad _ (weakenVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) bs v) := fun {y s} v hy same => by
    obtain ⟨s₀, v₀, eq⟩ := places.reused fits hy v same
    exact ⟨s₀, v₀, congrArg (fun p : Σ a, Var Ω a =>
      (⟨p.1, weakenVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) bs p.2⟩ : Σ a, Var (bs ++ Ω) a)) eq⟩
  obtain ⟨c', longer', g, typed, value, uses⟩ := printed_supply (L := L) defined ground binders (θ i) rfl bad
    (fun a v ⟨s₀, v₀, eq⟩ => by cases eq; exact disjoint.absent i v₀) (ext.trans longer) (w := w')
    (fun s v => front_all (P := fun a y => ∀ s, a = L.srt s → c[y]? = some (Binder.bound s))
      (fun a v s eq => by subst eq; exact (more.trans longer).at (fits.known s v)) bs _
      (fun j hj s eq => by
        have hj' : j < scope.length := length ▸ hj
        have entry : bs[j] = L.srt (sortAt arguments (scope.getD j 0)) := by
          simp [bs, argumentArity, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', scope]
        obtain rfl := L.sorts (entry.symm.trans eq)
        exact longer.at (places.known _ (bound (in_scope j hj)))) _ v s rfl)
  refine ⟨c', longer', g, typed, fun E M M' proper inside => ?_, fun y hy free occurs => ?_⟩
  · refine value _ (under bs (fun j => (scope.map fun y => lookup y M').getD j junk) (along w M)) fun s v good => ?_
    rcases front_cases (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) bs v with ⟨j, hj, eq⟩ | ⟨v, rfl⟩
    · have hj' : j < scope.length := length ▸ hj
      rw [under_front, eq]
      refine Eq.trans ?_ (congrArg (lookup · _) (eq (fun j => z (scope.getD j 0)) w).symm)
      rw [lookup_assigned places.distinct proper M (bound (in_scope j hj)) (inside _ (in_scope j hj))]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    · rw [under_front]
      refine (front_weaken (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) _ bs _ _ v).trans
        (Eq.trans ?_ (congrArg (lookup · _)
          (front_weaken (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) _ bs _ _ v).symm))
      exact (lookup_unassigned proper M fun u hu same => good (reused v hu same)).symm
  · rcases uses _ occurs with outside | ⟨s, v, good, eq⟩
    · have := (List.getElem?_eq_some_iff.mp (longer.at (places.known y hy))).1
      omega
    · rcases front_cases (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) bs v with ⟨j, hj, value⟩ | ⟨v, rfl⟩
      · have := places.distinct _ (bound (in_scope j hj)) y hy ((value _ _).symm.trans eq)
        exact free (this ▸ in_scope j hj)
      · exact good (reused v hy ((front_weaken (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx))
          _ bs _ _ v).symm.trans eq).symm)

/-! ## An application of the axiom -/

variable (L ctx) in
/-- **An application of an axiom in MM0 matches an instance on the page**: the expressions are admissible, the
bound variables have the right positions, and the regular variables have the values of what the page supplies. -/
structure Matches (arguments : Context) (parameters : List Nat) (θ : Supply L arguments (contextNames L ctx) Ω)
    (κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω) (w : (a : Ty H V) → Var Ω a → Nat) (start : Nat)
    (z : Nat → Nat) (E : Nat → Preterm) (c : Context) : Prop where
  places : Places L arguments parameters κ w start c z
  admissible : Substitution.Admissible T.termSignature arguments c (assigned arguments z E)
  given : ∀ (M M' : Stack), Proper arguments M' → ∀ (x : Nat) (hx : x ∈ regularPositions arguments),
    (∀ y ∈ scopeOf arguments x, y ∈ keys M') →
      eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) (E x) []
          (enter (namesOf (assigned arguments z E)) M' ++ M) =
        supplied L (symbolValue T.termSignature T.definitions) (plain ctx) θ (along w M)
          ⟨(regularPositions arguments).idxOf x, List.idxOf_lt_length_of_mem hx⟩
          ((scopeOf arguments x).map fun y => lookup y M')

theorem Places.extended {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω}
    {w : (a : Ty H V) → Var Ω a → Nat} {start : Nat} {c c' : Context} {z : Nat → Nat}
    (more : Extended (DummyAllowedVal T) c c') (h : Places L arguments parameters κ w start c z) :
    Places L arguments parameters κ w start c' z :=
  ⟨h.parameter, h.fresh, h.old, fun x hx => more.at (h.known x hx), h.distinct⟩

theorem matches_exist (defined : Defined T.termSignature T.definitions) (ground : GroundRegular ctx)
    (binders : BinderSorts T) (nodup : parameters.Nodup)
    (allowed : ∀ x ∈ boundPositions arguments, x ∉ parameters → DummyAllowedVal T (sortAt arguments x))
    (θ : Supply L arguments (contextNames L ctx) Ω) {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω}
    (disjoint : Disjoint L θ κ) {w : (a : Ty H V) → Var Ω a → Nat} {ctx' : Context} (fits : Fits L w ctx')
    (ext : Extended (DummyAllowedVal T) ctx ctx') : ∃ c, Extended (DummyAllowedVal T) ctx' c ∧ ∃ z E,
      Matches L ctx arguments parameters θ κ w ctx'.length z E c := by
  obtain ⟨c₁, more₁, z, places⟩ := places_exist fits disjoint.different nodup allowed
  obtain ⟨c₂, more₂, E, all⟩ := extend_all (allowed := DummyAllowedVal T)
    (P := fun n c g => ∀ h : n < (regularPositions arguments).length, Supplies L θ w z ⟨n, h⟩ c g)
    (fun _ {_ _ _} more each h => (each h).extended more) (List.range (regularPositions arguments).length) c₁
    fun n hn c more => by
      obtain ⟨c', more', g, h⟩ := supplies_exist defined ground binders θ disjoint fits places (ext.trans more₁) more₁
        ⟨n, List.mem_range.mp hn⟩ c more
      exact ⟨c', more', g, fun _ => h⟩
  have each : ∀ x (hx : x ∈ regularPositions arguments), Supplies L θ w z
      ⟨(regularPositions arguments).idxOf x, List.idxOf_lt_length_of_mem hx⟩ c₂ (E ((regularPositions arguments).idxOf x)) :=
    fun x hx => all _ (List.mem_range.mpr (List.idxOf_lt_length_of_mem hx)) _
  refine ⟨c₂, more₁.trans more₂, z, fun x => E ((regularPositions arguments).idxOf x), places.extended more₂, ?_, ?_⟩
  · refine assigned_admissible (places.extended more₂).known places.distinct (fun x s deps known => ?_)
      fun x hx y hy free => ?_
    · have hx := (mem_regularPositions_iff _ _).mpr ⟨s, deps, known⟩
      have typed := (each x hx).typed
      simp only [unknowns, nameArity, argumentArity, List.getElem_idxOf] at typed
      rw [sortAt_of known] at typed
      exact typed
    · have avoids := (each x hx).avoids y hy
      simp only [List.getElem_idxOf] at avoids
      exact avoids free
  · intro M M' proper x hx inside
    have value := (each x hx).value (fun x => E ((regularPositions arguments).idxOf x)) M M' proper
    simp only [List.getElem_idxOf] at value
    exact value inside

section
variable {θ : Supply L arguments (contextNames L ctx) Ω} {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω}
  {w : (a : Ty H V) → Var Ω a → Nat} {start : Nat} {z : Nat → Nat} {E : Nat → Preterm} {c : Context}

theorem Matches.extended {c' : Context} (more : Extended (DummyAllowedVal T) c c')
    (h : Matches L ctx arguments parameters θ κ w start z E c) :
    Matches L ctx arguments parameters θ κ w start z E c' := by
  refine ⟨h.places.extended more, ?_, h.given⟩
  obtain ⟨ds, _, rfl⟩ := more
  exact h.admissible.weakenContext _

/-- **An instantiated statement of the axiom has the value of the instance on the page.** -/
theorem Matches.statement (h : Matches L ctx arguments parameters θ κ w start z E c)
    (defined : Defined T.termSignature T.definitions) (ext : Extended (DummyAllowedVal T) ctx c)
    {e e' : Preterm} {s : Nat} (typed : HasType T.termSignature arguments e [] s)
    (substituted : Substitutes (Substitution.ofList (assigned arguments z E)) e e') {Γ : List Nat}
    {w₀ : (s : Nat) → Var Γ s → Nat} (bound : ∀ s v, w₀ s v ∈ boundPositions arguments)
    {t : TableTerm T.termSignature (unknowns arguments) Γ s}
    (writes : Writes T.termSignature T.definitions arguments w₀ t e) (M : Stack) :
    eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) e' [] M =
      value (withNames (tableAlgebra (symbolValue T.termSignature T.definitions))
        (supplied L (symbolValue T.termSignature T.definitions) (plain ctx) θ (along w M))) t
          fun s v => lookup (z (w₀ s v)) M := by
  refine (instantiated defined (ext.faithful _ fun _ hx => hx) h.admissible.typed (fun hu hv name name' => ?_) M _
    (fun x hx a found M' proper inside => ?_) typed (typed.substitute h.admissible.typed substituted) substituted bound
    writes).trans (congrArg (value _ t) (funext fun s => funext fun v => ?_))
  · rw [names_assigned hu] at name
    rw [names_assigned hv] at name'
    exact h.places.distinct _ hu _ hv (Option.some.inj (name.trans name'.symm))
  · obtain ⟨s', deps, known⟩ := (mem_regularPositions_iff _ _).mp hx
    obtain rfl := Option.some.inj ((assigned_regular known).symm.trans found)
    exact h.given M M' proper x hx inside
  · rw [names_assigned (bound s v), Option.getD_some]

/-- The bound variables of a premise are different from those that the parameters and the other variables of the page
stand for. -/
theorem Matches.fits {ctx' : Context} (h : Matches L ctx arguments parameters θ κ w start z E c)
    (fits : Fits L w ctx') (more : Extended (DummyAllowedVal T) ctx' c) {bs : List Nat} (nodup : (bs ++ parameters).Nodup)
    (bound : ∀ x ∈ bs, x ∈ boundPositions arguments) :
    Fits L (Ω := (sorts arguments bs).map L.map.sortMap ++ Ω)
      (front ((sorts arguments bs).map L.map.sortMap) (fun j => z (bs.getD j 0)) w) c := by
  have at_j : ∀ j, j < (sorts arguments bs).length → ∃ h : j < bs.length, bs.getD j 0 = bs[j] := fun j hj => by
    have hj' : j < bs.length := by simpa using hj
    exact ⟨hj', by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']⟩
  refine fits.front more (fun j hj => ?_) (fun i j hi hj same => ?_) fun j hj s v same => ?_
  · obtain ⟨hj', eq⟩ := at_j j hj
    rw [eq, h.places.known _ (bound _ (List.getElem_mem hj'))]
    simp
  · obtain ⟨hi', eqi⟩ := at_j i hi
    obtain ⟨hj', eqj⟩ := at_j j hj
    rw [eqi, eqj] at same
    exact (List.Nodup.getElem_inj_iff (List.nodup_append.mp nodup).1).mp
      (h.places.distinct _ (bound _ (List.getElem_mem hi')) _ (bound _ (List.getElem_mem hj')) same)
  · obtain ⟨hj', eq⟩ := at_j j hj
    rw [eq] at same
    have new := h.places.fresh _ (bound _ (List.getElem_mem hj')) fun inside =>
      (List.nodup_append.mp nodup).2.2 _ (List.getElem_mem hj') _ inside rfl
    have := h.places.old s v
    omega

/-- **A premise of the page proves the hypothesis in MM0.** -/
theorem premise_proved (sound : Sound T) (inside : Inside ctx) {ctx' : Context}
    (h : Matches L ctx arguments parameters θ κ w start z E c) (fits : Fits L w ctx')
    (ext : Extended (DummyAllowedVal T) ctx ctx') (more : Extended (DummyAllowedVal T) ctx' c)
    {hs : Facts Judged (contextNames L ctx) Ω} (holds : ∀ j ∈ hs, Says L ctx hyps ctx' w j)
    {p : Premise T.termSignature arguments parameters} {hypothesis instantiation : Preterm}
    (states : p.States T.definitions hypothesis) (parametersBound : ∀ x ∈ parameters, x ∈ boundPositions arguments)
    (substituted : Substitutes (Substitution.ofList (assigned arguments z E)) hypothesis instantiation)
    (valid : Valid L ctx hyps (p.sequent L hs θ κ)) :
    ∃ c', Extended (DummyAllowedVal T) c c' ∧ Proves T c' hyps instantiation := by
  let bs := (sorts arguments p.binders).map L.map.sortMap
  let w' : (a : Ty H V) → Var (bs ++ Ω) a → Nat := front bs (fun j => z (p.binders.getD j 0)) w
  have provided := valid.2 c w' (ext.trans more) (h.fits fits more states.distinct states.bound) (fun j mem => by
    obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
    exact says_weaken more bs w' (fun _ v => front_weaken (S := Constructor.signature (Terms cs) V) w bs _ _ v) i
      (holds i original))
  obtain ⟨c₁, more₁, e, typed, same, proves⟩ := provided p.sort rfl c (.refl _)
  have ext₁ := ext.trans (more.trans more₁)
  have h₁ := h.extended more₁
  have stated := h₁.statement sound.defined ext₁ states.typed substituted
    (w₀ := positioned arguments p.binders (positioned arguments parameters noPosition))
    (fun s v => front_all (P := fun _ y => y ∈ boundPositions arguments)
      (fun s v => parametersBound _ (positioned_mem s v)) (sorts arguments p.binders) _ (fun j hj => by
        have hj' : j < p.binders.length := by simpa using hj
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using states.bound _ (List.getElem_mem hj')) s v)
    states.writes []
  have equal : eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) e [] [] =
      eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) instantiation [] [] := by
    have filled := L.value_fill (symbolValue T.termSignature T.definitions) (plain ctx) θ
      (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) bs v)
      (liftVarMap L.map.sortMap κ (sorts arguments p.binders)) p.statement (along w' [])
    refine Eq.trans (same []) (Eq.trans filled (Eq.trans (congrArg₂
      (fun names ν => value (withNames (tableAlgebra (symbolValue T.termSignature T.definitions)) names) p.statement ν)
        (congrArg (supplied L (symbolValue T.termSignature T.definitions) (plain ctx) θ) ?_) ?_) stated.symm))
    · funext a v
      exact congrArg (lookup · []) (front_weaken (S := Constructor.signature (Terms cs) V) w bs _ _ v)
    · funext s v
      refine congrArg (lookup · []) ((front_liftVarMap L.map.sortMap κ w (sorts arguments p.binders) _ s v).trans ?_)
      refine Eq.trans ?_ (front_map z (positioned arguments parameters noPosition) (sorts arguments p.binders) _ s v).symm
      exact congrArg (fun w => front (sorts arguments p.binders) (fun j => z (p.binders.getD j 0)) w s v)
        (funext fun s => funext fun v => (h.places.parameter s v).symm)
  obtain ⟨c₂, more₂, proves⟩ := proves.same_value sound inside ext₁ typed
    (states.typed.substitute h₁.admissible.typed substituted) equal
  exact ⟨c₂, more₁.trans more₂, proves⟩

theorem premises_proved (sound : Sound T) (inside : Inside ctx) {ctx' : Context} (fits : Fits L w ctx')
    (ext : Extended (DummyAllowedVal T) ctx ctx')
    {hs : Facts Judged (contextNames L ctx) Ω} (holds : ∀ j ∈ hs, Says L ctx hyps ctx' w j)
    (parametersBound : ∀ x ∈ parameters, x ∈ boundPositions arguments) :
    ∀ {ps : List (Premise T.termSignature arguments parameters)} {hypotheses instantiations : List Preterm},
      List.Forall₂ (fun p h => p.States T.definitions h) ps hypotheses →
      List.Forall₂ (Substitutes (Substitution.ofList (assigned arguments z E))) hypotheses instantiations →
      (∀ p ∈ ps, Valid L ctx hyps (p.sequent L hs θ κ)) →
        ∀ c, Matches L ctx arguments parameters θ κ w start z E c → Extended (DummyAllowedVal T) ctx' c →
          ∃ c', Extended (DummyAllowedVal T) c c' ∧ ∀ h ∈ instantiations, Proves T c' hyps h
  | [], _, _, .nil, .nil, _, c, _, _ => ⟨c, .refl _, fun _ h => by simp at h⟩
  | _ :: _, _, _, .cons states more, .cons substituted others, valid, c, h, longer => by
    obtain ⟨c₁, more₁, first⟩ := premise_proved sound inside h fits ext longer holds states parametersBound substituted
      (valid _ (List.mem_cons_self ..))
    obtain ⟨c₂, more₂, rest⟩ := premises_proved sound inside fits ext holds parametersBound more others
      (fun p hp => valid p (List.mem_cons_of_mem _ hp)) c₁ (h.extended more₁) (longer.trans more₁)
    refine ⟨c₂, more₁.trans more₂, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact first.extended more₂ ((ext.trans (longer.trans more₁)).inside inside)
    · exact rest e he
end

/-- **The axioms of the table hold.** -/
theorem valid_axiom (sound : Sound T) (wellFormed : T.WellFormed) (inside : Inside ctx) (ground : GroundRegular ctx)
    (binders : BinderSorts T) {a : AxiomClause T.termSignature} {index : Nat} {decl : TheoremDecl}
    (known : T.theoremSignature index = some decl) (states : a.States T.definitions decl)
    (allowed : ∀ x ∈ boundPositions a.arguments, x ∉ a.parameters → DummyAllowedVal T (sortAt a.arguments x))
    {hs : Facts Judged (contextNames L ctx) Ω} (θ : Supply L a.arguments (contextNames L ctx) Ω)
    (κ : VarMap L.map.sortMap (sorts a.arguments a.parameters ++ []) Ω) (disjoint : Disjoint L θ κ)
    (premises : ∀ p ∈ a.premises, Valid L ctx hyps (p.sequent L hs θ κ)) :
    Valid L ctx hyps ⟨Ω, hs, theoremOf (L.fill θ (fun _ v => v) κ a.conclusion)⟩ := by
  refine valid_theorem fun ctx' w ext fits holds s sort ctx₁ ext₁ => ?_
  obtain rfl := L.sorts sort
  have fits₁ : Fits L w ctx₁ := ⟨fun s v => ext₁.at (fits.known s v), fits.distinct⟩
  have holds₁ : ∀ j ∈ hs, Says L ctx hyps ctx₁ w j := fun j hj => says_extended ext₁ j (holds j hj)
  obtain ⟨c, more, z, E, matched⟩ := matches_exist sound.defined ground binders states.distinct allowed θ disjoint
    fits₁ (ext.trans ext₁)
  have admissible : ∀ arguments, a.arguments = arguments → Substitution.Admissible T.termSignature arguments c
      (assigned a.arguments z E) := fun _ same => by subst same; exact matched.admissible
  obtain ⟨⟨hypotheses, conclusion⟩, instantiates⟩ :=
    (wellFormed.theorems index decl known).instantiates (admissible _ states.arguments)
  obtain ⟨c', more', proves⟩ := premises_proved sound inside fits₁ (ext.trans ext₁) holds₁ states.bound states.premises
    instantiates.hypotheses premises c matched more
  have extended := (ext.trans ext₁).trans (more.trans more')
  have h := matched.extended more'
  refine ⟨c', more.trans more', conclusion, ?_, ?_, ?_⟩
  · exact states.typed.substitute h.admissible.typed instantiates.conclusion
  · intro M
    refine (h.statement sound.defined extended states.typed instantiates.conclusion (fun s v => states.bound _
      (positioned_mem s v)) states.writes M).trans (Eq.trans ?_ (L.value_fill (symbolValue T.termSignature T.definitions)
        (plain ctx) θ (fun _ v => v) κ a.conclusion (along w M)).symm)
    exact congrArg (value _ a.conclusion) (funext fun s => funext fun v => congrArg (lookup · M) (h.places.parameter s v))
  · obtain ⟨ds, _, rfl⟩ := more'
    exact .theoremApp known (instantiates.weakenContext _) proves

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
