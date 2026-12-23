module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Instances

/-!
# What MM0 proves, the page derives

`Derived`: every term of the page that says what the expression says is derived, wherever the bound
variables of the expression stand on the page. Every provable expression is derived (`derived`), by
induction on its proof in MM0: a theorem is an instance of its clause, a conversion and a renaming of bound
variables do not change values, and terms with the same values are equal on the page. Dummy variables are
left out one after the other (`derived_dummies`). The result is `derives_of_provable`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
  (DummyAllowedVal AlphaEqUnder AlphaEq extractBoundPairs_of_boundSlots hasType_applyArgs_of_fits)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (equation Equality Instances EqualityLaw DerivesWith)

/-- Expressions that differ in the names of bound variables have the same sort. -/
theorem alpha_typed {T : Kernel.Theory} {ctx : Context} {ρ : List (Nat × Nat)} {e e' : Preterm}
    (alpha : AlphaEqUnder T ctx ρ e e') : ∀ s, HasType T.termSignature ctx e [] s →
      HasType T.termSignature ctx e' [] s := by
  induction alpha with
  | bvar hi hj _ =>
    intro s typed
    cases typed with
    | var known =>
      obtain rfl := Option.some.inj (hi.symm.trans known)
      exact .var hj
  | rvar _ _ => exact fun s typed => typed
  | @term ρ f d as as' known len len' bound _ ih =>
    intro s typed
    obtain ⟨consumed, head, fits⟩ := (HasType.applyArgs_iff _ _ _ _ _ _).mp typed
    obtain ⟨formal, rfl⟩ := (HasType.term known).deterministic head
    obtain rfl : d.arguments = consumed := formal.trans (List.append_nil _)
    refine hasType_applyArgs_of_fits known (List.forall₂_iff_get.mpr ⟨len', fun u hu hu' => ?_⟩)
    have at_u' : as'[u]? = some as'[u] := List.getElem?_eq_getElem hu
    have formal := List.getElem?_eq_getElem hu'
    rw [List.get_eq_getElem, List.get_eq_getElem]
    generalize d.arguments[u] = b at formal ⊢
    cases b with
    | bound s =>
      obtain ⟨_, x', _, hx', _, known'⟩ := bound u s formal
      rw [Option.some.inj (at_u'.symm.trans hx')]
      exact .bound known'
    | regular s deps =>
      obtain ⟨a, ha, typed_a⟩ := regular_at fits formal
      obtain ⟨pairs, extracted, _⟩ := extractBoundPairs_of_boundSlots (td := d) (args₁ := as) (args₂ := as')
        (fun p s h => by
          obtain ⟨x, x', hx, hx', _⟩ := bound p s h
          exact ⟨x, x', hx, hx'⟩) (ks := boundDeps d.arguments deps) fun k hk => ((mem_boundDeps_iff _ _ _).mp hk).1
      exact .regular (ih u s deps a _ pairs formal ha at_u' extracted s typed_a)

section
variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  (L : Layout T.termSignature cs V) (ctx : Context) (hyps : List Preterm)
  (D : Query Judged (contextNames L ctx) → Prop)

/-- Every hypothesis is among the hypotheses of the sequent, as a term with its value. -/
def Available {Ω : List (Ty H V)} (hs : Facts Judged (contextNames L ctx) Ω) : Prop :=
  ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s ∧ ∃ q : Tm (contextNames L ctx) Ω (L.srt s), theoremOf q ∈ hs ∧
    L.Unfolded T.definitions D q ∧ ∀ names ν M, valueWith L ctx names q ν = readWith T ctx names h M

/-- **The page derives the expression**, in every form and wherever its bound variables stand. -/
def Derived (c : Context) (e : Preterm) : Prop :=
  ∀ (Ω : List (Ty H V)) (hs : Facts Judged (contextNames L ctx) Ω) (K : L.Placing c Ω), K.Different →
    Available L ctx hyps D hs → ∀ s, HasType T.termSignature c e [] s →
      ∀ p : Tm (contextNames L ctx) Ω (L.srt s), L.Unfolded T.definitions D p → K.Expresses p e → D ⟨Ω, hs, theoremOf p⟩

variable {L ctx hyps D}

theorem Available.weakened (equality : Equality (js := coreJudgments) D) {Ω : List (Ty H V)}
    {hs : Facts Judged (contextNames L ctx) Ω} (h : Available L ctx hyps D hs) (bs : List (Ty H V)) :
    Available L ctx hyps D (weakened bs hs) := by
  intro e he
  obtain ⟨s, typed, q, mem, unfolded, values⟩ := h e he
  refine ⟨s, typed, rename (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx))
    (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) bs v) q, ?_,
    L.unfolded_rename equality unfolded _, fun names ν M => ?_⟩
  · exact List.mem_map.mpr ⟨_, mem, rfl⟩
  · exact (value_rename _ _ q ν).trans (values names _ M)

/-! ## Every step of a proof -/

variable (L ctx D) in
/-- The set of sequents is closed under the core, under equality and under the clauses of the specification. -/
structure Complete (P : Specification T.termSignature) : Prop where
  core : Closed D
  equality : Equality (js := coreJudgments) D
  added : (P.Added L (contextNames L ctx)).Holds D
  states : P.States T
  sound : Sound T

variable {P : Specification T.termSignature} (complete : Complete L ctx D P)
include complete

theorem Complete.defines : Defines T.definitions L D P where
  equality := complete.equality
  definition c mem {_} hs θ := complete.added [] _ (.definition mem hs θ) fun _ h => by simp at h
  states := complete.states.definitions
  every := complete.states.every_definition
  defined := complete.sound.defined

/-- **A derived term can be replaced by one with the same values.** -/
theorem Complete.replaced {Ω : List (Ty H V)} {hs : Facts Judged (contextNames L ctx) Ω} {s : Nat}
    {p q : Tm (contextNames L ctx) Ω (L.srt s)} (hp : L.Unfolded T.definitions D p) (hq : L.Unfolded T.definitions D q)
    (same : ∀ names ν, valueWith L ctx names q ν = valueWith L ctx names p ν) (h : D ⟨Ω, hs, theoremOf q⟩) :
    D ⟨Ω, hs, theoremOf p⟩ :=
  complete.core.conversion hs q p h
    ((complete.defines.same_of_values (code := fun i : Fin (regularPositions ctx).length => i.val)
      (fun _ _ => Fin.ext) hq hp same).here hs)

/-- An instance of a theorem is derived, if the instances of its hypotheses are. -/
theorem Complete.instance {allowed : Nat → Prop} {c : Context} (ext : Extended allowed ctx c) (inside : Inside ctx)
    {a : AxiomClause T.termSignature} (mem : a ∈ P.axioms) {decl : TheoremDecl} (stated : a.States T.definitions decl)
    {as : List Preterm} {inst : TheoremInstance} (instantiates : TheoremDecl.Instantiates T.termSignature c decl as inst)
    (ih : ∀ h ∈ inst.hypotheses, Derived L ctx hyps D c h) :
    (∃ s, HasType T.termSignature c inst.conclusion [] s) ∧ Derived L ctx hyps D c inst.conclusion := by
  obtain ⟨arguments, hypotheses, conclusion⟩ := decl
  obtain ⟨_, parameters, premises, sort, statement⟩ := a
  obtain ⟨same, nodup, bound, stated, typed, writes⟩ := stated
  obtain rfl := same
  obtain ⟨admissible, substituted, concluded⟩ := instantiates
  have defined := complete.sound.defined
  have typed' := typed.substitute admissible.typed concluded
  refine ⟨⟨_, typed'⟩, fun Ω hs K different available s typing p unfolded expresses => ?_⟩
  obtain rfl := (typed'.deterministic typing).2
  obtain ⟨θ, κ, represents⟩ := represents_exists (ctx := ctx) defined ext inside admissible nodup bound different
  have here := represents.expresses defined ext inside admissible (xs := []) nodup bound typed concluded writes
  have derived := complete.added _ _ (.axiom mem hs θ κ represents.disjoint) (fun q hq => ?_)
  · refine complete.replaced unfolded (complete.defines.unfolded_instance θ represents.normal _ _ _) (fun names ν => ?_) derived
    obtain ⟨M, proper, agrees⟩ := K.stack_exists ν
    exact (here names ν M proper agrees).trans (expresses names ν M proper agrees).symm
  · obtain ⟨premise, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h, hh, said⟩ := forall₂_exists_right stated hp
    obtain ⟨h', hh', subst⟩ := forall₂_exists_right substituted hh
    exact ih h' hh' _ _ _ (K.new_different different _) (available.weakened complete.equality _) _
      (said.typed.substitute admissible.typed subst) _ (complete.defines.unfolded_instance θ represents.normal _ _ _)
      (represents.expresses defined ext inside admissible said.distinct
        (fun x hx => (List.mem_append.mp hx).elim (said.bound x) (bound x)) said.typed subst said.writes)

/-- **What MM0 proves is derived**, with the dummy variables of the proof among the bound variables. -/
theorem Complete.derived {allowed : Nat → Prop} {c : Context} (ext : Extended allowed ctx c) (inside : Inside ctx)
    (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s) {e : Preterm} (h : Proves T c hyps e) :
    (∃ s, HasType T.termSignature c e [] s) ∧ Derived L ctx hyps D c e := by
  have covered : ∀ x ∈ regularPositions c, x ∈ regularPositions ctx := fun x hx => (ext.regularPositions_iff x).mp hx
  have faithful : ∀ names, Faithful c (reading ctx (regularPositions ctx) names) := fun names =>
    ext.reading inside names ▸ reading_faithful c names covered
  induction h with
  | hypothesis mem =>
    refine ⟨(typed _ mem).imp fun _ => ext.typed, fun Ω hs K _ available s typing p unfolded expresses => ?_⟩
    obtain ⟨s', typed', q, member, unfolded', values⟩ := available _ mem
    obtain rfl := ((ext.typed typed').deterministic typing).2
    refine complete.replaced unfolded unfolded' (fun names ν => ?_) (complete.core.hypothesis member)
    obtain ⟨M, proper, agrees⟩ := K.stack_exists ν
    exact (values names ν M).trans (expresses names ν M proper agrees).symm
  | theoremApp known instantiates _ ih =>
    obtain ⟨a, mem, stated⟩ := complete.states.every_axiom _ _ known
    exact complete.instance ext inside mem stated instantiates fun h hh => (ih h hh).2
  | @conversion l r s conversion _ ih =>
    refine ⟨⟨s, conversion.typed.2⟩, fun Ω hs K different available s' typing p unfolded expresses => ?_⟩
    obtain rfl := (conversion.typed.2.deterministic typing).2
    refine ih.2 Ω hs K different available s conversion.typed.1 p unfolded fun names ν M proper agrees => ?_
    exact (expresses names ν M proper agrees).trans
      (converts_eval complete.sound.defined (faithful names) conversion M proper).symm
  | @alpha e e' alpha free free' _ ih =>
    obtain ⟨s, typed_e⟩ := ih.1
    refine ⟨⟨s, alpha_typed alpha s typed_e⟩, fun Ω hs K different available s' typing p unfolded expresses => ?_⟩
    obtain rfl := ((alpha_typed alpha s typed_e).deterministic typing).2
    refine ih.2 Ω hs K different available s typed_e p unfolded fun names ν M proper agrees => ?_
    refine (expresses names ν M proper agrees).trans (alpha_eval (faithful names) alpha free free' ?_).symm
    intro i j same
    exact congrArg (lookup · M) same

/-! ## Dummy variables -/

omit complete in
/-- The last bound variable of the context stands for a new variable of the page. -/
def Layout.Placing.last {c : Context} {Ω : List (Ty H V)} (K : L.Placing c Ω) (s : Nat) :
    L.Placing (c ++ [.bound s]) (L.srt s :: Ω) := fun y t h =>
  if e : y < c.length then .succ (K y t ((List.getElem?_append_left e).symm.trans h)) else
    Eq.rec (motive := fun t _ => Var (L.srt s :: Ω) (L.srt t)) .zero (show s = t by
      obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp h
      have last : y = c.length := by
        rw [List.length_append, List.length_singleton] at inside
        omega
      subst last
      simpa using same)

omit complete in
theorem Layout.Placing.last_different {c : Context} {Ω : List (Ty H V)} {K : L.Placing c Ω} (different : K.Different)
    (s : Nat) : (K.last s).Different := by
  have cases : ∀ y t h, (∃ h', K.last s y t h = .succ (K y t h')) ∨
      y = c.length ∧ ∃ same : s = t, K.last s y t h = same ▸ .zero := by
    intro y t h
    by_cases e : y < c.length
    · exact .inl ⟨(List.getElem?_append_left e).symm.trans h, dite_eq_left e⟩
    · obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp h
      have last : y = c.length := by
        rw [List.length_append, List.length_singleton] at inside
        omega
      have sorts : s = t := by
        subst last
        simpa using same
      subst sorts
      exact .inr ⟨last, rfl, dite_eq_right e⟩
  intro y t h y' t' h' same
  rcases cases y t h with ⟨k, eq⟩ | ⟨rfl, rfl, eq⟩ <;> rcases cases y' t' h' with ⟨k', eq'⟩ | ⟨rfl, rfl, eq'⟩
  · rw [eq, eq'] at same
    exact different _ _ _ _ _ _ same
  · rw [eq, eq'] at same
    exact absurd same (by simp [sameVar])
  · rw [eq, eq'] at same
    exact absurd same (by simp [sameVar])
  · rfl

omit complete in
theorem Layout.Placing.last_agrees {c : Context} {Ω : List (Ty H V)} {K : L.Placing c Ω} {s : Nat}
    {ν : Valuation (L.srt s :: Ω)} {M : Stack} (h : (K.last s).Agrees ν M) : K.Agrees (fun a v => ν a (.succ v)) M := by
  intro y t known
  have e := (List.getElem?_eq_some_iff.mp known).1
  have known' : (c ++ [Binder.bound s])[y]? = some (.bound t) := (List.getElem?_append_left e).trans known
  refine (h y t known').trans (congrArg (ν (L.srt t)) ?_)
  exact dite_eq_left e

/-- **What MM0 proves with dummy variables is derived**: they are left out one after the other. -/
theorem Complete.derived_dummies (inside : Inside ctx) (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s)
    {e : Preterm} : ∀ (ds : List Nat) {c : Context}, Extended (DummyAllowedVal T) ctx c → (∀ s ∈ ds, DummyAllowedVal T s) →
      Proves T (c ++ ds.map .bound) hyps e → Derived L ctx hyps D c e
  | [], c, ext, _, h => (complete.derived ext inside typed (by simpa using h)).2
  | d :: ds, c, ext, allowed, h => by
    have more : Extended (DummyAllowedVal T) c (c ++ [Binder.bound d]) :=
      ⟨[d], by simpa using allowed d (List.mem_cons_self ..), rfl⟩
    have given := Complete.derived_dummies inside typed ds (ext.trans more)
      (fun s hs => allowed s (List.mem_cons_of_mem _ hs)) (by simpa using h)
    intro Ω hs K different available s typing p unfolded expresses
    refine complete.added _ _ (.dummy (allowed d (List.mem_cons_self ..)) hs p) fun q hq => ?_
    obtain rfl := List.mem_singleton.mp hq
    refine given _ _ (K.last d) (K.last_different different d) (available.weakened complete.equality [L.srt d]) s
      (more.typed typing) _ (L.unfolded_rename complete.equality unfolded _) fun names ν M proper agrees => ?_
    refine (value_rename _ _ p ν).trans (expresses names _ M (fun y hy s deps regular => ?_) (K.last_agrees agrees))
    exact proper y hy s deps (more.at regular)
end

/-! ## Statements -/

section
variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  (L : Layout T.termSignature cs V) {ctx : Context}

theorem sameVar_variables : ∀ {Γ : List Nat} {s s' : Nat} (v : Var (Γ ++ []) s) (v' : Var (Γ ++ []) s'),
    sameVar (S := Constructor.signature (Terms cs) V) (liftVarMap (Δ := []) L.map.sortMap noVariables Γ s v)
      (liftVarMap (Δ := []) L.map.sortMap noVariables Γ s' v') = sameVar (S := tableSignature T.termSignature) v v'
  | [], _, _, v, _ => nomatch (show Var [] _ from v)
  | _ :: _, _, _, .zero, .zero => rfl
  | _ :: _, _, _, .succ v, .succ v' => sameVar_variables v v'
  | _ :: _, _, _, .zero, .succ _ => rfl
  | _ :: _, _, _, .succ _, .zero => rfl

/-- **The variables of a statement stand for the bound variables of its context**: a term of its sequent says what the
expression says that it states. -/
theorem Layout.variables_express : ∃ K : L.Placing ctx ((MM0LogicSource.sorts ctx (boundPositions ctx)).map L.map.sortMap ++ []),
    K.Different ∧ ∀ {s : Nat} {u : TableTerm T.termSignature (unknowns ctx) (MM0LogicSource.sorts ctx (boundPositions ctx) ++ []) s}
      {e : Preterm}, Writes T.termSignature T.definitions ctx (positioned ctx (boundPositions ctx) noPosition) u e →
        K.Expresses (L.embed (L.variables ctx) u) e := by
  have place : ∀ y s, ctx[y]? = some (.bound s) → ∃ v : Var (MM0LogicSource.sorts ctx (boundPositions ctx) ++ []) s,
      positioned ctx (boundPositions ctx) noPosition s v = y := by
    intro y s known
    have sort : sortAt ctx y = s := sortAt_of known
    subst sort
    exact positioned_at ((mem_boundPositions_iff _ _).mpr ⟨_, known⟩)
  choose v hv using place
  refine ⟨fun y s h => L.variables ctx s (v y s h), fun y s h y' s' h' same => ?_, fun {s u e} writes names ν M _ agrees => ?_⟩
  · have := sameVar_eq (S := tableSignature T.termSignature) _ _ ((sameVar_variables L _ _).symm.trans same)
    have positions := congrArg (fun p : Σ s, Var _ s => positioned ctx (boundPositions ctx) noPosition p.1 p.2) this
    exact (hv y s h).symm.trans (positions.trans (hv y' s' h'))
  · refine (L.value_embed _ names _ _ ν).trans (Eq.trans ?_ (writes names M).symm)
    refine congrArg (value _ u) (funext fun s => funext fun w => ?_)
    have known := positioned_known (c := ctx) (fun y hy => by
      obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp hy
      rw [sortAt_of known]
      exact known) s w
    have same := sameVar_eq (S := tableSignature T.termSignature) _ _ (positioned_injective (signature := T.termSignature)
      (boundPositions_nodup ctx) (v _ s known) w (hv _ s known))
    have same : v _ s known = w := by simpa using same
    exact (congrArg (fun v => ν (L.srt s) (L.variables ctx s v)) same).symm.trans (agrees _ s known).symm

variable {L} {hyps : List Preterm} {P : Specification T.termSignature} {t : Statement T.termSignature ctx} {e : Preterm}

/-- **Hypotheses without free variables are available** in the sequent of a statement. -/
theorem Complete.available {D : Query Judged (contextNames L ctx) → Prop} (complete : Complete L ctx D P)
    (said : t.States T.definitions hyps e) (closed : ∀ h ∈ hyps, FreeVars T.termSignature ctx h ∅) :
    Available L ctx hyps D (t.sequent L).hypotheses := by
  obtain ⟨K, _, express⟩ := L.variables_express (ctx := ctx)
  intro h hh
  obtain ⟨u, mem, typed, writes⟩ := forall₂_exists_right said.hypotheses.flip hh
  refine ⟨u.1, typed, L.embed (L.variables ctx) u.2, List.mem_map.mpr ⟨u, mem, rfl⟩,
    complete.defines.unfolded_embed _ _, fun names ν M => ?_⟩
  obtain ⟨M₀, proper, agrees⟩ := K.stack_exists ν
  exact (express writes names ν M₀ proper agrees).trans
    (closed_value complete.sound.defined (reading_faithful ctx names fun _ h => h) (closed h hh) M₀ M)

variable [DecidableEq V] {C : GuardedPremises.Interpretation (contextNames L ctx)}

/-- What belongs to every set of sequents that is closed under the page is derived. -/
theorem derives_of_complete (states : P.States T) (sound : Sound T) {q : Query Judged (contextNames L ctx)}
    (h : ∀ D, Complete L ctx D P → D q) :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _) q :=
  (derives_iff _ _).mpr fun D core holds =>
    have both := (Instances.holds_sup _ _ D).mp holds
    h D ⟨core, (FamilyFormation.equality_iff D).mp both.1, both.2, states, sound⟩

variable (L) in
/-- **What MM0 proves, the page derives**, from hypotheses without free variables. -/
theorem derives_of_provable (P : Specification T.termSignature) (admitted : Admitted T) (states : P.States T)
    (inside : Inside ctx) {t : Statement T.termSignature ctx} {e : Preterm} (said : t.States T.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars T.termSignature ctx h ∅) (h : Provable T ctx hyps e) :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _)
      (t.sequent L) := by
  refine derives_of_complete states admitted.sound fun D complete => ?_
  have typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s := fun h hh => by
    obtain ⟨_, _, typed, _⟩ := forall₂_exists_right said.hypotheses.flip hh
    exact ⟨_, typed⟩
  obtain ⟨ds, allowed, proves⟩ := h
  obtain ⟨K, different, express⟩ := L.variables_express (ctx := ctx)
  exact complete.derived_dummies inside typed ds (.refl ctx) allowed proves _ _ K different
    (complete.available said closed) t.sort said.typed _ (complete.defines.unfolded_embed t.conclusion _)
    (express said.writes)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
