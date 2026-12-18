module

public import Mettapedia.GSLT.Compilation.Correctness.SortInstantiation

/-!
# S4: Compilation commutes with sort instantiation (`C(G[σ]) = C(G)[σ]`)

For any parametric signature `(cs, rs)` and sort substitution `σ : V → Ty H W`:

1. **Syntactic commutation (`C(G[σ]) = C(G)[σ]`):** instancing a presentation `G` along
   `SortInstantiation.change cs rs σ` and then compiling via `Presentation.compile` yields the
   exact same `RuleSyntax.Program` as compiling `G` first and instantiating every rule's frame,
   reads, tells, checks, productions, and collects via `RuleInstance.map` (`compile_presentation_subst`).
2. **Instantiated premise & answer commutation:** at every rule occurrence and contextual
   assignment `θ`, the instantiated reads and productions of `C(G[σ])` at `φ.assignment θ` agree
   with mapping those of `C(G)` at `θ` (`compile_subst_instantiated`, reusing
   `SortInstantiation.compile_subst`), every compiled firing transports retaining its site and
   ordered citations (`firing_subst_commutes`, reusing `SortInstantiation.firing_subst`), and
   compiled answers transport (`answer_subst_commutes`, reusing `SortInstantiation.answer_subst`).
3. **Compile-once family commutation:** for `P : SortInstantiation.Family cs rs`, compiling each
   generic site once and instantiating its compiled rule by `τ` equals the compiled rule at
   `⟨i, τ⟩` in `(P.instances W).compile` (`family_compile_instances_subst`).
4. **Controls (`Controls`):**
   - *Positive control:* a parametric binder rule `InScope(α, α; ^x:α. x)` instantiated via
     `α ↦ Nat` commutes strictly and transports its compiled firing and least-model answer.
   - *Negative control 1 (mismatched binder sort):* trying to supply a `Bool`-binder term where
     `σ` instantiated the binder sort to `Nat` is rejected statically (`#guard_msgs`) and has
     no compiled firing or derivation (`mismatched_binder_sort_no_firing`).
   - *Negative control 2 (binder-sort collapse breaks converse reflection):* changing a binder's
     sort `α` to collide with an unrelated body sort `β` (`α, β ↦ Nat`) strictly creates a new
     compiled firing in `C(G[σ])` where `C(G)` has zero firings (`binder_sort_collapse_creates_firing`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortInstantiationCommutes

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding (Signature MetaArity Term Args Var)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Hosting.Premises (ContextualInference)
open TheoryMaps (JudgmentMap)
open SortInstantiation (arities change ask)

/-! ## Action of a `JudgmentMap` / sort instantiation on compiled `RuleSyntax` programs -/

/-- Push a compiled `RuleSyntax.Rule` forward along any `JudgmentMap`. -/
def mapRule {S T : Signature} {Head Head' : Type}
    {arity : Head → List (MetaArity S)} {arity' : Head' → List (MetaArity T)}
    (φ : JudgmentMap arity arity')
    (r : RuleSyntax.Rule (Judgment arity)) : RuleSyntax.Rule (Judgment arity') where
  locals := φ.frame r.locals
  body := r.body.map φ.judgment
  collect := r.collect.map φ.judgment

/-- Push a compiled `RuleSyntax.Program` forward along any `JudgmentMap`, preserving sites. -/
def mapProgram {S T : Signature} {Head Head' : Type}
    {arity : Head → List (MetaArity S)} {arity' : Head' → List (MetaArity T)}
    (φ : JudgmentMap arity arity')
    (P : RuleSyntax.Program.{1, 0, 0} (Judgment arity)) :
    RuleSyntax.Program.{1, 0, 0} (Judgment arity') where
  Site := P.Site
  rule site := mapRule φ (P.rule site)

section Commutation

variable {H : Sorts} {V W : Type}
  (cs : Schemes H Constructor) (rs : Schemes H Relation)

/-- Sort instantiation on a compiled transform rule (`C(r)[σ]`). -/
abbrev substRule (σ : V → Ty H W) :
    RuleSyntax.Rule (Judgment (arities cs rs V)) → RuleSyntax.Rule (Judgment (arities cs rs W)) :=
  mapRule (change cs rs σ)

/-- Sort instantiation on a compiled transform program (`C(G)[σ]`). -/
abbrev substProgram (σ : V → Ty H W) :
    RuleSyntax.Program.{1, 0, 0} (Judgment (arities cs rs V)) →
      RuleSyntax.Program.{1, 0, 0} (Judgment (arities cs rs W)) :=
  mapProgram (change cs rs σ)

/-- **Rule-level S4 commutation (`C(r[σ]) = C(r)[σ]`):** instantiating a contextual inference's
sort parameters before compiling yields the exact same transform rule as compiling first and
instantiating the compiled rule. -/
theorem compile_rule_subst (σ : V → Ty H W) (r : ContextualInference (arities cs rs V)) :
    ((change cs rs σ).inference r).compile = substRule cs rs σ r.compile := rfl

/-- **Presentation-level S4 commutation (`C(G[σ]) = C(G)[σ]`):** compiling the sort-instantiated
presentation equals sort-instantiating the compiled program, site for site. -/
theorem compile_presentation_subst (σ : V → Ty H W) (G : Presentation (arities cs rs V)) :
    ((change cs rs σ).presentation G).compile = substProgram cs rs σ G.compile := rfl

/-- Reading back a sort-instantiated compiled rule recovers the sort-instantiated source inference. -/
theorem readBack_substRule (σ : V → Ty H W) (r : ContextualInference (arities cs rs V)) :
    Presentation.readBack (substRule cs rs σ r.compile) = some ((change cs rs σ).inference r) := rfl

/-- **Instantiated premise and production commutation** at every site and contextual assignment
(directly reusing `SortInstantiation.compile_subst`). -/
theorem compile_subst_instantiated (σ : V → Ty H W) (G : Presentation (arities cs rs V))
    (site : G.Site) {B : Frame (Constructor.signature cs V)}
    (θ : Assignment (G.rule site).frame.arity B.arity) :
    let φ := change cs rs σ
    let compiled := (substProgram cs rs σ G.compile).rule site
    compiled.body.read.map (Judgment.instantiate (φ.assignment θ)) =
      ((G.compile.rule site).body.read.map (Judgment.instantiate θ)).map φ.judgment ∧
    compiled.body.produce.map (Judgment.instantiate (φ.assignment θ)) =
      ((G.compile.rule site).body.produce.map (Judgment.instantiate θ)).map φ.judgment :=
  SortInstantiation.compile_subst σ (G.rule site) θ

/-- **Firing, answer, and adequacy commutation** across sort instantiation (reusing
`SortInstantiation.firing_subst` and `SortInstantiation.answer_subst`):
1. Every compiled firing of `C(G)` transports to a compiled firing of `C(G[σ]) = C(G)[σ]`
   retaining its rule site and ordered premise citations.
2. Every compiled least-model answer of `C(G)` transports to `C(G[σ])`.
3. At the instantiated sort context, compiled answers of `C(G[σ])` coincide with `G[σ].Holds`. -/
theorem firing_and_answer_subst (σ : V → Ty H W) (G : Presentation (arities cs rs V))
    {B : Frame (Constructor.signature cs V)} :
    let φ := change cs rs σ
    (∀ {j : Judgment (arities cs rs V) B} (c : G.Call ask j ()),
      ∃ d : (φ.presentation G).Call ask (φ.judgment j) (),
        d.site = c.site ∧ d.choice.premises = c.choice.premises.map (Prod.map φ.judgment id)) ∧
    (∀ {j : Judgment (arities cs rs V) B},
      (G.firings ask).calls.leastModel j () →
        ((φ.presentation G).firings ask).calls.leastModel (φ.judgment j) ()) ∧
    (∀ {B' : Frame (Constructor.signature cs W)} (k : Judgment (arities cs rs W) B'),
      ((φ.presentation G).firings ask).calls.leastModel k () ↔ (φ.presentation G).Holds k) :=
  ⟨fun c => SortInstantiation.firing_subst σ c,
   fun h => SortInstantiation.answer_subst σ h,
   fun k => ((change cs rs σ).presentation G).transform_iff_holds ask (fun x => ⟨x, (), rfl⟩) k ()⟩

/-- **Compile-once family commutation:** for a parametric rule family `P`, compiling the generic
site `i` once (`P.compile i`) and sort-instantiating by `τ` equals the compiled rule at site
`⟨i, τ⟩` in `(P.instances W).compile`. -/
theorem family_compile_instances_subst (P : SortInstantiation.Family cs rs)
    (i : P.Site) (τ : P.Parameters i → Ty H W) :
    (P.instances W).compile.rule ⟨i, τ⟩ = substRule cs rs τ (P.compile i) := rfl

/-- **Hypothetical scope commutation:** sort instantiation on a hypothetical inference preserves
every premise's binder count and hypothesis heads while mapping every binder sort through
`Ty.subst σ`. -/
theorem hypothetical_binder_sorts_commute (σ : V → Ty H W)
    (r : HypotheticalJudgments.HypotheticalInference (arities cs rs V)) :
    (SortInstantiation.hypothetical σ r).premises.map
        (fun p => (p.binders, p.hypotheses.map HypotheticalJudgments.JudgmentAt.head)) =
      r.premises.map (fun p => (p.binders.map (Ty.subst σ),
        p.hypotheses.map fun h => h.head.subst σ)) :=
  SortInstantiation.hypothetical_scopes σ r

end Commutation

/-! ## Positive and Negative Controls (Parametric Binders & Binder-Sort Changes) -/

namespace Controls

/-- Base sort declarations: two distinct ground sorts `Nat` and `Bool`. -/
def baseSorts : Sorts
  | "Nat" => some 0
  | "Bool" => some 0
  | _ => none

def tyNat {V : Type} : Ty baseSorts V := Ty.con "Nat" [] rfl
def tyBool {V : Type} : Ty baseSorts V := Ty.con "Bool" [] rfl

theorem tyNat_ne_tyBool {V : Type} : (tyNat (V := V)) ≠ tyBool := by
  intro h
  have he : (tyNat (V := V)).expr = tyBool.expr := congrArg Ty.expr h
  exact absurd (SortExpr.con.inj he).1 (by decide)

/-- Empty constructor scheme (built-in binders/substitutions/collections still inhabit `Operator`). -/
def emptyCtors : Schemes baseSorts Constructor where
  Site := PEmpty
  entry i := nomatch i

/-- One parametric judgment scheme `InScope[A, B]` taking a binder-scoped term `[x : A] ⊢ e : B`. -/
def inScopeScheme : Scheme baseSorts Relation where
  names := ["A", "B"]
  distinct := by decide
  body :=
    { label := "InScope"
      inputs :=
        [ { name := "body"
            binders := [(some "x", Ty.param ⟨"A", by decide⟩)]
            body := Ty.param ⟨"B", by decide⟩ } ]
      outputs := [] }

def rels : Schemes baseSorts Relation where
  Site := Unit
  entry _ := inScopeScheme

/-- Occurrence `InScope(a, b)` over any sort-parameter context `V`. -/
def inScopeOcc {V : Type} (a b : Ty baseSorts V) : Occurrence rels V where
  index := ()
  arguments p := if p.val = "A" then a else b

theorem inScopeOcc_subst {V W : Type} (σ : V → Ty baseSorts W) (a b : Ty baseSorts V) :
    (inScopeOcc a b).subst σ = inScopeOcc (a.subst σ) (b.subst σ) := by
  unfold Occurrence.subst inScopeOcc
  congr 1
  funext p
  by_cases hA : p.val = "A" <;> simp [hA]

/-- Empty ambient frame (no metavariable unknowns). -/
def emptyFrame (V : Type) : Frame (Constructor.signature emptyCtors V) where
  Names := PEmpty
  arity i := nomatch i

/-- Build a closed `InScope(a, b)` judgment from a binder-scoped term `[x : a] ⊢ body : b`. -/
def mkInScope {V : Type} {F : Frame (Constructor.signature emptyCtors V)}
    (a b : Ty baseSorts V)
    (body : Term (Mettapedia.OSLF.Binding.ContextualFamily.signature
      (Constructor.signature emptyCtors V) F.arity) [a] b) :
    Judgment (arities emptyCtors rels V) F :=
  ⟨inScopeOcc a b, [], .cons body .nil⟩

/-! ### Positive Control: Coherent Parametric Binder Instantiation (`α ↦ Nat`) -/

/-- Parametric rule `IdRule` over `V = Unit` concluding `InScope(α, α; ^x:α. x)`. -/
def idRule : ContextualInference (arities emptyCtors rels Unit) where
  frame := emptyFrame Unit
  premises := []
  conclusion := mkInScope (Ty.param ()) (Ty.param ()) (.var .zero)

def idPres : Presentation (arities emptyCtors rels Unit) where
  Site := Unit
  rule _ := idRule

/-- Sort instantiation sending the binder's sort parameter `() ↦ Nat`. -/
def instNat : Unit → Ty baseSorts PEmpty := fun _ => tyNat

def jParam : Judgment (arities emptyCtors rels Unit) (emptyFrame Unit) :=
  mkInScope (Ty.param ()) (Ty.param ()) (.var .zero)

def jNat : Judgment (arities emptyCtors rels PEmpty)
    ((change emptyCtors rels instNat).frame (emptyFrame Unit)) :=
  mkInScope tyNat tyNat (.var .zero)

private theorem judgment_mk_heq {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {F : Frame S} {h₁ h₂ : Head} {Γ₁ Γ₂ : List S.Srt}
    {a₁ : Args (Mettapedia.OSLF.Binding.ContextualFamily.signature S F.arity) (arity h₁) Γ₁}
    {a₂ : Args (Mettapedia.OSLF.Binding.ContextualFamily.signature S F.arity) (arity h₂) Γ₂}
    (hh : h₁ = h₂) (hΓ : Γ₁ = Γ₂) (ha : HEq a₁ a₂) :
    (⟨h₁, Γ₁, a₁⟩ : Judgment arity F) = ⟨h₂, Γ₂, a₂⟩ := by
  subst hh; subst hΓ; cases ha; rfl

private theorem castArgsArity_heq {T : Signature} {Γ : List T.Srt}
    {as bs : List (MetaArity T)} (h : as = bs) (xs : Args T as Γ) :
    HEq (Mettapedia.OSLF.Binding.castArgsArity (T := T) h xs) xs := by
  subst h; exact HEq.rfl

theorem change_jParam_eq_jNat :
    (change emptyCtors rels instNat).judgment jParam = jNat := by
  refine (TheoryMaps.JudgmentMap.strict_judgment (Constructor.change emptyCtors instNat)
    (Occurrence.subst instNat) (fun o => (Occurrence.arity_subst Relation.fields instNat o).symm) jParam).trans ?_
  have hOcc : (inScopeOcc (Ty.param ()) (Ty.param ())).subst instNat = inScopeOcc tyNat tyNat := by
    rw [inScopeOcc_subst]; rfl
  refine judgment_mk_heq hOcc rfl ?_
  exact (castArgsArity_heq _ _).trans HEq.rfl

/-- **Positive control:**
1. `C(G[σ]) = C(G)[σ]` holds strictly for `idPres` under `instNat : α ↦ Nat`.
2. `idPres` has an explicit compiled firing `c` producing `InScope(α, α; ^x:α. x)`.
3. `SortInstantiation.firing_subst` transports `c` to a compiled firing of `idPres[instNat]`
   at site `()` with empty citations producing `InScope(Nat, Nat; ^x:Nat. x)`, and its
   compiled least-model answer holds. -/
theorem positive_binder_instantiation :
    ((change emptyCtors rels instNat).presentation idPres).compile =
      substProgram emptyCtors rels instNat idPres.compile ∧
    ∃ d : ((change emptyCtors rels instNat).presentation idPres).Call ask jNat (),
      d.site = () ∧ d.choice.premises = [] ∧
      (((change emptyCtors rels instNat).presentation idPres).firings ask).calls.leastModel jNat () := by
  refine ⟨compile_presentation_subst emptyCtors rels instNat idPres, ?_⟩
  let hInst : idPres.Instance ask jParam () :=
    ⟨(), (fun (i : PEmpty) => nomatch i), [], rfl, List.Forall₂.nil⟩
  obtain ⟨c, hcSite, hcPrem⟩ := Presentation.call_of_instance hInst
  obtain ⟨d, hdSite, hdPrem⟩ := SortInstantiation.firing_subst instNat c
  have hHolds : idPres.Holds jParam :=
    Presentation.Holds.rule (G := idPres) () (fun (i : PEmpty) => nomatch i) (fun _ hp => nomatch hp)
  have hAns : (idPres.firings ask).calls.leastModel jParam () :=
    (idPres.transform_iff_holds ask (fun x => ⟨x, (), rfl⟩) jParam ()).mpr hHolds
  have hAns' := SortInstantiation.answer_subst instNat hAns
  dsimp only at d hdSite hdPrem hAns'
  rw [← change_jParam_eq_jNat]
  exact ⟨d, hdSite.trans hcSite, hdPrem.trans (by rw [hcPrem]; rfl), hAns'⟩

/-! ### Negative Control 1: Changing Binder Sort to Mismatched `Bool` Refused -/

-- Compile-time refusal: a term with binder sort `Bool` (`[tyBool] ⊢ x : tyBool`) cannot inhabit
-- the `Nat`-instantiated judgment `InScope(Nat, Nat)` whose binder sort is `tyNat`.
/--
error: Application type mismatch: The argument
  Term.var Var.zero
has type
  Term
    (OSLF.Binding.ContextualFamily.signature (Constructor.signature emptyCtors PEmpty.{1})
      (emptyFrame PEmpty.{1}).arity)
    [tyBool] tyBool
but is expected to have type
  Term
    (OSLF.Binding.ContextualFamily.signature (Constructor.signature emptyCtors PEmpty.{1})
      (emptyFrame PEmpty.{1}).arity)
    [tyNat] tyNat
in the application
  mkInScope tyNat tyNat (Term.var Var.zero)
-/
#guard_msgs (error, drop info) in
#check (mkInScope tyNat tyNat
    (Term.var (S := Mettapedia.OSLF.Binding.ContextualFamily.signature
      (Constructor.signature emptyCtors PEmpty) (emptyFrame PEmpty).arity) (Γ := [tyBool]) .zero) :
    Judgment (arities emptyCtors rels PEmpty) (emptyFrame PEmpty))

def jBool : Judgment (arities emptyCtors rels PEmpty)
    ((change emptyCtors rels instNat).frame (emptyFrame Unit)) :=
  mkInScope tyBool tyBool (.var .zero)

/-- **Negative Control 1 (mismatched binder-sort refusal):** in `idPres[instNat]` (where `instNat`
sets the binder sort to `Nat`), NO derivation, NO instance, and NO compiled firing exists for the
`Bool`-binder judgment `InScope(Bool, Bool; ^x:Bool. x)`. -/
theorem mismatched_binder_sort_no_firing :
    ¬ ((change emptyCtors rels instNat).presentation idPres).Holds jBool ∧
    ¬ (((change emptyCtors rels instNat).presentation idPres).firings ask).calls.leastModel jBool () ∧
    IsEmpty (((change emptyCtors rels instNat).presentation idPres).Call ask jBool ()) := by
  have hNe : (inScopeOcc (V := PEmpty) tyNat tyNat) ≠ inScopeOcc tyBool tyBool := by
    intro h
    have hArg : (inScopeOcc (V := PEmpty) tyNat tyNat).arguments ⟨"A", by decide⟩ =
        (inScopeOcc (V := PEmpty) tyBool tyBool).arguments ⟨"A", by decide⟩ := by rw [h]
    exact tyNat_ne_tyBool hArg
  have hNoHolds : ¬ ((change emptyCtors rels instNat).presentation idPres).Holds jBool := by
    intro h
    generalize hJ : jBool = j at h
    cases h with
    | rule site θ _ =>
        cases site
        have hHead : (((change emptyCtors rels instNat).presentation idPres).rule ()).conclusion.head =
            jBool.head := by
          have h1 := congrArg Judgment.head hJ
          exact h1.symm
        change (inScopeOcc (Ty.param ()) (Ty.param ())).subst instNat = inScopeOcc tyBool tyBool at hHead
        rw [inScopeOcc_subst] at hHead
        exact hNe hHead
  refine ⟨hNoHolds, ?_, ⟨fun c => ?_⟩⟩
  · intro hLM
    exact hNoHolds ((((change emptyCtors rels instNat).presentation idPres).transform_iff_holds
      ask (fun x => ⟨x, (), rfl⟩) jBool ()).mp hLM)
  · obtain ⟨inst, _, _⟩ := Presentation.instance_of_call c
    rcases inst with ⟨site, θ, ps, hConcl, _⟩
    cases site
    change _ = jBool at hConcl
    exact hNoHolds (hConcl ▸ Presentation.Holds.rule
      (G := (change emptyCtors rels instNat).presentation idPres) () θ (fun _ hp => nomatch hp))

/-! ### Negative Control 2: Binder-Sort Collapse (`α, β ↦ Nat`) Breaks Converse Reflection -/

/-- Frame declaring one contextual metavariable `m : ([α] ⊢ β)` over `V = Bool` (`α = false`, `β = true`). -/
def openBinderFrame : Frame (Constructor.signature emptyCtors Bool) where
  Names := Unit
  arity _ := ([Ty.param false], Ty.param true)

/-- Parametric rule `UseOpen` over two distinct parameters `α = false`, `β = true`:
concludes `InScope(α, β; m)` for any contextual term `m : ([α] ⊢ β)`. -/
def openBinderRule : ContextualInference (arities emptyCtors rels Bool) where
  frame := openBinderFrame
  premises := []
  conclusion := mkInScope (Ty.param false) (Ty.param true)
    (Term.op (S := Mettapedia.OSLF.Binding.ContextualFamily.signature
      (Constructor.signature emptyCtors Bool) openBinderFrame.arity)
      (Γ := [Ty.param false]) (s := Ty.param true) (.inr (.mk ()))
      (.cons (.var .zero) .nil))

def collapsePres : Presentation (arities emptyCtors rels Bool) where
  Site := Unit
  rule _ := openBinderRule

/-- Non-injective sort substitution changing the binder's sort `false ↦ Nat` to collide with `true ↦ Nat`. -/
def instCollapse : Bool → Ty baseSorts PEmpty := fun _ => tyNat

/-- Structural impossibility: over `emptyCtors` and `emptyFrame Bool`, no term of sort `β = param true`
can be formed in any context `Γ` that does not already contain `param true`. -/
private theorem no_term_param_true :
    ∀ {Γ : List (Ty baseSorts Bool)} {s : Ty baseSorts Bool}
      (_ : Term (Mettapedia.OSLF.Binding.ContextualFamily.signature
        (Constructor.signature emptyCtors Bool) (emptyFrame Bool).arity) Γ s),
      (∀ x ∈ Γ, x ≠ Ty.param true) → s ≠ Ty.param true
  | _, _, .var v, hΓ => hΓ _ (by
      clear hΓ
      induction v with
      | zero => exact List.mem_cons_self
      | succ _ ih => exact List.mem_cons_of_mem _ ih)
  | _, _, .op op args, hΓ =>
      match op, args with
      | .inr (.mk i), _ => nomatch i
      | .inl ⟨.declared o, _⟩, _ => nomatch o.index
      | .inl ⟨.lambda _ _, hRes⟩, _ => by
          subst hRes; intro h; have he := congrArg Ty.expr h; cases he
      | .inl ⟨.multiLambda _ _ _, hRes⟩, _ => by
          subst hRes; intro h; have he := congrArg Ty.expr h; cases he
      | .inl ⟨.collection _ _ _, hRes⟩, _ => by
          subst hRes; intro h; have he := congrArg Ty.expr h; cases he
      | .inl ⟨.substitute a b, hRes⟩, .cons body (.cons arg .nil) => by
          subst hRes
          have ha : a ≠ Ty.param true := no_term_param_true arg hΓ
          exact no_term_param_true body (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hΓ x hx')

private theorem instantiateArgs_castArgsArity_heq {S : Signature} {F B : Frame S}
    (θ : Assignment F.arity B.arity) {Γ : List S.Srt} {as bs : List (MetaArity S)}
    (h : as = bs) (xs : Args (Mettapedia.OSLF.Binding.ContextualFamily.signature S F.arity) as Γ) :
    HEq (Mettapedia.OSLF.Binding.ContextualFamily.instantiateArgs θ
          (Mettapedia.OSLF.Binding.castArgsArity
            (T := Mettapedia.OSLF.Binding.ContextualFamily.signature S F.arity) h xs))
        (Mettapedia.OSLF.Binding.ContextualFamily.instantiateArgs θ xs) := by
  subst h; exact HEq.rfl

def jCollapsedNat : Judgment (arities emptyCtors rels PEmpty)
    ((change emptyCtors rels instCollapse).frame (emptyFrame Bool)) :=
  mkInScope tyNat tyNat (.var .zero)

/-- **Negative Control 2 (binder-sort collapse creates a new compiled firing — non-reflection):**
1. Before instantiation (`α ≠ β`), `collapsePres` has ZERO derivations and ZERO compiled firings
   at `emptyFrame Bool` (the binder of sort `α` cannot supply a term of sort `β`).
2. After instantiating `instCollapse : α, β ↦ Nat` (changing the binder's sort `α` to match `β`),
   `C(collapsePres[instCollapse])` has a genuine compiled firing and least-model answer at
   `InScope(Nat, Nat; ^x:Nat. x)` that is NOT the image of any firing of `C(collapsePres)`. -/
theorem binder_sort_collapse_creates_firing :
    (∀ (j : Judgment (arities emptyCtors rels Bool) (emptyFrame Bool)),
      ¬ collapsePres.Holds j ∧ IsEmpty (collapsePres.Call ask j ())) ∧
    ∃ d : ((change emptyCtors rels instCollapse).presentation collapsePres).Call ask jCollapsedNat (),
      d.site = () ∧
      (((change emptyCtors rels instCollapse).presentation collapsePres).firings ask).calls.leastModel
        jCollapsedNat () := by
  have hNoPre : ∀ (j : Judgment (arities emptyCtors rels Bool) (emptyFrame Bool)),
      ¬ collapsePres.Holds j ∧ IsEmpty (collapsePres.Call ask j ()) := by
    intro j
    have hNoAssign : IsEmpty (Assignment openBinderFrame.arity (emptyFrame Bool).arity) :=
      ⟨fun θ => no_term_param_true (θ ()) (fun x hx => by
        simp only [openBinderFrame, List.mem_singleton] at hx
        subst hx
        intro h; have he := congrArg Ty.expr h; cases he) rfl⟩
    have hNoHolds : ¬ collapsePres.Holds j := by
      intro h
      cases h with
      | rule site θ _ => cases site; exact hNoAssign.false θ
    refine ⟨hNoHolds, ⟨fun c => ?_⟩⟩
    obtain ⟨inst, _, _⟩ := Presentation.instance_of_call c
    cases inst.site
    exact hNoAssign.false inst.assignment
  refine ⟨hNoPre, ?_⟩
  let θ_nat : Assignment
      (((change emptyCtors rels instCollapse).frame openBinderFrame).arity)
      (((change emptyCtors rels instCollapse).frame (emptyFrame Bool)).arity) :=
    fun _ => Term.var .zero
  have hConcl : (((change emptyCtors rels instCollapse).presentation collapsePres).rule ()).conclusion.instantiate θ_nat =
      jCollapsedNat := by
    have hOcc : (inScopeOcc (Ty.param false) (Ty.param true)).subst instCollapse = inScopeOcc tyNat tyNat := by
      rw [inScopeOcc_subst]; rfl
    have hStrict := TheoryMaps.JudgmentMap.strict_judgment (Constructor.change emptyCtors instCollapse)
      (Occurrence.subst instCollapse)
      (fun o => (Occurrence.arity_subst Relation.fields instCollapse o).symm)
      openBinderRule.conclusion
    refine (congrArg (Judgment.instantiate θ_nat) hStrict).trans ?_
    refine judgment_mk_heq hOcc rfl ?_
    dsimp only
    exact (instantiateArgs_castArgsArity_heq θ_nat _ _).trans HEq.rfl
  have hInst : ((change emptyCtors rels instCollapse).presentation collapsePres).Instance
      ask jCollapsedNat () :=
    ⟨(), θ_nat, [], hConcl, List.Forall₂.nil⟩
  obtain ⟨d, hdSite, _⟩ := Presentation.call_of_instance hInst
  have hHolds : ((change emptyCtors rels instCollapse).presentation collapsePres).Holds jCollapsedNat :=
    hConcl ▸ Presentation.Holds.rule
      (G := (change emptyCtors rels instCollapse).presentation collapsePres) () θ_nat (fun _ hp => nomatch hp)
  have hLM := (((change emptyCtors rels instCollapse).presentation collapsePres).transform_iff_holds
    ask (fun x => ⟨x, (), rfl⟩) jCollapsedNat ()).mpr hHolds
  exact ⟨d, hdSite, hLM⟩

end Controls

#print axioms compile_rule_subst
#print axioms compile_presentation_subst
#print axioms readBack_substRule
#print axioms compile_subst_instantiated
#print axioms firing_and_answer_subst
#print axioms family_compile_instances_subst
#print axioms hypothetical_binder_sorts_commute
#print axioms Controls.positive_binder_instantiation
#print axioms Controls.mismatched_binder_sort_no_firing
#print axioms Controls.binder_sort_collapse_creates_firing

end Mettapedia.GSLT.Compilation.Correctness.SortInstantiationCommutes
