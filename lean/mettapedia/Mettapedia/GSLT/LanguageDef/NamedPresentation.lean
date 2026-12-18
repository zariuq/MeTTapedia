module

public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows
public import Mettapedia.GSLT.LanguageDef.BindingLayout
public import Mettapedia.GSLT.LanguageDef.BindingSignatureNotation
public import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.NativeAuthoring
public import Mettapedia.GSLT.Compilation.Correctness.PresentationQuotient

/-!
# Named presentations of a core language

Resolution checks scopes, freshness and occurrence arguments. Normalizing the
grammar also curries grouped parameters and adjusts concrete notation.
At fixed grammar, projection identifies exactly changes of bound names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef

open Mettapedia.OSLF.MeTTaIL (CoreLanguageDef)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CoreReduction

/-- A checked reading retaining the grammar and resolved binder labels. -/
structure NamedPresentation where
  language : LanguageDef
  resolved : ∃ source, present source = .ok language
  checked : isCore (comparison language) = true

namespace NamedPresentation

def read (source : LanguageDef) : Except Failure NamedPresentation :=
  match found : present source with
  | .error e => .error e
  | .ok named =>
    if h : isCore (comparison named) then .ok ⟨named,⟨source,found⟩,h⟩
    else .error (.notCore source.name)

def toCore (p : NamedPresentation) : CoreLanguageDef :=
  ⟨comparison p.language, p.checked⟩

/-- The two readers agree on results and on the first failure. -/
theorem read_toCore (source : LanguageDef) :
    (read source).map toCore = source.toCore := by
  unfold read LanguageDef.toCore reduce
  split
  · rename_i h; rw [h]; rfl
  · rename_i p h
    conv_rhs => rw [h]
    by_cases ok : isCore (comparison p) = true <;>
      simp only [Except.map, Bind.bind, Except.bind, ok, ↓reduceDIte] <;> rfl

/-- Projection after fixing the grammar. Residual freshness premises
stay in place, including the free names they test. -/
def project (l : LanguageDef) : LanguageDef :=
  { l with equations := l.equations.map compareEquation
           rewrites := l.rewrites.map RewriteRule.eraseBinderMetadata }

theorem project_core (c : CoreLanguageDef) : project c.language = c.language := by
  obtain ⟨l, ok⟩ := c
  simp only [isCore, Bool.and_eq_true, List.all_eq_true] at ok
  have eqs := List.map_eq_self_iff.mpr (fun e he => projected_equation l (ok.2 e he))
  have rws := List.map_eq_self_iff.mpr (fun r hr => projected_rule l (ok.1.2 r hr))
  change project l = l
  simp only [project, eqs, rws]

private theorem map_eq_iff {X Y : Type} (f : X → Y) (R : X → X → Prop)
    (h : ∀ a b, f a = f b ↔ R a b) (xs ys : List X) :
    xs.map f = ys.map f ↔ List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [h, ih]

/-- Alpha-equivalence acts only on patterns in a premise. -/
def PremiseAlpha : Premise → Premise → Prop
  | .freshness x, .freshness y => x.varName = y.varName ∧ x.term.AlphaEquiv y.term
  | .congruence s t, .congruence u v => s.AlphaEquiv u ∧ t.AlphaEquiv v
  | .scopedStep x, .scopedStep y =>
    x.binders = y.binders ∧ x.resultType = y.resultType ∧
    x.source.AlphaEquiv y.source ∧ x.target.AlphaEquiv y.target
  | .relationQuery r xs, .relationQuery q ys => r = q ∧ List.Forall₂ Pattern.AlphaEquiv xs ys
  | .forAll c n x, .forAll d m y => c = d ∧ n = m ∧ PremiseAlpha x y
  | _, _ => False

theorem premise_iff (a b : Premise) :
    a.eraseBinderMetadata = b.eraseBinderMetadata ↔ PremiseAlpha a b := by
  have lists := map_eq_iff Pattern.eraseBinderMetadata Pattern.AlphaEquiv (fun _ _ => Iff.rfl)
  induction a generalizing b <;> cases b <;>
    simp [Premise.eraseBinderMetadata, PremiseAlpha, Pattern.AlphaEquiv, *]

/-- Order, dependencies and the direction of a rule are fixed. -/
def RuleAlpha (r s : RewriteRule) : Prop :=
  r.name = s.name ∧ r.typeContext = s.typeContext ∧
  List.Forall₂ PremiseAlpha r.premises s.premises ∧ r.left.AlphaEquiv s.left ∧
  r.right.AlphaEquiv s.right ∧ r.bindings = s.bindings

def EquationAlpha (e f : Equation) : Prop :=
  RuleAlpha ⟨e.name,e.typeContext,e.premises,e.left,e.right,e.bindings⟩
    ⟨f.name,f.typeContext,f.premises,f.left,f.right,f.bindings⟩

theorem rule_iff (r s : RewriteRule) :
    r.eraseBinderMetadata = s.eraseBinderMetadata ↔ RuleAlpha r s := by
  simp only [RewriteRule.eraseBinderMetadata, RewriteRule.mk.injEq, RuleAlpha, Pattern.AlphaEquiv,
    map_eq_iff _ _ premise_iff]

theorem equation_iff (e f : Equation) : compareEquation e = compareEquation f ↔ EquationAlpha e f := by
  simp only [compareEquation, Equation.mk.injEq, EquationAlpha, RuleAlpha, Pattern.AlphaEquiv,
    map_eq_iff _ _ premise_iff]

def Alpha (l r : LanguageDef) : Prop :=
  l.name = r.name ∧ l.types = r.types ∧ l.terms = r.terms ∧
    List.Forall₂ EquationAlpha l.equations r.equations ∧ List.Forall₂ RuleAlpha l.rewrites r.rewrites

theorem project_eq_iff (l r : LanguageDef) : project l = project r ↔ Alpha l r := by
  simp only [project, LanguageDef.mk.injEq, Alpha, map_eq_iff _ _ rule_iff, map_eq_iff _ _ equation_iff]

/-- Only the normalization of declaration notation precedes the quotient
on already resolved presentations. -/
theorem toCore_eq_iff (a b : NamedPresentation) :
    a.toCore = b.toCore ↔ Alpha (canonicalGrammar a.language) (canonicalGrammar b.language) := by
  rw [← project_eq_iff]
  exact ⟨fun h => congrArg CoreLanguageDef.language h,
    fun h => by unfold toCore; congr 1⟩

/-- Label decorations of a fixed grammar. This only tests the projection.
The source reader separately checks that the decorations resolve. -/
abbrev Representative := {l : LanguageDef // isCore (project l) = true}

theorem core_ext : Function.Injective CoreLanguageDef.language := by
  rintro ⟨l,h⟩ ⟨m,k⟩ e
  cases e
  rfl

def quotientEquiv :
    Quot (fun x y : Representative => Alpha x.val y.val) ≃ CoreLanguageDef where
  toFun := Quot.lift (fun x => ⟨project x.val, x.property⟩)
    (by intro a b h; exact core_ext ((project_eq_iff _ _).mpr h))
  invFun c := Quot.mk _ ⟨c.language, by rw [project_core]; exact c.core⟩
  left_inv := Quot.ind fun x => Quot.sound ((project_eq_iff _ _).mp
    (project_core ⟨project x.val, x.property⟩))
  right_inv c := by
    exact core_ext (project_core c)

/-- Each result is fixed by reading its nameless language again. -/
theorem fixed (p : NamedPresentation) : reduce p.toCore.language = .ok p.toCore.language := by
  obtain ⟨source,h⟩ := p.resolved
  apply reduce_reduce (authored := source)
  rw [reduce,h]
  rfl

/-- The checked record alone need not have normalized grammar syntax. -/
abbrev NormalForm := {c : CoreLanguageDef // reduce c.language = .ok c.language}

def representative (c : NormalForm) : {p : NamedPresentation // p.toCore = c.val} := by
  have hc : c.val.language.toCore = .ok c.val := by
    unfold LanguageDef.toCore
    rw [c.property]
    simp only [Bind.bind, Except.bind, c.val.core, ↓reduceDIte]
    rfl
  rw [← read_toCore] at hc
  cases found : read c.val.language with
  | error e => rw [found] at hc; cases hc
  | ok p => rw [found] at hc; exact ⟨p, Except.ok.inj hc⟩

/-- The actual resolved presentations, modulo changes of binder spelling
after grammar normalization, present exactly the normal forms. -/
def readingEquiv :
    Quot (fun p q : NamedPresentation => Alpha (canonicalGrammar p.language)
      (canonicalGrammar q.language)) ≃ NormalForm := by
  let f (p : NamedPresentation) : NormalForm := ⟨p.toCore,p.fixed⟩
  exact
    { toFun := Quot.lift f (by intro a b h; exact Subtype.ext ((toCore_eq_iff _ _).mpr h))
      invFun := fun c => Quot.mk _ (representative c).val
      left_inv := Quot.ind fun p => Quot.sound ((toCore_eq_iff _ _).mp (representative (f p)).property)
      right_inv := fun c => Subtype.ext (representative c).property }

open Extension (CoGSLTLayer DeclarationDocument ExactDeclarationCodec)
open ModuleAlgebra.NativeAuthoring (assembleRaw splitCore assembleRaw_splitCore)

/-- Authored fragments and explicit operator layouts over a fixed core. -/
abbrev Item (c : CoreLanguageDef) := LanguageDef ⊕ BindingLayout.Declaration c.language

structure Source (c : CoreLanguageDef) where
  authored : LanguageDef
  layouts : List (BindingLayout.Declaration c.language)
  reads : authored.toCore = .ok c

variable {c : CoreLanguageDef}

theorem Source.name (s : Source c) : s.authored.name = c.language.name := by
  have reduced := reduce_of_toCore s.reads
  rw [reduce_eq] at reduced
  cases rs : s.authored.rewrites.mapM (reduceRewrite (canonicalGrammar s.authored)) with
  | error e => simp only [rs, bind, Except.bind] at reduced; cases reduced
  | ok rs =>
    cases es : s.authored.equations.mapM (reduceEquation (canonicalGrammar s.authored)) with
    | error e => simp only [rs, es, bind, Except.bind] at reduced; cases reduced
    | ok es =>
      simp only [rs, es, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at reduced
      have h := congrArg LanguageDef.name reduced
      exact h

def assembleLanguage? (c : CoreLanguageDef) (l : LanguageDef)
    (layouts : List (BindingLayout.Declaration c.language)) : Option (Source c) :=
  match h : l.toCore with
  | .error _ => none
  | .ok result =>
    if he : result.language = c.language then
      some ⟨l, layouts, h.trans (congrArg Except.ok (core_ext he))⟩
    else none

/-- Assembly precedes scope checking. A declaration belongs to this
fibre only when its assembled language reads back to this core. -/
def assemble? (c : CoreLanguageDef) (parts : List (Item c)) : Option (Source c) :=
  assembleLanguage? c (assembleRaw c.language.name (parts.filterMap Sum.getLeft?))
    (parts.filterMap Sum.getRight?)

def fragments (s : Source c) : List (Item c) :=
  (splitCore s.authored).map Sum.inl ++ s.layouts.map Sum.inr

theorem assemble_fragments (s : Source c) : assemble? c (fragments s) = some s := by
  have left : assembleRaw c.language.name ((fragments s).filterMap Sum.getLeft?) = s.authored := by
    simpa [fragments, List.filterMap_map, Function.comp_def, s.name] using
      assembleRaw_splitCore s.authored
  have right : (fragments s).filterMap Sum.getRight? = s.layouts := by
    simp [fragments, List.filterMap_map, Function.comp_def]
  rw [assemble?, left, right]
  unfold assembleLanguage?
  split
  · rename_i h; rw [s.reads] at h; cases h
  · rename_i result h
    obtain rfl := Except.ok.inj (h.symm.trans s.reads)
    simp

def authoring : CoGSLTLayer CoreLanguageDef where
  Fiber := Source
  sourceGSLT c := ExactDeclarationCodec.documentGSLT (Item c)
  elaborate c doc := assemble? c doc.values
  quote _ s := .bundle ((fragments s).map DeclarationDocument.declaration)
  elaborate_quote := by
    intro c s
    exact (congrArg (assemble? c) (DeclarationDocument.values_bundle_map (fragments s))).trans
      (assemble_fragments s)
  elaborate_equation := by
    intro c x y same
    exact congrArg (assemble? c) same
  elaborate_rewrite := by intro _ _ _ step; exact False.elim step

/-- Observations of the checked language are independent of its spelling. -/
theorem source_reading (s : Source c) : (read s.authored).map toCore = .ok c :=
  (read_toCore s.authored).trans s.reads

/-- Quoting two different sources cannot turn them into the same document,
even when both project to the same core. -/
theorem distinguish {x y : Source c} (different : x.authored ≠ y.authored) :
    ¬ (authoring.sourceGSLT c).Equiv (authoring.quote c x) (authoring.quote c y) :=
  BindingLayout.separate authoring c (fun same => different (congrArg Source.authored same))

open Mettapedia.OSLF.Binding (MetaArity)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Compilation.Correctness (Presentation)
open Compilation.Correctness.Presentation (NamedJudgment)
open Compilation.Correctness.IndCompilation (Under)

/-- On the binding signature of the checked language, exact lifting of
rule instances gives reflection in *all* contexts precisely when a single
hypothesis can be used at any alpha-equivalent spelling. This is stronger
than invariance of closed theorems under global permutations. -/
theorem reflects_open_iff (c : CoreLanguageDef) {Head : Type}
    {arity : Head → List (MetaArity (BindingSyntax.signatureOf c.language))}
    {B : Frame (BindingSyntax.signatureOf c.language)} (G : Presentation arity)
    (r : NamedJudgment arity B → List (NamedJudgment arity B) → Prop)
    (instances : G.IsQuotient ⟨NamedJudgment arity B, r⟩ NamedJudgment.toNative) :
    (∀ (Γ : NamedJudgment arity B → Prop) x,
      Under G (fun j => ∃ a, Γ a ∧ a.toNative = j.1) x.toNative →
        (InferenceTheory.mk _ r).Derives Γ x) ↔
    (∀ x y : NamedJudgment arity B, NamedJudgment.Alpha x y → (InferenceTheory.mk _ r).Derives (· = x) y) := by
  let T := InferenceTheory.mk _ r
  let q := NamedJudgment.toNative (arity := arity) (B := B)
  refine Iff.trans ?_ ((T.reflects_open_iff q).trans ?_)
  · refine forall_congr' fun Γ => forall_congr' fun x => imp_congr ?_ Iff.rfl
    exact (instances.under_iff (Γ := Γ) (Δ := fun j => ∃ a, Γ a ∧ q a = j.1) (by intro a; rfl) x).trans
      (T.pushforward_iff q (Γ := Γ) (Δ := fun j => ∃ a, Γ a ∧ q a = j) (by intro a; rfl) x).symm
  · exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (NamedJudgment.toNative_eq_iff (arity := arity) (B := B) (a := x) (b := y)) Iff.rfl

end NamedPresentation

namespace BindingLayout.Declaration

open BindingSyntax (signatureOf)
open BindingSyntax.Notation (mapOperator unmapOperator unmap_map_operator map_unmap_operator)
open Mettapedia.GSLT.Parsing.GrammarPresentationTransport (mapLanguage)

/-- Reindex the routing table along an equality of binding arities. -/
def carry {l r : LanguageDef} {a b : List (List TypeExpr × TypeExpr)}
    (e : b = a) (p : BindingLayout (signatureOf l) a) : BindingLayout (signatureOf r) b :=
  e.symm ▸ (⟨p.slots,p.route⟩ : BindingLayout (signatureOf r) a)

/-- Transport every binder position along an arity-preserving change
of operators. The two signatures use the same sorts. -/
def along {l r : LanguageDef}
    (f : ∀ {s}, BindingSyntax.Operator l s → BindingSyntax.Operator r s)
    (arity : ∀ {s} (op : BindingSyntax.Operator l s),
      (signatureOf r).arity (f op) = (signatureOf l).arity op)
    (d : Declaration l) : Declaration r where
  result := d.result
  op := f d.op
  layout := carry (arity d.op) d.layout

theorem along_inverse {l r : LanguageDef}
    (f : ∀ {s}, BindingSyntax.Operator l s → BindingSyntax.Operator r s)
    (g : ∀ {s}, BindingSyntax.Operator r s → BindingSyntax.Operator l s)
    (hf : ∀ {s} (op : BindingSyntax.Operator l s),
      (signatureOf r).arity (f op) = (signatureOf l).arity op)
    (hg : ∀ {s} (op : BindingSyntax.Operator r s),
      (signatureOf l).arity (g op) = (signatureOf r).arity op)
    (inv : ∀ {s} (op : BindingSyntax.Operator l s), g (f op) = op)
    (d : Declaration l) : along g hg (along f hf d) = d := by
  obtain ⟨s,o,p⟩ := d
  suffices ∀ (a : List (List TypeExpr × TypeExpr)) (z : BindingSyntax.Operator l s)
      (e : a = (signatureOf l).arity o) (h : (signatureOf l).arity z = a),
      z = o → Declaration.mk s z (carry h (carry (r := r) e p)) = ⟨s,o,p⟩ from
    this _ _ (hf o) (hg (f o)) (inv o)
  rintro a z rfl h rfl
  rfl

/-- A terminal permutation transports the operator and its entire layout.
Unused slots remain available to a reader that preserves spelling. -/
def notationEquiv (tokens : String ≃ String) (l : LanguageDef) :
    Declaration l ≃ Declaration (mapLanguage tokens l) :=
  let f := @mapOperator tokens l
  let g := @unmapOperator tokens l
  let hf : ∀ {s} (op : BindingSyntax.Operator l s),
      (signatureOf (mapLanguage tokens l)).arity (f op) = (signatureOf l).arity op :=
    by intro s op; cases op <;> rfl
  let hg : ∀ {s} (op : BindingSyntax.Operator (mapLanguage tokens l) s),
      (signatureOf l).arity (g op) = (signatureOf (mapLanguage tokens l)).arity op :=
    by intro s op; cases op <;> rfl
  ⟨along f hf, along g hg, along_inverse f g hf hg (unmap_map_operator tokens),
    along_inverse g f hg hf (map_unmap_operator tokens)⟩

/-- Every occurrence projects the same names into its argument scopes.
The arity indices come from two different grammar declarations. -/
theorem notation_scopes (tokens : String ≃ String) {l : LanguageDef} (d : Declaration l) :
    HEq ((notationEquiv tokens l d).layout.scopes) d.layout.scopes := by
  obtain ⟨s,o,p⟩ := d
  cases o <;> rfl

end BindingLayout.Declaration

end Mettapedia.GSLT.LanguageDef
