module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature
public import Mettapedia.GSLT.Compilation.Correctness.TheoryMaps

/-!
# Compiling in a context of sort parameters

Changing the sort arguments of an operation and a judgment gives a strict
map of signatures and a map of judgment forms. Instantiate an inference
before compiling it, or compile first and instantiate the resulting reads
and products. Both orders give the same lists, including repeated uses of
one hypothesis. Every firing therefore has an image at the same site.

Instantiating two parameters by one sort can enable new compositions of
rules. Two-sided correctness compares the compiled program *at that
instance* with its source at that instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortInstantiation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding (MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open TheoryMaps
open Hosting.Premises (ContextualInference)

variable {H : Sorts} {V W : Type}
  (cs : Schemes H Constructor) (rs : Schemes H Relation)

abbrev arities (V : Type) (head : Occurrence rs V) :
    List (MetaArity (Constructor.signature cs V)) :=
  head.arity Relation.fields

/-- Sort parameters of a judgment and its object terms are changed together. -/
def change (σ : V → Ty H W) :
    JudgmentMap (arities cs rs V) (arities cs rs W) :=
  JudgmentMap.strict (Constructor.change cs σ) (Occurrence.subst σ)
    (fun o => (Occurrence.arity_subst Relation.fields σ o).symm)

variable {cs rs}
  (σ : V → Ty H W) {B : Frame (Constructor.signature cs V)}

/-- Both orders of instantiation and compilation give identical premises
and answers at every contextual assignment. -/
theorem compile_subst (r : ContextualInference (arities cs rs V))
    (θ : Assignment r.frame.arity B.arity) :
    let φ := change cs rs σ
    let image := (φ.inference r).compile.body
    image.read.map (Judgment.instantiate (φ.assignment θ)) =
      (r.compile.body.read.map (Judgment.instantiate θ)).map φ.judgment ∧
    image.produce.map (Judgment.instantiate (φ.assignment θ)) =
      (r.compile.body.produce.map (Judgment.instantiate θ)).map φ.judgment := by
  simp [JudgmentMap.inference,
    List.map_map, Function.comp_def, JudgmentMap.judgment_instantiate]

/-- Every judgment is available as a question in the declarative reading. -/
abbrev ask (j : Judgment (arities cs rs V) B) (_ : Unit) := j

/-- The order and multiplicity of the premise occurrences in an instance
survive the change of sort parameters. -/
theorem instance_subst {G : Presentation (arities cs rs V)}
    {j : Judgment (arities cs rs V) B} (d : G.Instance ask j ()) :
    let φ := change cs rs σ
    ∃ e : (φ.presentation G).Instance ask (φ.judgment j) (),
      e.site = d.site ∧ e.premises = d.premises.map (Prod.map φ.judgment id) := by
  let φ := change cs rs σ
  refine ⟨⟨d.site, φ.assignment d.assignment, d.premises.map (Prod.map φ.judgment id),
    ?_, ?_⟩, rfl, rfl⟩
  · exact (φ.judgment_instantiate d.assignment _).symm.trans (congrArg φ.judgment d.concludes)
  · change List.Forall₂ _ ((G.rule d.site).premises.map φ.judgment) _
    have pr := d.cites
    generalize (G.rule d.site).premises = ps, d.premises = qs at pr ⊢
    induction pr with
    | nil => exact .nil
    | cons h _ ih =>
      exact .cons ((φ.judgment_instantiate _ _).symm.trans (congrArg φ.judgment h)) ih

/-- Change sort arguments of a compiled firing, retaining its site and the
ordered citation of every premise. -/
theorem firing_subst {G : Presentation (arities cs rs V)}
    {j : Judgment (arities cs rs V) B} (c : G.Call ask j ()) :
    let φ := change cs rs σ
    ∃ d : (φ.presentation G).Call ask (φ.judgment j) (),
      d.site = c.site ∧ d.choice.premises = c.choice.premises.map (Prod.map φ.judgment id) := by
  obtain ⟨i, si, pi⟩ := Presentation.instance_of_call c
  obtain ⟨e, se, pe⟩ := instance_subst σ i
  obtain ⟨d, sd, pd⟩ := Presentation.call_of_instance e
  exact ⟨d, sd.trans (se.trans si), pd.trans (pe.trans (by rw [pi]))⟩

/-- Compiled answers transport along any sort substitution. -/
theorem answer_subst {G : Presentation (arities cs rs V)}
    {j : Judgment (arities cs rs V) B}
    (answered : (G.firings ask).calls.leastModel j ()) :
    let φ := change cs rs σ
    ((φ.presentation G).firings ask).calls.leastModel (φ.judgment j) () :=
  ((change cs rs σ).toImage G).transform ask ask (fun x => ⟨x, (), rfl⟩)
    (fun x => ⟨x, (), rfl⟩) (change cs rs σ).judgment id (fun _ _ => rfl) answered

/-- Each declaration binds its own parameters. There is one rule here
for each authored occurrence, regardless of the number of applicable
sort assignments. -/
structure Family (cs : Schemes H Constructor) (rs : Schemes H Relation) where
  Site : Type
  Parameters : Site → Type
  rule : (i : Site) → ContextualInference (arities cs rs (Parameters i))

namespace Family

variable (P : Family cs rs)

/-- Compile the generic rule once at its own context of parameters. -/
def compile (i : P.Site) := (P.rule i).compile

/-- A semantic firing can choose any assignment of the parameters at
its site. Different firings of one rule may choose different assignments. -/
def instances (V : Type) : Presentation (arities cs rs V) where
  Site := Σ i : P.Site, P.Parameters i → Ty H V
  rule p := (change cs rs p.2).inference (P.rule p.1)

/-- Source derivability chooses a sort assignment, then one contextual
term assignment, then derives each of the instantiated hypotheses. -/
inductive Derives (B : Frame (Constructor.signature cs V)) :
    Judgment (arities cs rs V) B → Prop
  | rule (i : P.Site) (τ : P.Parameters i → Ty H V)
      (θ : Assignment ((change cs rs τ).frame (P.rule i).frame).arity B.arity)
      (premises : ∀ p ∈ (P.rule i).premises,
        Derives B (((change cs rs τ).judgment p).instantiate θ)) :
      Derives B (((change cs rs τ).judgment (P.rule i).conclusion).instantiate θ)

theorem derives_iff {j : Judgment (arities cs rs V) B} :
    P.Derives B j ↔ (P.instances V).Holds j := by
  constructor
  · intro h
    induction h with
    | rule i τ θ _ ih =>
      refine Presentation.Holds.rule (G := P.instances V) (B := B) ⟨i,τ⟩ θ ?_
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ih q hq
  · intro h
    induction h with
    | rule site θ _ ih =>
      obtain ⟨i,τ⟩ := site
      exact .rule i τ θ fun p hp => ih _ (List.mem_map_of_mem hp)

/-- At any ambient context, compiled answers are exactly what the
parameterized rules derive. Every use chooses its sort arguments locally. -/
theorem transform_iff (j : Judgment (arities cs rs V) B) :
    ((P.instances V).firings ask).calls.leastModel j () ↔ P.Derives B j := by
  rw [P.derives_iff]
  exact (P.instances V).transform_iff_holds ask (fun x => ⟨x,(),rfl⟩) j ()

/-- An actual firing at one occurrence and sort assignment is equivalent
to reading precisely its compiled premise list, in order, at one term
assignment and making exactly its compiled answer. -/
theorem firing_iff (j : Judgment (arities cs rs V) B) (i : P.Site)
    (τ : P.Parameters i → Ty H V) (citations : List (Judgment (arities cs rs V) B × Unit)) :
    let φ := change cs rs τ
    (∃ c : (P.instances V).Call ask j (),
      c.site = ⟨i,τ⟩ ∧ c.choice.premises = citations) ↔
    ∃ θ : Assignment (φ.frame (P.rule i).frame).arity B.arity,
      ((P.compile i).body.produce.map (fun p => (φ.judgment p).instantiate θ)) = [j] ∧
      List.Forall₂ (fun p citation => (φ.judgment p).instantiate θ = citation.1)
        (P.compile i).body.read citations := by
  let φ := change cs rs τ
  constructor
  · rintro ⟨c,site,parents⟩
    obtain ⟨⟨occ,θ,ps,answer,hs⟩,s,p⟩ := Presentation.instance_of_call c
    have occEq : occ = ⟨i,τ⟩ := s.trans site
    have psEq : ps = citations := p.trans parents
    subst occ ps
    exact ⟨θ, congrArg (fun x => [x]) answer, List.forall₂_map_left_iff.mp hs⟩
  · rintro ⟨θ,answer,hs⟩
    have result : (φ.judgment (P.rule i).conclusion).instantiate θ = j :=
      (List.cons.inj answer).1
    obtain ⟨c,site,parents⟩ := Presentation.call_of_instance (G := P.instances V)
      (label := ask) (q := j) (v := ())
      ⟨⟨i,τ⟩,θ,citations,result,List.forall₂_map_left_iff.mpr hs⟩
    exact ⟨c,site,parents⟩

end Family

open HypotheticalJudgments (JudgmentAt HypotheticalPremise HypotheticalInference
  HypotheticalPresentation Sequent)

/-- A judgment in an explicit object context, regarded as a judgment of
the contextual syntax. -/
def contextual {Γ : List (Ty H V)} (j : JudgmentAt (arities cs rs V) B Γ) :
    Judgment (arities cs rs V) B :=
  ⟨j.head, Γ, j.arguments⟩

theorem contextual_injective {Γ : List (Ty H V)} :
    Function.Injective (contextual (rs := rs) (Γ := Γ) (B := B)) := by
  rintro ⟨h,a⟩ ⟨k,b⟩ eq
  cases eq
  rfl

/-- Change sort arguments while retaining the context of a hypothetical
judgment, including the order of its bound variables. -/
def atContext {Γ : List (Ty H V)} (j : JudgmentAt (arities cs rs V) B Γ) :
    JudgmentAt (arities cs rs W) ((change cs rs σ).frame B) (Γ.map (Ty.subst σ)) :=
  let k := (change cs rs σ).judgment (contextual j)
  JudgmentAt.mk k.head k.arguments

theorem atContext_instantiate {A : Frame (Constructor.signature cs V)}
    {Γ : List (Ty H V)} (θ : Assignment A.arity B.arity)
    (j : JudgmentAt (arities cs rs V) A Γ) :
    atContext σ (j.instantiate θ) =
      (atContext σ j).instantiate ((change cs rs σ).assignment θ) := by
  apply contextual_injective
  exact (change cs rs σ).judgment_instantiate θ (contextual j)

def under {Γ : List (Ty H V)} (p : HypotheticalPremise (arities cs rs V) B Γ) :
    HypotheticalPremise (arities cs rs W) ((change cs rs σ).frame B) (Γ.map (Ty.subst σ)) :=
  let castScope := fun (j : JudgmentAt (arities cs rs V) B (p.binders ++ Γ)) =>
    (List.map_append (f := Ty.subst σ) (l₁ := p.binders) (l₂ := Γ)) ▸ atContext σ j
  HypotheticalPremise.mk (p.binders.map (Ty.subst σ)) (p.hypotheses.map castScope) (castScope p.judgment)

def hypothetical (r : HypotheticalInference (arities cs rs V)) :
    HypotheticalInference (arities cs rs W) :=
  ⟨(change cs rs σ).frame r.frame, r.context.map (Ty.subst σ),
    r.premises.map (under σ),atContext σ r.conclusion⟩

/-- Every premise keeps its local binder count and its own list of
hypotheses, including the order and repetition of their judgment heads. -/
theorem hypothetical_scopes (r : HypotheticalInference (arities cs rs V)) :
    (hypothetical σ r).premises.map (fun p => (p.binders, p.hypotheses.map JudgmentAt.head)) =
      r.premises.map (fun p => (p.binders.map (Ty.subst σ),
        p.hypotheses.map fun h => h.head.subst σ)) := by
  have preserve : ∀ {xs ys} (e : xs = ys)
      (j : JudgmentAt (arities cs rs W) ((change cs rs σ).frame r.frame) xs),
      (e ▸ j : JudgmentAt (arities cs rs W) ((change cs rs σ).frame r.frame) ys).head =
        j.head := by
    rintro _ _ rfl j
    rfl
  simp only [hypothetical, List.map_map, Function.comp_def, under, preserve]
  rfl

/-- Local assumptions are retained as hypotheses, scoped to the premise
that introduced them. -/
structure HypotheticalFamily (cs : Schemes H Constructor) (rs : Schemes H Relation) where
  Site : Type
  Parameters : Site → Type
  rule : (i : Site) → HypotheticalInference (arities cs rs (Parameters i))

def HypotheticalFamily.instances (P : HypotheticalFamily cs rs) (V : Type) :
    HypotheticalPresentation (arities cs rs V) where
  Site := Σ i : P.Site, P.Parameters i → Ty H V
  rule p := hypothetical p.2 (P.rule p.1)

/-- The existing hypothetical compiler applies to all instances. A call
observes exactly the judgment and the assumptions at the selected scope. -/
theorem HypotheticalFamily.transform_iff (P : HypotheticalFamily cs rs)
    (s : Sequent (arities cs rs V) B) :
    ((P.instances V).sequents.firings (fun q (_ : Unit) => Sequent.encode q)).calls.leastModel s () ↔
      (P.instances V).Derives s :=
  (P.instances V).transform_iff_derives (fun q (_ : Unit) => q) (fun q => ⟨q,(),rfl⟩) s ()

end Mettapedia.GSLT.Compilation.Correctness.SortInstantiation
