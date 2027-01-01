module

public import Mettapedia.GSLT.Compilation.Correctness.OccurrenceTransport
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionJoint

/-!
# Transport of a conditional equation and its proof

An equation has its own telescope. Its tests can call ordinary rules
at different occurrences in different programs. Their numbers may
change independently. The receipt of the equation keeps its initial,
returned and reconciled substitutions. The proof trees keep exactly
the queries and conversions made by those calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Formation Sites Typing)
open TypedFirings (Program compile)
open EquationClosure (Theory)
open ScopedEquationExecution (Orientation)
open ScopedPremiseCorrespondence.ToTransform (Test)
open ResolvedEquations (Visit)
open ResolvedEquations.Use (Receipt)

variable {I : Type} {J K : Typing} {T U : Theory} {policy : Columns}
  {Γ : List TypeExpr} {s t : Pattern}

private theorem residual {ctx bs}
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (ok : TypedOccurrences.Residual J Γ ctx bs) :
    TypedOccurrences.Residual K Γ ctx bs := by
  intro x Δ a mem free
  obtain ⟨v,h⟩ := ok x Δ a mem free
  exact ⟨v,typed h⟩

/-- Conditions can be checked in a standalone telescope, even if the
program has no rewrite sites. Local typing is propagated at every prefix. -/
theorem Extension.tests {n m : Nat} {P : Program n} {Q : Program m}
    (h : Extension P Q J K T U) (p : I → P.Site) (q : I → Q.Site)
    {ctx before ds} {cmds : List Test} (ws : List (Tree I))
    (plan : ∀ u ∈ Tree.exitsList ws, Corresponds P Q (p u.1) (q u.1) u.2)
    (ok : Sequence (machine P) policy J T Γ ctx before
      (cmds.map (test P.query)) ds (Tree.relabelList p ws)) :
    Sequence (machine Q) policy K U Γ ctx before
      (cmds.map (test Q.query)) ds (Tree.relabelList q ws) := by
  induction ws generalizing before ds cmds with
  | nil =>
    cases cmds <;> cases ds <;> simp [Tree.relabelList,Sequence] at ok ⊢
    exact residual h.typed ok
  | cons w tail ih =>
    cases cmds <;> cases ds <;> try contradiction
    rw [Tree.exitsList,List.forall_mem_append] at plan
    simp only [Tree.relabelList,List.map_cons,Sequence,Tree.returned_relabel] at ok ⊢
    exact ⟨h.action p q w plan.1 ok.1,
      fun x Δ a m v found => h.typed (ok.2.1 x Δ a m v found),
      ih plan.2 ok.2.2⟩

namespace Law

variable {l r l₀ r₀ sig₁ sig₂ : LanguageDef.Source} {S : Sites l} {D : Sites r}
  {A : TypedOccurrenceReader.Reading sig₁} {B : TypedOccurrenceReader.Reading sig₂}
  {v : Visit l₀ A} {z : Visit r₀ B} {side : Orientation} {d : Receipt}
  {env dst : RelationEnv} {p : I → S.Site} {q : I → D.Site} {ws : List (Tree I)}

/-- This comparison concerns just the resolved declaration and its
formation in the direction being used. The surrounding languages,
proof positions, providers and available equations may all differ. -/
structure Retains (v : Visit l₀ A) (z : Visit r₀ B) (side : Orientation) : Prop where
  equation : z.law = v.law
  formation : ResolvedEquations.Use.formation z side = ResolvedEquations.Use.formation v side

theorem Retains.refl : Retains v v side := ⟨rfl,rfl⟩

theorem Retains.trans {other root : LanguageDef.Source} {C : TypedOccurrenceReader.Reading other}
    {w : Visit root C} (f : Retains v z side) (g : Retains z w side) : Retains v w side :=
  ⟨g.equation.trans f.equation,g.formation.trans f.formation⟩

open ResolvedEquations.Use in
private theorem typed_receipt {f : Formation}
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a) (ok : Typed J Γ f s t d) :
    Typed K Γ f s t d := by
  have move : ∀ {bs}, Assigned J Γ f.locals bs → Assigned K Γ f.locals bs :=
    fun h => ⟨h.1,fun x Δ a m v found => typed (h.2 x Δ a m v found)⟩
  have contextual : ∀ {xs}, Contextual J Γ f.locals xs → Contextual K Γ f.locals xs :=
    fun h => ⟨h.1,move h.2⟩
  obtain ⟨left,right,sub,rest⟩ := ok
  refine ⟨typed left,typed right,?_,residual typed rest⟩
  cases d with
  | rule => exact ⟨move sub.1,move sub.2⟩
  | declared => exact ⟨contextual sub.1,move sub.2.1,contextual sub.2.2⟩

/-- Carry one occurrence in either orientation, including all calls
made in checking its conditions, without deriving a new substitution. -/
theorem transport (law : Retains v z side)
    (ext : Extension (compile env S) (compile dst D) J K T U)
    (plan : Aligned S D p q (.each ws))
    (ok : Source v side policy J Γ s t d env S T (Tree.relabelList p ws)) :
    Source z side policy K Γ s t d dst D U (Tree.relabelList q ws) := by
  obtain ⟨f,computed,typed,used⟩ := ok
  refine ⟨f,law.formation.trans computed,typed_receipt ext.typed typed,?_⟩
  rw [law.equation]
  obtain ⟨⟨checked,last⟩,replace⟩ := used.guards
  refine replace _ ⟨(sequence_iff ..).mp ?_,?_⟩
  · exact ext.tests p q ws (plan.for_services env dst) ((sequence_iff ..).mpr checked)
  · simpa only [Tree.finish_relabel] using last

/-- Only services actually cited by this proof have to survive. A
different reply proving the same conclusion need not suffice. -/
theorem source_iff_ports (law : Retains v z side)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S D p q (.each ws))
    (ok : Source v side policy J Γ s t d env S T (Tree.relabelList p ws)) :
    Source z side policy K Γ s t d dst D U (Tree.relabelList q ws) ↔
      (Tree.obligations ws).available dst r U := by
  constructor
  · intro step
    simpa only [Tree.obligations_relabel] using (support step).1
  · intro needed
    let bridge : RelationEnv := ⟨(compile env S).query⟩
    have ext : Extension (compile env S) (compile bridge D) J K T T :=
      ⟨typed,fun _ _ _ a => List.mem_append_right _ a,fun a => a⟩
    have copied := transport law ext plan ok
    apply (support copied).2 dst U
    rwa [Tree.obligations_relabel]

theorem replay_iff_ports (inspect : ResolvedEquations.Use.Check K) (convert : Conversion U)
    (law : Retains v z side)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S D p q (.each ws))
    (ok : Source v side policy J Γ s t d env S T (Tree.relabelList p ws)) :
    (∃ n, (replay z side policy Γ s t d dst D (Tree.relabelList q ws) inspect convert).run n = true) ↔
      (Tree.obligations ws).available dst r U :=
  (ResolvedEquations.Use.succeeds _).trans (source_iff_ports law typed plan ok)

/-- A receiving table with direct sites also supplies the native
firing and the exact assignment receipt. -/
theorem certified_iff_ports (direct : D.direct) (law : Retains v z side)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S D p q (.each ws))
    (ok : Source v side policy J Γ s t d env S T (Tree.relabelList p ws)) :
    Certified z side policy K Γ s t d dst D U (Tree.relabelList q ws) ↔
      (Tree.obligations ws).available dst r U :=
  (firing_iff _ _ _ _ _ _ _ _ _ _ _ _ direct).symm.trans (source_iff_ports law typed plan ok)

/-- Reading the required services separately suffices to obtain a
single successful replay. The declared conditional equations of the
receiving language determine conversion for that replay. -/
theorem batch_replay_iff (supply : ConversionReads.Supply) {F : Sites supply.language}
    {choose : I → F.Site} (inspect : ResolvedEquations.Use.Check K) (hints : List Pattern)
    (law : Retains v z side)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S F p choose (.each ws))
    (ok : Source v side policy J Γ s t d env S T (Tree.relabelList p ws)) :
    (∃ f : supply.Batch, ∃ n,
      (replay z side policy Γ s t d f.provider F (Tree.relabelList choose ws) inspect
        (conditional f.provider supply.language hints)).run n = true) ↔
      supply.uses (Tree.obligations ws) := by
  rw [supply.common]
  exact exists_congr fun f => replay_iff_ports inspect
    (conditional f.provider supply.language hints) law typed plan ok

open DerivedContexts (OneHoleContext)
open JointDerivation (System)

/-- An actual joint proof in the receiving caller must attach children
to this equation's ports. The other direction constructs the node from
just those dependencies, in any enclosing one-hole context. -/
theorem node_iff_ports {C H M L : Type} (G : System C H M L) (γ : C)
    (table : ResolvedEquations.Tables r₀ B) (installed : G.language γ = table.language)
    (i : Fin table.language.equations.length) (c : OneHoleContext)
    {choose : I → table.rules.Site}
    (law : Retains v (table.visit i) side)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S table.rules p choose (.each ws))
    (ok : Source v side policy J Γ s t d env S T (Tree.relabelList p ws)) :
    Node G γ policy K Γ s t table installed i side c d (Tree.relabelList choose ws) ↔
      (G.supply G.established γ).uses (Tree.obligations ws) := by
  rw [← joint_iff,ConversionReads.Supply.common]
  refine exists_congr fun f => (source_iff_ports law typed plan ok).trans ?_
  change (Tree.obligations ws).available f.provider table.language f.equalities ↔
    (Tree.obligations ws).available f.provider (G.language γ) f.equalities
  rw [installed]

/-- From a checked joint derivation in one theory to the corresponding
node in another. The caller types and even the shapes of the underlying
judgment systems may change. -/
theorem between_nodes {C H M L C' H' M' L' : Type}
    {G : System C H M L} {γ : C}
    {src : ResolvedEquations.Tables l₀ A} {old : G.language γ = src.language}
    {i : Fin src.language.equations.length} {before : OneHoleContext}
    (F : System C' H' M' L') (δ : C') (table : ResolvedEquations.Tables r₀ B)
    (installed : F.language δ = table.language) (j : Fin table.language.equations.length)
    (after : OneHoleContext) {first : I → src.rules.Site} {second : I → table.rules.Site}
    (law : Retains (src.visit i) (table.visit j) side)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned src.rules table.rules first second (.each ws))
    (ok : Node G γ policy J Γ s t src old i side before d (Tree.relabelList first ws)) :
    Node F δ policy K Γ s t table installed j side after d (Tree.relabelList second ws) ↔
      (F.supply F.established δ).uses (Tree.obligations ws) := by
  obtain ⟨_,used⟩ := (joint_iff ..).mpr ok
  exact node_iff_ports F δ table installed j after law typed plan used

end Law

#print axioms Extension.tests
#print axioms Law.transport
#print axioms Law.source_iff_ports
#print axioms Law.replay_iff_ports
#print axioms Law.certified_iff_ports
#print axioms Law.batch_replay_iff
#print axioms Law.node_iff_ports
#print axioms Law.between_nodes

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
