module

public import Mettapedia.GSLT.Compilation.IndexedQueryWitnesses
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Compilation.IndexedFactFirings

/-! # A reachable complete table of indexed outputs

All matching witnesses of one emitted rule can fire into the same table.
There, every subsequent firing leaves its support fixed: made edge rows
cannot become provider rows or machine seeds. This provides a concrete
completed finite table from which the source order can be replayed.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedQuerySaturation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)
open Mettapedia.GSLT.Control.QueryOccurrences (Fact)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (RuleWithCondition Relations RelationStep)
open RuleSyntax.Presentation.Schematic
open Uniform.DemandTransformation (readRule readRule_fires readRule_fired bagSystem fire multiStep_trans)
open RootRewritesOnTheStep (encode numeral)
open IndexedFactFirings (edge bag emit)
open private edge_absent from Mettapedia.GSLT.Compilation.IndexedFactFirings
open Mettapedia.GSLT.Compilation.IndexedFactFirings (tupleTerm)
open Mettapedia.GSLT.Compilation.IndexedFactFirings (outTerm)
open Mettapedia.GSLT.Compilation.IndexedFactFirings (factTerm)
open Mettapedia.GSLT.Compilation.IndexedFactFirings (seedTerm)

def wire (ordinal : Nat) (o : Expr) (x : List Nat × Pattern) : Expr :=
  edge ordinal (IndexedFactFirings.rowList (x.1.map numeral)) o (encode x.2)
def made (ordinal : Nat) (o : Expr) (xs : List (List Nat × Pattern)) : Multiset Expr :=
  (xs.map (wire ordinal o) : List Expr)

private theorem add_to {R : Relations} {reads : List Tm} {produce : Tm} {initial : Multiset Expr} {row : Expr}
    (can : ∃ after, RelationStep R (readRule reads [produce] []) initial after ∧ row ∈ after)
    (fresh : row ∉ initial) (extra : Multiset Expr) :
    RelationStep R (readRule reads [produce] []) (extra+initial) ({row}+(extra+initial)) := by
  obtain ⟨after,fired,mem⟩ := can
  obtain ⟨θ,uses,_,rfl⟩ := readRule_fired fired
  obtain same : row = inst θ produce := List.mem_singleton.mp (Multiset.mem_coe.mp ((Multiset.mem_add.mp mem).resolve_right fresh))
  subst row
  exact readRule_fires (θ := θ) (fun u hu => Multiset.mem_add.mpr (.inr (uses u hu))) (by simp)

theorem complete_table {facts : List Fact} (data : ∀ f ∈ facts, Uniform.OrderedMatching.isDataList f.2 = true)
    {r : RewriteRule} {qs code} (supported : IndexedQueryWitnesses.Supported r qs)
    (compiled : IndexedQueryCompiler.compile r.left r.right qs = some code)
    (R : Relations) (ordinal : Nat) (origin : Expr) (source : Pattern) (object : Uniform.OrderedMatching.isData source = true) :
    let rows := IndexedQueryWitnesses.outputs facts r qs source
    let rule := emit ordinal code.origin code.input code.output code.reads
    let initial := bag origin (encode source) facts
    let full := made ordinal origin rows + initial
    (bagSystem R [rule]).MultiStep initial full ∧
      ∀ after, RelationStep R rule full after → ∀ x ∈ after, x ∈ full := by
  let rows := IndexedQueryWitnesses.outputs facts r qs source
  let rule := emit ordinal code.origin code.input code.output code.reads
  let initial := bag origin (encode source) facts
  let extra := made ordinal origin rows
  have edges := ((IndexedQueryWitnesses.replay_iff data supported compiled R ordinal origin source object rows).mp rfl).2
  have reach (xs : List (List Nat × Pattern)) (sub : xs ⊆ rows) :
      (bagSystem R [rule]).MultiStep initial (made ordinal origin xs + initial) := by
    induction xs with
    | nil => simpa [made] using (@Mettapedia.GSLT.GSLT.MultiStep.refl (bagSystem R [rule]) initial)
    | cons x xs ih =>
      have first := (edges x).mp (sub List.mem_cons_self)
      have next : RelationStep R rule (made ordinal origin xs + initial)
          ({wire ordinal origin x} + (made ordinal origin xs + initial)) :=
        add_to first (edge_absent _ _ _ _ _ _ _) _
      have prior := ih (fun z hz => sub (List.mem_cons_of_mem _ hz))
      have cons : made ordinal origin (x::xs) = {wire ordinal origin x} + made ordinal origin xs := rfl
      rw [cons,add_assoc]
      exact multiStep_trans prior (fire (rules := [rule]) List.mem_cons_self next)
  refine ⟨reach rows (fun _ x => x),?_⟩
  intro after fired x inside
  obtain ⟨θ,reads,_,finish⟩ := readRule_fired fired
  let output := outTerm ordinal (tupleTerm (code.reads.map fun q => .var q.slot)) (.var code.origin) code.output
  have baseReads : ∀ t ∈ seedTerm (.var code.origin) code.input ::
      code.reads.map (fun q => factTerm q.name (.var q.slot) q.tuple), inst θ t ∈ initial := by
    intro t ht
    rcases Multiset.mem_add.mp (reads t ht) with before | base
    · obtain ⟨z,_,e⟩ := List.mem_map.mp (Multiset.mem_coe.mp before)
      rcases List.mem_cons.mp ht with rfl | inReads
      · simp [wire,edge,seedTerm] at e
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp inReads
        simp [wire,edge,factTerm] at e
    · exact base
  have once : RelationStep R rule initial ({inst θ output}+initial) :=
    readRule_fires (θ := θ) baseReads (by simp)
  obtain ⟨ids,target,shape,actual⟩ := IndexedQueryCompiler.no_junk compiled once
  have eq : inst θ output = wire ordinal origin (ids,target) :=
    Multiset.singleton_inj.mp (add_right_cancel shape)
  have known := (IndexedQueryWitnesses.outputs_iff data supported compiled object ids).mpr actual
  have inExtra : inst θ output ∈ extra :=
    eq ▸ Multiset.mem_coe.mpr (List.mem_map.mpr ⟨(ids,target),known,rfl⟩)
  rw [finish] at inside
  rcases Multiset.mem_add.mp inside with fresh | old
  · have same : x = inst θ output := List.mem_singleton.mp (Multiset.mem_coe.mp fresh)
    exact same ▸ Multiset.mem_add.mpr (.inl inExtra)
  · exact old

end Mettapedia.GSLT.Compilation.IndexedQuerySaturation
