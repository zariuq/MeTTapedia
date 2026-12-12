module

public import Mettapedia.GSLT.Compilation.EvaluationWireFiring
public import Mettapedia.GSLT.Core.ComputationQuotient

/-! # Witnessed evaluation traces on direct and compiled object layouts

A label names the occurrence, the guest port, the position in the ordered
matcher output and the rule witness. Different occurrences in the output
keep distinct choices even when both their results and their witnesses
coincide. Physical ports in the compiled world follow the argument cells.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine Root)
open PositionedEvaluation (physical sourceAt edits)
open EvaluationMetagraphValues (tree tree_injective)

structure Choice (O : Type) where
  occurrence : O
  port : Path
  index : Nat
  witness : Witness

variable {O : Type} [DecidableEq O] (m : Machine) (env : RelationEnv) (domain : Set O)

/-- Spectators can contain declarations and other inert data. The relation
specifies the readback of every root made available to this evaluator. -/
def Related (w raw : World O) : Prop :=
  ∀ o ∈ domain, ∃ s, w.sees o = some (tree s) ∧ raw.sees o = some (wire s)

def Direct (c : Choice O) (w out : World O) : Prop :=
  c.occurrence ∈ domain ∧ physical m.spec.declaration (Root env m.language m.spec) w c.occurrence c.port out ∧
    ∃ t v, w.sees c.occurrence = some t ∧ out.sees c.occurrence = some v ∧
      (edits m env t c.port)[c.index]? = some (c.witness,v)

def Packed (c : Choice O) (w out : World O) : Prop :=
  c.occurrence ∈ domain ∧ fire m env w c.occurrence c.port c.witness out ∧
    ∃ t v, w.sees c.occurrence = some t ∧ out.sees c.occurrence = some v ∧
      (results m env t c.port)[c.index]? = some (c.witness,v)

private theorem update {w raw out rawOut : World O} (prior : Related domain w raw) (o : O) (s : Pattern)
    (one : out.sees o = some (tree s)) (two : rawOut.sees o = some (wire s))
    (others : ∀ q ≠ o, out.sees q = w.sees q) (untouched : ∀ q ≠ o, rawOut.sees q = raw.sees q) :
    Related domain out rawOut := by
  intro q inside
  by_cases same : q = o
  · subst q; exact ⟨s,one,two⟩
  · obtain ⟨old,d,r⟩ := prior q inside
    exact ⟨old,(others _ same).trans d,(untouched _ same).trans r⟩

theorem forward {c : Choice O} {w raw out : World O} (prior : Related domain w raw)
    (move : Direct m env domain c w out) : ∃ rawOut, Packed m env domain c raw rawOut ∧ Related domain out rawOut := by
  obtain ⟨inside,changed,t,v,src,dst,selected⟩ := move
  obtain ⟨s,read,encoded⟩ := prior c.occurrence inside
  obtain rfl := Option.some.inj (src.symm.trans read)
  obtain ⟨word,direct,packed⟩ := ordered m env s c.port
  rw [direct,List.getElem?_map] at selected
  obtain ⟨⟨label,result⟩,at_,equal⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
  have item : (results m env (wire s) c.port)[c.index]? = some (c.witness,wire result) := by
    simp [packed,List.getElem?_map,at_]
  obtain ⟨rawOut,firing,atEnd,others⟩ := (fire_results m env raw c.occurrence encoded c.port _ _).mp
    (List.mem_iff_getElem?.mpr ⟨_,item⟩)
  exact ⟨rawOut,⟨inside,firing,_,_,encoded,atEnd,item⟩,update domain prior c.occurrence result dst atEnd
    (PositionedEvaluation.other_roots m.spec.declaration changed).2 others⟩

theorem backward {c : Choice O} {w raw rawOut : World O} (prior : Related domain w raw)
    (move : Packed m env domain c raw rawOut) : ∃ out, Direct m env domain c w out ∧ Related domain out rawOut := by
  obtain ⟨inside,changed,t,v,src,dst,selected⟩ := move
  obtain ⟨s,read,encoded⟩ := prior c.occurrence inside
  obtain rfl := Option.some.inj (src.symm.trans encoded)
  obtain ⟨word,direct,packed⟩ := ordered m env s c.port
  rw [packed,List.getElem?_map] at selected
  obtain ⟨⟨label,result⟩,at_,equal⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
  have item : (edits m env (tree s) c.port)[c.index]? = some (c.witness,tree result) := by simp [direct,List.getElem?_map,at_]
  obtain ⟨u,source,eq⟩ := (PositionedEvaluation.edits_exact m env s c.port _).mp
    ⟨c.witness,List.mem_iff_getElem?.mpr ⟨_,item⟩⟩
  obtain rfl := tree_injective eq
  obtain ⟨out,step,atEnd⟩ := (PositionedEvaluation.physical_exact m.spec.declaration _ w c.occurrence c.port s u read).mpr source
  obtain ⟨_,_,_,_,_,delta⟩ := changed
  obtain ⟨_,_,_,_,_,views⟩ := reflect_edit delta
  exact ⟨out,⟨inside,step,_,_,read,atEnd,item⟩,update domain prior c.occurrence u atEnd dst
    (PositionedEvaluation.other_roots m.spec.declaration step).2 (fun q sep => by simpa [sep] using views q)⟩

private theorem carry {S T E : Type} {a : E → S → S → Prop} {b : E → T → T → Prop} {r : S → T → Prop}
    (lift : ∀ {e s t u}, r s t → a e s u → ∃ v, b e t v ∧ r u v) {s u : S} {es : List E} (path : ComputationQuotient.Split.Trace a s es u) :
    ∀ t, r s t → ∃ v, ComputationQuotient.Split.Trace b t es v ∧ r u v := by
  induction path with
  | nil => exact fun t start => ⟨t,.nil _,start⟩
  | cons step _ ih =>
    intro t start
    obtain ⟨mid,fired,related⟩ := lift start step
    obtain ⟨last,rest,finish⟩ := ih mid related
    exact ⟨last,.cons fired rest,finish⟩

/-- All finite executions can be transported in both directions with the
same ordered labels and the same final readback at every active root. -/
theorem traces {w raw : World O} (prior : Related domain w raw) (es : List (Choice O)) :
    (∀ out, ComputationQuotient.Split.Trace (Direct m env domain) w es out → ∃ last, ComputationQuotient.Split.Trace (Packed m env domain) raw es last ∧ Related domain out last) ∧
    (∀ last, ComputationQuotient.Split.Trace (Packed m env domain) raw es last → ∃ out, ComputationQuotient.Split.Trace (Direct m env domain) w es out ∧ Related domain out last) :=
  ⟨fun _ path => carry (forward m env domain) path raw prior,
   fun _ path => carry (a := Packed m env domain) (b := Direct m env domain) (r := fun e d => Related domain d e) (backward m env domain) path w prior⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
