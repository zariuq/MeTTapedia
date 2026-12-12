module

public import Mettapedia.GSLT.Compilation.EvaluationCaptureReplay
public import Mettapedia.GSLT.Compilation.EvaluationRelayoutOrder

/-! # Public ordered queries and emitted programs with captured proof events -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.StructuralValues
open Control.AuthoredEvaluation (AnswerDemand)

structure Translation where
  block : Control.AuthoredEvaluation.Named.StrategyBlock
  source : Program
  target : Program
  control : check (slots source.language target.language) source.code target.code = true
  rules : tables (slots source.language target.language) source.language target.language = true

/-- Select a strategy, move its fields, and check its two first-order guest
tables. The successful result carries both executable programs. -/
def transportLocal (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Document) (sourceName key : String)
    (lib' : ModuleProgram.Library) (dst : LanguageDef.ModuleSource.Document) (targetName : String)
    (policy targetPolicy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) : Except String Translation := do
  let (block,a,b) ← readTransport lib src sourceName key lib' dst targetName policy targetPolicy
  let p := slots a.language b.language
  if control : check p a.code b.code then
    if guest : tables p a.language b.language then
      return ⟨block,a,b,control,guest⟩
    else throw s!"{sourceName}.{key} and {targetName}.{key} require corresponding premise-free constructor rules with all result variables captured at input"
  else throw s!"{sourceName}.{key} and {targetName}.{key} disagree on value fields or evaluation order"

abbrev Translation.layout (tr : Translation) := slots tr.source.language tr.target.language

theorem Translation.typed_order (tr : Translation) (grain : QueryGrain)
    {lib lib' : ModuleProgram.Library} {d d' : LanguageDef.ModuleSource.Document} {key key' theory theory'}
    {free free' bound bound' sort sort' t u} (env : Engine.RelationEnv)
    (source : compileLocal lib d key theory = .ok tr.source)
    (target : compileLocal lib' d' key' theory' = .ok tr.target)
    (typed : LanguageDef.WellSorted.OpenPatternWellSorted tr.source.language free bound sort t)
    (typed' : LanguageDef.WellSorted.OpenPatternWellSorted tr.target.language free' bound' sort' u)
    (start : Rel tr.layout t u) (n : Nat) (q : AnswerDemand) :
    ∃ a b, askAt grain lib d key env free bound sort t n q theory = .ok a ∧
      askAt grain lib' d' key' env free' bound' sort' u n q theory' = .ok b ∧
      RelatedResults (Event tr.layout tr.source.language tr.target.language env) tr.layout a b := by
  refine ⟨_,_,(withInput_iff ..).mpr ⟨_,source,typed,rfl⟩,(withInput_iff ..).mpr ⟨_,target,typed',rfl⟩,?_⟩
  have law := ordered (env := env) tr.control tr.rules
  cases grain with
  | machineStep => exact machine_order_of_scan law start n q
  | guestContraction => exact guest_order_of_scan law start n q

private theorem counterpart {α β} {R : α → β → Prop} {xs ys} (rows : List.Forall₂ R xs ys)
    {x} (hit : x ∈ xs) : ∃ y ∈ ys, R x y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hit
  have bound : i.val < ys.length := rows.length_eq ▸ i.isLt
  exact ⟨_,List.get_mem ys ⟨_,bound⟩,rows.get i.isLt bound⟩

theorem Translation.returns (tr : Translation) (env : Engine.RelationEnv) {t u v z : Pattern}
    (start : Rel tr.layout t u) (stop : Rel tr.layout v z) :
    (∃ w, Evaluates (tr.source.code.strategy tr.source.language env) (.eval t) w v) ↔
    (∃ w, Evaluates (tr.target.code.strategy tr.target.language env) (.eval u) w z) := by
  have law := ordered (env := env) tr.control tr.rules
  constructor
  · rintro ⟨w,run⟩
    obtain ⟨n,seen⟩ := (tr.source.guest_fair env ..).mpr run
    have rows := (guest_order_of_scan law start n .all).2
    obtain ⟨other,mem,h⟩ := counterpart rows seen
    obtain rfl : other.2 = z := h.2.functional stop
    exact ⟨_,(tr.target.guest_fair env ..).mp ⟨n,mem⟩⟩
  · rintro ⟨w,run⟩
    obtain ⟨n,seen⟩ := (tr.target.guest_fair env ..).mpr run
    have rows := (guest_order_of_scan law start n .all).2
    obtain ⟨other,mem,h⟩ := counterpart (List.Forall₂.flip (R := flip _) rows) seen
    obtain rfl : other.2 = v := h.2.inverse.functional stop.inverse
    exact ⟨_,(tr.source.guest_fair env ..).mp ⟨n,mem⟩⟩

theorem Translation.emitted_iff (tr : Translation) {lib lib' : ModuleProgram.Library}
    {d d' : LanguageDef.ModuleSource.Document} {key key' supply supply' theory theory' policy policy'}
    {code code' : EvaluationMachineLowering.Code} {out : ModuleProgram.Output (.base code.sort)}
    {out' : ModuleProgram.Output (.base code'.sort)} {sort sort' t u v z}
    (source : compileLocal lib d key theory policy = .ok tr.source)
    (target : compileLocal lib' d' key' theory' policy' = .ok tr.target)
    (built : lowerLocal lib d key supply theory policy = .ok ⟨code,out⟩)
    (built' : lowerLocal lib' d' key' supply' theory' policy' = .ok ⟨code',out'⟩)
    (valid : Physical.closedQuery tr.source code out lib d theory supply policy sort t v = true)
    (valid' : Physical.closedQuery tr.target code' out' lib' d' theory' supply' policy' sort' u z = true)
    (start : Rel tr.layout t u) (stop : Rel tr.layout v z) :
    (∃ depth fuel, out.reach Engine.RelationEnv.empty []
      (EvaluationMachineLowering.load code.layout sort t) (EvaluationMachineLowering.value code.layout sort v) fuel depth = .yes) ↔
    (∃ depth fuel, out'.reach Engine.RelationEnv.empty []
      (EvaluationMachineLowering.load code'.layout sort' u) (EvaluationMachineLowering.value code'.layout sort' z) fuel depth = .yes) := by
  exact (Physical.public_convergence source built valid).1.trans
    ((tr.returns _ start stop).trans (Physical.public_convergence target built' valid').1.symm)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures
