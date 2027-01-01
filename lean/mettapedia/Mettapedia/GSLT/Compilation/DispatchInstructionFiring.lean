module

public import Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
import all Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
public import Mettapedia.GSLT.Compilation.EvaluationAdministration
import all Mettapedia.GSLT.Compilation.EvaluationAdministration
public import Mettapedia.GSLT.Compilation.EvaluationAdministrationInventory
public import Batteries.Tactic.OpenPrivate

/-! # Firings of the control rules emitted by an authored dispatch

The final rewrite block contains six rules per arm and a final exhaustion
rule. Inverting the actual matcher recovers the saved store, proposed store
and answer that a rule uses. The store can be an arbitrarily large term.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern RewriteRule GrammarRule)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern applyBindings isMatchCorrectAux)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (matchPattern_correct)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (matchRule ruleReduct?)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (matchPattern_applyBindings_complete)
open EvaluationMachineLowering (controlRule)
open EvaluationMachineLowering.Administration (Fires)
open GuardedResolution.DispatchMachine (Mode)
open LanguageDef.ModuleSource (ApplicationPolicy Module)
open LanguageDef.ModuleSource.StaticInterface.Blocks (finalRules)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (atom)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (app)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (stages)
open private direct_match direct_result from Mettapedia.GSLT.Compilation.EvaluationAdministration

def Derived.controlBlock (d : Derived) := d.module_.theories.getLast?.map finalRules

theorem authored_block {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out) :
    out.controlBlock = some (controlInventory (RegisterNames.forLanguage out.guest) out.stem f out.declaration) := by
  obtain ⟨d,l,path,args,_,_,_,_,rfl⟩ := derive_build returned
  simp [Derived.controlBlock,build,controlInventory,stages,finalRules,
    LanguageDef.ModuleSource.StaticInterface.Blocks.blockList,List.flatMap_map,Function.comp_def]

private theorem control_fires {label ctx l r} (left : isMatchCorrectAux l = true) (right : isMatchCorrectAux r = true)
    (functional : ∀ b c : Bindings, applyBindings b l = applyBindings c l → applyBindings b r = applyBindings c r)
    (s t : Pattern) : Fires (controlRule label ctx l r) s t ↔
      ∃ b : Bindings, s = applyBindings b l ∧ t = applyBindings b r := by
  constructor
  · rintro ⟨_,b,matched,output⟩
    rw [direct_match left] at matched
    rw [direct_result left right,Option.some.injEq] at output
    exact ⟨b,(matchPattern_correct matched left).symm,output.symm⟩
  · rintro ⟨b,rfl,rfl⟩
    obtain ⟨c,match_,_⟩ := matchPattern_applyBindings_complete (bs := b) left
    exact ⟨rfl,c,(direct_match left _).symm ▸ match_,
      (direct_result left right c).trans (congrArg some (functional c b (matchPattern_correct match_ left)))⟩

private def registers (n : RegisterNames) (w v a : Pattern) : Bindings := [(n.saved,w),(n.written,v),(n.answer,a)]

private theorem subst_endpoints (n : RegisterNames) (p : String) (f : Interface) (m : Mode) (arm : String) (i : Nat)
    (op : Instruction) (b : Bindings) :
    Prod.map (applyBindings b) (applyBindings b) (endpoints p f m arm i (.fvar n.saved) (.fvar n.written) (.fvar n.answer) op) =
      endpoints p f m arm i (applyBindings b (.fvar n.saved)) (applyBindings b (.fvar n.written)) (applyBindings b (.fvar n.answer)) op := by
  cases op <;> cases m <;> simp [endpoints,app,atom,Mode.isolation,Mode.afterSuccess,GuardedResolution.Isolation.afterFailure,applyBindings]

private theorem determines (p : String) (f : Interface) (m : Mode) (arm : String) (i : Nat)
    (op : Instruction) (w v a w' v' a' : Pattern)
    (h : (endpoints p f m arm i w v a op).1 = (endpoints p f m arm i w' v' a' op).1) :
    (endpoints p f m arm i w v a op).2 = (endpoints p f m arm i w' v' a' op).2 := by
  cases op <;> cases m <;> simp [endpoints,app,atom,Mode.isolation,Mode.afterSuccess,GuardedResolution.Isolation.afterFailure] at * <;> grind

/-- Every firing is an actual match of the emitted rule. The converse covers
every register tuple, including terms with local binders and equal siblings. -/
theorem fires_instruction (n : RegisterNames) (p : String) (f : Interface) (m : Mode) (arm : String) (i : Nat) (op : Instruction)
    (s t : Pattern) : Fires (instructionRule n p f m arm i op) s t ↔
      ∃ w v a, (s,t) = endpoints p f m arm i w v a op := by
  let shape := endpoints p f m arm i (.fvar n.saved) (.fvar n.written) (.fvar n.answer) op
  have left : isMatchCorrectAux shape.1 = true := by cases op <;> cases m <;> rfl
  have right : isMatchCorrectAux shape.2 = true := by cases op <;> cases m <;> rfl
  have lhs (b : Bindings) := congrArg Prod.fst (subst_endpoints n p f m arm i op b)
  have rhs (b : Bindings) := congrArg Prod.snd (subst_endpoints n p f m arm i op b)
  have functional (b c : Bindings) (h : applyBindings b shape.1 = applyBindings c shape.1) :
      applyBindings b shape.2 = applyBindings c shape.2 :=
    (rhs b).trans ((determines _ _ _ _ _ _ _ _ _ _ _ _ ((lhs b).symm.trans (h.trans (lhs c)))).trans (rhs c).symm)
  change Fires (controlRule _ _ shape.1 shape.2) s t ↔ _
  rw [control_fires left right functional]
  constructor
  · rintro ⟨b,rfl,rfl⟩
    exact ⟨_,_,_,subst_endpoints n _ _ _ _ _ _ b⟩
  · rintro ⟨w,v,a,eq⟩
    let b := registers n w v a
    obtain ⟨⟨sw,sa⟩,wa⟩ : (n.saved ≠ n.written ∧ n.saved ≠ n.answer) ∧ n.written ≠ n.answer := by simpa using n.separate
    have vals : Prod.map (applyBindings b) (applyBindings b) shape = endpoints p f m arm i w v a op := by
      simpa [b,registers,applyBindings,shape,sw,sa,wa] using subst_endpoints n p f m arm i op b
    exact ⟨b,congrArg Prod.fst (eq.trans vals.symm),congrArg Prod.snd (eq.trans vals.symm)⟩

theorem fires_exhaustion (n : RegisterNames) (p : String) (f : Interface) (len : Nat) (s t : Pattern) :
    Fires (exhaustionRule n p f len) s t ↔
      ∃ w, s = .apply (stageName p "Scan" len) [w] ∧ t = .apply (p ++ "Exhausted") [w] := by
  unfold exhaustionRule
  rw [control_fires (by rfl) (by rfl) (by intro b c; simp [app,applyBindings])]
  constructor
  · rintro ⟨b,rfl,rfl⟩
    exact ⟨applyBindings b (.fvar n.saved),by simp [app,applyBindings],by simp [app,applyBindings]⟩
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨[(n.saved,w)],by simp [app,applyBindings],by simp [app,applyBindings]⟩

theorem inventory_fires_iff (n : RegisterNames) (p : String) (f : Interface) (d : Declaration) (s t : Pattern) :
    (∃ r ∈ controlInventory n p f d, Fires r s t) ↔
      (∃ i arm op w v a, d.arms[i]? = some arm ∧ (s,t) = endpoints p f d.mode arm i w v a op) ∨
      ∃ w, s = .apply (stageName p "Scan" d.arms.length) [w] ∧ t = .apply (p ++ "Exhausted") [w] := by
  have all (op : Instruction) : op ∈ Instruction.all := by cases op <;> decide
  simp only [controlInventory,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_singleton]
  constructor
  · rintro ⟨r,(⟨⟨arm,i⟩,atArm,op,_,rfl⟩ | rfl),fired⟩
    · obtain ⟨w,v,a,h⟩ := (fires_instruction ..).mp fired
      exact Or.inl ⟨i,arm,op,w,v,a,List.mk_mem_zipIdx_iff_getElem?.mp atArm,h⟩
    · exact Or.inr ((fires_exhaustion ..).mp fired)
  · rintro (⟨i,arm,op,w,v,a,atArm,h⟩ | ends)
    · exact ⟨_,.inl ⟨(arm,i),List.mk_mem_zipIdx_iff_getElem?.mpr atArm,op,all op,rfl⟩,
        (fires_instruction ..).mpr ⟨w,v,a,h⟩⟩
    · exact ⟨_,.inr rfl,(fires_exhaustion ..).mpr ends⟩

/-- In the actual open extension, none of the variables declared by a
    synthesized rewrite is a constructor of the inherited module. -/
theorem declared_variables_fresh {l : LanguageDef.Source} {p : String} {f : Interface} {d : Declaration} {r : RewriteRule}
    (generated : r ∈ controlInventory (RegisterNames.forLanguage l) p f d)
    {key : String} (inRule : key ∈ r.typeContext.map Prod.fst) : key ∉ l.terms.map GrammarRule.label := by
  apply RegisterNames.fresh
  rcases List.mem_append.mp generated with regular | last
  · obtain ⟨⟨arm,i⟩,_,registered⟩ := List.mem_flatMap.mp regular
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp registered
    cases op <;> simp [instructionRule,controlRule,Instruction.context] at inRule ⊢ <;> tauto
  · obtain rfl := List.mem_singleton.mp last
    simp [exhaustionRule,controlRule] at inRule
    simp [inRule]

/-- Changing the register spelling preserves each instruction's name and
    complete graph of firings, in the same list order. Distinct occurrences
    of the same arm are retained. The capture environments may be renamed. -/
theorem register_renaming (first second : RegisterNames) (p : String) (f : Interface) (d : Declaration) :
    (controlInventory first p f d).map (fun r => (r.name,Fires r)) =
      (controlInventory second p f d).map (fun r => (r.name,Fires r)) := by
  have instruction (arm : String) (i : Nat) (op : Instruction) :
      Fires (instructionRule first p f d.mode arm i op) = Fires (instructionRule second p f d.mode arm i op) :=
    funext fun s => funext fun t => propext ((fires_instruction first p f d.mode arm i op s t).trans
      (fires_instruction second p f d.mode arm i op s t).symm)
  have end_ : Fires (exhaustionRule first p f d.arms.length) = Fires (exhaustionRule second p f d.arms.length) :=
    funext fun s => funext fun t => propext ((fires_exhaustion first p f d.arms.length s t).trans
      (fires_exhaustion second p f d.arms.length s t).symm)
  simp only [controlInventory,List.map_append,List.map_flatMap,List.map_map,List.map_cons,List.map_nil]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    rintro ⟨arm,i⟩ _
    apply List.map_congr_left
    exact fun op _ => Prod.ext rfl (instruction arm i op)
  · rw [end_]
    rfl

end Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
