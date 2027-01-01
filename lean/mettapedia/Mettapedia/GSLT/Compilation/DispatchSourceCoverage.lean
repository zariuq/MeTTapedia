module

public import Mettapedia.GSLT.Compilation.DispatchStageAdmission
import all Mettapedia.GSLT.Compilation.AuthoredDispatchMachine

/-! # Source-side coverage of the dispatch namespace

Freshness of all new instruction heads follows from the original module.
For constructor-headed guest rewrites it separates the original rules from
the new control states in both directions. The remaining directory
qualification concerns how the ordinary reader transports the two blocks.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern GrammarRule RewriteRule)
open LanguageDef.ModuleSource (ApplicationPolicy Module)
open EvaluationMachineLowering (namespaceNames presentationNames)
open EvaluationMachineLowering.Administration (possibleHead operationalRow)
open DispatchStageMachine (Head alphabet)
open Uniform.CollectionMatching (widest length_le_widest)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (atom)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (app)

/-- Actual source admission supplies the reply distinction and every
arity required by the abstract dispatch machine, for all declared arms. -/
theorem source_calls {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out) :
    DispatchStageMachine.distinct out.interface ∧
    (out.interface.guardOp,2) ∈ alphabet out.guest ∧
    ((if out.declaration.mode = .immediate then out.interface.liveOp else out.interface.privateOp),2) ∈
      alphabet out.guest ∧ ∀ arm ∈ out.declaration.arms, (arm,0) ∈ alphabet out.guest := by
  obtain ⟨d,l,path,args,_,_,_,supports,rfl⟩ := derive_build returned
  change DispatchStageMachine.distinct f ∧ (f.guardOp,2) ∈ alphabet l ∧
    ((if d.mode = .immediate then f.liveOp else f.privateOp),2) ∈ alphabet l ∧
    ∀ arm ∈ d.arms, (arm,0) ∈ alphabet l
  have ranked (op result : String) (inputs : List String) (decl : (op,result,inputs) ∈ f.operations d) :
      (op,inputs.length) ∈ alphabet l := by
    obtain ⟨g,found,label,_,params⟩ := supports.2 _ decl
    exact List.mem_map.mpr ⟨g,found,Prod.ext label params.length_eq⟩
  refine ⟨supports.1,ranked f.guardOp f.guardSort [f.arm,f.world] (by simp [Interface.operations]),?_,?_⟩
  · apply ranked _ f.trialSort [f.arm,f.world]
    simp [Interface.operations]
  · intro arm member
    apply ranked arm f.arm []
    exact List.mem_append_right _ (List.mem_map.mpr ⟨arm,member,rfl⟩)

theorem protected_names {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out)
    {x : String} (inUse : x ∈ namespaceNames out.guest ++ m.theories.map LanguageDef.ModuleSource.Theory.name)
    (suffix : String) : x ≠ out.stem ++ suffix := by
  obtain ⟨_,l,_,_,_,_,_,_,rfl⟩ := derive_build returned
  let names := namespaceNames l ++ m.theories.map LanguageDef.ModuleSource.Theory.name
  change x ∈ names at inUse
  change x ≠ (if names.any (fun n => n.startsWith "Dispatch") then
    "Dispatch" ++ String.ofList (List.replicate (widest names + 1) '_') else "Dispatch") ++ suffix
  split
  · intro eq
    have len := congrArg String.length eq
    have bound := length_le_widest inUse
    simp only [String.length_append,String.length_ofList,List.length_replicate] at len
    omega
  · rename_i no
    intro eq
    have prefix_ : x.startsWith "Dispatch" = true := by rw [eq,String.startsWith_string_iff]; simp
    exact no (List.any_eq_true.mpr ⟨x,inUse,prefix_⟩)

theorem constructor_fresh {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out)
    (g : GrammarRule) (declared : g ∈ out.guest.terms) (suffix : String) : g.label ≠ out.stem ++ suffix := by
  refine protected_names returned ?_ suffix
  have listed : g.label ∈ out.guest.terms.map GrammarRule.label := List.mem_map.mpr ⟨g,declared,rfl⟩
  simp [namespaceNames,presentationNames,listed]

private def rootHead (i : Nat) : Instruction → Head
  | .enter => .scan i
  | .skip | .wait | .attempt => .guard_ i
  | .failed | .won => .trial i

private theorem instruction_head (n : RegisterNames) (p : String) (f : Interface)
    (m : GuardedResolution.DispatchMachine.Mode) (arm : String) (i : Nat) (op : Instruction) :
    ∃ xs, (instructionRule n p f m arm i op).left = .apply ((rootHead i op).name p) xs := by
  cases op <;> simp [instructionRule,EvaluationMachineLowering.controlRule,endpoints,app,rootHead,Head.name,
    Head.suffix,stageName,String.append_assoc]

theorem roots_of_inventory (n : RegisterNames) (p : String) (f : Interface) (d : Declaration)
    {r : RewriteRule} (inBlock : r ∈ controlInventory n p f d) :
    ∃ h args, r.left = .apply (Head.name p h) args := by
  rcases List.mem_append.mp inBlock with many | last
  · obtain ⟨⟨a,i⟩,_,generated⟩ := List.mem_flatMap.mp many
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp generated
    exact ⟨_,instruction_head n p f d.mode a i op⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨.scan d.arms.length,[.fvar n.saved],by simp [exhaustionRule,EvaluationMachineLowering.controlRule,app,stageName,Head.name,Head.suffix,String.append_assoc]⟩

/-- Every generated instruction leaves the entire guest alphabet untouched
when the guest requests a root rewrite. This direction needs no assumption
on the shape of the guest's own rule heads. -/
theorem disjoint_from_guest {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out)
    {r : RewriteRule} (inBlock : r ∈ controlInventory (RegisterNames.forLanguage out.guest) out.stem f out.declaration) :
    RecursiveGuestLowering.Isolation.disjointHead (alphabet out.guest) r = true := by
  obtain ⟨h,args,shape⟩ := roots_of_inventory _ _ _ _ inBlock
  apply List.all_eq_true.mpr
  intro key member
  obtain ⟨g,old,rfl⟩ := List.mem_map.mp member
  have apart := constructor_fresh returned g old h.suffix
  simpa [shape,possibleHead,Head.name] using Ne.symm apart

/-- A source grammar can also certify the converse: if its rule heads are
declared constructors, none of them matches a generated control state. -/
theorem guest_heads_separate {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out)
    (rooted : ∀ r ∈ out.guest.rewrites, ∃ g ∈ out.guest.terms, ∃ xs, r.left = .apply g.label xs)
    (h : Head) (r : RewriteRule) (inGuest : r ∈ out.guest.rewrites) : possibleHead (h.name out.stem) r.left = false := by
  obtain ⟨g,mem,as,shape⟩ := rooted r inGuest
  simpa [shape,possibleHead,Head.name] using constructor_fresh returned g mem h.suffix

end Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
