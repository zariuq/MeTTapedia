module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeReadback
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming
import all Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

@[expose] public section

/-!
# A saved range chain reads its reached scope in the same coordinates

Filling a private slot, validating the saved return binder, and
reading the scope at the chain's address all commute with one map.
The map changes neither marks nor the decision to skip a range check.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open RawBindingReadout (materialize_renames_value renamedGraph_has_renamed_lookups)
open RawBindingScopeExit (contains_renamed)
open RawBindingReconciliation (termSupport termSupport_renamed)

def Chain.rename (p : Equiv.Perm String) (saved : Chain) : Chain :=
  ⟨p saved.binder,saved.template.rename p,saved.scope.map p,saved.status⟩

theorem fill_renamed (p : Equiv.Perm String) (name : String) (value term : Value) :
    fill (p name) (value.rename p) (term.rename p) = (fill name value term).rename p :=
  materialize_renames_value p (renamedGraph_has_renamed_lookups p [(name,.assigned value)]) term

theorem shared_renamed (p : Equiv.Perm String) (nested template : Value) :
    shared (nested.rename p) (template.rename p) = (shared nested template).map p := by
  change (termSupport (nested.rename p)).filter (termSupport (template.rename p)).contains =
    ((termSupport nested).filter (termSupport template).contains).map p
  simp only [termSupport_renamed, List.filter_map, Function.comp_def, contains_renamed]

#print axioms fill_renamed
#print axioms shared_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value isErrorAtom_renameTypeVars isEmptyAtom_renameTypeVars)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_injective)
open HERawFunctionFrames (Chain SharedScopes fill_renamed shared_renamed)
open RawBindingReadout (renamedGraph_has_renamed_lookups resolve_renames_reply)
open RawBindingReconciliation (termSupport termSupport_renamed)

def Args.rename (p : Equiv.Perm String) (args : Args) : Args :=
  ⟨args.invocation.rename p,args.received.rename p,args.range.rename p,args.space⟩

def Resumption.rename (p : Equiv.Perm String) (resumed : Resumption) : Resumption :=
  ⟨resumed.args.rename p,p resumed.returned,resumed.token⟩

theorem resultSlot_renamed (p : Equiv.Perm String) (name : String) (value : Value) :
    resultSlot (p name) (value.rename p) = (resultSlot name value).rename p := by
  have seen : RawBindingReadout.resolve (privateBinding (p name) (value.rename p)) ⟨[],p name⟩ =
      (RawBindingReadout.resolve (privateBinding name value) ⟨[],name⟩).rename p :=
    resolve_renames_reply p (renamedGraph_has_renamed_lookups p (privateBinding name value)) ⟨[],name⟩
  rw [resultSlot, resultSlot, seen]
  cases RawBindingReadout.resolve (privateBinding name value) ⟨[],name⟩ <;>
    simp only [RawBindingReadout.Reply.rename, Value.rename_var]

private theorem decode_success_renamed (p : Equiv.Perm String) {term : Value} {resumed : Resumption}
    (done : decodeResumption term = some resumed) :
    decodeResumption (term.rename p) = some (resumed.rename p) := by
  unfold decodeResumption at done
  split at done
  · split at done
    · rename_i same
      obtain rfl := Option.some.inj done
      simp [Value.rename_expression, Value.rename_symbol, Value.rename_var, Value.rename_grounded,
        decodeResumption, Resumption.rename, Args.rename, same]
    · cases done
  · cases done

theorem decodeResumption_renamed (p : Equiv.Perm String) (term : Value) :
    decodeResumption (term.rename p) = (decodeResumption term).map (Resumption.rename p) := by
  cases found : decodeResumption term with
  | some resumed => exact decode_success_renamed p found
  | none =>
    cases moved : decodeResumption (term.rename p) with
    | none => rfl
    | some resumed =>
      have recovered := decode_success_renamed p.symm moved
      rw [Value.rename_cancel, found] at recovered
      cases recovered

theorem resumeResumption_renamed (p : Equiv.Perm String) (saved : Chain) (value : Value) :
    resumeResumption (saved.rename p) (value.rename p) = (resumeResumption saved value).map (Resumption.rename p) := by
  simp only [resumeResumption, Chain.rename, fill_renamed, decodeResumption_renamed]

theorem returnAtom_renamed (p : Equiv.Perm String) (value : Value) :
    (returnAtom value).rename p = returnAtom (value.rename p) := by
  simp only [returnAtom, Value.rename_expression, List.map_cons, List.map_nil, Value.rename_symbol]

theorem mettaInstruction_renamed (p : Equiv.Perm String) (args : Args) :
    (args.rename p).mettaInstruction = args.mettaInstruction.rename p := by
  simp only [Args.mettaInstruction, Args.rename, Value.rename_expression, List.map_cons, List.map_nil,
    Value.rename_symbol, Value.rename_grounded]

theorem returnInstruction_renamed (p : Equiv.Perm String) (args : Args) (token : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue) :
    (args.rename p).returnNativeInstruction token = (args.returnNativeInstruction token).rename p := by
  simp only [Args.returnNativeInstruction, Args.nativeArguments, Args.rename, Value.rename_expression,
    List.map_cons, List.map_nil, Value.rename_symbol, Value.rename_grounded]

theorem args_scope_renamed (p : Equiv.Perm String) (args : Args) : (args.rename p).scope = args.scope.map p := by
  change termSupport (args.invocation.rename p) ++ (termSupport (args.received.rename p) ++
    (termSupport (args.range.rename p) ++ [])) =
    (termSupport args.invocation ++ (termSupport args.received ++ (termSupport args.range ++ []))).map p
  simp only [termSupport_renamed, List.map_append, List.map_nil]

def ReturnLayout.rename (p : Equiv.Perm String) (layout : ReturnLayout) : ReturnLayout :=
  ⟨layout.chain.rename p,layout.functionScope.map p,layout.nativeScope.map p,layout.invocationScope.map p⟩

theorem layout_renamed (p : Equiv.Perm String) (resumed : Resumption) (original reached : List String) :
    (resumed.rename p).layout (original.map p) (reached.map p) = (resumed.layout original reached).rename p := by
  have generated :
      Value.expression .active [.symbol "function",(resumed.rename p).args.returnNativeInstruction resumed.token] =
        (Value.expression .active [.symbol "function",resumed.args.returnNativeInstruction resumed.token]).rename p := by
    simp only [Value.rename_expression, List.map_cons, List.map_nil, Value.rename_symbol, Resumption.rename,
      returnInstruction_renamed]
  have template := returnAtom_renamed p (.var resumed.returned)
  simp only [Value.rename_var] at template
  simp only [Resumption.layout, ReturnLayout.rename, Chain.rename, List.map_append]
  change ReturnLayout.mk _ _ _ _ = ReturnLayout.mk _ _ _ _
  simp only [Resumption.rename] at generated ⊢
  rw [generated, ← template, shared_renamed, args_scope_renamed]

theorem reachedReadback_renamed (p : Equiv.Perm String) (saved : Chain)
    (scopes : SharedScopes) (address : Nat) (value : Value) :
    reachedReadback (saved.rename p) (scopes.map (List.map p)) address (value.rename p) =
      (reachedReadback saved scopes address value).map
        (fun (resume,layout) => (resume.rename p,layout.rename p)) := by
  simp only [reachedReadback, List.getElem?_map, resumeResumption_renamed]
  cases scopes[address]? with
  | none => rfl
  | some reached =>
    cases resumeResumption saved value with
    | none => rfl
    | some resumed =>
      change some (resumed.rename p,(resumed.rename p).layout (saved.scope.map p) (reached.map p)) = _
      rw [layout_renamed]
      rfl

theorem shortcut_renamed (p : Equiv.Perm String) (args : Args) :
    (args.rename p).shortcut = args.shortcut.map (Value.rename p) := by
  have fixes : renameTypeVars p Atom.notReducible = Atom.notReducible := by
    simp only [Atom.notReducible, renameTypeVars]
  have stable : renameTypeVars p args.received.erase = Atom.notReducible ↔ args.received.erase = Atom.notReducible :=
    ⟨fun same => renameTypeVars_perm_injective p (same.trans fixes.symm),
      fun same => (congrArg (renameTypeVars p) same).trans fixes⟩
  simp only [Args.shortcut, Args.rename, Value.rename_erase, stable, isErrorAtom_renameTypeVars, isEmptyAtom_renameTypeVars]
  split <;> try rfl
  split <;> rfl

def ReturnAction.rename (p : Equiv.Perm String) : ReturnAction → ReturnAction
  | .expose scope => .expose (scope.map p)
  | .fillPrivate name => .fillPrivate (p name)

theorem shortcutWord_renamed (p : Equiv.Perm String) (layout : ReturnLayout) :
    (layout.rename p).shortcutWord = layout.shortcutWord.map (ReturnAction.rename p) := rfl

theorem checkedChild_renamed (p : Equiv.Perm String) (layout : ReturnLayout) (args : Args) (name : String) :
    (layout.rename p).checkedChild (args.rename p) (p name) = (layout.checkedChild args name).rename p := by
  have mapped := returnAtom_renamed p (.var name)
  simp only [Value.rename_var] at mapped
  simp only [ReturnLayout.checkedChild, ReturnLayout.rename, Chain.rename, List.map_append, mettaInstruction_renamed,
    ← mapped, shared_renamed]

theorem checkedWord_renamed (p : Equiv.Perm String) (layout : ReturnLayout) (args : Args) (name : String) :
    (layout.rename p).checkedWord (args.rename p) (p name) =
      (layout.checkedWord args name).map (ReturnAction.rename p) := by
  unfold ReturnLayout.checkedWord
  rw [checkedChild_renamed]
  simp only [ReturnLayout.finishWord, Chain.rename, ReturnLayout.rename,
    List.map_append, List.map_cons, List.map_nil, ReturnAction.rename]

#print axioms resultSlot_renamed
#print axioms decodeResumption_renamed
#print axioms reachedReadback_renamed
#print axioms shortcut_renamed
#print axioms checkedWord_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

end
