module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FreshJoinCertificate
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages
public meta import Lean

/-! # Projecting a signature before its final rewrite block

Checking the keys licenses the actual insertion of all the rewrites.
Their bodies remain the original bodies of the module interpreter. The
signature projection reads only the prefix preceding this insertion.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Blocks
open Mettapedia.OSLF.MeTTaIL.Syntax
open FreshJoinCertificate (withRewrites freshRewrites)

@[expose] public section
@[expose] section
def blockList (row : Theory) := match row.body with | .extend _ bs => bs | _ => []
def finalRules (row : Theory) : List RewriteRule :=
  match (blockList row).getLast? with | some (.rewrites rs) => rs | _ => []
def tag (owner : String) (v : Value) : Value := {v with instanceOf := (owner :: v.instanceOf).eraseDups}
def fallback : Closure := ⟨"",[],fun _ => StateT.lift (.error .noEntry)⟩
def empty : Value := {entries := []}

def typeRows (row : Theory) := match (blockList row)[0]? with | some (.types ds) => ds | _ => []
def constructors (row : Theory) := match (blockList row)[1]? with | some (.terms ts _ _) => ts | _ => []

end

/-- Quote a proposed list of declaration labels. Consumers separately
check equality with the source projection in the kernel. -/
scoped syntax (name := labelsView) "module_labels% " term:max : term
public meta section
open Lean Elab Term in
@[term_elab labelsView] unsafe def elabLabels : TermElab := fun stx _ => do
  let `(module_labels% $source:term) := stx | throwUnsupportedSyntax
  let t := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let expression ← elabTermEnsuringType source t
  synthesizeSyntheticMVarsNoPostponing
  let value ← Meta.evalExpr (List String) t (← instantiateMVars expression)
  return toExpr value

end
@[expose] section
theorem first_blocks {n : Nat} {start : Value} {ds : List TypeDecl} {ts : List GrammarRule}
    (types : FreshJoinCertificate.typesFresh n start ds = true)
    (terms : FreshJoinCertificate.termsFresh n (FreshJoinCertificate.withTypes n start ds) ts = true) :
    [Block.types ds, Block.terms ts []].foldlM (applyBlock n) start =
      .ok (FreshJoinCertificate.withTerms n (FreshJoinCertificate.withTypes n start ds) ts) := by
  simp [FreshJoinCertificate.apply_types types,FreshJoinCertificate.apply_terms terms,bind,Except.bind,pure,Except.pure]

theorem tail_signature (owner : String) (inst : Nat) (before : Value) (rows : List RewriteRule)
    (noBinary : before.binaryCollections = []) (noLex : before.lexical = []) :
    let l := represent owner (tag owner (withRewrites inst before rows))
    ({ LanguageDef.Source.empty "signature" with «types» := l.types, terms := l.terms } : LanguageDef.Source) =
      compactSignature before := by
  dsimp only
  rw [compactSignature_correct owner (tag owner (withRewrites inst before rows)) noBinary noLex]
  simp [compactSignature,tag,withRewrites,newItem,List.filterMap_append,List.filterMap_map]

theorem after_blocks {bs : List Block} {rs : List RewriteRule} {inst : Nat} {start before : Value}
    (applied : bs.foldlM (applyBlock inst) start = .ok before)
    (headers : freshRewrites inst before rs = true) :
    (bs ++ [Block.rewrites rs]).foldlM (applyBlock inst) start = .ok (withRewrites inst before rs) := by
  simp [List.foldlM_append,applied,FreshJoinCertificate.apply_rewrites headers,bind,Except.bind,pure,Except.pure]

theorem empty_body {scope : Scope} {inst : Nat} {blocks : List Block} {v : Value}
    (ok : blocks.foldlM (applyBlock inst) empty = .ok v) :
    evalExpr scope inst (.extend (some (.extend none [])) blocks) (inst+1) = .ok (v,inst+1) := by
  unfold empty at ok
  simp [evalExpr,liftExcept,bind,StateT.bind,StateT.lift,pure,StateT.pure,ok,Except.bind,Except.pure]

theorem unary_body {ts : List (Path × Closure)} {p : String} {arg : Value} {inst : Nat} {blocks : List Block} {v : Value}
    (ok : blocks.foldlM (applyBlock inst) arg = .ok v) :
    evalExpr ⟨ts,[(p,arg)]⟩ inst (.extend (some (.ref p)) blocks) (inst+1) = .ok (v,inst+1) := by
  simp [evalExpr,liftExcept,bind,StateT.bind,StateT.lift,pure,StateT.pure,ok,Except.bind,Except.pure]

theorem closed_call {ts : List (Path × Closure)} {owner : String} {row : Theory} {c : Closure}
    {v : Value} {inst : Nat} (params : row.params = []) (made : closure ts owner row = .ok c)
    (body : evalExpr ⟨ts,[]⟩ inst row.body (inst+1) = .ok (v,inst+1)) :
    c.run [] inst = .ok (tag owner v,inst+1) := by
  unfold closure at made
  simp only [params,List.mapM_nil,pure,Except.pure,bind,Except.bind,Except.ok.injEq] at made
  subst c
  simp [liftExcept,bind,StateT.bind,pure,StateT.pure,fresh,
    modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,body,Except.bind,Except.pure,tag]

theorem ok_of_option {A E : Type} {a : Except E A} {x : A} (h : a.toOption = some x) : a = .ok x := by
  cases a with
  | error e => contradiction
  | ok v => exact congrArg Except.ok (Option.some.inj h)

theorem compare_required {lib : List (String × Module)} {m : Module} {p : Path} {args : List Expr}
    {required : LanguageDef.Source} (known : (applyTheory lib m p args).toOption.map (fun v => represent v.1 v.2) = some required)
    (supplied : LanguageDef.Source) : (applyTheory lib m p args).toOption.map (fun v => check (represent v.1 v.2) supplied) =
      some (check required supplied) := by
  cases h : (applyTheory lib m p args).toOption with
  | none => simp [h] at known
  | some v => simp only [h,Option.map_some,Option.some.injEq] at known ⊢; rw [known]

theorem empty_arguments {scope : Scope} {head : Path} {c : Closure} {inst next last : Nat} {v : Value}
    (found : lookupTheory scope head = .ok c) (call : c.run [] next = .ok (v,last)) :
    evalExpr scope inst (.apply head []) next = .ok (v,last) := by
  simp [evalExpr,evalList,liftExcept,bind,StateT.bind,StateT.lift,pure,StateT.pure,found,call,Except.bind,Except.pure]

theorem signature_of_application (lib : List (String × Module)) (m : Module) (p : Path) (args : List Expr)
    (owner : String) (inst : Nat) (before : Value) (rows : List RewriteRule)
    (read : applyTheory lib m p args = .ok (owner,tag owner (withRewrites inst before rows)))
    (base : before.binaryCollections = []) (plain : before.lexical = []) :
    suppliedSignature lib m p args = some (compactSignature before) := by
  simp only [suppliedSignature,read,Except.toOption,Option.map_some,Option.some.injEq]
  exact tail_signature owner inst before rows base plain

theorem compare_two (lib : List (String × Module)) (m : Module) (requiredPath suppliedPath : Path)
    (requiredArgs suppliedArgs : List Expr) (required supplied : LanguageDef.Source)
    (offered : suppliedSignature lib m suppliedPath suppliedArgs = some supplied)
    (wanted : (applyTheory lib m requiredPath requiredArgs).toOption.map
      (fun p => represent p.1 p.2) = some required) (accepts : check required supplied = true) :
    (checkApplication lib m requiredPath suppliedPath requiredArgs suppliedArgs).toOption = some true := by
  rw [check_with_supplied offered,compare_required wanted,accepts]

theorem unary_found (ts : List (Path × Closure)) (path : Path) (c : Closure) (input : Value × Nat) (v : Value) (n : Nat)
    (found : lookupTheory ⟨ts,[]⟩ path = .ok c) (ok : c.run [input.1] input.2 = .ok (v,n)) :
    EntryStages.unary ts path input = .ok (v,n) := by
  simp only [EntryStages.unary,found,bind,Except.bind]
  exact ok

theorem scope_ok {m : Module} {lib : List (String × Module)} {fuel : Nat}
    (h : (theoriesOf lib fuel m).toOption.isSome = true) :
    theoriesOf lib fuel m = .ok ((theoriesOf lib fuel m).toOption.getD []) := by
  cases a : theoriesOf lib fuel m <;> simp [a,Except.toOption] at h ⊢

end
end
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Blocks
