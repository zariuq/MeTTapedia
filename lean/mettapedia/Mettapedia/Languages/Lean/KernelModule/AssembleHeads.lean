module

public import Mettapedia.Languages.Lean.KernelModule.Declarations
public import Mettapedia.Languages.Lean.KernelModule.Diagnoses
meta import Lean

/-!
# A common interpretation of the calls in the kernel module

Each family specifies equations for a few names. Read those equations from
its constructor, reject duplicate keys and assemble a single interpretation.
The instances below are checked by reduction. The equations for the delayed
operations are independent of the call interpretation, so they go first.
Unspecified names denote the empty relation.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace Mettapedia.Languages.Lean.KernelModule

def selectSpec (name key : String) (value other : HeadSpec) : HeadSpec :=
  if name == key then value else other

/-- A length-first order on strings, with positive digits for Unicode scalar values.
The leaf always checks the original name. -/
def keyOf (s : String) : Nat :=
  s.toList.foldl (fun k c => 0x110001*k + c.toNat + 1) 0

def branchSpec (name pivot : String) (left right : HeadSpec) : HeadSpec :=
  if keyOf name < keyOf pivot then left else right

def unknownSpec : HeadSpec := fun _ _ => False

end Mettapedia.Languages.Lean.KernelModule
end

public meta section
namespace Mettapedia.Languages.Lean.KernelModule
open _root_.Lean Meta Elab Elab.Term

private def families : List Name :=
  [``Prim.Heads,
   ``Data.Heads,
   ``Level.Heads,
   ``Term.Heads,
   ``Consts.Heads,
   ``Tel.Heads,
   ``BlockData.Heads,
   ``Blocks.Heads,
   ``DeclData.Heads,
   ``Answers.Heads,
   ``Conv.Heads,
   ``Proj.Heads,
   ``Cong.Heads,
   ``Eqn.Heads,
   ``Rewrite.Heads,
   ``Head.Heads,
   ``Step.Heads,
   ``Eta.Heads,
   ``Infer.Heads,
   ``Claims.Heads,
   ``Declarations.Heads,
   ``Diagnoses.Heads]

/-- Constructor fields are equalities `S "name" = specification` or
`F "name" = specification`. Only the host and the already assembled delayed
operations may occur in the right hand sides. -/
private def assignments (kind : Name) (host : Expr) (formers : Option Expr) :
    MetaM (List (String × Expr)) := do
  let mut entries := []
  for family in families do
    let .inductInfo info ← getConstInfo family | throwError "expected a structure"
    let ctor ← getConstInfo info.ctors.head!
    let pairs ← forallTelescope ctor.type fun xs _ => do
      let mut pairs := []
      for x in xs[info.numParams:] do
        let some (_, lhs, rhs) := (← inferType x).eq? | throwError "expected an equation"
        let .lit (.strVal key) := lhs.appArg! | throwError "expected a literal head"
        if (← lhs.appFn!.fvarId!.getDecl).userName == kind then
          let mut body := rhs
          for p in xs[:info.numParams] do
            let n := (← p.fvarId!.getDecl).userName
            if n == `h then body := body.replaceFVar p host
            if n == `F then
              if let some fn := formers then body := body.replaceFVar p fn
          pairs := (key, body) :: pairs
      return pairs
    entries := pairs ++ entries
  unless (entries.map Prod.fst).eraseDups.length == entries.length do
    throwError "duplicate specification"
  return entries

/-- A balanced dispatch on literal names keeps the cost of checking each projection
logarithmic in the number of specified operations. -/
private partial def dispatch (n : Expr) (xs : Array (String × Expr)) : Expr :=
  if xs.size == 1 then
    let (key, rhs) := xs[0]!
    mkApp4 (_root_.Lean.mkConst ``selectSpec) n (mkStrLit key) rhs (_root_.Lean.mkConst ``unknownSpec)
  else
    let mid := xs.size / 2
    mkApp4 (_root_.Lean.mkConst ``branchSpec) n (mkStrLit xs[mid]!.1)
      (dispatch n (xs.extract 0 mid)) (dispatch n (xs.extract mid xs.size))

private def makeTable (family : Name) (host : Syntax) (fs : Option Syntax) : TermElabM Expr := do
  let h ← elabTermEnsuringType host (some (_root_.Lean.mkConst ``Host))
  let formers ← fs.mapM fun t => elabTermEnsuringType t (some (_root_.Lean.mkConst ``Heads))
  let entries ← assignments family h formers
  if entries.isEmpty then throwError "no specifications for {family}"
  withLocalDeclD `name (_root_.Lean.mkConst ``String) fun n => do
    mkLambdaFVars #[n] (dispatch n (entries.toArray.qsort fun a b =>
      a.1.length < b.1.length || (a.1.length == b.1.length && decide (a.1 < b.1))))

elab "kernel_formers% " h:term:max : term => makeTable `F h none
elab "kernel_heads% " h:term:max fs:term:max : term => makeTable `S h (some fs)

end Mettapedia.Languages.Lean.KernelModule
end
