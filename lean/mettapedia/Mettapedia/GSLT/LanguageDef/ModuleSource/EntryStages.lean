module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews

/-! # Evaluating unary extension chains in separate stages

Each stage uses a resolved ordinary theory closure and threads its fresh
instance counter. A let-binding passes the resulting nominal value to
the rest of the original expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages

def unary (theories : List (Path × Closure)) (path : Path) (input : Value × Nat) :
    Except Error (Value × Nat) := do
  let c ← lookupTheory {theories} path
  (c.run [input.1]).run input.2

def inOrder (theories : List (Path × Closure)) (input : Value × Nat) (paths : List Path) :
    Except Error (Value × Nat) := paths.foldlM (fun v path => unary theories path v) input

def application (first : Expr) (paths : List Path) : Expr :=
  paths.foldl (fun arg path => .apply path [arg]) first

theorem unary_eval (scope : Scope) (inst next : Nat) (head : Path) (arg : Expr) (input : Value × Nat)
    (value : (evalExpr scope inst arg).run next = .ok input) :
    (evalExpr scope inst (.apply head [arg])).run next = unary scope.theories head input := by
  cases h : lookupTheory scope head with
  | error err =>
    have hh : lookupTheory {theories := scope.theories} head = .error err := h
    simp [evalExpr,liftExcept,StateT.run,bind,StateT.bind,StateT.lift,h,hh,unary,Except.bind]
  | ok c =>
    have hh : lookupTheory {theories := scope.theories} head = .ok c := h
    rcases input with ⟨v,n⟩
    change evalExpr scope inst arg next = _ at value
    simp [evalExpr,evalList,liftExcept,StateT.run,bind,StateT.bind,StateT.lift,pure,StateT.pure,h,hh,unary,value,
      Except.bind,Except.pure]

theorem sequence (scope : Scope) (inst next : Nat) (first : Expr) (input result : Value × Nat) (paths : List Path)
    (ready : (evalExpr scope inst first).run next = .ok input)
    (computed : inOrder scope.theories input paths = .ok result) :
    (evalExpr scope inst (application first paths)).run next = .ok result := by
  induction paths generalizing first input with
  | nil => exact ready.trans computed
  | cons p paths ih =>
    change (unary scope.theories p input).bind (fun x => inOrder scope.theories x paths) = _ at computed
    cases checked : unary scope.theories p input with
    | error err => simp [checked,Except.bind] at computed
    | ok middle =>
      have nextValue := (unary_eval scope inst next p first input ready).trans checked
      exact ih (.apply p [first]) middle nextValue (by simpa only [checked,Except.bind] using computed)

theorem ref_head (scope : Scope) (inst next : Nat) (x : String) (v : Value) :
    (evalExpr {scope with values := (x,v) :: scope.values} inst (.ref x)).run next = .ok (v,next) := by
  simp [evalExpr,List.find?,StateT.run,pure,StateT.pure,Except.pure]

theorem let_next (scope : Scope) (inst next : Nat) (x : String) (rhs body : Expr) (v : Value × Nat)
    (checked : (evalExpr scope inst rhs).run next = .ok v) :
    (evalExpr scope inst (.letIn x rhs body)).run next =
      (evalExpr {scope with values := (x,v.1) :: scope.values} inst body).run v.2 := by
  change evalExpr scope inst rhs next = _ at checked
  simp [evalExpr,StateT.run,bind,StateT.bind,checked,Except.bind]

/-- Intermediate names in a chain of extension applications. -/
def pipeline (x : String) : List (String × List Path) → List Path → Expr
  | [],finish => application (.ref x) finish
  | (next,paths) :: rest,finish =>
    .letIn next (application (.ref x) paths) (pipeline next rest finish)

def run (theories : List (Path × Closure)) (input : Value × Nat) :
    List (String × List Path) → List Path → Except Error (Value × Nat)
  | [],finish => inOrder theories input finish
  | (_,paths) :: rest,finish => do
    let mid ← inOrder theories input paths
    run theories mid rest finish

theorem run_cons {ts : List (Path × Closure)} {input mid out : Value × Nat}
    {x : String} {ps finish : List Path} {rest : List (String × List Path)}
    (first : inOrder ts input ps = .ok mid) (later : run ts mid rest finish = .ok out) :
    run ts input ((x,ps) :: rest) finish = .ok out := by
  change (inOrder ts input ps).bind _ = _
  rw [first]
  exact later

theorem pipeline_runs (scope : Scope) (inst : Nat) (x : String) (input out : Value × Nat)
    (mid : List (String × List Path)) (finish : List Path)
    (h : run scope.theories input mid finish = .ok out) :
    (evalExpr {scope with values := (x,input.1) :: scope.values} inst (pipeline x mid finish)).run input.2 =
      .ok out := by
  induction mid generalizing scope input x with
  | nil => exact sequence _ _ _ _ input _ _ (ref_head ..) h
  | cons step mid ih =>
    rcases step with ⟨next,ps⟩
    change (inOrder scope.theories input ps).bind _ = _ at h
    cases hm : inOrder scope.theories input ps with
    | error err => simp [hm,Except.bind] at h
    | ok found =>
      have ha := sequence {scope with values := (x,input.1) :: scope.values} inst input.2 (.ref x)
        input found ps (ref_head ..) hm
      rw [pipeline, let_next _ _ _ _ _ _ _ ha]
      exact ih _ next found (by simpa only [hm,Except.bind] using h)

/-- Invoke a unary closure with a nominal witness already held by the argument. -/
theorem created_call (ts : List (Path × Closure)) (canonical : String) (row : Theory)
    (p : Param) (formal made : Closure) (arg v : Value) (next last : Nat)
    (params : row.params = [p]) (declared : lookupTheory {theories := ts} p.theory = .ok formal)
    (created : closure ts canonical row = .ok made) (member : arg.instanceOf.contains formal.name = true)
    (body : (evalExpr ⟨ts,[(p.name,arg)]⟩ next row.body).run (next+1) = .ok (v,last)) :
    (made.run [arg]).run next = .ok ({v with instanceOf := (canonical :: v.instanceOf).eraseDups},last) := by
  simp [closure,params,declared,bind,Except.bind,pure,Except.pure] at created
  subst made
  have mem : formal.name ∈ arg.instanceOf := by simpa using member
  have accepted : admitArgument .nominal canonical p.name formal arg = .ok () := by
    simp [admitArgument,mem,pure,Except.pure]
  change evalExpr ⟨ts,[(p.name,arg)]⟩ next row.body (next+1) = _ at body
  simp [liftExcept,StateT.run,bind,StateT.bind,StateT.lift,pure,StateT.pure,fresh,
    modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,accepted,body,Except.bind,Except.pure]

theorem applied_theory (library : List (String × «Module»)) (m : «Module») (path : Path) (args : List Expr)
    (ts : List (Path × Closure)) (made : Closure) (v : Value) (n : Nat)
    (opened : theoriesOf library (library.length+1) m = .ok ts)
    (found : lookupTheory ⟨ts,[]⟩ path = .ok made)
    (evaluated : (evalExpr ⟨ts,[]⟩ 0 (.apply path args)).run 0 = .ok (v,n)) :
    applyTheory library m path args = .ok (made.name,v) := by
  change evalExpr ⟨ts,[]⟩ 0 (.apply path args) 0 = _ at evaluated
  simp [applyTheory,opened,found,StateT.run',evaluated,bind,Except.bind,pure,Except.pure]

end Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages

