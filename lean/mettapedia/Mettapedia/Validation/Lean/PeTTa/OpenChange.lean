module

public import Mettapedia.Languages.Lean.Spec.TelescopeBeta
public import Mettapedia.Validation.Lean.PeTTa.ImageHistory

/-!
# Opening a stored term under binders

The open operation first compares the loose-variable bound with
the binder depth. Otherwise it indexes the arguments for a variable
or requests descent for a compound node. An absent argument gives
no answer. Inserted terms must be closed for readback without lifting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Mettapedia.Languages.Lean.Spec (Expr)

namespace Syntax

def opening (xs : Atom) := form "Open" [xs]
def openArgs := [opening (.var "es"),.var "k",.var "e",.var "form",markedVars "i" "_n" "_p" "_z"]
def offsetArg := form "-" [.var "j",.var "k"]
def openIndex := form "index-atom" [.var "es",offsetArg]
def openCases (wild : Atom) := casesOn (.var "form")
  [(form "Bound" [.var "j"],openIndex),(wild,.symbol "Inside")]
def openChange (wild : Atom) :=
  form "if" [form "<=" [.var "i",.var "k"],.var "e",openCases wild]

end Syntax

def openOp (args : List Atom) := Syntax.opening (.expression args)

structure OpenCode (p : Program) : Prop where
  clause : ∃ w : String, Serial.Clause p "kernel:change" Syntax.openArgs
    (Syntax.openChange (.var w)) ∧ w ∉ ["_z","_p","_n","i","form","e","k","es"]

variable {p : Program} {s : State} {args : List Atom} {k j : Nat} {e f : Atom} {m : Marks}

private def context (args : List Atom) (k : Nat) (e f : Atom) (m : Marks) : Subst :=
  [("_z",Effects.boolean m.lets), ("_p",Effects.boolean m.levels), ("_n",number m.locals),
    ("i",number m.bound), ("form",f), ("e",e), ("k",number k), ("es",.expression args)]

private theorem OpenCode.answer (code : OpenCode p)
    {xs : List Atom}
    (step : ∀ w : String, w ∉ ["_z","_p","_n","i","form","e","k","es"] →
      Returns p s (context args k e f m)
        (if m.bound ≤ k then .var "e" else Syntax.openCases (.var w)) s xs) :
    Applies p s "kernel:change" [openOp args,number k,e,f,m.row] s xs := by
  obtain ⟨w,cl,fresh⟩ := code.clause
  apply cl.invoke (b := context args k e f m) (by with_unfolding_all rfl)
  apply Returns.branch (Returns.le (i := m.bound) (j := k)
    (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl))
  simpa only [decide_eq_true_eq] using step w fresh

theorem OpenCode.skip (code : OpenCode p) (h : m.bound ≤ k) :
    Applies p s "kernel:change" [openOp args,number k,e,f,m.row] s [e] := by
  apply code.answer
  intro _ _
  rw [ite_eq_left h]
  exact Returns.lookup _ _ rfl

theorem OpenCode.index (code : OpenCode p) (h : k ≤ j) (loose : k < m.bound) :
    Applies p s "kernel:change" [openOp args,number k,e,(Leaf.bound j).node,m.row]
      s (args[j-k]?).toList := by
  apply code.answer
  intro w _
  rw [ite_eq_right (Nat.not_le.mpr loose)]
  let b := ("j",number j) :: context args k e (Leaf.bound j).node m
  apply Returns.cases (bound := b) (code := Syntax.openIndex)
    (Returns.lookup _ _ (a := (Leaf.bound j).node) rfl) (by with_unfolding_all rfl)
  have diff : Returns p s b Syntax.offsetArg s [Intern.int (j-k : Int)] := by
    exact Returns.builtin₂ rfl rfl rfl rfl rfl
      (Returns.lookup _ _ (a := number j) rfl) (Returns.lookup _ _ (a := number k) rfl) rfl
  rw [← Int.ofNat_sub h] at diff
  apply Returns.builtin₂ rfl rfl rfl rfl rfl (Returns.lookup _ _ (a := .expression args) rfl) diff
  change Except.ok (ε := Effects.Fault) (if ((j-k : Nat) : Int) < 0 then (s, [])
    else (s, (args[((j-k : Nat) : Int).toNat]?).toList)) = _
  simp

theorem OpenCode.descend (code : OpenCode p) (loose : k < m.bound) (kind : Branch)
    (l r : Atom) :
    Applies p s "kernel:change" [openOp args,number k,e,kind.node l r,m.row] s [.symbol "Inside"] := by
  apply code.answer
  intro w fresh
  rw [ite_eq_right (Nat.not_le.mpr loose)]
  let b := context args k e (kind.node l r) m
  have no : b.lookup w = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at fresh
    rcases fresh with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    simp [b, context, Subst.lookup, Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,
      Ne.symm h₅,Ne.symm h₆,Ne.symm h₇,Ne.symm h₈]
  apply Returns.cases (bound := (w,kind.node l r) :: b) (code := .symbol "Inside")
    (Returns.lookup _ _ (a := kind.node l r) rfl) _ (Returns.symbol _ _ _ _)
  have miss : matchValue b (form "Bound" [.var "j"]) (kind.node l r) = none := by
    cases kind <;> with_unfolding_all rfl
  change SpaceSemantics.selectCase b _ _ = _
  simp only [SpaceSemantics.selectCase, miss, Serial.match_fresh no]

theorem Marks.skip_many {x : Expr} (h : (Marks.summary x).bound ≤ k) (σ : List Expr) (n : Nat) :
    x.substAll σ n k = x := by
  have ok := (Marks.bound_iff x k).mp h
  clear h
  induction x generalizing k with
  | bvar i => rw [Expr.substAll_bvar,ite_eq_left (show i < k from ok)]
  | app f a ihf iha => simp only [Expr.substAll, ihf ok.1, iha ok.2]
  | lam a b iha ihb | forallE a b iha ihb =>
    simp only [Expr.substAll, iha ok.1, ihb ok.2]
  | letE a v b iha ihv ihb => simp only [Expr.substAll, iha ok.1, ihv ok.2.1, ihb ok.2.2]
  | proj _ _ a iha => simp only [Expr.substAll, iha ok]
  | sort | const | lit => rfl

theorem OpenCode.keep (code : OpenCode p) {x : Expr} {id : Nat} {o result : Atom} {t : State}
    (h : (Marks.summary x).bound ≤ k)
    (run : Image p s (openOp args) o (number k) (number id) f (Marks.summary x).row t result)
    (σ : List Expr) :
    t = s ∧ result = number id ∧ x.substAll σ 0 k = x := by
  have act := code.skip (s := s) (args := args) (e := number id) (f := f) h
  cases run with
  | direct call _ =>
    obtain ⟨rfl,rfl⟩ := act.identified call
    exact ⟨rfl,rfl, Marks.skip_many h σ 0⟩
  | inside call _ => cases (act.identified call).2

/-- A missing argument makes success impossible even when an image
with the same key is already present. -/
theorem OpenCode.missing (code : OpenCode p) {o result : Atom} {t : State}
    (outside : k ≤ j) (short : args.length ≤ j-k) :
    ¬ Image p s (openOp args) o (number k) e (Leaf.bound j).node
        (Marks.summary (.bvar j)).row t result := by
  have act := code.index (s := s) (e := e) (args := args)
    (m := Marks.summary (.bvar j)) outside (Nat.lt_succ_of_le outside)
  rw [List.getElem?_eq_none short] at act
  intro run
  cases run with
  | direct call _ | inside call _ => cases (call.identify act).2

/-- Substitution in this fragment takes closed arguments. The actual
argument references are natural numbers so none can be the descent token. -/
theorem OpenCode.replace (code : OpenCode p) {o result : Atom} {t : State}
    {σ : List Expr} {i : Nat} {x : Expr} (outside : k ≤ j)
    (ref : args[j-k]? = some (number i)) (val : σ[j-k]? = some x) (closed : x.ClosedN 0)
    (run : Image p s (openOp args) o (number k) e (Leaf.bound j).node
       (Marks.summary (.bvar j)).row t result) :
    t = s ∧ result = number i ∧ (Expr.bvar j).substAll σ 0 k = x := by
  have act := code.index (s := s) (e := e) (args := args)
    (m := Marks.summary (.bvar j)) outside (Nat.lt_succ_of_le outside)
  rw [ref,Option.toList_some] at act
  cases run with
  | direct call _ =>
    obtain ⟨rfl,rfl⟩ := act.identified call
    refine ⟨rfl,rfl,?_⟩
    rw [Expr.substAll_bvar,ite_eq_right (Nat.not_lt.mpr outside),val,
      Option.map_some,Option.getD_some,closed.liftN_eq (Nat.le_refl 0)]
  | inside call _ => cases (act.identified call).2

theorem OpenCode.branch (code : OpenCode p) {kind : Branch} {l r o result : Atom} {t : State}
    (loose : k < m.bound)
    (run : Image p s (openOp args) o (number k) e (kind.node l r) m.row t result) :
    Cached p s (openOp args) o (number k) e (kind.node l r) m.row t result := by
  have act := code.descend (s := s) (args := args) (e := e) loose kind l r
  cases run with
  | direct call stop => exact (stop (act.identified call).2).elim
  | inside call cached => cases (act.identified call).1; exact cached

/-- Each reference and its meaning are paired at the point where the
arguments are supplied. A local constant has a closed representation. -/
def Arguments (p : Program) (s : State) (table : Intern.Table)
    (xs : List (Nat × Expr)) : Prop :=
  ∀ i x, (i,x) ∈ xs → x.ClosedN 0 ∧ Represents p table s (number i) x

/-- At a variable the cache and the descent into children are both
unnecessary. The concluded judgment uses simultaneous substitution,
including when this occurrence lies under further binders. -/
theorem OpenCode.variable (code : OpenCode p)
    {table : Intern.Table} {xs : List (Nat × Expr)} {id : Nat} {t : State} {o result : Atom}
    (variableAt : Represents p table s (number id) (.bvar j))
    (valid : Arguments p s table xs)
    (run : Image p s (openOp (xs.map (fun x => number x.1))) o (number k) (number id)
        (Leaf.bound j).node (Marks.summary (.bvar j)).row t result) :
    t = s ∧ Represents p table t result ((Expr.bvar j).substAll (xs.map Prod.snd) 0 k) := by
  by_cases inner : j < k
  · have closed : (Marks.summary (.bvar j)).bound ≤ k := inner
    obtain ⟨rfl,rfl,eq⟩ := code.keep closed run (xs.map Prod.snd)
    rw [eq]
    exact ⟨rfl,variableAt⟩
  have outside := Nat.le_of_not_gt inner
  cases atIndex : xs[j-k]? with
  | none =>
    have short := List.getElem?_eq_none_iff.mp atIndex
    exact (code.missing outside (by simpa only [List.length_map] using short) run).elim
  | some entry =>
    rcases entry with ⟨i,x⟩
    obtain ⟨closed,rep⟩ := valid i x (List.mem_of_getElem? atIndex)
    obtain ⟨rfl,rfl,eq⟩ := code.replace (i := i) (x := x) (σ := xs.map Prod.snd) outside
      (by simp [List.getElem?_map, atIndex]) (by simp [List.getElem?_map, atIndex]) closed run
    rw [eq]
    exact ⟨rfl,rep⟩

/-- Recover both the stored form and its bound from the creation event.
This starts from an actual call, with no premise about its cache path or
the metadata the call will find. -/
theorem OpenCode.below_variable (code : OpenCode p) (cache : CacheCode p) (view : ViewCode p)
    {table : Intern.Table} {xs : List (Nat × Expr)} {id : Nat} {t : State} {o result : Atom}
    (variableAt : Represents p table s (number id) (.bvar j))
    (valid : Arguments p s table xs)
    (call : Invokes p s "kernel:below" [openOp (xs.map (fun x => number x.1)),
       o,number k,number id] t [result]) :
    t = s ∧ Represents p table t result ((Expr.bvar j).substAll (xs.map Prod.snd) 0 k) := by
  apply code.variable variableAt valid
  refine cache.descend_on ?_ call
  cases variableAt with
  | bound born =>
    cases born with
    | issue marks row =>
      obtain ⟨_,rfl⟩ := (view.leaf.marks.bound _ _).identified marks
      exact row

/-- Under a binder an index below the cutoff is retained. The next one
denotes the first argument, and its successor denotes the second. -/
theorem two_arguments_under_lambda (a b : Expr) (ha : a.ClosedN 0) (hb : b.ClosedN 0) :
    (Expr.lam (.sort .zero) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))).substAll [a,b] 0 0 =
      .lam (.sort .zero) (.app (.app b a) (.bvar 0)) := by
  change Expr.lam (.sort .zero) (.app (.app (b.liftN 1) (a.liftN 1)) (.bvar 0)) = _
  rw [ha.liftN_eq (Nat.le_refl 0), hb.liftN_eq (Nat.le_refl 0)]

/-- Without closure, reading an argument directly would capture its
outermost variable. -/
theorem open_capture :
    (Expr.bvar 1).substAll [.bvar 0] 0 1 ≠ .bvar 0 := by
  rw [Expr.substAll_bvar]
  decide

end Terms

end Mettapedia.Validation.Lean.PeTTa
