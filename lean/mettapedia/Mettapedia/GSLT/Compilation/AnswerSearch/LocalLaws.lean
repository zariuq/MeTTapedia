module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Specialization
public import Mettapedia.Languages.MeTTa.PeTTa.CompletedInlining

/-!
# Local laws for residual PeTTa programs

The laws below refer to the unmodified evaluator, including its
pattern matcher. They compare complete answers and worlds in both
directions. The caller must supply every parameter that has been
moved to a new environment. The extra variable bound by a default
arm must be fresh. These conditions concern lexical lookups only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.LocalLaws

open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.TypeSchemeActivation (rename rename_id freeVars)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open CompletedEquations
open Eval (Control)
open BetaInlining
open SpaceSemantics (Program matchValue selectCase)

variable {p : Program} {env : Subst} {w z : World} {out : Answers}

/-- A concrete renaming at a call boundary. Injectivity on names is
unnecessary when the two aliases are already known to agree. -/
theorem move {toEnv : Subst} {names : String → String} {params : List String} {body : Atom}
    (inside : Within params body) (agree : Agree env toEnv names params) :
    Completes p (.evaluate env body) w out z ↔
      Completes p (.evaluate toEnv (rename names body)) w out z := by
  have related : Rel env toEnv names params (w.start (.evaluate env body))
      (w.start (.evaluate toEnv (rename names body))) :=
    ⟨rfl,rfl,rfl,.evaluate body inside,.nil⟩
  exact ⟨fun h => runs_complete_forward agree h rfl related,
    fun h => runs_complete_backward agree h rfl related⟩

def Bound (env : Subst) (body : Atom) :=
  ∀ x ∈ freeVars body, ∃ v, env.lookup x = some v

theorem unused {x : String} {body : Atom} (bound : Bound env body) (fresh : env.lookup x = none)
    (value : Atom) :
    Completes p (.evaluate ((x,value) :: env) body) w out z ↔
      Completes p (.evaluate env body) w out z := by
  have agree : Agree ((x,value) :: env) env id (freeVars body) := by
    intro y mem
    obtain ⟨v,h⟩ := bound y mem
    have ne : y ≠ x := by rintro rfl;rw [fresh] at h;cases h
    exact ⟨v,by simp [lookup_cons, Ne.symm ne, h],h⟩
  simpa only [rename_id] using
    (move (p := p) (w := w) (z := z) (out := out) (body := body) (fun _ m => m) agree)

private theorem variable_batch {x : String} (vs : List Atom) :
    Batch p (vs.map fun v => .evaluate ((x,v) :: env) (.var x)) w out z ↔
      out = vs ∧ w = z := by
  induction vs generalizing w out with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .nil _
  | cons v vs ih =>
    have head : Yields p (.evaluate ((x,v) :: env) (.var x)) [v] :=
      .bound (by simp [lookup_cons])
    rw [List.map_cons,batch_cons_iff]
    constructor
    · rintro ⟨mid,ys,zs,h,g,rfl⟩
      obtain ⟨rfl,rfl⟩ := head.completes_iff.mp h
      obtain ⟨rfl,rfl⟩ := ih.mp g
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,[v],vs,head _,ih.mpr ⟨rfl,rfl⟩,rfl⟩

/-- Eliminate a let whose body simply returns its argument. This also
holds for an empty or nondeterministic producer and for writes. -/
theorem let_return {x : String} (fresh : env.lookup x = none) (e : Atom) :
    Completes p (.evaluate env (.expression [.symbol "let",.var x,e,.var x])) w out z ↔
      Completes p (.evaluate env e) w out z := by
  rw [let_var_iff _ _ _ fresh]
  constructor
  · rintro ⟨mid,vs,run,rest⟩
    obtain ⟨rfl,rfl⟩ := (variable_batch _).mp rest
    exact run
  · exact fun h => ⟨_,_,h,(variable_batch _).mpr ⟨rfl,rfl⟩⟩

private theorem batch_congr {f g : Atom → Control} (vs : List Atom)
    (same : ∀ a w out z, Completes p (f a) w out z ↔ Completes p (g a) w out z) :
    Batch p (vs.map f) w out z ↔ Batch p (vs.map g) w out z := by
  induction vs generalizing w out with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,batch_cons_iff,same,ih]

def casesOf (yes no : Atom) (x : String) : SpaceSemantics.Cases :=
  [(Effects.boolean true,yes),(.var x,no)]

def twoArms (yes no : Atom) (x : String) : List Atom :=
  [.expression [Effects.boolean true,yes],.expression [.var x,no]]

def choose (env : Subst) (yes no : Atom) (x : String) (v : Atom) : Control :=
  if v == Effects.boolean true then .evaluate env yes else .evaluate ((x,v) :: env) no

theorem chooses {x : String} (fresh : env.lookup x = none) (yes no v : Atom) :
    ((selectCase env v (casesOf yes no x)).map fun (bound,t) => Control.evaluate bound t) =
      some (choose env yes no x v) := by
  have yesLit : SpaceSemantics.Literal (Effects.boolean true) := .grounded _
  have default : matchValue env (.var x) v = some ((x,v) :: env) := by
    rw [matchValue_atomic _ _ _ (by simp)]
    simp [matchAtom,fresh]
  unfold casesOf choose
  rw [selectCase,SpaceSemantics.matchValue_literal yesLit]
  by_cases same : v = Effects.boolean true
  · subst v
    simp
  · simp [selectCase,default,same,Ne.symm same]

/-- In a two-arm choice, only the binding of the fresh default
variable distinguishes the selected controls from those of an if.
There is no speculative evaluation of either arm. -/
theorem case_if {x : String} (e yes no : Atom)
    (fresh : env.lookup x = none) (closed : Bound env no) :
    Completes p (.evaluate env (.expression [.symbol "case",e,.expression (twoArms yes no x)]))
        w out z ↔
      Completes p (.evaluate env (.expression [.symbol "if",e,yes,no])) w out z := by
  rw [case_iff e _ (casesOf yes no x) rfl,if_iff]
  have changeArm (v : Atom) (w : World) (out : Answers) (z : World) :
      Completes p (choose env yes no x v) w out z ↔
        Completes p (selectedBody env yes no v) w out z := by
    unfold choose selectedBody
    split
    · rfl
    · exact unused closed fresh v
  apply exists_congr
  intro u
  apply exists_congr
  intro vs
  apply and_congr_right
  intro _
  have eq : (fun v => (selectCase env v (casesOf yes no x)).map
      (fun (bound,b) => Control.evaluate bound b)) = some ∘ choose env yes no x :=
    funext (chooses fresh yes no)
  rw [eq,List.filterMap_eq_map]
  exact batch_congr vs changeArm

end Mettapedia.GSLT.Compilation.AnswerSearch.LocalLaws
