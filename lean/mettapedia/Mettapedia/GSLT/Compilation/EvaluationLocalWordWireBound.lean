module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordScopeTermination
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordRawHelper

/-! # Bounding a physical helper row by its algebraic projection

Distinct wire encodings can have the same projection. On a fixed
alphabet their fibres are finite: each physical constructor contributes
at most twice the size retained by the projected constructor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireBound
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open Hosting.Premises.Descent (nodes one_le_nodes)
open RawHelper (project combine)
open Guest.Readback (dataForm)
open Publication (form)
open Uniform.DemandTransformation (demand answer supplementary)

mutual
  def weight : Atom → Nat
    | .expression xs => 1 + weights xs
    | _ => 1
  def weights : List Atom → Nat
    | [] => 0
    | a :: xs => weight a + weights xs
end

private def total (xs : List Expr) := (xs.map nodes).sum

private theorem folded (xs : List Expr) (z : Expr) : total xs + nodes z ≤ nodes (xs.foldr Expr.app z) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.foldr_cons,nodes] at ih ⊢
    omega

private theorem form_weight {h xs t} (ok : dataForm h xs = some t) (θ : Nat → Expr) :
    1 + total (xs.map (inst θ)) ≤ nodes (inst θ t) := by
  unfold dataForm at ok; split at ok <;> cases ok
  all_goals simp [total,RootRewritesOnTheStep.inst_appTerm,RootRewritesOnTheStep.inst_symTerm,nodes,inst,args1,body]
  all_goals first | omega | (rw [Nat.add_comm]; exact Nat.le_refl _)

private theorem combine_weight (h : String) (xs : List Expr) : 1 + total xs ≤ nodes (combine h xs) := by
  cases shape : dataForm h (xs.map toTerm) with
  | none => simpa [combine,shape,nodes,Nat.add_comm] using folded xs (.name 0)
  | some t =>
    let θ := fun _ : Nat => Expr.sym 0
    have size := form_weight shape θ
    have eq := RawHelper.combine_inst shape θ
    have idMap : (xs.map toTerm).map (inst θ) = xs := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp [inst_toTerm]
    rw [idMap] at eq size
    rw [eq]; exact size

private theorem sum_bound {xs : List Atom} (each : ∀ a ∈ xs, weight a ≤ 2 * nodes (project a)) :
    weights xs ≤ 2 * total (xs.map project) := by
  induction xs with
  | nil => simp [weights,total]
  | cons a xs ih =>
    have here := each a List.mem_cons_self
    have tail := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
    simp only [weights,total,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem data_bound (a : Atom) : weight a ≤ 2 * nodes (project a) := by
  cases a with
  | var | symbol | grounded =>
    change 1 ≤ 2 * nodes _
    exact (one_le_nodes _).trans (Nat.le_mul_of_pos_left _ (by decide))
  | expression xs =>
    have inside (x : Atom) (member : x ∈ xs) : weight x ≤ 2 * nodes (project x) := data_bound x
    cases xs with
    | nil => simp [weight,weights,project,nodes]
    | cons hd rest =>
      have opaqueCase (eq : project (.expression (hd :: rest)) =
          .code (((hd :: rest).map project).foldr Expr.app (.name 0))) : weight (.expression (hd :: rest)) ≤ 2 * nodes (project (.expression (hd :: rest))) := by
        rw [eq]; change 1 + weights (hd :: rest) ≤ 2 * (nodes _ + 1)
        have lower := folded ((hd :: rest).map project) (.name 0)
        have upper := sum_bound inside
        omega
      cases hd with
      | symbol h =>
        rw [show Atom.expression (.symbol h :: rest) = form h rest from rfl,RawHelper.project_form]
        change 1 + (1 + weights rest) ≤ 2 * nodes (combine h (rest.map project))
        have lower := combine_weight h (rest.map project)
        have upper := sum_bound (fun x mem => inside x (List.mem_cons_of_mem _ mem))
        omega
      | var | grounded | expression => apply opaqueCase; rw [project] <;> simp_all
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem member; simp_wf; omega

private theorem request_weight (h rel : String) (x : Atom) (id : Nat) :
    weight (form h [.symbol rel,x]) ≤ 4 + 2 * nodes (demand id (project x)) := by
  have size := data_bound x
  simp only [form,weight,weights,demand,nodes]; omega

private theorem reply_weight (h rel : String) (x y : Atom) (id : Nat) :
    weight (form h [.symbol rel,x,y]) ≤ 4 + 2 * nodes (answer id (project x) (project y)) := by
  have left := data_bound x
  have right := data_bound y
  simp only [form,weight,weights,answer,nodes]; omega

theorem row_bound {p a v} (read : RawHelper.row p a = some v) : weight a ≤ 4 + 2 * nodes v := by
  unfold RawHelper.row at read; split at read <;> try contradiction
  rename_i h xs
  obtain ⟨k,_,got⟩ := Option.bind_eq_some_iff.mp read
  cases k with
  | stage i j =>
    obtain rfl := Option.some.inj got
    have lower := folded (xs.map project) (.sym 0)
    have upper := sum_bound (xs := xs) (fun x _ => data_bound x)
    simp only [nodes] at lower
    simp only [weight,weights,supplementary,nodes]; omega
  | request | reply =>
    simp only [RawHelper.atKind] at got; split at got <;> try contradiction
    obtain ⟨r,_,out⟩ := Option.bind_eq_some_iff.mp got
    obtain rfl := Option.some.inj out
    first | exact request_weight .. | exact reply_weight ..

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireBound
