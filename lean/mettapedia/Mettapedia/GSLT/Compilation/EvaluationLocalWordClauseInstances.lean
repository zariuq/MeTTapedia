module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordDemandReplay

/-! # Specializing a rendered helper clause at ground register values

Rendering at a concrete assignment commutes with instantiating the emitted
first-order template. In particular an assignment only fills variable slots;
it never interprets the child's value as a branch of a template.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open Uniform.DemandTransformation (Clause)
open Guest.Wire (Call Schema render reg describeWith signature)
open Frames (substitute substitute_form)
open Publication (form)

private theorem substitute_wire (σ : String → Atom) (h : String) (xs : List Atom) :
    substitute σ (Guest.Wire.form h xs) = Guest.Wire.form h (xs.map (substitute σ)) := substitute_form ..

private theorem sub_str (σ : String → Atom) (s : String) :
    substitute σ (.grounded (.string s)) = .grounded (.string s) := by simp [substitute]

private theorem render_at (n : Beta.Names) (σ : String → Atom) (x : Expr) (ty : Guest.Wire.FieldType) :
    render (fun j => σ (toString j)) n x ty = (render reg n x ty).map (substitute σ) := by
  fun_induction render reg n x ty <;>
    simp only [render, reg, Option.map_some,Option.map_none,Frames.substitute_symbol,Frames.substitute_var]
  all_goals repeat' first | (split <;> rename_i h) | rfl
  all_goals simp_all [Option.bind_map,substitute_wire,Guest.Wire.str,sub_str]

private theorem call_at (n : Beta.Names) (σ : String → Atom) (r : Nat) (x y : Tm) :
    Guest.Wire.renderCall (fun i => σ (toString i)) n r x y =
      (Guest.Wire.renderCall reg n r x y).map (groundCall σ) := by
  cases h : signature r with
  | none => simp [Guest.Wire.renderCall,h]
  | some rel =>
    simp only [Guest.Wire.renderCall,h,bind,Option.bind_some,render_at n σ]
    cases render reg n (inst .name x) rel.input <;> cases render reg n (inst .name y) rel.output <;> rfl

private theorem goals_at (n : Beta.Names) (σ : String → Atom) (gs : List Uniform.DemandTransformation.Goal) :
    gs.mapM (Guest.Wire.renderGoal (fun i => σ (toString i)) n) =
      (gs.mapM (Guest.Wire.renderGoal reg n)).map (List.map (groundCall σ)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | query => simp [Guest.Wire.renderGoal,List.mapM_cons]
    | ask r x y =>
      simp only [List.mapM_cons,Guest.Wire.renderGoal,call_at,ih]
      cases Guest.Wire.renderCall reg n r x y <;> cases gs.mapM (Guest.Wire.renderGoal reg n) <;> rfl

private theorem schema_at (n : Beta.Names) (σ : String → Atom) (c : Clause) :
    describeWith (fun i => σ (toString i)) n c =
      (Guest.Wire.describe n c).map (fun s => ⟨groundCall σ s.head, s.goals.map (groundCall σ)⟩) := by
  simp only [Guest.Wire.describe,describeWith,call_at,goals_at]
  cases Guest.Wire.renderCall reg n c.relation c.input c.output <;>
    cases c.body.mapM (Guest.Wire.renderGoal reg n) <;> rfl

def direct (n : Beta.Names) (i : Nat) (vs : List Atom) : Option Schema :=
  (Guest.program n)[i]?.bind (describeWith (fun j => vs[j]?.getD (.symbol "nil")) n)

theorem direct_eq (n : Beta.Names) (i : Nat) (vs : List Atom) : direct n i vs = instanceAt n i vs := by
  have assigned : (fun j : Nat => vs[j]?.getD (.symbol "nil")) = (fun j => assign vs (toString j)) := by
    funext j
    simpa only [Guest.Wire.reg,Frames.substitute_var] using (register vs j).symm
  cases found : (Guest.program n)[i]? with
  | none => simp [direct,instanceAt,schemaAt,found]
  | some c => simpa only [direct,instanceAt,schemaAt,found,Option.bind,assigned] using schema_at n (assign vs) c

theorem useClause {p n text head goals} (image : Frames.Inspected p n text) (i : Nat) (vs : List Atom)
    (closed : vs.all isGroundAtom = true) (built : direct n i vs = some ⟨head,goals⟩)
    (premises : ∀ g ∈ goals, Responds image.rows g) : Responds image.rows head :=
  applyAt image i vs closed ((direct_eq ..).symm.trans built) premises

theorem useSource {p n text head goals} (image : Frames.Inspected p n text) (c : Clause) (member : c ∈ Guest.program n)
    (vs : List Atom) (closed : vs.all isGroundAtom = true)
    (built : describeWith (fun j => vs[j]?.getD (.symbol "nil")) n c = some ⟨head,goals⟩)
    (premises : ∀ g ∈ goals, Responds image.rows g) : Responds image.rows head := by
  obtain ⟨i,found⟩ := List.getElem?_of_mem member
  exact useClause image i vs closed (by simpa only [direct,found,Option.bind] using built) premises

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
