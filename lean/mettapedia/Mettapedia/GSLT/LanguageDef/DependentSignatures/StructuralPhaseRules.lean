module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards

/-! # A before/after protocol for fixed guarded Transform rules

Equation rules preserve either phase. A rewrite rule consumes a before
row and produces an after row. Equations and rewrites carry disjoint
guard identifiers, and the original guards see the original payload.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseRules

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open RuleSyntax.Presentation.Schematic (inst)
open RuleSyntax.Machines (unknowns)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm symTerm inst_appTerm inst_symTerm unknowns_appTerm unknowns_symTerm)
open StructuralOpenGuards (schema ready needed table match_iff)
open Relation (ReflTransGen)
abbrev Row := RuleSyntax.Presentation.Schematic.Tm

/-- False is before a rewrite; true is after it. -/
def frame (phase : Bool) (payload : Expr) : Expr := .app (.sym phase.toNat) payload

@[simp] theorem frame_inj {p q : Bool} {x y : Expr} :
    frame p x = frame q y ↔ p = q ∧ x = y := by cases p <;> cases q <;> simp [frame]

def mark (phase : Bool) (t : Row) := appTerm (symTerm phase.toNat) t

private theorem inst_mark (θ : Nat → Expr) (p : Bool) (t : Row) :
    inst θ (mark p t) = frame p (inst θ t) := rfl

private theorem missing (p q : Bool) (l r : Row) : needed (mark p l) (mark q r) = needed l r := by
  have marks (p : Bool) (t : Row) : unknowns (mark p t) = unknowns t := by
    rw [mark,unknowns_appTerm,unknowns_symTerm,List.nil_append]
  unfold needed
  rw [marks,marks]

def guardID (rewrite : Bool) (index : Nat) := Nat.pair rewrite.toNat index

def wrappedCondition (rewrite start : Bool) (c : Condition Nat Row) : Condition Nat Row where
  name := guardID rewrite c.name
  arguments := c.arguments.map (mark start)
  value := c.value

def wrap (rewrite start finish : Bool) (r : Executable.Schema) : Executable.Schema :=
  ⟨mark start r.left,r.conditions.map (wrappedCondition rewrite start),mark finish r.right⟩

private theorem wrap_schema (rewrite start finish : Bool) (i : Nat) (l r : Row) :
    wrap rewrite start finish (schema i l r) = schema (guardID rewrite i) (mark start l) (mark finish r) := by
  let build (fields : List Nat) : Executable.Schema :=
    ⟨mark start l,[{ name := guardID rewrite i, arguments := [mark start l], value := table fields }],mark finish r⟩
  exact congrArg build (missing start finish l r).symm

def dispatch (eqs rules : Executable.Builtins) : Executable.Builtins
  | id,[.app _ x] =>
    match id.unpair.1 with
    | 0 => eqs id.unpair.2 [x]
    | 1 => rules id.unpair.2 [x]
    | _ => []
  | _,_ => []

private theorem dispatch_frame (eqs rules : Executable.Builtins) (rw_ p : Bool) (id : Nat) (x : Expr) :
    dispatch eqs rules (guardID rw_ id) [frame p x] = (if rw_ then rules else eqs) id [x] := by
  cases rw_ <;> simp [dispatch,guardID,frame,Nat.unpair_pair]

/-- No wrapped rule can consume the other phase. Exactly the original
structural guard and construction execute on the selected phase. -/
private theorem local_iff (eqs rules : Executable.Builtins) (rw_ p q incoming : Bool) (id : Nat)
    (l r : Row) (x z : Expr) :
    z ∈ (wrap rw_ p q (schema id l r)).successors (dispatch eqs rules) (frame incoming x) ↔
      incoming = p ∧ ∃ y ∈ (schema id l r).successors (if rw_ then rules else eqs) x, frame q y = z := by
  rw [wrap_schema,match_iff]
  constructor
  · rintro ⟨θ,inRow,answer,out⟩
    obtain ⟨phase,value⟩ := frame_inj.mp (show frame p (inst θ l) = frame incoming x from inRow)
    refine ⟨phase.symm,inst θ r,(match_iff ..).mpr ⟨θ,value,?_,rfl⟩,out⟩
    simpa only [missing,dispatch_frame] using answer
  · rintro ⟨rfl,y,hit,rfl⟩
    obtain ⟨θ,input,answer,made⟩ := (match_iff ..).mp hit
    exact ⟨θ,by rw [inst_mark,input],by simpa only [missing,dispatch_frame] using answer,
      by rw [inst_mark,made]⟩

/-- Compiled dependent inventories have precisely this fixed guard shape. -/
def Guarded (program : List Executable.Schema) : Prop :=
  ∀ r ∈ program, ∃ i l t, r = schema i l t

def program (eqs rules : List Executable.Schema) :=
  eqs.map (wrap false false false) ++ rules.map (wrap true false true) ++ eqs.map (wrap false true true)

private theorem part (eqs rules : Executable.Builtins) (rw_ p q incoming : Bool)
    (rows : List Executable.Schema) (formed : Guarded rows) (x z : Expr) :
    z ∈ Executable.successors (dispatch eqs rules) (rows.map (wrap rw_ p q)) (frame incoming x) ↔
      incoming = p ∧ ∃ y ∈ Executable.successors (if rw_ then rules else eqs) rows x, frame q y = z := by
  simp only [Executable.successors,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨original,member,rfl⟩,hit⟩
    obtain ⟨i,l,r,rfl⟩ := formed original member
    obtain ⟨phase,out,returned,eq⟩ := (local_iff eqs rules rw_ p q incoming i l r x z).mp hit
    exact ⟨phase,out,⟨schema i l r,member,returned⟩,eq⟩
  · rintro ⟨phase,out,⟨original,member,returned⟩,eq⟩
    obtain ⟨i,l,r,rfl⟩ := formed original member
    exact ⟨_,⟨_,member,rfl⟩,(local_iff eqs rules rw_ p q incoming i l r x z).mpr ⟨phase,out,returned,eq⟩⟩

variable (be br : Executable.Builtins) (eqs rules : List Executable.Schema)
abbrev Step (x y : Expr) := y ∈ Executable.successors (dispatch be br) (program eqs rules) x

private theorem combined (p : Bool) (x z : Expr) :
    Step be br eqs rules (frame p x) z ↔
      z ∈ Executable.successors (dispatch be br) (eqs.map (wrap false false false)) (frame p x) ∨
      z ∈ Executable.successors (dispatch be br) (rules.map (wrap true false true)) (frame p x) ∨
      z ∈ Executable.successors (dispatch be br) (eqs.map (wrap false true true)) (frame p x) := by
  simp only [Step,program,Executable.successors,List.flatMap_append,List.mem_append,or_assoc]

variable (eg : Guarded eqs) (pg : Guarded rules)

include eg pg in
theorem before_step (x z : Expr) : Step be br eqs rules (frame false x) z ↔
    (∃ y ∈ Executable.successors be eqs x, frame false y = z) ∨
    ∃ y ∈ Executable.successors br rules x, frame true y = z := by
  rw [combined,part be br _ _ _ _ eqs eg,part be br _ _ _ _ rules pg,part be br _ _ _ _ eqs eg]
  simp

include eg pg in
theorem after_step (x z : Expr) : Step be br eqs rules (frame true x) z ↔
    ∃ y ∈ Executable.successors be eqs x, frame true y = z := by
  rw [combined,part be br _ _ _ _ eqs eg,part be br _ _ _ _ rules pg,part be br _ _ _ _ eqs eg]
  simp

private theorem wrapped_ready {rows : List Executable.Schema} (h : Guarded rows) (a b c : Bool)
    {r : Executable.Schema} (mem : r ∈ rows.map (wrap a b c)) : Executable.Ready r.right [r.left] r.conditions := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,l,t,rfl⟩ := h s hs
  rw [wrap_schema]
  exact ready _ _ _

include eg pg in
theorem real_firing (x y : Expr) : Step be br eqs rules x y ↔
    ∃ r ∈ program eqs rules, RelationStep (dispatch be br).relates r.rule {x} {y} := by
  apply Executable.mem_program_successors
  intro r h
  simp only [program,List.mem_append,or_assoc] at h
  rcases h with pre | cross | post
  · exact wrapped_ready eg _ _ _ pre
  · exact wrapped_ready pg _ _ _ cross
  · exact wrapped_ready eg _ _ _ post

abbrev Edges (hooks : Executable.Builtins) (rows : List Executable.Schema) (x y : Expr) :=
  y ∈ Executable.successors hooks rows x

include eg pg in
/-- A path that crosses the phase boundary has exactly one rewrite, even
when the rewrite leaves its payload unchanged. -/
theorem crossing (x y : Expr) : ReflTransGen (Step be br eqs rules) (frame false x) (frame true y) ↔
    ∃ a b, ReflTransGen (Edges be eqs) x a ∧ Edges br rules a b ∧ ReflTransGen (Edges be eqs) b y := by
  constructor
  · intro path
    have classify {z : Expr} (h : ReflTransGen (Step be br eqs rules) (frame false x) z) :
        (∃ u, frame false u = z ∧ ReflTransGen (Edges be eqs) x u) ∨
        ∃ a b u, frame true u = z ∧ ReflTransGen (Edges be eqs) x a ∧
          Edges br rules a b ∧ ReflTransGen (Edges be eqs) b u := by
      induction h with
      | refl => exact Or.inl ⟨x,rfl,.refl⟩
      | tail _ step ih =>
        rcases ih with ⟨u,rfl,pre⟩ | ⟨a,b,u,rfl,pre,rule,post⟩
        · rcases (before_step be br eqs rules eg pg u _).mp step with ⟨v,eq,atV⟩ | ⟨v,rule,atV⟩
          · exact Or.inl ⟨v,atV,pre.tail eq⟩
          · exact Or.inr ⟨u,v,v,atV,pre,rule,.refl⟩
        · obtain ⟨v,eq,atV⟩ := (after_step be br eqs rules eg pg u _).mp step
          exact Or.inr ⟨a,b,v,atV,pre,rule,post.tail eq⟩
    rcases classify path with ⟨_,bad,_⟩ | ⟨a,b,u,same,pre,rule,post⟩
    · simp only [frame_inj,Bool.false_eq_true,false_and] at bad
    · obtain rfl := (frame_inj.mp same).2
      exact ⟨a,b,pre,rule,post⟩
  · rintro ⟨a,b,pre,rule,post⟩
    have stay (p : Bool) {u v : Expr} (h : ReflTransGen (Edges be eqs) u v) :
        ReflTransGen (Step be br eqs rules) (frame p u) (frame p v) := by
      induction h with
      | refl => exact .refl
      | tail _ edge ih =>
        apply ih.tail
        cases p with
        | false => exact (before_step be br eqs rules eg pg _ _).mpr (.inl ⟨_,edge,rfl⟩)
        | true => exact (after_step be br eqs rules eg pg _ _).mpr ⟨_,edge,rfl⟩
    exact ((stay false pre).tail ((before_step be br eqs rules eg pg _ _).mpr (.inr ⟨_,rule,rfl⟩))).trans
      (stay true post)

theorem no_rewrite_no_cross (eqs : List Executable.Schema) (eg : Guarded eqs) (x y : Expr) :
    ¬ ReflTransGen (Step be br eqs []) (frame false x) (frame true y) := by
  intro h
  obtain ⟨a,b,_,impossible,_⟩ := (crossing be br eqs [] eg (by simp [Guarded]) x y).mp h
  cases impossible

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseRules
