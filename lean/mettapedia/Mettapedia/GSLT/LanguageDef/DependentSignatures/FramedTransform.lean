module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseRules

/-! # Saving a caller around a Transform subprogram

A running child occupies a tagged row containing an immutable saved caller.
Each lifted rule matches and produces the same saved field. The register used
for this purpose is fresh for the entire child schema, including its guards.
Two boundary rules enter and leave the child through ordinary Transform firings.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.FramedTransform

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open RuleSyntax.Presentation.Schematic (Tm inst inst_congr)
open RuleSyntax.Machines (rowRule row_of_singleton unknowns mem_unknowns vars_of_mem_unknowns)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm symTerm inst_appTerm inst_symTerm unknowns_appTerm unknowns_symTerm)
open StructuralOpenGuards (schema needed table)
open StructuralPhaseRules (frame frame_inj)
open Relation (ReflTransGen)

structure Machine where
  rows : List Executable.Schema
  hooks : Executable.Builtins

def Fires (m : Machine) (x y : Expr) := ∃ r ∈ m.rows, RelationStep m.hooks.relates r.rule {x} {y}
def Ready (m : Machine) := ∀ r ∈ m.rows, Executable.Ready r.right [r.left] r.conditions

theorem executable_iff (m : Machine) (ready : Ready m) (x y : Expr) :
    y ∈ Executable.successors m.hooks m.rows x ↔ Fires m x y := Executable.mem_program_successors _ _ ready _ _

def phase (after : Bool) (t : Tm) := appTerm (symTerm after.toNat) t
def box (caller child : Expr) := Expr.app (.sym 2) (.app caller child)
def bracket (caller child : Tm) := appTerm (symTerm 2) (appTerm caller child)
@[simp] theorem box_inj (a x b y : Expr) : box a x = box b y ↔ a=b ∧ x=y := by simp [box]
@[simp] theorem frame_ne_box (p : Bool) (x a y : Expr) : frame p x ≠ box a y := by cases p <;> simp [frame,box]
@[simp] theorem box_ne_frame (p : Bool) (x a y : Expr) : box a y ≠ frame p x := fun eq => frame_ne_box p x a y eq.symm

private def Holds (b : Executable.Builtins) (cs : List (Condition Nat Tm)) (θ : Nat → Expr) :=
  ∀ c ∈ cs, inst θ c.value ∈ b c.name (c.arguments.map (inst θ))

private theorem single_iff (b : Executable.Builtins) (r : Executable.Schema) (x y : Expr) :
    RelationStep b.relates r.rule {x} {y} ↔ ∃ θ, inst θ r.left = x ∧ Holds b r.conditions θ ∧ inst θ r.right = y := by
  constructor
  · rintro ⟨θ,rest,read,_,_,guards,write⟩
    obtain ⟨input,rfl⟩ := row_of_singleton (by simpa [Executable.Schema.rule,rowRule] using read :
      {inst θ r.left} + rest = {x})
    exact ⟨θ,input,guards,by simpa [Executable.Schema.rule,rowRule] using write.symm⟩
  · rintro ⟨θ,l,g,rfl⟩
    exact ⟨θ,0,by simp [Executable.Schema.rule,rowRule,l],by simp [Executable.Schema.rule,rowRule],
      by simp [Executable.Schema.rule,rowRule,RuleSyntax.Presentation.Schematic.equationsOf],g,
      by simp [Executable.Schema.rule,rowRule]⟩

def terms (r : Executable.Schema) := r.left :: r.right :: (r.conditions.flatMap fun c => c.value :: c.arguments)
def used (r : Executable.Schema) : Finset Nat := ((terms r).flatMap unknowns).toFinset
def saved (r : Executable.Schema) := (used r).sup id + 1

private theorem fresh {r : Executable.Schema} {t : Tm} (h : t ∈ terms r) : saved r ∉ t.freeVars := by
  intro contains
  have inSet : saved r ∈ used r := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t,h,mem_unknowns t contains⟩)
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) inSet)

private theorem preserved (r : Executable.Schema) (θ : Nat → Expr) (arg : Expr) (t : Tm) (h : t ∈ terms r) :
    inst (Function.update θ (saved r) arg) t = inst θ t :=
  inst_congr t fun i hi => by
    have ne : i ≠ saved r := fun eq => fresh h (eq ▸ hi)
    exact Function.update_of_ne ne _ _

def liftCondition (c : Condition Nat Tm) : Condition Nat Tm := {c with name := c.name+2}

def carry (r : Executable.Schema) : Executable.Schema :=
  ⟨bracket (.var (saved r)) r.left,r.conditions.map liftCondition,bracket (.var (saved r)) r.right⟩

abbrev Service := List Expr → List Expr

def dispatch (entry exit : Service) (child : Executable.Builtins) : Executable.Builtins
  | 0 => entry
  | 1 => exit
  | i+2 => child i

private theorem condition_iff (ent ret : Service) (child : Executable.Builtins)
    (cs : List (Condition Nat Tm)) (θ : Nat → Expr) :
    Holds (dispatch ent ret child) (cs.map liftCondition) θ ↔ Holds child cs θ := by
  constructor
  · exact fun ok c mem => ok (liftCondition c) (List.mem_map.mpr ⟨c,mem,rfl⟩)
  · rintro ok _ mem
    obtain ⟨c,has,rfl⟩ := List.mem_map.mp mem
    exact ok c has

theorem carry_iff (entry exit : Service) (child : Executable.Builtins) (r : Executable.Schema) (x y : Expr) :
    RelationStep (dispatch entry exit child).relates (carry r).rule {x} {y} ↔
      ∃ caller s t, box caller s = x ∧ RelationStep child.relates r.rule {s} {t} ∧ box caller t = y := by
  rw [single_iff]
  constructor
  · rintro ⟨θ,read,valid,write⟩
    exact ⟨θ (saved r),inst θ r.left,inst θ r.right,read,(single_iff ..).mpr
      ⟨θ,rfl,(condition_iff entry exit child _ θ).mp valid,rfl⟩,write⟩
  · rintro ⟨caller,s,t,rfl,childStep,rfl⟩
    obtain ⟨θ,l,guards,g⟩ := (single_iff ..).mp childStep
    let τ := Function.update θ (saved r) caller
    have keep (term : Tm) (h : term ∈ terms r) := preserved r θ caller term h
    have key : τ (saved r) = caller := Function.update_self ..
    refine ⟨τ,?_,(condition_iff entry exit child _ τ).mpr ?_,?_⟩
    · change box (τ (saved r)) (inst τ r.left) = _
      rw [key,keep _ (.head _),l]
    · intro c member
      have fields (v : Tm) (inC : v ∈ c.value :: c.arguments) : v ∈ terms r :=
        .tail _ (.tail _ (List.mem_flatMap.mpr ⟨c,member,inC⟩))
      have args : c.arguments.map (inst τ) = c.arguments.map (inst θ) :=
        List.map_congr_left fun t has => keep t (fields t (.tail _ has))
      rw [keep c.value (fields _ (.head _)),args]
      exact guards c member
    · change box (τ (saved r)) (inst τ r.right) = _
      rw [key,keep _ (.tail _ (.head _)),g]

/-- A gate can return only the in-scope right-pattern fields absent from
its matched left pattern. The program constructs the output template. -/
structure Gate where
  lhs : Tm
  rhs : Tm
  propose : Expr → Option (Nat → Expr)

def Gate.checked (g : Gate) (x : Expr) := (g.propose x).filter fun θ => decide (inst θ g.lhs = x)
def Gate.output (g : Gate) (x : Expr) := (g.checked x).map fun θ => inst θ g.rhs
def Gate.service (g : Gate) : Service
  | [x] => ((g.checked x).map fun θ => inst θ (table (needed g.lhs g.rhs))).toList
  | _ => []

private theorem determinate (l r : Tm) (θ τ : Nat → Expr) (same : inst θ l = inst τ l)
    (fields : inst θ (table (needed l r)) = inst τ (table (needed l r))) : inst θ r = inst τ r := by
  let pairs := [(l,inst τ l),(table (needed l r),inst τ (table (needed l r)))]
  have first : Executable.Satisfies pairs θ := by
    intro p mem
    rcases List.mem_cons.mp mem with e | tail
    · cases e; exact same
    · obtain rfl := List.mem_singleton.mp tail; exact fields
  have second : Executable.Satisfies pairs τ := by
    intro p mem
    rcases List.mem_cons.mp mem with e | tail
    · cases e; rfl
    · obtain rfl := List.mem_singleton.mp tail; rfl
  exact Executable.inst_eq_of_bound first second (StructuralOpenGuards.ready 0 l r).2

theorem gate_iff (g : Gate) (b : Executable.Builtins) (id : Nat) (uses : b id = g.service) (x y : Expr) :
    RelationStep b.relates (schema id g.lhs g.rhs).rule {x} {y} ↔ g.output x = some y := by
  rw [← Executable.mem_successors_iff _ _ (StructuralOpenGuards.ready ..),StructuralOpenGuards.match_iff,uses]
  constructor
  · rintro ⟨θ,input,fields,output⟩
    obtain ⟨τ,found,answer⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp fields)
    have agree := (Option.filter_eq_some_iff.mp found).2
    have read : inst τ g.lhs = x := of_decide_eq_true agree
    exact Option.map_eq_some_iff.mpr ⟨τ,found,(determinate _ _ θ τ (input.trans read.symm) answer.symm).symm.trans output⟩
  · intro success
    obtain ⟨θ,found,result⟩ := Option.map_eq_some_iff.mp success
    have input : inst θ g.lhs = x := of_decide_eq_true (Option.filter_eq_some_iff.mp found).2
    exact ⟨θ,input,Option.mem_toList.mpr (by simp [found]),result⟩

def wrapped (enter leave : Gate) (child : Machine) : Machine where
  rows := schema 0 enter.lhs enter.rhs :: schema 1 leave.lhs leave.rhs :: child.rows.map carry
  hooks := dispatch enter.service leave.service child.hooks

theorem branches (enter leave : Gate) (child : Machine) (x y : Expr) :
    Fires (wrapped enter leave child) x y ↔ enter.output x = some y ∨ leave.output x = some y ∨
      ∃ caller s t, box caller s = x ∧ Fires child s t ∧ box caller t = y := by
  constructor
  · rintro ⟨r,mem,step⟩
    rcases List.mem_cons.mp mem with rfl | next
    · exact .inl ((gate_iff enter _ 0 rfl _ _).mp step)
    rcases List.mem_cons.mp next with rfl | tail
    · exact .inr (.inl ((gate_iff leave _ 1 rfl _ _).mp step))
    obtain ⟨s,has,rfl⟩ := List.mem_map.mp tail
    obtain ⟨orig,u,v,l,m,r⟩ := (carry_iff _ _ _ _ _ _).mp step
    exact .inr (.inr ⟨orig,u,v,l,⟨s,has,m⟩,r⟩)
  · rintro (start|endF|⟨orig,u,v,l,⟨s,has,m⟩,r⟩)
    · exact ⟨_,.head _,(gate_iff enter _ 0 rfl _ _).mpr start⟩
    · exact ⟨_,.tail _ (.head _),(gate_iff leave _ 1 rfl _ _).mpr endF⟩
    · exact ⟨carry s,.tail _ (.tail _ (List.mem_map.mpr ⟨s,has,rfl⟩)),
        (carry_iff ..).mpr ⟨orig,u,v,l,m,r⟩⟩


def Cross (m : Machine) (x y : Expr) := ReflTransGen (Fires m) (frame false x) (frame true y)

/-- Only the entry rule creates a suspended caller; lifted child firings
preserve that caller. Only the return rule can publish an outer result. -/
theorem crossing (enter leave : Gate) (child : Machine)
    (Call : Expr → Expr → Prop) (Return : Expr → Expr → Expr → Prop)
    (ent : ∀ x z, enter.output x = some z ↔ ∃ s u, frame false s = x ∧ Call s u ∧ box s (frame false u) = z)
    (ret : ∀ x z, leave.output x = some z ↔ ∃ s v y, box s (frame true v) = x ∧ Return s v y ∧ frame true y = z)
    (x y : Expr) :
    Cross (wrapped enter leave child) x y ↔ ∃ u v, Call x u ∧ Cross child u v ∧ Return x v y := by
  let M := wrapped enter leave child
  have launch (s z : Expr) : Fires M (frame false s) z ↔ ∃ u, Call s u ∧ box s (frame false u) = z := by
    simp [M,branches,ent,ret]
  have waiting (s inner z : Expr) : Fires M (box s inner) z ↔
      (∃ v y, frame true v = inner ∧ Return s v y ∧ frame true y = z) ∨
      ∃ w, Fires child inner w ∧ box s w = z := by
    simp [M,branches,ent,ret]
  have stopped (s z : Expr) : ¬ Fires M (frame true s) z := by simp [M,branches,ent,ret]
  constructor
  · intro path
    have classify {z : Expr} (walk : ReflTransGen (Fires M) (frame false x) z) :
        z = frame false x ∨ (∃ u q, Call x u ∧ ReflTransGen (Fires child) (frame false u) q ∧ box x q = z) ∨
        ∃ u v w, Call x u ∧ Cross child u v ∧ Return x v w ∧ frame true w = z := by
      induction walk with
      | refl => exact Or.inl rfl
      | tail _ step ih =>
        rcases ih with rfl | ⟨u,q,proposed,inner,rfl⟩ | ⟨u,v,w,_,_,_,rfl⟩
        · obtain ⟨u,start,rfl⟩ := (launch ..).mp step
          exact Or.inr (Or.inl ⟨u,_,start,.refl,rfl⟩)
        · rcases (waiting ..).mp step with ⟨v,w,rfl,endF,rfl⟩ | ⟨next,small,rfl⟩
          · exact Or.inr (Or.inr ⟨u,v,w,proposed,inner,endF,rfl⟩)
          · exact Or.inr (Or.inl ⟨u,next,proposed,inner.tail small,rfl⟩)
        · exact (stopped _ _ step).elim
    rcases classify path with wrong | ⟨_,_,_,_,wrong⟩ | ⟨u,v,w,start,inner,finish,atEnd⟩
    · simp at wrong
    · exact (box_ne_frame _ _ _ _ wrong).elim
    · exact ⟨u,v,start,inner,(frame_inj.mp atEnd).2 ▸ finish⟩
  · rintro ⟨u,v,start,inner,finish⟩
    have along : ReflTransGen (Fires M) (box x (frame false u)) (box x (frame true v)) :=
      ReflTransGen.lift (box x) (fun a b step => (waiting ..).mpr (Or.inr ⟨b,step,rfl⟩)) _ _ inner
    exact ((ReflTransGen.single ((launch ..).mpr ⟨u,start,rfl⟩)).trans along).tail
      ((waiting ..).mpr (Or.inl ⟨v,y,rfl,finish,rfl⟩))


private theorem bracket_vars (i k : Nat) (r : Tm) :
    i ∈ (bracket (.var k) r).freeVars ↔ i = k ∨ i ∈ r.freeVars := by
  have t : i ∈ (bracket (.var k) r).freeVars ↔ i ∈ unknowns (bracket (.var k) r) :=
    ⟨mem_unknowns _,vars_of_mem_unknowns _⟩
  rw [t]
  simp only [bracket,unknowns_appTerm,unknowns_symTerm,List.nil_append,unknowns,List.singleton_append,List.mem_cons]
  exact or_congr_right ⟨vars_of_mem_unknowns _,mem_unknowns _⟩

private def Covers (xs ys : List Tm) := ∀ t ∈ xs, ∀ i ∈ t.freeVars, ∃ u ∈ ys, i ∈ u.freeVars

private theorem extend {xs ys : List Tm} (h : Covers xs ys) (zs : List Tm) : Covers (xs++zs) (ys++zs) := by
  intro t mem i iv
  rcases List.mem_append.mp mem with before | later
  · obtain ⟨u,m,ok⟩ := h t before i iv
    exact ⟨u,List.mem_append_left _ m,ok⟩
  · exact ⟨t,List.mem_append_right _ later,iv⟩

private theorem moded (cs : List (Condition Nat Tm)) {xs ys : List Tm} (cov : Covers xs ys)
    (before : RuleWithCondition.WellModedAfter xs cs) :
    RuleWithCondition.WellModedAfter ys (cs.map liftCondition) := by
  induction cs generalizing xs ys with
  | nil => trivial
  | cons c ds ih =>
    constructor
    · intro t member i iv
      obtain ⟨u,mem,uv⟩ := before.1 t member i iv
      exact cov u mem i uv
    · exact ih (extend cov [c.value]) before.2

theorem carry_ready (r : Executable.Schema) (ready : Executable.Ready r.right [r.left] r.conditions) :
    Executable.Ready (carry r).right [(carry r).left] (carry r).conditions := by
  have cover : Covers [r.left] [(carry r).left] := by
    rintro t mem i iv
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,.head _,(bracket_vars ..).mpr (Or.inr iv)⟩
  refine ⟨moded r.conditions cover ready.1,?_⟩
  intro i used
  rcases (bracket_vars ..).mp used with rfl | rhs
  · exact ⟨_,.head _,(bracket_vars ..).mpr (Or.inl rfl)⟩
  · obtain ⟨t,mem,has⟩ := ready.2 i rhs
    have equal : ((carry r).conditions.map Condition.value) = r.conditions.map Condition.value := by
      simp [carry,List.map_map,liftCondition,Function.comp_def]
    rw [equal]
    exact extend cover _ t mem i has

theorem wrapped_ready (enter leave : Gate) (child : Machine) (ready : Ready child) :
    Ready (wrapped enter leave child) := by
  intro r member
  rcases List.mem_cons.mp member with rfl | rest
  · exact StructuralOpenGuards.ready _ _ _
  rcases List.mem_cons.mp rest with rfl | tail
  · exact StructuralOpenGuards.ready _ _ _
  obtain ⟨base,used,rfl⟩ := List.mem_map.mp tail
  exact carry_ready base (ready base used)


theorem gate_output (g : Gate) (x y : Expr) : g.output x = some y ↔
    ∃ θ, g.propose x = some θ ∧ inst θ g.lhs = x ∧ inst θ g.rhs = y := by
  constructor
  · intro ok
    obtain ⟨θ,found,made⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨offered,matched⟩ := Option.filter_eq_some_iff.mp found
    exact ⟨θ,offered,of_decide_eq_true matched,made⟩
  · rintro ⟨θ,offered,matched,made⟩
    exact Option.map_eq_some_iff.mpr ⟨θ,Option.filter_eq_some_iff.mpr ⟨offered,decide_eq_true matched⟩,made⟩

def unframe (i : Nat) : Expr → Option Expr
  | .app (.sym j) x => if j = i then some x else none
  | _ => none

theorem unframe_iff (i : Nat) (x y : Expr) : unframe i x = some y ↔ .app (.sym i) y = x := by
  cases x with
  | sym | name | code => simp [unframe]
  | app a b => cases a <;> simp [unframe,eq_comm]

def unbox : Expr → Option (Expr × Expr)
  | .app (.sym 2) (.app s c) => some (s,c)
  | _ => none

theorem unbox_iff (x s c : Expr) : unbox x = some (s,c) ↔ box s c = x := by
  cases x with
  | sym | name | code => simp [box,unbox]
  | app f b =>
    cases f with
    | sym tag =>
      by_cases two : tag = 2
      · subst tag; cases b <;> simp [unbox,box,eq_comm]
      · cases b <;> simp [unbox,box,two,Ne.symm two]
    | name | code | app => simp [unbox,box]

/-- The entry template saves the complete caller and starts the child at
the projected input. The service only needs to return that input. -/
def entry (project : Expr → Option Expr) : Gate where
  lhs := phase false (.var 0)
  rhs := bracket (.var 0) (phase false (.var 1))
  propose row := do
    let caller ← unframe 0 row
    let subject ← project caller
    return fun i => if i = 0 then caller else subject

theorem enter_iff (project : Expr → Option Expr) (x z : Expr) :
    (entry project).output x = some z ↔
      ∃ s u, frame false s = x ∧ project s = some u ∧ box s (frame false u) = z := by
  rw [gate_output]
  constructor
  · rintro ⟨θ,offer,_,made⟩
    obtain ⟨s,read,rest⟩ := Option.bind_eq_some_iff.mp offer
    obtain ⟨u,proj,assignment⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj assignment
    exact ⟨s,u,(unframe_iff ..).mp read,proj,made⟩
  · rintro ⟨s,u,rfl,proj,rfl⟩
    refine ⟨fun i => if i = 0 then s else u,?_,rfl,rfl⟩
    simp [entry,unframe,frame,proj]

end Mettapedia.GSLT.LanguageDef.DependentSignatures.FramedTransform
