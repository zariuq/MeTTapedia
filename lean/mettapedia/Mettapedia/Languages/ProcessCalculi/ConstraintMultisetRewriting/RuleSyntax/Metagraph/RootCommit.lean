module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootedValues
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core

/-! # Root-only firing over addressed atoms
The solver, opening and dialect observation are unchanged. The resource
check is computed on occurrence IDs in the current space, not on addresses
of equal terms. The batch below is pure and makes no intermediate state
public. It describes one atomic publication, not rollback of arbitrary I/O.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootCommit
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface (Frames)
variable {O : Type*} [DecidableEq O]

def validate (s : Finset O) (f : Selection O) : Bool :=
  f.taken.all (· ∈ s) && f.read.all (fun o => decide (o ∈ s ∧ o ∉ f.taken)) &&
    f.made.all (· ∉ s)

theorem validate_iff (s : Finset O) (f : Selection O) :
    validate s f = true ↔ Enabled (fun _ : O => ()) s (f.commit (T := Unit)) := by
  simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨tk,rd⟩,mk⟩
    exact ⟨fun _ h => tk _ (List.mem_toFinset.mp h), fun _ h => (rd _ (List.mem_toFinset.mp h)).1,
      Finset.disjoint_left.mpr (fun x hx hy => (rd x (List.mem_toFinset.mp hy)).2 (List.mem_toFinset.mp hx)),
      Finset.disjoint_left.mpr (fun x hx => mk x (List.mem_toFinset.mp hx)), by intro x hx; cases hx⟩
  · intro h
    exact ⟨⟨fun _ m => h.taken_subset (List.mem_toFinset.mpr m),
      fun x m => ⟨h.kept_subset (List.mem_toFinset.mpr m),
        fun t => Finset.disjoint_left.mp h.apart (List.mem_toFinset.mpr t) (List.mem_toFinset.mpr m)⟩⟩,
      fun x m => Finset.disjoint_left.mp h.fresh (List.mem_toFinset.mpr m)⟩

private theorem removed (s : Finset O) (xs : List O) :
    xs.foldl Finset.erase s = s \ xs.toFinset := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.toFinset_cons]; ext; simp; tauto

private theorem added (s : Finset O) (xs : List O) :
    xs.foldl (fun w o => insert o w) s = s ∪ xs.toFinset := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.toFinset_cons]; ext; simp

/-- Preflight the complete removal/addition authority on one world. Failed
preflight returns no candidate, including on the last requested write. -/
def batch? (s : Finset O) (f : Selection O) (canTake canMake : O → Bool) : Option (Finset O) :=
  if validate s f && f.taken.all canTake && f.made.all canMake then
    some (f.made.foldl (fun w o => insert o w) (f.taken.foldl Finset.erase s))
  else none

theorem batch_exact (s : Finset O) (f : Selection O) (canTake canMake : O → Bool) (out : Finset O) :
    batch? s f canTake canMake = some out ↔ Enabled (fun _ : O => ()) s (f.commit (T := Unit)) ∧
      (∀ o ∈ f.taken, canTake o = true) ∧ (∀ o ∈ f.made, canMake o = true) ∧
      out = fire s (f.commit (T := Unit)) := by
  rw [← validate_iff]
  unfold batch?
  split <;> rename_i test
  · simp only [Bool.and_eq_true,List.all_eq_true] at test
    rw [added,removed]
    exact ⟨fun eq => ⟨test.1.1,test.1.2,test.2,(Option.some.inj eq).symm⟩,
      fun h => congrArg some h.2.2.2.symm⟩
  · simp only [Bool.and_eq_true,List.all_eq_true] at test
    constructor
    · intro eq; cases eq
    · intro h
      exact (test ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩).elim

variable {Obj : Type*} {Tm : Obj → Type*} {Hom : Obj → Obj → Type*}
  {N M : Type*} {E : Extensions Hom} {P : Program Tm}

structure Space (Tm : Obj → Type*) (O N : Type*) where
  frame : Obj
  knowledge : EquationStore (Tm frame)
  roots : Roots O N
  parts : N → List N
  value : N → Tm frame

def project (s : Space Tm O N) : State Tm O :=
  ⟨s.frame,s.knowledge,s.roots.live,fun o => s.value (s.roots.target o)⟩

/-- A flat presentation always exists, independently of any choice of
decomposition for the atoms. Root adequacy is also valid for non-flat ones. -/
def flat (s : State Tm O) : Space Tm O O :=
  ⟨s.frame,s.knowledge,⟨s.present,id⟩,fun _ => [],s.label⟩

omit [DecidableEq O] in
theorem flat_project (s : State Tm O) : project (flat s) = s := by cases s; rfl

/-- Replace only roots named by the output ports. Unchanged occurrences
retain their handles (or their transported handles across a frame extension). -/
def overlay {V : Type*} (base : O → V) : List O → List V → O → V
  | o :: os, v :: vs => Function.update (overlay base os vs) o v
  | _,_ => base

private theorem decode_overlay {V : Type*} {a : Obj} (dec : V → Tm a) (base : O → V)
    (os : List O) (ids : List V) (q : O) :
    dec (overlay base os ids q) = relabel (Tm := Tm) (dec ∘ base) os (ids.map dec) q := by
  induction os generalizing ids with
  | nil => rfl
  | cons o os ih =>
    cases ids with
    | nil => rfl
    | cons i ids =>
      by_cases eq : q = o <;> simp [overlay,relabel,eq,Function.update_of_ne,ih]

/-- A producer supplies handles in the new frame. Only their decoded values
are prescribed; pointer order, maximal sharing and a particular store engine
are not assumptions of the semantics. -/
structure Output (X : Frames Tm Hom) (s : Space Tm O N) (f : Firing O E P s.frame) (M : Type*) where
  decode : M → Tm (E.target f.ext)
  parts : M → List M
  carry : N → M
  ids : List M
  oldValues : ∀ i, decode (carry i) = X.act (E.weaken f.ext) (s.value i)
  newValues : ids.map decode = (f.opened X).produce

def issue (X : Frames Tm Hom) (s : Space Tm O N) (f : Firing O E P s.frame)
    (out : Output X s f M) (live : Finset O) : Space Tm O M :=
  ⟨E.target f.ext, f.information X (project s),
    ⟨live, overlay (out.carry ∘ s.roots.target) f.selection.made out.ids⟩,out.parts,out.decode⟩

theorem issue_exact (X : Frames Tm Hom) (s : Space Tm O N) (f : Firing O E P s.frame)
    (out : Output X s f M) :
    project (issue X s f out (fire s.roots.live (f.selection.commit (T := Unit)))) = f.result X (project s) := by
  have lab (o : O) := decode_overlay (Tm := Tm) out.decode (out.carry ∘ s.roots.target) f.selection.made out.ids o
  have base : out.decode ∘ (out.carry ∘ s.roots.target) = f.row X (project s) := funext fun o => out.oldValues _
  rw [base, out.newValues] at lab
  exact congrArg (fun label => State.mk (E.target f.ext) (f.information X (project s))
    (fire s.roots.live (f.selection.commit (T := Unit))) label) (funext lab)

/-- Re-evaluate the logical side conditions at commit. A receipt that only
revalidates takes cannot justify this equivalence. -/
def Allowed (X : Frames Tm Hom) (s : Space Tm O N) (f : Firing O E P s.frame) : Prop :=
  f.Shapes X (project s) ∧ X.Solvable (f.information X (project s)) ∧
    X.Entails (f.information X (project s)) (fun _ σ => f.Holds X (project s) σ)

theorem root_adequacy (X : Frames Tm Hom) (s : Space Tm O N) (f : Firing O E P s.frame)
    (out : Output X s f M) (target : State Tm O) :
    (∃ live, batch? s.roots.live f.selection (fun _ => true) (fun _ => true) = some live ∧
      Allowed X s f ∧ project (issue X s f out live) = target) ↔
      (step X O E P).Admits (s := project s) f ∧ f.result X (project s) = target := by
  constructor
  · rintro ⟨live,ok,⟨shape,sol,guards⟩,value⟩
    obtain ⟨enabled,_,_,rfl⟩ := (batch_exact ..).mp ok
    exact ⟨⟨shape,enabled,sol,guards⟩,(issue_exact X s f out).symm.trans value⟩
  · rintro ⟨⟨shape,enabled,sol,guards⟩,rfl⟩
    exact ⟨_,(batch_exact ..).mpr ⟨enabled,by simp,by simp,rfl⟩,⟨shape,sol,guards⟩,issue_exact ..⟩

def flatOutput (X : Frames Tm Hom) (s : Space Tm O N) (f : Firing O E P s.frame) :
    Output X s f (Tm (E.target f.ext)) :=
  ⟨id,fun _ => [],fun i => X.act (E.weaken f.ext) (s.value i),(f.opened X).produce,
    fun _ => rfl,by simp⟩

theorem stale_read_refused :
    let f : Selection Nat := ⟨[1],[2],[3]⟩
    batch? {1,2} f (fun _ => true) (fun _ => true) = some {3,2} ∧
    batch? {1} f (fun _ => true) (fun _ => true) = none := by decide

theorem late_denial_preserves_source :
    let s : Finset Nat := {1,2}
    let f : Selection Nat := ⟨[1,2],[],[3]⟩
    (batch? s f (· != 2) (fun _ => true)).getD s = s ∧
    (batch? s f (fun _ => true) (fun _ => false)).getD s = s := by decide

/-- Restoring equal atoms by appending them is not atomic for a reader
that observes order. In this example even a first-match observer notices. -/
theorem compensation_is_not_ordered_refusal :
    let initial := [1,2,1]
    let restored := initial.erase 1 ++ [1]
    restored.Perm initial ∧ restored.head? ≠ initial.head? := by decide

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootCommit
