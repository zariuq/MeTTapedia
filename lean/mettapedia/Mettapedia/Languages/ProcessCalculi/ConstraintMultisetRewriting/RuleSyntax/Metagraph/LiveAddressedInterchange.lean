module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TracedFiringPolicy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedFiringDiamond

/-! # A guarded diamond at live, addressed commit boundaries
Each proposal has its own policy and writer. The other edit must preserve
the reads actually used by its strategy and writer as well as the rule's
guarded selection. Commuting the data edits by themselves is insufficient. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Publication RulePositions RuleDomains RuleDomains.Interchange StrategyReads
variable {Obj O C D : Type} [DecidableEq O] {H : Obj → Obj → Type} {a : Obj} {ds : Rules Obj}
  {X : Interface.Frames (@Values Obj) H}

structure Choice (X : Interface.Frames (@Values Obj) H) (ds : Rules Obj) (O : Type) [DecidableEq O] (a : Obj) (C : Type) where
  plan : Prepared X ds O a
  site : Address O
  policy : TracedFiringPolicy.Strategy O C
  writer : Write O → Q O Bool

def grant (s : Store O) (f : Choice X ds O a C) (w : Write O) := (run (store s) (f.writer w)).answer

def checks (writer : Write O → Q O Bool) : List (Write O) → Q O Bool
  | [] => .pure true
  | w::ws => Mettapedia.Machines.ReadOnlyQuery.bind (writer w) fun ok => if ok then checks writer ws else .pure false

theorem checks_exact (s : Store O) (writer : Write O → Q O Bool) (ws : List (Write O)) :
    (run (store s) (checks writer ws)).answer = ws.all (fun w => (run (store s) (writer w)).answer) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : (run (store s) (writer w)).answer <;> simp [checks,run_bind,h,run,ih]

def policyAt (s : Store O) (f : Choice X ds O a C) := TracedFiringPolicy.placement f.policy s
def delta (s : Store O) (f : Choice X ds O a C) := contribution X (policyAt s f) s f.plan.event

def reads (s : Store O) (f : Choice X ds O a C) :=
  (TracedFiringPolicy.decision f.policy s f.site).reads ++ (run (store s) (checks f.writer f.plan.edits)).reads

structure Commit (s : Store O) (k : EquationStore Tree) (f : Choice X ds O a C) (t : Store O) : Prop where
  selected : Slot.site f.site ∈ f.plan.event.selection.taken ++ f.plan.event.selection.read
  demanded : (TracedFiringPolicy.decision f.policy s f.site).answer.2.isSome
  ready : Ready X (policyAt s f) k s f.plan
  writes : Batch (grant s f) s f.plan.edits t

theorem Commit.fires {s t : Store O} {k} {f : Choice X ds O a C} (h : Commit s k f t) :
    Fires (E:=Extensions.identity.{0,0,0,0} X) (.parts (policyAt s f) ds) X
      (state a k s) (state a (k++delta s f) t) (grant s f) :=
  fires_of_ready X _ _ _ _ _ _ h.ready h.writes

private theorem batch_grants {s t : Store O} {can ws} (batch : Batch can s ws t) :
    ∀ w ∈ ws, can w = true := by
  induction batch with
  | nil => simp
  | cons ok _ _ ih =>
    intro w m; rcases List.mem_cons.mp m with rfl | member
    · exact ok
    · exact ih _ member

private theorem reauthorize {s t : Store O} {can ws} (batch : Batch can s ws t) {next : Write O → Bool}
    (grants : ∀ w ∈ ws, next w = true) : Batch next s ws t := by
  induction batch with
  | nil => exact .nil
  | cons ok one _ ih => exact .cons (grants _ List.mem_cons_self) one (ih (fun w h => grants w (List.mem_cons_of_mem _ h)))

theorem batch_permissions {s t : Store O} (can : Write O → Bool) (ws : List (Write O)) :
    Batch can s ws t ↔ ws.all can = true ∧ Batch (fun _ => true) s ws t := by
  constructor
  · intro b; exact ⟨List.all_eq_true.mpr (batch_grants b),reauthorize b (by simp)⟩
  · rintro ⟨all_,b⟩; exact reauthorize b (List.all_eq_true.mp all_)

theorem observations_stable {s t : Store O} {can ws} (batch : Batch can s ws t)
    (f : Choice X ds O a C) (valid : validate t (reads s f) ws = true) :
    TracedFiringPolicy.decision f.policy t f.site = TracedFiringPolicy.decision f.policy s f.site ∧
    run (store t) (checks f.writer f.plan.edits) = run (store s) (checks f.writer f.plan.edits) := by
  have origin : Agrees (store s) (reads s f) := (agrees_append ..).mpr ⟨run_agrees _ _,run_agrees _ _⟩
  have both := (agrees_append ..).mp ((validate_iff batch _ origin).mp valid)
  exact ⟨run_eq_of_agrees _ _ _ both.1,run_eq_of_agrees _ _ _ both.2⟩

theorem reads_stable {s t : Store O} {can ws} (batch : Batch can s ws t)
    (f : Choice X ds O a C) (valid : validate t (reads s f) ws = true) : reads t f = reads s f := by
  obtain ⟨g,w⟩ := observations_stable batch f valid
  simp only [reads,g,w]

/-- The permission to write is the one at entry to the residual firing.
The firing's own authority preflight is atomic, as in the original stage. -/
theorem witnesses_stable {s t : Store O} {can ws} (batch : Batch can s ws t)
    (f : Choice X ds O a C) (noConflict : validate t (reads s f) ws = true) :
    TracedFiringPolicy.decision f.policy t f.site = TracedFiringPolicy.decision f.policy s f.site ∧
    policyAt t f = policyAt s f ∧ f.plan.edits.all (grant t f) = f.plan.edits.all (grant s f) := by
  obtain ⟨stable,writer⟩ := observations_stable batch f noConflict
  have cfg := congrArg (fun o => o.answer.1) stable
  change (TracedFiringPolicy.decision f.policy t f.site).answer.1 =
    (TracedFiringPolicy.decision f.policy s f.site).answer.1 at cfg
  simp only [TracedFiringPolicy.decision_exact] at cfg
  have wr := congrArg (·.answer) writer
  simp only [checks_exact] at wr
  exact ⟨stable,congrArg (TracedFiringPolicy.mode f.policy) cfg,wr⟩

theorem diamond {s l r : Store O} {k : EquationStore Tree} (u : Choice X ds O a C) (v : Choice X ds O a D)
    (left : Commit s k u l) (right : Commit s k v r)
    (apart : ∀ e ∈ u.plan.edits, ∀ g ∈ v.plan.edits, separated e.address g.address = true)
    (keepV : validate l (reads s v) u.plan.edits = true) (keepU : validate r (reads s u) v.plan.edits = true)
    {ut vt : Set (Slot O)} (uv : Retains X (policyAt s v) k (delta s u) s l v.plan ut)
    (vu : Retains X (policyAt s u) k (delta s v) s r u.plan vt)
    (joint : X.Solvable (a:=a) ((k++delta s u)++delta s v)) :
    ∃ t, Commit l (k++delta s u) v t ∧ Commit r (k++delta s v) u t ∧
      delta l v = delta s v ∧ delta r u = delta s u ∧
      ((k++delta s u)++delta l v).Perm ((k++delta s v)++delta r u) := by
  obtain ⟨sv,mv,gv⟩ := witnesses_stable left.writes v keepV
  obtain ⟨su,mu,gu⟩ := witnesses_stable right.writes u keepU
  have symmetric_ : ((k++delta s u)++delta s v).Perm ((k++delta s v)++delta s u) := by
    simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
  have joint' : X.Solvable (a:=a) ((k++delta s v)++delta s u) := by
    obtain ⟨b,sub,model⟩ := joint
    exact ⟨b,sub,fun e mem => model e (symmetric_.mem_iff.mpr mem)⟩
  obtain ⟨rv,dv⟩ := residual X right.ready uv joint
  obtain ⟨ru,du⟩ := residual X left.ready vu joint'
  obtain ⟨t,vl,ur⟩ := batch_diamond (can:=fun _ => true) apart
    (reauthorize left.writes (by simp)) (reauthorize right.writes (by simp))
  have permsV := List.all_eq_true.mp (gv.trans (List.all_eq_true.mpr (batch_grants right.writes)))
  have permsU := List.all_eq_true.mp (gu.trans (List.all_eq_true.mpr (batch_grants left.writes)))
  have dv' : delta l v = delta s v := by simpa only [delta,mv] using dv
  have du' : delta r u = delta s u := by simpa only [delta,mu] using du
  exact ⟨t,⟨right.selected,sv ▸ right.demanded,mv ▸ rv,reauthorize vl permsV⟩,
    ⟨left.selected,su ▸ left.demanded,mu ▸ ru,reauthorize ur permsU⟩,
    dv',du',by rwa [dv',du']⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed

