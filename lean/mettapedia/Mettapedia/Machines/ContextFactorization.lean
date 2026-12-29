module

public import Mettapedia.Machines.ContextVisibility
public import Mettapedia.Machines.PositiveWitnesses

/-!
# Factoring a scoped context for reuse

The ordered part contains bindings and any occurrence that mentions
a name. Its projection controls numbering and reachability. Only the
remaining facts can be looked up through set observations. The set
retains the whole fact, even where two facts have the same judgment
and the same lists of names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ContextFactorization

open ContextVisibility
open ScopedFactReads (Query read summarize)
open ReadOnlyQuery (Program run)

variable {J F A : Type*} {r : Request J} {f : Fact J} {n : Nat}
    {fs gs : List (Fact J)}

def plain (f : Fact J) : Bool := f.judgment.isSome && f.names.isEmpty

def named (tags : F → Fact J) (xs : List F) := xs.filter fun x => !(plain (tags x))

theorem bare (ok : plain f) : f.names = [] := by
  simpa only [List.isEmpty_iff] using (Bool.and_eq_true_iff.mp ok).2

theorem kept {i : Nat} (present : f ∈ fs) (usesName : i ∈ f.names) :
    f ∈ named id fs := by
  refine List.mem_filter.mpr ⟨present,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  rw [bare (f := f) h] at usesName
  cases usesName

theorem names_iff (same : named id fs = named id gs) :
    Reaches r fs n ↔ Reaches r gs n := by
  have move {xs ys : List (Fact J)} (alike : named id xs = named id ys)
      (proof : Reaches r xs n) : Reaches r ys n := by
    induction proof with
    | start active => exact .start active
    | fact mem chosen _ source ih =>
      have hit := kept mem source
      rw [alike] at hit
      exact .fact (List.mem_filter.mp hit).1 chosen ih source
  exact ⟨move same,move same.symm⟩

theorem reached_eq (same : named id fs = named id gs) :
    reached r fs = reached r gs := by
  ext n
  exact reached_iff.trans ((names_iff same).trans reached_iff.symm)

theorem enabled_iff (same : named id fs = named id gs) :
    Enabled r fs f ↔ Enabled r gs f := by
  simp only [Enabled,names_iff (r := r) same]

theorem plain_rename (keys : Finset Nat) (f : Fact J) :
    plain (rename keys f) = plain f := by
  simp [plain,rename,Fact.names]

theorem named_tags (tags : F → Fact J) (xs : List F) :
    named id (xs.map tags) = (named tags xs).map tags := by
  simp [named,List.filter_map,Function.comp_def]

theorem project_named (r : Request J) (fs : List (Fact J)) :
    named id (project r fs) = project r (named id fs) := by
  classical
  have same : named id fs = named id (named id fs) := by
    simp [named,List.filter_filter]
  have ok : Enabled r fs = Enabled r (named id fs) :=
    funext fun _ => propext (enabled_iff same)
  unfold project
  rw [← reached_eq (r := r) same,← ok]
  simp only [named,List.filter_map,id_eq,List.filter_filter]
  simp [plain_rename,Bool.and_comm]

theorem unchanged (same : named id fs = named id gs) :
    named id (project r fs) = named id (project r gs) := by
  rw [project_named,project_named,same]

theorem selected_plain (ok : plain f) :
    Enabled r fs f ↔ Selected r f := by
  refine ⟨And.left,fun visible => ⟨visible,?_⟩⟩
  intro _ i input
  have impossible : i ∈ f.names := List.mem_append_left _ input
  rw [bare ok] at impossible
  contradiction

theorem unmoved (ok : plain f) (keys : Finset Nat) : rename keys f = f := by
  apply rename_iff.mpr
  rw [bare ok]
  simp

/-- Deleting all nameless facts preserves the name mechanism, even
if the newly reached names are needed on another branch. -/
theorem remove_plain (r : Request J) (fs : List (Fact J)) :
    reached r fs = reached r (named id fs) := by
  exact reached_eq (by simp [named,List.filter_filter])

variable [DecidableEq F]

def facts (tags : F → Fact J) (xs : List F) :=
  (xs.filter fun x => plain (tags x)).toFinset

theorem extend (tags : F → Fact J) (xs ys : List F) :
    named tags (xs ++ ys) = named tags xs ++ named tags ys ∧
    facts tags (xs ++ ys) = facts tags xs ∪ facts tags ys := by
  simp [named,facts]

variable (tags : F → Fact J) {xs ys : List F}

omit [DecidableEq F] in
theorem visibility (same : named tags xs = named tags ys) :
    named id (project r (xs.map tags)) = named id (project r (ys.map tags)) := by
  apply unchanged
  rw [named_tags,named_tags,same]

/-- At fixed authority the program can inspect the ordered part and
its projected names in any way. The other observations are queried
under the lexical additions supplied at each request. -/
noncomputable def execute (r : Request J)
    (plan : List F → List (Fact J) → Program (Query F) (Finset F) A) (xs : List F) :=
  run (read (facts tags xs)) (plan (named tags xs) (named id (project r (xs.map tags))))

theorem replay_iff (same : named tags xs = named tags ys) (r : Request J)
    (plan : List F → List (Fact J) → Program (Query F) (Finset F) A) :
    (summarize (execute tags r plan xs).reads).accept (facts tags ys) = true ↔
      execute tags r plan ys = execute tags r plan xs := by
  unfold execute
  rw [← same,← visibility tags same]
  exact ScopedFactReads.run_iff _


variable {D : Type*}

/-- A new fact can introduce a kind of assumption the old world
never contained. A summary compiled for the earlier domain can be
used on the new facts only if its domain still covers them. -/
def mask (classOf : F → D) (enabled : D → Bool) (slot : F → Bool)
    (p : ScopedFactReads.Frame F) : ScopedFactReads.Frame F :=
  ⟨p.used,fun f => enabled (classOf f) && slot f⟩

omit [DecidableEq F] in
theorem mask_safe (classOf : F → D) (enabled : D → Bool) (slot : F → Bool)
    {p : ScopedFactReads.Frame F} {world : Finset F}
    (known : ∀ f ∈ world, enabled (classOf f))
    (contains : ∀ f, enabled (classOf f) → p.asked f → slot f)
    (ok : (mask classOf enabled slot p).valid world) : p.valid world := by
  refine ⟨ok.1,fun f mem hit => ok.2 f mem ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨known _ mem,contains _ (known _ mem) hit⟩

omit [DecidableEq F] in
theorem same_generation (classOf : F → D) (enabled current : D → Bool)
    {world : Finset F} (listed : ∀ f ∈ world, current (classOf f))
    (same : ∀ i, current i → enabled i) :
    ∀ f ∈ world, enabled (classOf f) := fun f m => same _ (listed f m)

theorem masked_replay (same : named tags xs = named tags ys) (r : Request J)
    (plan : List F → List (Fact J) → Program (Query F) (Finset F) A)
    (classOf : F → D) (enabled : D → Bool) (slot : F → Bool)
    (known : ∀ f ∈ facts tags ys, enabled (classOf f))
    (contains : ∀ f, enabled (classOf f) → (summarize (execute tags r plan xs).reads).asked f → slot f)
    (ok : (mask classOf enabled slot (summarize (execute tags r plan xs).reads)).accept
      (facts tags ys) = true) :
    execute tags r plan ys = execute tags r plan xs :=
  (replay_iff tags same r plan).mp (ScopedFactReads.accepts.mpr
    (mask_safe _ _ _ known contains (ScopedFactReads.accepts.mp ok)))

end Mettapedia.Machines.ContextFactorization
