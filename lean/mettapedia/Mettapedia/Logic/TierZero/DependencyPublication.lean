module

public import Mettapedia.Logic.TierZero.ResumableControl

/-! A suspended Transform plan observes a finite set of named spaces. Its local
occurrences carry a port in that set, so a private write cannot escape it.
Intervening writers may change other spaces. Capture, validation and publication
below describe an atomic abstract transition over unbounded versions. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.TransactionalControl.Resumable.DependencyPublication
open TransactionalControl

universe u v w
variable {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] {A : Type w}

structure Token where
  identity : Nat
  revision : Nat
  dependencies : Nat
  deriving DecidableEq, Repr

structure Cell (J : Type v) where
  token : Token
  rows : Store J
  deriving DecidableEq

abbrev World (I : Type u) (J : Type v) := I → Cell J

inductive Change (J : Type v) where
  | write (rows : Store J)
  | refreshDependencies (rows : Store J)
  | replace (rows : Store J)

def updateCell (s : Cell J) : Option (Change J) → Cell J
  | none => s
  | some (.write rows) => ⟨{s.token with revision := s.token.revision + 1}, rows⟩
  | some (.refreshDependencies rows) =>
    ⟨{s.token with dependencies := s.token.dependencies + 1}, rows⟩
  | some (.replace rows) => ⟨⟨s.token.identity + 1, 0, 0⟩, rows⟩

/-- A batch may write several spaces at one cut. Replacement creates a fresh
identity. A dependency refresh advances the effective view of its consumer. -/
def Batch (base live : World I J) : Prop :=
  ∃ changes : I → Option (Change J), live = fun i => updateCell (base i) (changes i)

private def Earlier (a b : Token) : Prop :=
  a.identity < b.identity ∨ a.identity = b.identity ∧
    (a.revision < b.revision ∨ a.revision = b.revision ∧ a.dependencies < b.dependencies)

omit [DecidableEq J] in
private theorem update_progress (c : Cell J) (e : Option (Change J)) :
    c = updateCell c e ∨ Earlier c.token (updateCell c e).token := by
  cases e with
  | none => exact .inl rfl
  | some e => right; cases e <;> simp [Earlier,updateCell]

omit [DecidableEq I] [DecidableEq J] in
theorem unchanged_of_history {base live : World I J}
    (h : Relation.ReflTransGen Batch base live) (i : I) (same : (base i).token = (live i).token) :
    base i = live i := by
  suffices q : base i = live i ∨ Earlier (base i).token (live i).token by
    rcases q with eq | lt
    · exact eq
    · simp [Earlier,same] at lt
  clear same
  induction h with
  | refl => exact .inl rfl
  | @tail before after _ change ih =>
    obtain ⟨updates,rfl⟩ := change
    rcases ih with eq | lt
    · rw [eq]; exact update_progress _ _
    · rcases update_progress (before i) (updates i) with eq | lt'
      · right
        change Earlier (base i).token (updateCell (before i) (updates i)).token
        rw [← eq]
        exact lt
      · right
        simp only [Earlier] at lt lt' ⊢
        omega

abbrev Row (ports : Finset I) (J : Type v) := {i // i ∈ ports} × J

def project (ports : Finset I) (world : World I J) : Store (Row ports J) :=
  ports.attach.biUnion fun i => (world i.val).rows.image fun row => (row.1,(i,row.2))

def slice {ports : Finset I} (rows : Store (Row ports J)) (i : {i // i ∈ ports}) : Store J :=
  (rows.filter fun row => row.2.1 = i).image fun row => (row.1,row.2.2)

private theorem mem_project {ports : Finset I} {s : World I J}
    (n : Nat) (i : {i // i ∈ ports}) (j : J) :
    (n,(i,j)) ∈ project ports s ↔ (n,j) ∈ (s i.val).rows := by
  simp only [project,Finset.mem_biUnion,Finset.mem_attach,true_and,Finset.mem_image]
  constructor
  · rintro ⟨k,⟨a,b⟩,m,h⟩
    cases h
    exact m
  · exact fun m => ⟨i,(n,j),m,rfl⟩

private theorem mem_slice {ports : Finset I} {t : Store (Row ports J)}
    (n : Nat) (i : {i // i ∈ ports}) (j : J) :
    (n,j) ∈ slice t i ↔ (n,(i,j)) ∈ t := by
  simp only [slice,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,k,b⟩,⟨m,rfl⟩,h⟩
    cases h
    exact m
  · exact fun m => ⟨(n,i,j),⟨m,rfl⟩,rfl⟩

def current (ports : Finset I) (base live : World I J) : Bool :=
  decide (∀ i ∈ ports, (base i).token = (live i).token)

theorem validated_projection (ports : Finset I) {base live : World I J}
    (history : Relation.ReflTransGen Batch base live) (ok : current ports base live = true) :
    project ports base = project ports live := by
  simp only [current,decide_eq_true_eq] at ok
  ext ⟨n,i,j⟩
  rw [mem_project,mem_project,unchanged_of_history history i (ok i i.property)]

/-- Preserve each unselected space and each unchanged cell. Changed cells
receive a new revision in the same logical commit. -/
def install (ports : Finset I) (rows : Store (Row ports J)) (live : World I J) : World I J :=
  fun i => if h : i ∈ ports then
    let out := slice rows ⟨i,h⟩
    if out = (live i).rows then live i else updateCell (live i) (some (.write out))
  else live i

theorem install_batch (ports : Finset I) (rows : Store (Row ports J)) (live : World I J) :
    Batch live (install ports rows live) := by
  refine ⟨fun i => if h : i ∈ ports then
    let out := slice rows ⟨i,h⟩
    if out = (live i).rows then none else some (.write out)
    else none, ?_⟩
  funext i
  by_cases mem : i ∈ ports
  · simp only [install,mem,↓reduceDIte]
    split <;> rfl
  · simp [install,mem,updateCell]

theorem project_install (ports : Finset I) (rows : Store (Row ports J)) (live : World I J) :
    project ports (install ports rows live) = rows := by
  ext ⟨n,i,j⟩
  rw [mem_project,← mem_slice]
  simp only [install,i.property,↓reduceDIte]
  split <;> simp_all [updateCell]

theorem install_untouched {ports : Finset I} (rows : Store (Row ports J)) (live : World I J)
    {i : I} (h : i ∉ ports) : install ports rows live i = live i := by simp [install,h]

def publish (ports : Finset I) (base live : World I J) (q : State (Row ports J) A) :
    Outcome (Row ports J) A × World I J :=
  if current ports base live then
    match q with
    | .pending jobs => (.paused jobs,live)
    | .done none => (.exhausted,live)
    | .done (some (a,rows)) => (.committed a,install ports rows live)
  else (.stale,live)

theorem changed_refuses {ports : Finset I} {base live : World I J} (q : State (Row ports J) A)
    {i : I} (mem : i ∈ ports) (changed : (base i).token ≠ (live i).token) :
    publish ports base live q = (.stale,live) := by
  have bad : current ports base live = false := by
    cases h : current ports base live with
    | false => rfl
    | true => simp only [current,decide_eq_true_eq] at h
              exact False.elim (changed (h i mem))
  simp [publish,bad]

/-- Every winner observed after a pause has a legal complete derivation on
the live projected stores. All changes to other spaces survive this commit. -/
theorem resumed_commit (ports : Finset I) (order : Order (Row ports J)) (covers : Covers order)
    (base live next : World I J) (p : Plan (Row ports J) A) (m n : Nat) (a : A)
    (history : Relation.ReflTransGen Batch base live)
    (won : publish ports base live (advance order n (advance order m (start p (project ports base)))) =
      (.committed a,next)) :
    Succeeds p (project ports live) a (project ports next) ∧
      ∀ i ∉ ports, next i = live i := by
  cases ok : current ports base live with
  | false => simp [publish,ok] at won
  | true =>
    have view := validated_projection ports history ok
    rw [← advance_add] at won
    cases done : advance order (m+n) (start p (project ports base)) with
    | pending => simp [publish,ok,done] at won
    | done answer =>
      cases answer with
      | none => simp [publish,ok,done] at won
      | some pair =>
        obtain ⟨v,out⟩ := pair
        simp [publish,ok,done] at won
        obtain ⟨rfl,rfl⟩ := won
        have h := completed_first order _ p _ done
        rw [first_eq_head] at h
        obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp h
        constructor
        · rw [project_install,← view]
          exact (all_iff order covers ..).mp (eq ▸ List.mem_cons_self)
        · exact fun _ outside => install_untouched _ _ outside

/-- A competing write to a distinct space preserves the saved projected
view and publishes a complete result without discarding that writer's rows. -/
theorem disjoint_write_commits (ports : Finset I) (base : World I J) (other : I)
    (outside : other ∉ ports) (newRows : Store J) (answer : A) (rows : Store (Row ports J)) :
    let later := Function.update base other (updateCell (base other) (some (.write newRows)))
    (publish ports base later (.done (some (answer,rows)))).1 = .committed answer ∧
    ((publish ports base later (.done (some (answer,rows)))).2 other).rows = newRows := by
  dsimp only
  have ok : current ports base
      (Function.update base other (updateCell (base other) (some (.write newRows)))) = true := by
    simp only [current,decide_eq_true_eq]
    intro i mem
    rw [Function.update_of_ne (by rintro rfl; exact outside mem)]
  simp only [publish,ok,↓reduceIte,true_and]
  rw [install_untouched _ _ outside,Function.update_self]
  rfl

/-- An accepted old absence or read becomes stale even if an intervening
writer replaces the same rows. The checked observation includes the revision. -/
theorem same_rows_new_revision_refuses (ports : Finset I) (base : World I J)
    (i : I) (required : i ∈ ports) (q : State (Row ports J) A) :
    let later := Function.update base i (updateCell (base i) (some (.write (base i).rows)))
    publish ports base later q = (.stale,later) := by
  dsimp only
  apply changed_refuses q required
  intro eq
  have clash := congrArg Token.revision eq
  simp [updateCell] at clash

end Mettapedia.Logic.TierZero.TransactionalControl.Resumable.DependencyPublication
