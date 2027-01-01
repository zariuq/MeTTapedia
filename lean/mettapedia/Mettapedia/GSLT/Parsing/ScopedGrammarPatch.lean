module

public import Mettapedia.GSLT.Parsing.ScopedGrammarOverride

/-!
# Installing a group of names with one priority claim

Each production key has a stack whose head wins. Every operator
declaration increments one reference count, including a redeclaration
at an already occupied level. The two logs store keys to pop and
counters to decrement. The snapshot semantics uses four priority
sets and a functional update of all names instead.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

open KeyedParserDispatch (Key)

abbrev Reservation (N : Type) := LevelKey N × Class

structure Stacks (N P : Type) where
  buckets : Key N → List (Bucket P)
  counts : Reservation N → Nat

structure Patch (N : Type) where
  active : List (Key N) := []
  reservations : List (Reservation N) := []

variable {N P : Type}

def Stacks.blank : Stacks N P := ⟨fun _ => [],fun _ => 0⟩

def Stacks.observe (t : Stacks N P) : Live N P :=
  ⟨fun k => (t.buckets k).head?,fun k c => t.counts (k,c)⟩

def pushes (d : Declaration N P) := d.keys.map (fun k => (k,d.bucket))
def claims (d : Declaration N P) := d.claim.toList.map (fun k => (k,()))
def charge (d : Declaration N P) := d.names.length + d.claim.toList.length
def increment (_ : Unit) (n : Nat) := n+1

variable [DecidableEq N]

def publish (t : Stacks N P) (d : Declaration N P) : Stacks N P :=
  ⟨Cells.write List.cons t.buckets (pushes d),Cells.write increment t.counts (claims d)⟩

namespace Patch

def count (w : Patch N) := w.active.length + w.reservations.length

def capture (t : Stacks N P) (old : Patch N) (d : Declaration N P) : Stacks N P × Patch N :=
  let (e,le) := Cells.install List.cons (pushes d) t.buckets old.active
  let (r,lr) := Cells.install increment (claims d) t.counts old.reservations
  (⟨e,r⟩,⟨le,lr⟩)

def restore (t : Stacks N P) (old : Patch N) : Stacks N P × Nat :=
  let (e,ne) := Cells.rewind List.tail old.active t.buckets
  let (r,nr) := Cells.rewind Nat.pred old.reservations t.counts
  (⟨e,r⟩,ne+nr)

variable (t : Stacks N P) (old : Patch N) (d : Declaration N P)

theorem captured : (capture t old d).1 = publish t d := by
  simp only [capture,publish,Cells.current]

theorem previous :
    (restore (capture t old d).1 (capture t old d).2).1 = (restore t old).1 := by
  have ops := Cells.restore List.cons List.tail t.buckets old.active (pushes d) (fun _ _ => rfl)
  have levels := Cells.restore increment Nat.pred t.counts old.reservations (claims d) (fun _ _ => rfl)
  simp only [capture,restore,ops,levels]

theorem restore_exact : (restore t old).2 = old.count := by
  simp only [restore,count,Cells.restore_count]

theorem capture_count : (capture t old d).2.count = old.count + charge d := by
  simp only [count,capture,Cells.log_length,charge,claims,pushes,Declaration.keys,List.length_map]
  omega

theorem reversed :
    (capture t old d).2.active = d.keys.reverse ++ old.active ∧
    (capture t old d).2.reservations = d.claim.toList.reverse ++ old.reservations := by
  simp [capture,Cells.keys,claims,pushes,Function.comp_def]

theorem untouched (k : Key N) (absent : k ∉ old.active) :
    (restore t old).1.buckets k = t.buckets k :=
  Cells.untouched _ _ _ k absent

theorem other_level (i : Reservation N) (absent : i ∉ old.reservations) :
    (restore t old).1.counts i = t.counts i :=
  Cells.untouched _ _ _ i absent

end Patch

def changes (d : Declaration N P) (k : Key N) : Bool :=
  decide (k.category = d.category ∧ k.phase = d.bucket.form.phase ∧
    k.token ∈ d.names.map some)

theorem changes_iff (d : Declaration N P) (k : Key N) : changes d k ↔ k ∈ d.keys := by
  obtain ⟨category,phase,token⟩ := k
  simp only [changes,decide_eq_true_eq,Declaration.keys,List.mem_map,Declaration.key,Key.mk.injEq]
  grind

/-- The source tables are persistent snapshots. A later reservation
adds to the four membership sets and never deletes earlier membership. -/
def sourceWrite (s : Source N P) (d : Declaration N P) : Source N P :=
  ⟨fun k => if changes d k then some d.bucket else s.entries k,
    fun k => match d.claim with
    | none => s.levels k
    | some (atLevel,c) => if k = atLevel then (s.levels k).add c else s.levels k⟩

variable {d : Declaration N P} {t : Stacks N P}

theorem lookup (t : Stacks N P) (d : Declaration N P) (k : Key N) :
    (publish t d).observe.entries k = if k ∈ d.keys then some d.bucket else t.observe.entries k :=
  Cells.latest ..

theorem depth (t : Stacks N P) (d : Declaration N P) (k : Key N) :
    ((publish t d).buckets k).length = (t.buckets k).length + d.keys.count k :=
  Cells.height ..

theorem overrides {x : N} (name : x ∈ d.names) (t : Stacks N P) :
    (publish t d).observe.entries (d.key x) = some d.bucket := by
  have hit : d.key x ∈ d.keys := List.mem_map.mpr ⟨x,name,rfl⟩
  rw [lookup,ite_eq_left hit]

theorem other_phase {k : Key N} (other : k.phase ≠ d.bucket.form.phase) (t : Stacks N P) :
    (publish t d).observe.entries k = t.observe.entries k := by
  rw [lookup,ite_eq_right]
  exact fun present => other ((of_decide_eq_true (show changes d k from
    (changes_iff d k).mpr present)).2.1)

theorem counts (t : Stacks N P) (d : Declaration N P) (i : Reservation N) :
    (publish t d).counts i = t.counts i + (if d.claim = some i then 1 else 0) := by
  unfold publish claims
  cases d.claim with
  | none => rfl
  | some k =>
    by_cases same : i = k
    · simp [Cells.write,Cells.change,increment,same]
    · simp [Cells.write,Cells.change,same,Ne.symm same]

theorem installed {k : Reservation N} (new : d.claim = some k) (t : Stacks N P) :
    (publish t d).counts k = t.counts k + 1 := by rw [counts,ite_eq_left new]

theorem retained {k : Reservation N} (used : 0 < t.counts k) (d : Declaration N P) :
    0 < (publish t d).counts k := by rw [counts]; omega

theorem publishes (t : Stacks N P) (d : Declaration N P) :
    expand (publish t d).observe = sourceWrite (expand t.observe) d := by
  unfold expand sourceWrite
  congr 1
  · funext k
    simp only [lookup,changes_iff]
  · funext k
    cases tag : d.claim with
    | none => simp [Stacks.observe,counts,tag]
    | some slot =>
      obtain ⟨atLevel,c⟩ := slot
      by_cases h : k = atLevel
      · subst atLevel
        have atKey : (publish t d).observe.levels k = increase (t.observe.levels k) c := by
          funext x
          by_cases eq : x = c
          · simp [Stacks.observe,counts,tag,increase,eq]
          · simp [Stacks.observe,counts,tag,increase,eq,Ne.symm eq]
        simp only [atKey,ite_true,recorded]
      · simp [Stacks.observe,counts,tag,h,Ne.symm h]

end Mettapedia.GSLT.Parsing.ScopedGrammar
