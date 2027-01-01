module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingOccurrence
public import Mettapedia.Languages.Lean.Spec.NestedGeneration

/-!
# Registering written specializations

Each row retains the actual arguments used to specialize it. A lookup
can see all earlier rows except a different spelling of the very group
being requested. The ordinary allocator therefore still checks sibling
order, reserved names, freshness and the common suffix counter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)

structure Entry where
  request : Request
  written : List Term

structure Book where
  entries : List Entry := []
  next : Nat := 1

def Entry.pair (e : Entry) := (e.request.container,e.written)

def Book.erase (q : Book) : Queue := ⟨q.entries.map Entry.request,q.next⟩

/-- All members of the installed mutual declaration share the levels
and the entire written parameter prefix. -/
def Key.group (E : Env) (k : Key) : List Container :=
  match E.lookup k.name with
  | some (.inductInfo _ _ _ _ _ _ all ..) => all.map (fun n => { k.erase with name := n })
  | _ => []

def Key.candidates (E : Env) (k : Key) := k.erase :: k.group E

def Key.keep (E : Env) (k : Key) (e : Entry) : Bool :=
  if (k.candidates E).any (sameKey e.request.container)
  then decide (e.written = k.args) else true

theorem Key.keep_iff {E : Env} {k : Key} {e : Entry} :
    k.keep E e = true ↔ (e.request.container ∈ k.candidates E → e.written = k.args) := by
  have hit : (k.candidates E).any (sameKey e.request.container) = true ↔
      e.request.container ∈ k.candidates E := by simp [List.any_eq_true,sameKey_iff]
  rw [keep]
  split
  · rename_i h
    simp [hit.mp h]
  · rename_i h
    simp [mt hit.mpr h]

def Book.view (E : Env) (k : Key) (q : Book) : Queue :=
  ⟨(q.entries.filter (k.keep E)).map Entry.request,q.next⟩

def lookupKey (E : Env) (q : Book) (k : Key) : Except Error Name :=
  resolve (q.view E k).requests k.erase

def known (E : Env) (q : Book) (k : Key) : Bool :=
  match lookupKey E q k with
  | .ok _ => true
  | .error _ => false

def Book.extend (q : Book) (E : Env) (k : Key) (out : Queue) : Book :=
  ⟨q.entries ++ (out.requests.drop (q.view E k).requests.length).map (fun r => ⟨r,k.args⟩),
   out.next⟩

def assign (E : Env) (fuel : Nat) (k : Key) : StateT Book (Except Error) Name :=
  fun q => ((register E fuel k.erase).run (q.view E k)).map
    fun (n,out) => (n,q.extend E k out)

variable {E : Env} {k : Key} {q q' : Book} {fuel : Nat} {n : Name}

theorem lookupKey_sound (ok : lookupKey E q k = .ok n) :
    (⟨⟨k.erase,n⟩,k.args⟩ : Entry) ∈ q.entries := by
  obtain ⟨⟨r,xs⟩,member,eq⟩ := List.mem_map.mp (resolve_sound ok)
  obtain ⟨prior,keep⟩ := List.mem_filter.mp member
  change r = ⟨k.erase,n⟩ at eq
  subst r
  have written : xs = k.args := Key.keep_iff.mp keep List.mem_cons_self
  exact written ▸ prior

/-- Reuse depends on one earlier row with both the same semantic
container and the same written arguments. Residual indices play no role. -/
theorem known_iff :
    known E q k = true ↔ (k.erase,k.args) ∈ q.entries.map Entry.pair := by
  constructor
  · intro yes
    unfold known at yes
    split at yes
    · rename_i n lookup
      exact List.mem_map.mpr ⟨_,lookupKey_sound lookup,rfl⟩
    · contradiction
  · rintro found
    obtain ⟨⟨r,xs⟩,prior,same⟩ := List.mem_map.mp found
    obtain ⟨head,written⟩ := Prod.mk.inj same
    change xs = k.args at written
    subst xs
    have mem : r ∈ (q.view E k).requests :=
      List.mem_map.mpr ⟨⟨r,k.args⟩,List.mem_filter.mpr
        ⟨prior,Key.keep_iff.mpr (fun _ => rfl)⟩,rfl⟩
    have hit : sameKey k.erase r.container = true := sameKey_iff.mpr head.symm
    unfold known lookupKey resolve
    cases find : (q.view E k).requests.find? (sameKey k.erase ·.container) with
    | some => rfl
    | none => exact (List.find?_eq_none.mp find r mem hit).elim

private theorem update_view {out : Queue} {newRows : List Request}
    (grew : out.requests = (q.view E k).requests ++ newRows) :
    (q.extend E k out).view E k = out := by
  have keep (r : Request) : k.keep E ⟨r,k.args⟩ = true := Key.keep_iff.mpr (fun _ => rfl)
  have filter : (newRows.map (fun r => Entry.mk r k.args)).filter (k.keep E) =
      newRows.map (fun r => Entry.mk r k.args) := by
    apply List.filter_eq_self.mpr
    simp [keep]
  obtain ⟨requests,next⟩ := out
  dsimp only at grew
  subst requests
  simp only [Book.extend,List.drop_left,Book.view,List.filter_append,filter,
    List.map_append,List.map_map,Function.comp_def]
  rw [show newRows.map (fun r => r) = newRows from List.map_id _]

/-- For every registration, including a spelling collision, the selected
view of the new book is exactly the queue returned by the existing
allocator. Errors are preserved as well. -/
theorem assign_view (E : Env) (fuel : Nat) (k : Key) (q : Book) :
    ((assign E fuel k).run q).map (fun p => (p.1,p.2.view E k)) =
      (register E fuel k.erase).run (q.view E k) := by
  simp only [assign, StateT.run]
  cases h : register E fuel k.erase (q.view E k) with
  | error err => rfl
  | ok pair =>
    obtain ⟨m,out⟩ := pair
    change (register E fuel k.erase).run (q.view E k) = .ok _ at h
    have grew : ∃ added, out.requests = (q.view E k).requests ++ added := by
      cases prior : lookupKey E q k with
      | ok old =>
        rw [register_reuse prior] at h
        cases h
        exact ⟨[],(List.append_nil _).symm⟩
      | error err =>
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,more,_⟩ := register_group prior h
        obtain ⟨added,e,_,_⟩ := enqueue_order more
        exact ⟨added,e⟩
    obtain ⟨added,e⟩ := grew
    exact congrArg (fun a => Except.ok (m,a)) (update_view e)

/-- Successful registration appends exactly the missing group, with
each member retaining the argument spelling. This includes the case of
a reusable key and a zero-length suffix. -/
theorem assigned (ok : (assign E fuel k).run q = .ok (n,q')) :
    lookupKey E q' k = .ok n ∧
    ∃ added : List Request,
      q'.entries = q.entries ++ added.map (fun r => ⟨r,k.args⟩) ∧
      added.map Request.container = (if known E q k then [] else k.group E) ∧
      (∀ r ∈ added, E.lookup r.temporary = none) := by
  simp only [assign, StateT.run] at ok
  cases h : register E fuel k.erase (q.view E k) with
  | error err => rw [h] at ok; cases ok
  | ok pair =>
    obtain ⟨m,out⟩ := pair
    rw [h] at ok
    cases ok
    change (register E fuel k.erase).run (q.view E k) = .ok _ at h
    cases prior : lookupKey E q k with
    | ok old =>
      rw [register_reuse prior] at h
      cases h
      have reuse : q.extend E k (q.view E k) = q := by
        cases q
        simp [Book.extend,Book.view]
      rw [reuse]
      exact ⟨prior,[],by simp [known,prior]⟩
    | error err =>
      obtain ⟨I,U,T,np,ni,nn,all,cs,recFlag,reflex,risk,lookup,insert,found⟩ :=
        register_group prior h
      obtain ⟨added,grew,keys,fresh⟩ := enqueue_order insert
      refine ⟨?_,added,?_,?_,fresh⟩
      · rw [lookupKey,update_view grew]
        exact found
      · simp only [Book.extend,grew,List.drop_left]
      · change E.lookup k.name = _ at lookup
        simp only [known,prior,Bool.false_eq_true,↓reduceIte,Key.group,lookup,keys]

theorem cost (ok : (assign E fuel k).run q = .ok (n,q')) :
    q'.entries.length = q.entries.length +
      (if known E q k then 0 else (k.group E).length) := by
  obtain ⟨_,added,grew,keys,_⟩ := assigned ok
  have count := congrArg List.length keys
  rw [List.length_map] at count
  rw [grew,List.length_append,List.length_map,count]
  split <;> rfl

theorem reuse (yes : known E q k = true) (fuel : Nat) :
    ∃ name, (assign E fuel k).run q = .ok (name,q) := by
  unfold known at yes
  cases prev : lookupKey E q k with
  | error e => rw [prev] at yes; contradiction
  | ok n =>
    refine ⟨n,?_⟩
    change ((register E fuel k.erase).run (q.view E k)).map
      (fun p => (p.1,q.extend E k p.2)) = _
    rw [register_reuse prev]
    have unchanged : q.extend E k (q.view E k) = q := by
      cases q
      simp [Book.extend,Book.view]
    exact congrArg (fun a => Except.ok (n,a)) unchanged

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
