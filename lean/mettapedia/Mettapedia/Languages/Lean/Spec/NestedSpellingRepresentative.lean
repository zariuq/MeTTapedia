module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingWalk

/-!
# The first spelling of a shared application

A key used for comparison can be coarser than the retained parameter
terms. Each newly allocated group stores its first arguments verbatim.
A later lookup cannot change those representatives, even on an earlier
release which ignores the binder labels when comparing keys.

The medium does not change during this operation. In particular a
metadata map unavailable from the input is never supplied here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)

def retainLabel {α : Type} : Revision → Option α → Option α
  | .v436,_ => none
  | .v438,b => b

def Term.compareAs (v : Revision) : Term → Term
  | .app f a => .app (f.compareAs v) (a.compareAs v)
  | .lam b A t => .lam (retainLabel v b) (A.compareAs v) (t.compareAs v)
  | .forallE b A t => .forallE (retainLabel v b) (A.compareAs v) (t.compareAs v)
  | .letE n flag A a t =>
    .letE (retainLabel v n) flag (A.compareAs v) (a.compareAs v) (t.compareAs v)
  | .mdata data t => .mdata data (t.compareAs v)
  | .proj n i t => .proj n i (t.compareAs v)
  | t => t

theorem Term.compare_erase (v : Revision) (t : Term) :
    (t.compareAs v).erase = t.erase := by
  induction t <;> simp [compareAs,erase, *]

/-- Comparison is a quotient of the reading with the available
labels retained. The non-dependence bit and metadata are untouched. -/
theorem read_comparison (v : Revision) (m : Medium) (us : List Name)
    (k : Nat) (e : _root_.Lean.Expr) :
    (read ⟨.v438,m⟩ us k e).map (Term.compareAs v) = read ⟨v,m⟩ us k e := by
  induction e generalizing k with
  | bvar i => by_cases h : i < k <;> simp [read,h,Term.compareAs]
  | fvar | mvar | lit => rfl
  | sort u => cases h : Lean4Lean.VLevel.ofLevel us u <;> simp [read,h,Term.compareAs]
  | const n ls =>
    cases h : ls.mapM (Lean4Lean.VLevel.ofLevel us) <;> simp [read,h,Term.compareAs]
  | proj n i e ih | mdata _ e ih =>
    rw [read,read,← ih]
    cases read ⟨.v438,m⟩ us k e <;> rfl
  | app f a ihf iha =>
    rw [read,read,← ihf,← iha]
    cases read ⟨.v438,m⟩ us k f <;> cases read ⟨.v438,m⟩ us k a <;> rfl
  | lam _ A b _ ihA ihb | forallE _ A b _ ihA ihb =>
    rw [read,read,← ihA,← ihb]
    cases read ⟨.v438,m⟩ us k A <;> cases read ⟨.v438,m⟩ us (k+1) b <;> cases v <;> rfl
  | letE _ A a b _ ihA iha ihb =>
    rw [read,read,← ihA,← iha,← ihb]
    cases read ⟨.v438,m⟩ us k A <;> cases read ⟨.v438,m⟩ us k a <;>
      cases read ⟨.v438,m⟩ us (k+1) b <;> cases v <;> rfl

def Key.compareAs (v : Revision) (k : Key) : Key :=
  {k with args := k.args.map (Term.compareAs v)}

def Entry.compareAs (v : Revision) (e : Entry) : Entry :=
  {e with written := e.written.map (Term.compareAs v)}

def Book.compareAs (v : Revision) (q : Book) : Book :=
  ⟨q.entries.map (Entry.compareAs v),q.next⟩

theorem Key.compare_erase (v : Revision) (k : Key) :
    (k.compareAs v).erase = k.erase := by
  simp [compareAs,erase,Function.comp_def,Term.compare_erase]

theorem Book.compare_erase (v : Revision) (q : Book) :
    (q.compareAs v).erase = q.erase := by
  simp [compareAs,erase,Entry.compareAs,Function.comp_def]

/-- Only new entries are annotated. Existing rows are copied unchanged. -/
def Book.remember (q : Book) (k : Key) (out : Book) : Book :=
  ⟨q.entries ++ (out.entries.drop q.entries.length).map (fun e => ⟨e.request,k.args⟩),
   out.next⟩

def issue (E : Env) (v : Revision) (fuel : Nat) (k : Key) : Process Book Name :=
  fun q => ((assign E fuel (k.compareAs v)).run (q.compareAs v)).map
    fun p => (p.1,q.remember k p.2)

variable {E : Env} {v : Revision} {fuel : Nat} {k : Key} {q out : Book} {n : Name}

theorem remember_exact
    (ok : (assign E fuel (k.compareAs v)).run (q.compareAs v) = .ok (n,out)) :
    (q.remember k out).compareAs v = out := by
  obtain ⟨_,added,grew,_⟩ := assigned ok
  have length : (q.compareAs v).entries.length = q.entries.length := List.length_map _
  have saved : (q.remember k out).entries =
      q.entries ++ added.map (fun r => ⟨r,k.args⟩) := by
    simp only [Book.remember,grew,← length,List.drop_left,List.map_map,Function.comp_def]
  have selected : (q.remember k out).entries.map (Entry.compareAs v) = out.entries := by
    rw [saved,grew,List.map_append,List.map_map]
    rfl
  rw [Book.compareAs,selected]
  rfl

/-- Registration with retained representatives has exactly the same
successes, errors, allocated names and projected states. -/
theorem issue_agrees (E : Env) (v : Revision) (fuel : Nat) (k : Key) (q : Book) :
    ((issue E v fuel k).run q).map (fun p => (p.1,p.2.compareAs v)) =
      (assign E fuel (k.compareAs v)).run (q.compareAs v) := by
  unfold issue
  simp only [StateT.run]
  cases h : assign E fuel (k.compareAs v) (q.compareAs v) with
  | error err => rfl
  | ok pair =>
    obtain ⟨m,after⟩ := pair
    exact congrArg (fun r => Except.ok (m,r)) (remember_exact h)

theorem retained (seen : known E (q.compareAs v) (k.compareAs v) = true) (fuel : Nat) :
    ∃ n, (issue E v fuel k).run q = .ok (n,q) := by
  obtain ⟨answer,reused⟩ := reuse seen fuel
  refine ⟨answer,?_⟩
  change ((assign E fuel (k.compareAs v)).run (q.compareAs v)).map
    (fun p => (p.1,q.remember k p.2)) = _
  rw [reused]
  have same : q.remember k (q.compareAs v) = q := by
    cases q
    simp [Book.remember,Book.compareAs]
  exact congrArg (fun r => Except.ok (answer,r)) same

theorem first_spelling (new : known E (q.compareAs v) (k.compareAs v) = false)
    (ok : (issue E v fuel k).run q = .ok (n,out)) :
    (Entry.mk ⟨k.erase,n⟩ k.args) ∈ out.entries := by
  have admitted := issue_agrees E v fuel k q
  rw [ok] at admitted
  have selected := lookupKey_sound (assigned admitted.symm).1
  obtain ⟨entry,member,same⟩ := List.mem_map.mp selected
  have holds : (entry.request.container,entry.written.map (Term.compareAs v)) =
      ((k.compareAs v).erase,(k.compareAs v).args) := congrArg Entry.pair same
  have absent : entry ∉ q.entries := by
    intro old
    have seen := (known_iff (E := E) (q := q.compareAs v) (k := k.compareAs v)).mpr
      (List.mem_map.mpr ⟨entry.compareAs v,List.mem_map_of_mem old,holds⟩)
    exact Bool.false_ne_true (new.symm.trans seen)
  have original := congrArg Entry.request same
  change entry.request = ⟨(k.compareAs v).erase,n⟩ at original
  rw [Key.compare_erase] at original
  have suffix : ∃ extra : List Entry, out.entries = q.entries ++
      extra.map (fun e : Entry => Entry.mk e.request k.args) := by
    simp only [issue,StateT.run] at ok
    cases step : assign E fuel (k.compareAs v) (q.compareAs v) with
    | error err => rw [step] at ok; cases ok
    | ok pair =>
      rw [step] at ok
      cases ok
      exact ⟨_,rfl⟩
  obtain ⟨extra,grew⟩ := suffix
  rw [grew] at member ⊢
  obtain ⟨e,whereAt,eq⟩ := List.mem_map.mp ((List.mem_append.mp member).resolve_left absent)
  refine List.mem_append_right _ (List.mem_map.mpr ⟨e,whereAt,?_⟩)
  rw [← eq] at original
  exact congrArg (fun r => Entry.mk r k.args) original

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
