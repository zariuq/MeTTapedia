module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Firings

/-!
# A firing at the empty path and a root commit

The same rules can be fired in two ways on whole atoms: by the clauses `inPlace L R` under the policy `top`, where
the only permitted part of an atom is the atom itself, and by the root program of their cores, which takes a
whole occurrence and makes a new one.

* `fires_top_iff`: under `top` an in-place clause fires at whole atoms only; the occurrence keeps its identity.
* `fires_roots_iff`: the root commit of the same rule removes the taken occurrence and makes an occurrence whose
  identity is not present.
* `roots_to_top`, `top_to_roots`: the two choose the same rule, opening and occurrence, and their successors
  have the same knowledge and the same atoms (`SameContent`).
* `top_ne_roots`: the two successors are never the same state: the taken occurrence stays present in one and is
  absent from the other.
* `roots_need_fresh`: a root commit needs an occurrence identity that is not present; an in-place firing does
  not (`top_to_roots` asks for one).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Commit Enabled fire mem_fire)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax
open RuleSyntax.Metagraph (Path Edit replace? replace_exact)
open RuleSyntax.Metagraph.RulePositions (Policy probe top)
open RuleSyntax.Metagraph.RuleDomains

variable {O : Type} [DecidableEq O] {Hom : Unit → Unit → Type} (X : Frames (@Values Unit) Hom)

/-! ## The root program -/

/-- **The root program of a set of clauses**: their cores, one site per clause, fired on whole atoms. -/
def cores (rs : Rules Unit) : Program (@Values Unit) := ⟨rs.clauses, fun c => c.1.core⟩

/-- A generic opening at the whole atoms of a state. -/
def GenericRoot (s : State (@Values Unit) O) (θ : Hom () ()) (L R : Tree) : Prop :=
  ∀ g h : Hom () (), ∃ u : Hom () (),
    (∀ t : Tree, s.Mentions t → X.E (a := ()) (X.act u t) (X.act g t)) ∧
      X.E (a := ()) (X.act u (X.act θ L)) (X.act h L) ∧ X.E (a := ()) (X.act u (X.act θ R)) (X.act h R)

/-- The successor of a root commit: the entry knowledge with the equation of the opened take pattern and the
taken atom; the taken occurrence removed, and the made occurrence present with the opened result. -/
def afterRoot (s : State (@Values Unit) O) (θ : Hom () ()) (L R : Tree) (o o' : O) : State (@Values Unit) O :=
  ⟨(), s.knowledge ++ [(X.act θ L, s.label o)], insert o' (s.present.erase o),
    Function.update s.label o' (X.act θ R)⟩

omit [DecidableEq O] in
theorem fire_single [DecidableEq O] (store : Finset O) (o o' : O) :
    fire store (⟨[o].toFinset, ([] : List O).toFinset, [o'].toFinset, []⟩ : Commit O Unit) =
      insert o' (store.erase o) := by
  ext x
  simp only [mem_fire, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_erase,
    Finset.notMem_empty, or_false]
  constructor
  · rintro (⟨inStore, notTaken⟩ | isMade)
    · exact .inr ⟨notTaken, inStore⟩
    · exact .inl isMade
  · rintro (isMade | ⟨notTaken, inStore⟩)
    · exact .inr isMade
    · exact .inl ⟨inStore, notTaken⟩

theorem relabel_single (old : O → Tree) (o' : O) (v : Tree) :
    (relabel (Tm := @Values Unit) (a := ()) old [o'] [v] : O → Tree) = Function.update old o' v := by
  funext x
  simp [relabel, Function.update_apply]

/-- **A root commit of in-place rules, read off**: a rule, an opening that is generic for the state and the rule,
a present occurrence whose atom the opened take pattern matches at a solution of the knowledge, and an occurrence
identity that is not present, which receives the opened result. -/
theorem fires_roots_iff {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    (s t : State (@Values Unit) O) :
    Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.roots (cores rs)) X s t (fun _ => true, fun _ _ _ => true) ↔
      ∃ (L R : Tree) (θ : Hom () ()) (o o' : O), inPlace L R ∈ rs.clauses ∧ o ∈ s.present ∧ o' ∉ s.present ∧
        GenericRoot X s θ L R ∧ X.Solvable (a := ()) (s.knowledge ++ [(X.act θ L, s.label o)]) ∧
        t = afterRoot X s θ L R o o' := by
  rw [roots_exact]
  have labels : (fun x => X.act (X.id ()) (s.label x)) = s.label := funext fun x => X.act_id _
  constructor
  · rintro ⟨⟨rule, member, ext, opening, ⟨taken, read, made⟩, seen⟩, admitted, rfl⟩
    obtain ⟨⟨c, cmem⟩, ruleIs⟩ := member
    obtain ⟨L, R, rfl⟩ := shape c cmem
    have ruleIs' : rule = (inPlace L R).core := ruleIs.symm
    subst ruleIs'
    obtain ⟨⟨fresh, -, -, takeLen, readLen, makeLen, -⟩, enabled, solvable, -⟩ := admitted
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp (takeLen.symm : taken.length = 1)
    obtain rfl := List.length_eq_zero_iff.mp (readLen.symm : read.length = 0)
    obtain ⟨o', rfl⟩ := List.length_eq_one_iff.mp (makeLen.symm : made.length = 1)
    have present : o ∈ s.present :=
      enabled.taken_subset (show o ∈ ([o] : List O).toFinset by simp)
    have unused : o' ∉ s.present := fun inStore =>
      Finset.disjoint_left.mp enabled.fresh (show o' ∈ ([o'] : List O).toFinset by simp) inStore
    have solvable' : X.Solvable (a := ()) (X.applyStore (X.id ()) s.knowledge ++
        [(X.act opening L, X.act (X.id ()) (s.label o))] ++ [] ++ []) := solvable
    rw [X.applyStore_id, X.act_id] at solvable'
    have generic : GenericRoot X s opening L R := by
      intro g h
      obtain ⟨u, onState, onRule⟩ := fresh () g h
      refine ⟨u, fun t mentioned => ?_, onRule L (show L ∈ [L, R] by simp), onRule R (show R ∈ [L, R] by simp)⟩
      have onT : X.E (a := ()) (X.act u (X.act (X.id ()) t)) (X.act g t) := onState t mentioned
      rwa [X.act_id] at onT
    refine ⟨L, R, opening, o, o', cmem, present, unused, generic, by simpa using solvable', ?_⟩
    show (⟨(), X.applyStore (X.id ()) s.knowledge ++
        [(X.act opening L, X.act (X.id ()) (s.label o))] ++ [] ++ [],
        fire s.present (⟨[o].toFinset, ([] : List O).toFinset, [o'].toFinset, []⟩ : Commit O Unit),
        relabel (fun x => X.act (X.id ()) (s.label x)) [o'] [X.act opening R]⟩ : State (@Values Unit) O) = _
    rw [X.applyStore_id, X.act_id, labels, fire_single, relabel_single]
    simp [afterRoot]
  · rintro ⟨L, R, θ, o, o', cmem, present, unused, generic, solvable, rfl⟩
    let f : Firing O (Extensions.identity.{0, 0, 0, 0} X) (cores rs) s.frame :=
      ⟨(inPlace L R).core, ⟨⟨inPlace L R, cmem⟩, rfl⟩, PUnit.unit, θ, ⟨[o], [], [o']⟩, []⟩
    have info : f.information X s = s.knowledge ++ [(X.act θ L, s.label o)] := by
      show X.applyStore (X.id ()) s.knowledge ++ [(X.act θ L, X.act (X.id ()) (s.label o))] ++ [] ++ [] = _
      rw [X.applyStore_id, X.act_id]
      simp
    have fresh : f.Fresh X s := by
      intro b g h
      obtain ⟨u, onState, onLeft, onRight⟩ := generic g h
      refine ⟨u, fun t mentioned => ?_, fun t inRule => ?_⟩
      · show X.E (a := ()) (X.act u (X.act (X.id ()) t)) (X.act g t)
        rw [X.act_id]
        exact onState t mentioned
      · have inSides : t ∈ [L, R] := inRule
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at inSides
        rcases inSides with isLeft | isRight
        · rw [isLeft]
          exact onLeft
        · rw [isRight]
          exact onRight
    have admitted : f.Admits X s := by
      refine ⟨⟨fresh, ?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · show ([o] : List O).Nodup
        simp
      · show ([o'] : List O).Nodup
        simp
      · intro x inTaken
        have inTaken' : x ∈ ([o] : List O).toFinset := inTaken
        obtain rfl : x = o := by simpa using inTaken'
        exact present
      · intro x inKept
        have inKept' : x ∈ ([] : List O).toFinset := inKept
        simp at inKept'
      · show Disjoint ([o] : List O).toFinset ([] : List O).toFinset
        simp
      · refine Finset.disjoint_left.mpr fun x inMade inStore => ?_
        have inMade' : x ∈ ([o'] : List O).toFinset := inMade
        obtain rfl : x = o' := by simpa using inMade'
        exact unused inStore
      · intro read inQueries
        have inQueries' : read ∈ ([] : List _) := inQueries
        cases inQueries'
      · rw [info]
        exact solvable
      · intro b σ _
        exact ⟨fun c inChecks => (by cases inChecks), fun q inCollect => (by cases inCollect)⟩
    refine ⟨f, admitted, ?_⟩
    show (⟨(), f.information X s,
        fire s.present (⟨[o].toFinset, ([] : List O).toFinset, [o'].toFinset, []⟩ : Commit O Unit),
        relabel (fun x => X.act (X.id ()) (s.label x)) [o'] [X.act θ R]⟩ : State (@Values Unit) O) =
      afterRoot X s θ L R o o'
    rw [info, labels, fire_single, relabel_single]
    rfl

/-! ## The policy `top` -/

omit [DecidableEq O] in
/-- Under `top` the only part of a tree is the tree. -/
theorem probe_top (t : Tree) (p : Path) (a : Tree) : probe top t p = some a ↔ p = [] ∧ a = t := by
  cases p with
  | nil => simp [probe, eq_comm]
  | cons i p => cases t <;> simp [probe, top]

/-- Under `top` the exposed state mentions what the state mentions. -/
theorem mentions_top (s : State (@Values Unit) O) (t : Tree) : (expose top s).Mentions t ↔ s.Mentions t := by
  constructor
  · rintro (inFst | inSnd | ⟨slot, slotPresent, rfl⟩)
    · exact .inl inFst
    · exact .inr (.inl inSnd)
    · cases slot with
      | output address => exact absurd slotPresent (output_not_present _ s address)
      | site address =>
        obtain ⟨o, p⟩ := address
        obtain ⟨present, readable⟩ := (site_iff _ s o p).mp slotPresent
        obtain ⟨part, partIs⟩ := Option.isSome_iff_exists.mp readable
        obtain ⟨rfl, -⟩ := (probe_top _ _ _).mp partIs
        exact .inr (.inr ⟨o, present, rfl⟩)
  · rintro (inFst | inSnd | ⟨o, present, rfl⟩)
    · exact .inl inFst
    · exact .inr (.inl inSnd)
    · exact .inr (.inr ⟨.site (o, []), (site_iff _ s o []).mpr ⟨present, rfl⟩, rfl⟩)

theorem generic_top (s : State (@Values Unit) O) (θ : Hom () ()) (L R : Tree) :
    Generic X top s θ L R ↔ GenericRoot X s θ L R := by
  constructor
  · intro generic g h
    obtain ⟨u, onState, sides⟩ := generic g h
    exact ⟨u, fun t mentioned => onState t ((mentions_top s t).mpr mentioned), sides⟩
  · intro generic g h
    obtain ⟨u, onState, sides⟩ := generic g h
    exact ⟨u, fun t mentioned => onState t ((mentions_top s t).mp mentioned), sides⟩

/-- **Under `top` an in-place clause fires at whole atoms only**, and the occurrence keeps its identity. -/
theorem fires_top_iff {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    (s t : State (@Values Unit) O) :
    Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts top rs) X s t (fun _ => true) ↔
      ∃ (L R : Tree) (θ : Hom () ()) (o : O), inPlace L R ∈ rs.clauses ∧ o ∈ s.present ∧
        GenericRoot X s θ L R ∧ X.Solvable (a := ()) (s.knowledge ++ [(X.act θ L, s.label o)]) ∧
        t = after X s θ L o (s.label o) (X.act θ R) := by
  rw [fires_inPlace_iff X shape]
  constructor
  · rintro ⟨L, R, θ, o, p, a, v, member, present, found, generic, solvable, edit, -, rfl⟩
    obtain ⟨rfl, rfl⟩ := (probe_top _ _ _).mp found
    have replaced := (replace_exact (s.label o) [] (X.act θ R) v).mpr edit
    obtain rfl : X.act θ R = v := by simpa [replace?] using replaced
    exact ⟨L, R, θ, o, member, present, (generic_top X s θ L R).mp generic, solvable, rfl⟩
  · rintro ⟨L, R, θ, o, member, present, generic, solvable, rfl⟩
    exact ⟨L, R, θ, o, [], s.label o, X.act θ R, member, present, rfl, (generic_top X s θ L R).mpr generic,
      solvable, .root _ _, rfl, rfl⟩

/-! ## The two successors -/

omit [DecidableEq O] in
/-- The atoms a state holds: the labels of its present occurrences, with multiplicity. -/
def atoms (t : State (@Values Unit) O) : Multiset Tree := t.present.val.map t.label

omit [DecidableEq O] in
/-- Two states have the same knowledge and hold the same atoms. -/
def SameContent (t t' : State (@Values Unit) O) : Prop :=
  (t.knowledge : List (Tree × Tree)) = t'.knowledge ∧ atoms t = atoms t'

theorem atoms_after (s : State (@Values Unit) O) (θ : Hom () ()) (L : Tree) {o : O} (present : o ∈ s.present)
    (a v : Tree) : atoms (after X s θ L o a v) = v ::ₘ (s.present.erase o).val.map s.label := by
  show Multiset.map (Function.update s.label o v) s.present.val = _
  have whole : s.present.val = o ::ₘ (s.present.erase o).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase o s.present), Finset.insert_erase present]
  rw [whole, Multiset.map_cons, Function.update_self]
  congr 1
  exact Multiset.map_congr rfl fun x inRest =>
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_val.mp inRest)) _ _

theorem atoms_afterRoot (s : State (@Values Unit) O) (θ : Hom () ()) (L R : Tree) (o : O) {o' : O}
    (unused : o' ∉ s.present) :
    atoms (afterRoot X s θ L R o o') = X.act θ R ::ₘ (s.present.erase o).val.map s.label := by
  have absent : o' ∉ s.present.erase o := fun inRest => unused (Finset.mem_of_mem_erase inRest)
  show Multiset.map (Function.update s.label o' (X.act θ R)) (insert o' (s.present.erase o)).val = _
  rw [Finset.insert_val_of_notMem absent, Multiset.map_cons, Function.update_self]
  congr 1
  exact Multiset.map_congr rfl fun x inRest =>
    Function.update_of_ne (fun (same : x = o') => absent (same ▸ Finset.mem_val.mp inRest)) _ _

/-- **Every root commit has a firing at the empty path with the same knowledge and the same atoms.** -/
theorem roots_to_top {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    {s t' : State (@Values Unit) O}
    (fired : Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.roots (cores rs)) X s t'
      (fun _ => true, fun _ _ _ => true)) :
    ∃ t, Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts top rs) X s t (fun _ => true) ∧
      SameContent t t' := by
  obtain ⟨L, R, θ, o, o', member, present, unused, generic, solvable, rfl⟩ := (fires_roots_iff X shape s t').mp fired
  refine ⟨_, (fires_top_iff X shape s _).mpr ⟨L, R, θ, o, member, present, generic, solvable, rfl⟩, rfl, ?_⟩
  rw [atoms_after X s θ L present, atoms_afterRoot X s θ L R o unused]

/-- **Every firing at the empty path has a root commit with the same knowledge and the same atoms**, for each
occurrence identity that is not present. -/
theorem top_to_roots {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    {s t : State (@Values Unit) O}
    (fired : Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts top rs) X s t (fun _ => true))
    {o' : O} (unused : o' ∉ s.present) :
    ∃ t', Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.roots (cores rs)) X s t'
        (fun _ => true, fun _ _ _ => true) ∧ SameContent t t' ∧ o' ∈ t'.present := by
  obtain ⟨L, R, θ, o, member, present, generic, solvable, rfl⟩ := (fires_top_iff X shape s t).mp fired
  refine ⟨_, (fires_roots_iff X shape s _).mpr ⟨L, R, θ, o, o', member, present, unused, generic, solvable, rfl⟩,
    ⟨rfl, ?_⟩, Finset.mem_insert_self o' _⟩
  rw [atoms_after X s θ L present, atoms_afterRoot X s θ L R o unused]

/-- **A root commit needs an occurrence identity that is not present.** -/
theorem roots_need_fresh {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    {s t' : State (@Values Unit) O}
    (fired : Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.roots (cores rs)) X s t'
      (fun _ => true, fun _ _ _ => true)) : ∃ o' : O, o' ∉ s.present := by
  obtain ⟨_, _, _, _, o', -, -, unused, -⟩ := (fires_roots_iff X shape s t').mp fired
  exact ⟨o', unused⟩

/-- **The two successors are never the same state**: a firing at the empty path keeps the present occurrences,
and a root commit removes the taken one. -/
theorem top_ne_roots {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    {s t t' : State (@Values Unit) O}
    (inPlaceFired : Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts top rs) X s t (fun _ => true))
    (rootFired : Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.roots (cores rs)) X s t'
      (fun _ => true, fun _ _ _ => true)) : t.present ≠ t'.present := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := (fires_top_iff X shape s t).mp inPlaceFired
  obtain ⟨_, _, _, o, o', -, present, unused, -, -, rfl⟩ := (fires_roots_iff X shape s t').mp rootFired
  intro same
  have kept : o ∈ insert o' (s.present.erase o) := by
    have here : o ∈ s.present := present
    exact (show s.present = insert o' (s.present.erase o) from same) ▸ here
  rcases Finset.mem_insert.mp kept with isNew | inRest
  · exact unused (isNew ▸ present)
  · exact Finset.notMem_erase o s.present inRest

#print axioms fires_roots_iff
#print axioms fires_top_iff
#print axioms roots_to_top
#print axioms top_to_roots
#print axioms top_ne_roots

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
