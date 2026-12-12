module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-!
# Firings of clauses that replace one part in place

A clause `inPlace L R` takes one part matching `L` and makes `R` at the same address. For a set of such
clauses, over any frame on tree values that keeps the frame of a firing, `fires_inPlace_iff` spells out the
addressed firing relation:

* a clause, an opening `θ`, a present occurrence `o` and a path `p` that the policy permits, with part `a`;
* the opening is generic for the state and the rule (`Generic`);
* the knowledge extended by the equation of the opened take pattern with the part has a solution;
* the single write puts the opened result at `(o, p)`, and it is authorized;
* the successor keeps the present occurrences and every other label, and adds that one equation.

Positive: `writes_inPlace` computes the single put. Negative: the successor's knowledge is never the entry
knowledge (`fires_inPlace` adds an equation), so a firing never returns a state without that equation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax
open RuleSyntax.Metagraph (Path Edit replace? replace_exact)
open RuleSyntax.Metagraph.RulePositions (Policy probe)
open RuleSyntax.Metagraph.Publication (Store Write stage apply?)
open RuleSyntax.Metagraph.RuleDomains

variable {O : Type} [DecidableEq O] {Hom : Unit → Unit → Type} (X : Frames (@Values Unit) Hom)

/-- **The clause that replaces a matched part in place**: one take pattern, one produced atom at the take's
address, no reads, tells, checks, collect patterns, routes or captures. -/
def inPlace (L R : Tree) : Clause Unit where
  core := ⟨(), ⟨[L], [], [], [], [R]⟩, []⟩
  outputs := [.atTake 0]

/-- The writes of a take with its replacement: one put at the take's address. -/
theorem writes_inPlace (o : O) (p : Path) (v : Tree) :
    writes? (O := O) ⟨[.site (o, p)], [], [.output (o, p)]⟩ [v] = some [.put (o, p) v] := by
  simp [writes?, takeWrite, makeWrite]

/-- Staging one put: it is authorized, its occurrence is live, and the label is edited at the path. -/
theorem stage_put (can : Write O → Bool) (st out : Store O) (o : O) (p : Path) (v : Tree) :
    stage can st [.put (o, p) v] = some out ↔
      can (.put (o, p) v) = true ∧ o ∈ st.live ∧
        ∃ v', Edit (st.label o) p v v' ∧ out = ⟨st.live, Function.update st.label o v'⟩ := by
  constructor
  · intro staged
    unfold stage at staged
    split at staged
    · rename_i allowed
      obtain ⟨mid, applied, rest⟩ := Option.bind_eq_some_iff.mp staged
      simp only [stage, Option.some.injEq] at rest
      subst rest
      simp only [apply?] at applied
      split at applied
      · rename_i live
        obtain ⟨v', replaced, rfl⟩ := Option.map_eq_some_iff.mp applied
        exact ⟨allowed, live, v', (replace_exact ..).mp replaced, rfl⟩
      · cases applied
    · cases staged
  · rintro ⟨allowed, live, v', edit, rfl⟩
    simp [stage, apply?, allowed, live, (replace_exact ..).mpr edit]

/-- **A generic opening**: every instantiation of the state and every instantiation of the rule's two sides
are realized together by one instantiation of the opened sides. -/
def Generic (m : Policy) (s : State (@Values Unit) O) (θ : Hom () ()) (L R : Tree) : Prop :=
  ∀ g h : Hom () (), ∃ u : Hom () (),
    (∀ t : Tree, (expose m s).Mentions t → X.E (a := ()) (X.act u t) (X.act g t)) ∧
      X.E (a := ()) (X.act u (X.act θ L)) (X.act h L) ∧ X.E (a := ()) (X.act u (X.act θ R)) (X.act h R)

/-- The successor of an in-place firing: the entry knowledge with the equation of the opened take pattern and
the part, the same present occurrences, and one edited label. -/
def after (s : State (@Values Unit) O) (θ : Hom () ()) (L : Tree) (o : O) (a v : Tree) : State (@Values Unit) O :=
  ⟨(), s.knowledge ++ [(X.act θ L, a)], s.present, Function.update s.label o v⟩

/-- **A firing of in-place clauses, read off.** -/
theorem fires_inPlace {m : Policy} {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    {s t : State (@Values Unit) O} {can : Write O → Bool}
    (go : Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts m rs) X s t can) :
    ∃ (L R : Tree) (θ : Hom () ()) (o : O) (p : Path) (a v : Tree),
      inPlace L R ∈ rs.clauses ∧ o ∈ s.present ∧ probe m (s.label o) p = some a ∧ Generic X m s θ L R ∧
        X.Solvable (a := ()) (s.knowledge ++ [(X.act θ L, a)]) ∧ Edit (s.label o) p (X.act θ R) v ∧
        can (.put (o, p) (X.act θ R)) = true ∧ t = after X s θ L o a v := by
  obtain ⟨⟨rule, member, ext, opening, ⟨taken, read, made⟩, seen⟩, c, cs, edits, out, cmem, ruleIs, -, -, placedOk,
    admitted, -, plan, ran, rfl⟩ := go
  obtain ⟨L, R, rfl⟩ := shape c cmem
  have ruleIs' : rule = (inPlace L R).specialize cs := ruleIs
  subst ruleIs'
  obtain ⟨⟨fresh, -, -, takeLen, readLen, makeLen, -⟩, enabled, solvable, -⟩ := admitted
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (takeLen.symm : taken.length = 1)
  obtain rfl := List.length_eq_zero_iff.mp (readLen.symm : read.length = 0)
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (makeLen.symm : made.length = 1)
  have placedOk' : placed [x] [Placement.atTake 0] [y] = true := placedOk
  cases y with
  | site a => simp [placed] at placedOk'
  | output a =>
    obtain rfl : x = .site a := by simpa [placed] using placedOk'
    obtain ⟨o, p⟩ := a
    have here : Slot.site (o, p) ∈ (expose m s).present :=
      enabled.taken_subset (show Slot.site (o, p) ∈ ([Slot.site (o, p)] : List (Slot O)).toFinset by simp)
    obtain ⟨present, readable⟩ := (site_iff m s o p).mp here
    obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp readable
    have solvable' : X.Solvable (a := ()) (X.applyStore (X.id ()) s.knowledge ++
        [(X.act opening L, X.act (X.id ()) ((probe m (s.label o) p).getD (.leaf [])))] ++ [] ++ []) := solvable
    rw [X.applyStore_id, X.act_id, found] at solvable'
    have generic : Generic X m s opening L R := by
      intro g h
      obtain ⟨u, onState, onRule⟩ := fresh () g h
      refine ⟨u, fun t mentioned => ?_, onRule L (show L ∈ [L, R] by simp), onRule R (show R ∈ [L, R] by simp)⟩
      have onT : X.E (a := ()) (X.act u (X.act (X.id ()) t)) (X.act g t) := onState t mentioned
      rwa [X.act_id] at onT
    have plan' : writes? (O := O) ⟨[.site (o, p)], [], [.output (o, p)]⟩ [X.act opening R] = some edits := plan
    rw [writes_inPlace] at plan'
    obtain rfl := Option.some.inj plan'
    have ran' : stage can ⟨s.present, fun o' => X.act (X.id ()) (s.label o')⟩ [.put (o, p) (X.act opening R)] =
        some out := ran
    obtain ⟨allowed, -, v, edit, rfl⟩ := (stage_put can _ out o p _).mp ran'
    have labels : (fun o' => X.act (X.id ()) (s.label o')) = s.label := funext fun o' => X.act_id _
    have edit' : Edit (X.act (X.id ()) (s.label o)) p (X.act opening R) v := edit
    rw [X.act_id] at edit'
    refine ⟨L, R, opening, o, p, a, v, cmem, present, found, generic, by simpa using solvable', edit', allowed, ?_⟩
    show (⟨(), X.applyStore (X.id ()) s.knowledge ++
        [(X.act opening L, X.act (X.id ()) ((probe m (s.label o) p).getD (.leaf [])))] ++ [] ++ [], s.present,
        Function.update (fun o' => X.act (X.id ()) (s.label o')) o v⟩ : State (@Values Unit) O) = _
    rw [X.applyStore_id, X.act_id, found, labels]
    simp [after]

/-- **An in-place clause fires** at a permitted part, under a generic opening whose take equation is solvable
with the entry knowledge, when the put is authorized. -/
theorem inPlace_fires {m : Policy} {rs : Rules Unit} {L R : Tree} (member : inPlace L R ∈ rs.clauses)
    {s : State (@Values Unit) O} {can : Write O → Bool} {θ : Hom () ()} {o : O} {p : Path} {a v : Tree}
    (present : o ∈ s.present) (found : probe m (s.label o) p = some a) (generic : Generic X m s θ L R)
    (solvable : X.Solvable (a := ()) (s.knowledge ++ [(X.act θ L, a)]))
    (edit : Edit (s.label o) p (X.act θ R) v) (allowed : can (.put (o, p) (X.act θ R)) = true) :
    Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts m rs) X s (after X s θ L o a v) can := by
  let f : Firing (Slot O) (Extensions.identity.{0, 0, 0, 0} X) (rulesOf rs) s.frame :=
    ⟨(inPlace L R).specialize [], ⟨⟨(inPlace L R, []), member⟩, rfl⟩, PUnit.unit, θ,
      ⟨[.site (o, p)], [], [.output (o, p)]⟩, []⟩
  have labels : (fun o' => X.act (X.id ()) (s.label o')) = s.label := funext fun o' => X.act_id _
  have info : f.information X (expose m s) = s.knowledge ++ [(X.act θ L, a)] := by
    show X.applyStore (X.id ()) s.knowledge ++
      [(X.act θ L, X.act (X.id ()) ((probe m (s.label o) p).getD (.leaf [])))] ++ [] ++ [] = _
    rw [X.applyStore_id, X.act_id, found]
    simp
  have fresh : f.Fresh X (expose m s) := by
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
  have admitted : f.Admits X (expose m s) := by
    refine ⟨⟨fresh, ?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show ([Slot.site (o, p)] : List (Slot O)).Nodup
      simp
    · show ([Slot.output (o, p)] : List (Slot O)).Nodup
      simp
    · intro x inTaken
      have inTaken' : x ∈ ([Slot.site (o, p)] : List (Slot O)).toFinset := inTaken
      obtain rfl : x = Slot.site (o, p) := by simpa using inTaken'
      exact (site_iff m s o p).mpr ⟨present, by simp [found]⟩
    · intro x inKept
      have inKept' : x ∈ ([] : List (Slot O)).toFinset := inKept
      simp at inKept'
    · show Disjoint ([Slot.site (o, p)] : List (Slot O)).toFinset ([] : List (Slot O)).toFinset
      simp
    · refine Finset.disjoint_left.mpr fun x inMade inStore => ?_
      have inMade' : x ∈ ([Slot.output (o, p)] : List (Slot O)).toFinset := inMade
      obtain rfl : x = Slot.output (o, p) := by simpa using inMade'
      exact output_not_present m s (o, p) inStore
    · intro read inQueries
      have inQueries' : read ∈ ([] : List _) := inQueries
      cases inQueries'
    · rw [info]
      exact solvable
    · intro b σ _
      exact ⟨fun c inChecks => (by cases inChecks), fun q inCollect => (by cases inCollect)⟩
  have stable : stableSelection X s m f := by
    intro o' p' inSelection
    have inSelection' : Slot.site (o', p') ∈ ([Slot.site (o, p)] : List (Slot O)) ++ [] := inSelection
    obtain ⟨rfl, rfl⟩ : o' = o ∧ p' = p := by simpa using inSelection'
    show probe m (X.act (X.id ()) (s.label o')) p' =
      some (X.act (X.id ()) ((probe m (s.label o') p').getD (.leaf [])))
    rw [X.act_id, X.act_id, found]
    rfl
  have plan : writes? f.selection (f.opened X).produce = some [.put (o, p) (X.act θ R)] := writes_inPlace o p _
  have ran : stage can ⟨s.present, fun o' => X.act ((Extensions.identity.{0, 0, 0, 0} X).weaken f.ext) (s.label o')⟩
      [.put (o, p) (X.act θ R)] = some ⟨s.present, Function.update s.label o v⟩ := by
    show stage can ⟨s.present, fun o' => X.act (X.id ()) (s.label o')⟩ _ = _
    rw [labels]
    exact (stage_put can _ _ o p _).mpr ⟨allowed, present, v, edit, rfl⟩
  have placedOk : placed f.selection.taken (inPlace L R).outputs f.selection.made = true :=
    show placed [Slot.site (o, p)] [Placement.atTake 0] [Slot.output (o, p)] = true by simp [placed]
  refine ⟨f, inPlace L R, [], _, _, member, rfl, ⟨fun pr inRoutes => (by cases inRoutes), List.Forall₂.nil⟩,
    fun captured inCaptures => (by cases inCaptures), placedOk, admitted, stable, plan, ran, ?_⟩
  show after X s θ L o a v = (⟨(), f.information X (expose m s), s.present, Function.update s.label o v⟩ :
    State (@Values Unit) O)
  rw [info]
  rfl

/-- **The firing relation of in-place clauses.** -/
theorem fires_inPlace_iff {m : Policy} {rs : Rules Unit} (shape : ∀ c ∈ rs.clauses, ∃ L R, c = inPlace L R)
    (s t : State (@Values Unit) O) (can : Write O → Bool) :
    Fires (E := Extensions.identity.{0, 0, 0, 0} X) (.parts m rs) X s t can ↔
      ∃ (L R : Tree) (θ : Hom () ()) (o : O) (p : Path) (a v : Tree),
        inPlace L R ∈ rs.clauses ∧ o ∈ s.present ∧ probe m (s.label o) p = some a ∧ Generic X m s θ L R ∧
          X.Solvable (a := ()) (s.knowledge ++ [(X.act θ L, a)]) ∧ Edit (s.label o) p (X.act θ R) v ∧
          can (.put (o, p) (X.act θ R)) = true ∧ t = after X s θ L o a v :=
  ⟨fires_inPlace X shape, fun ⟨_, _, _, _, _, _, _, member, present, found, generic, solvable, edit, allowed, same⟩ =>
    same ▸ inPlace_fires X member present found generic solvable edit allowed⟩

#print axioms fires_inPlace_iff

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
