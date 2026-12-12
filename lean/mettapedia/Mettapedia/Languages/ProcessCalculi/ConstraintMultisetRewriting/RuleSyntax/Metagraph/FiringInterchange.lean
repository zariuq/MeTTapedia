module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedReplay
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IndependentBatches

/-! # Residuals of concrete addressed firings at a fixed frame
The logical increment includes the selected take/read equations as well as
the explicit tells. Admission after an appended increment is tested on its
joint models, not on all old models. Data, query eligibility and write
authority are independent observations. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange
open Interface Publication RulePositions
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type}
    (X : Frames (@Values Obj) H) {a : Obj} {ds : Rules Obj}

abbrev Event (X : Frames (@Values Obj) H) (ds : Rules Obj) (O : Type) (a : Obj) :=
  Firing (Slot O) (Extensions.identity.{0,0,0,0} X) (rulesOf ds) a

def state (a : Obj) (k : EquationStore Tree) (s : Store O) : State (@Values Obj) O :=
  ⟨a,k,s.live,s.label⟩

def contribution (m : Policy) (s : Store O) (f : Event X ds O a) : EquationStore Tree :=
  let v := entered m a [] s
  f.matching X v (f.opened X).take f.selection.taken ++
    f.matching X v (f.opened X).read f.selection.read ++ (f.opened X).tell

theorem information_eq (m : Policy) (k : EquationStore Tree) (s : Store O) (f : Event X ds O a) :
    f.information X (entered m a k s) = k ++ contribution X m s f := by
  change X.applyStore (X.id _) k ++ _ ++ _ ++ _ = _
  rw [Frames.applyStore_id]
  simp only [List.append_assoc,contribution]
  rfl

private theorem matching_congr {I V A : Type} (ps : List A) (is_ : List I) (l r : I → V)
    (same : ∀ i ∈ is_, l i = r i) :
    ps.zipWith (fun p i => (p,l i)) is_ = ps.zipWith (fun p i => (p,r i)) is_ := by
  induction ps generalizing is_ with
  | nil => rfl
  | cons p ps ih =>
    cases is_ with
    | nil => rfl
    | cons i is_ => simp [List.zipWith,same i (.head _),ih is_ (fun _ hm => same _ (.tail _ hm))]

theorem contribution_congr (m : Policy) (s t : Store O) (f : Event X ds O a)
    (same : ∀ i ∈ f.selection.taken ++ f.selection.read,
      (entered m a [] s).label i = (entered m a [] t).label i) :
    contribution X m s f = contribution X m t f := by
  unfold contribution Firing.matching Firing.row
  simp only [Extensions.identity,Frames.act_id]
  rw [matching_congr _ f.selection.taken _ (entered m a [] t).label
        (fun i h => same i (List.mem_append_left _ h)),
      matching_congr _ f.selection.read _ (entered m a [] t).label
        (fun i h => same i (List.mem_append_right _ h))]

/-- At the same visible contents and opening, extra equations restrict
solutions. Joint consistency and freshness at the enlarged knowledge are
essential; the old checks, including negative checks, need not be rerun. -/
theorem strengthen (m : Policy) (s : Store O) (k more : EquationStore Tree) (f : Event X ds O a)
    (ok : f.Admits X (entered m a k s)) (fresh : f.Fresh X (entered m a (k++more) s))
    (joint : X.Solvable (a := a) ((k++more) ++ contribution X m s f)) :
    f.Admits X (entered m a (k++more) s) := by
  refine ⟨⟨fresh,ok.1.2⟩,ok.2.1,by rw [information_eq]; exact joint,?_⟩
  intro b σ model
  apply ok.2.2.2 b σ
  rw [information_eq] at model ⊢
  obtain ⟨first,own⟩ := (Frames.models_append (X := X) σ _ _).mp model
  exact (Frames.models_append (X := X) σ _ _).mpr ⟨((Frames.models_append (X := X) σ _ _).mp first).1,own⟩

/-- A stable selection for the identity extension follows from resource
availability. No assumption of identity for the *opening* or solver. -/
theorem stable_of_admitted (m : Policy) (k : EquationStore Tree) (s : Store O) (f : Event X ds O a)
    (h : f.Admits X (entered m a k s)) : stableSelection X (state a k s) m f := by
  intro o p member
  have inside : Slot.site (o,p) ∈ (entered m a k s).present := by
    rcases List.mem_append.mp member with ht | hr
    · exact h.2.1.taken_subset (List.mem_toFinset.mpr ht)
    · exact h.2.1.kept_subset (List.mem_toFinset.mpr hr)
  have ex := ((site_iff m (state a k s) o p).mp inside).2
  change probe m (X.act (X.id _) (s.label o)) p = some (X.act (X.id _)
    ((probe m (s.label o) p).getD (.leaf [])))
  rw [Frames.act_id,Frames.act_id]
  cases hit : probe m (s.label o) p with
  | none => change (probe m (s.label o) p).isSome = true at ex; simp [hit] at ex
  | some t => rfl

structure Prepared (X : Frames (@Values Obj) H) (ds : Rules Obj) (O : Type) [DecidableEq O] (a : Obj) where
  event : Event X ds O a
  clause : Clause Obj
  captures : List Captured
  edits : List (Write O)
  member : clause ∈ ds.clauses
  specialized : event.rule = clause.specialize captures
  literals : ∀ v ∈ captures, X.act event.opening v.value = v.value ∧ ∀ b (σ : H a b), X.act σ v.value = v.value
  placement : placed event.selection.taken clause.outputs event.selection.made = true
  plan : writes? event.selection (event.opened X).produce = some edits

def Ready (m : Policy) (k : EquationStore Tree) (s : Store O) (p : Prepared X ds O a) :=
  p.clause.Checked m ds.symbols (state a k s) p.event.selection p.captures ∧ p.event.Admits X (entered m a k s)

theorem fires_of_ready (m : Policy) (k : EquationStore Tree) (s t : Store O) (p : Prepared X ds O a)
    (can : Write O → Bool) (ready : Ready X m k s p) (run : Batch can s p.edits t) :
    Fires (E := Extensions.identity.{0,0,0,0} X) (.parts m ds) X (state a k s)
      (state a (k ++ contribution X m s p.event) t) can := by
  refine ⟨p.event,p.clause,p.captures,p.edits,t,p.member,p.specialized,ready.1,p.literals,
    p.placement,ready.2,stable_of_admitted X m k s p.event ready.2,p.plan,?_,?_⟩
  · simpa only [state,Extensions.identity,Frames.act_id] using (batch_exact ..).mpr run
  · exact congrArg (fun know => state a know t) (information_eq X m k s p.event).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange
