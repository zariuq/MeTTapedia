module

public import Mettapedia.GSLT.Compilation.Correctness.InferenceVisits

/-!
# Replay of operation groups at every checked site

When sort inference records a use, its arguments refer to positions in
the telescope allocated at that use. Later allocations only extend the
telescope. Every assignment accepted by formation therefore supplies all
the groups needed by the independent replay of operation occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortEvidence

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Unification (Open)
open SortInference
open ParametricDecode (Declarations Rule)

variable {H : Sorts} {V : Type} {α β : Type}

def Allocated (p : Problem H V) : Prop :=
  ∀ u ∈ p.uses, ∀ field ∈ u.arguments, ∃ i < p.next, field.2 = Ty.param (.inr i)

private def Keeps (m : Check H V α) : Prop :=
  ∀ p q x, Allocated p → m.run p = .ok (x,q) → Allocated q

private theorem fixed {p q : Problem H V} (same : q.uses = p.uses)
    (bound : p.next ≤ q.next) (ok : Allocated p) : Allocated q := by
  intro u mem field here
  obtain ⟨i,lt,e⟩ := ok u (same ▸ mem) field here
  exact ⟨i,lt.trans_le bound,e⟩

private theorem good_bind {m : Check H V α} {f : α → Check H V β}
    (first : Keeps m) (then_ : ∀ x, Keeps (f x)) : Keeps (m >>= f) := by
  intro p q y h run
  rw [StateT.run_bind] at run
  obtain ⟨⟨x,r⟩,one,two⟩ := ModuleGrammar.Proofs.linked run
  exact then_ x r q y (first p r x h one) two

private theorem good_pure (x : α) : Keeps (H := H) (V := V) (pure x) := by
  intro p q y ok h
  cases h
  exact ok

private theorem good_error (msg : String) : Keeps (H := H) (V := V) (α := α) (throw msg) := by
  intro p q a _ h
  contradiction

private theorem good_get : Keeps (H := H) (V := V) (α := Problem H V) get := by
  intro p q y ok h
  cases h
  exact ok

private theorem good_modify {f : Problem H V → Problem H V}
    (h : ∀ p, (f p).uses = p.uses) (k : ∀ p, p.next ≤ (f p).next) :
    Keeps (modify f) := by
  intro p q y ok ran
  cases ran
  exact fixed (h p) (k p) ok

private theorem good_map {xs : List α} {f : α → Check H V β}
    (keep : ∀ x ∈ xs, Keeps (f x)) : Keeps (xs.mapM f) := by
  induction xs with
  | nil => exact good_pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact good_bind (keep x List.mem_cons_self) fun _ =>
      good_bind (ih fun y hy => keep y (List.mem_cons_of_mem _ hy)) fun _ => good_pure _

private theorem good_loop {f : α → β → Check H V (ForInStep β)}
    (keep : ∀ x y, Keeps (f x y)) (xs : List α) (start : β) :
    Keeps (forIn xs start f) := by
  induction xs generalizing start with
  | nil => exact good_pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply good_bind (keep _ _)
    intro step
    cases step
    · exact good_pure _
    · exact ih _

private theorem allocates {F : Type → Type} (label : String) (s : Scheme H F) (op : Bool) :
    Keeps (V := V) (arguments label s op) := by
  intro p q f ok ran
  cases ran
  intro u mem pair here
  rcases List.mem_cons.mp mem with rfl | old
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp here
    exact ⟨_,Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr x.property) _,rfl⟩
  · obtain ⟨i,lt,eq⟩ := ok u old pair here
    exact ⟨i,lt.trans_le (Nat.le_add_right ..),eq⟩


private theorem good_lift (a : Except String α) : Keeps (H := H) (V := V) (liftM a) := by
  intro p q x ok ran
  cases a with
  | error => contradiction
  | ok => cases ran; exact ok

private theorem good_unique (label : String) (entries : List α) :
    Keeps (H := H) (V := V) (SortInference.unique label entries) := by
  unfold SortInference.unique
  split <;> first | exact good_pure _ | exact good_error _

private theorem good_fresh : Keeps (H := H) (V := V) fresh := by
  intro p q x ok ran
  cases ran
  exact fixed (p := p) rfl (Nat.le_succ _) ok

private theorem good_require (x y : Open H V) : Keeps (require x y) := by
  apply good_modify <;> intro <;> rfl

private theorem good_fail (msg : String) (f : α → Check H V β) :
    Keeps (throw msg >>= f) := by
  intro p q y _ run
  contradiction

local macro "preserve_step" : tactic => `(tactic|
  first
    | assumption
    | exact good_pure _
    | exact good_fail _ _
    | exact good_error _
    | exact good_get
    | exact good_fresh
    | exact good_require ..
    | exact good_lift _
    | exact good_unique ..
    | exact allocates ..
    | (apply good_modify <;> intro <;> rfl)
    | apply good_bind
    | apply good_loop
    | (intro)
    | (dsimp only)
    | (split))

local macro "preserve" : tactic => `(tactic| with_reducible repeat' preserve_step)

private theorem good_fields (label : String) (fs : List (Mettapedia.GSLT.LanguageDef.Parametric.Field
    (Open H V))) (args : List Pattern) (ts : List (Open H V)) :
    Keeps (checkFields label fs args ts) := by
  unfold checkFields
  preserve

private theorem good_constructor (Γ : Context H V) (label : String) (op : Bool) :
    Keeps (constructor Γ label op) := by
  unfold constructor
  preserve

private theorem good_application (ts : List (Open H V)) : Keeps (application ts) := by
  unfold application
  preserve

private theorem good_visit (Γ : Context H V) (x : String) : Keeps (visit Γ x) := by
  unfold visit noteScope
  preserve

private theorem good_opening (n : Nat) (p : Pattern) : Keeps (H := H) (V := V) (noteOpening n p) := by
  unfold noteOpening
  preserve

local macro "walk" : tactic => `(tactic|
  with_reducible repeat' first
    | exact good_visit ..
    | exact good_fields ..
    | exact good_constructor ..
    | exact good_application _
    | exact good_opening ..
    | apply good_map
    | preserve_step)

private theorem good_descend {tail : Context H V → String → Open H V → Check H V Unit}
    (keep : ∀ Γ x a, Keeps (tail Γ x a)) (Γ : Context H V) (p : Pattern) :
    Keeps (descend tail Γ p) := by
  induction Γ, p using descend.induct
    (motive_2 := fun Γ ps => Keeps (descendList tail Γ ps)) <;>
      first | rw [descend] | rw [descendList]
  all_goals walk
  all_goals apply_assumption

private theorem good_remainder (Γ : Context H V) (x : String) (a : Open H V) :
    Keeps (remainder Γ x a) := by
  unfold remainder
  have term := good_descend (H := H) (V := V)
    (tail := fun _ _ _ => throw "open argument of a remainder") (fun _ _ _ => good_error _)
  walk
  exact term _ _

private theorem good_term (Γ : Context H V) (p : Pattern) : Keeps (term Γ p) :=
  good_descend good_remainder _ _

private theorem good_call (Γ : Context H V) (j : Judgments.Call) : Keeps (call Γ j) := by
  unfold call
  walk
  exact good_term _ _

private theorem good_hypotheses (Γ : Context H V) (ps : List (ParametricDecode.Hypothesis (Ty H V))) :
    Keeps (hypotheses Γ ps) := by
  induction Γ, ps using hypotheses.induct (motive_1 := fun Γ p => Keeps (hypothesis Γ p)) <;>
    first | rw [hypothesis] | rw [hypotheses]
  case case7 Γ xs x p t found ih =>
    rw [found]
    unfold noteScope
    preserve
  case case8 Γ xs x p missing =>
    cases eq : (lookup Γ xs).bind element? with
    | none => exact good_error _
    | some t => exact (missing t eq).elim
  all_goals
    with_reducible repeat' first
      | exact good_call ..
      | exact good_term ..
      | (unfold transition)
      | (unfold noteScope)
      | preserve_step

private theorem good_initial (Γ : Context H V) (r : Rule (Ty H V)) : Keeps (initialIn Γ r) := by
  unfold initialIn
  with_reducible repeat' first
    | exact good_hypotheses ..
    | exact good_term ..
    | exact good_call ..
    | (unfold transition)
    | preserve_step

private theorem good_specialize (a : ParametricDecode.InstanceAt (Ty H V)) :
    Keeps (specialize a) := by
  unfold specialize
  preserve

private theorem collected {d : Declarations H} {r : Rule (Ty H V)} {p : Problem H V}
    (read : collect d r = .ok p) : Allocated p := by
  let init : Problem H V := {tails := r.tails}
  let action : Check H V Unit := do
    initial d r
    for a in r.instances do specialize a
  have keep : Keeps action := by
    unfold action initial
    with_reducible repeat' first | exact good_initial .. | exact good_specialize _ | preserve_step
  change (do
    let (_,q) ← action.run init
    unless q.tails.consumed do throw "unused collection remainder"
    pure {q with constraints := q.openingEquations ++ q.constraints}) = .ok p at read
  obtain ⟨⟨_,q⟩,ok,h⟩ := ModuleGrammar.Proofs.linked read
  dsimp only at h
  split at h
  · obtain rfl := Except.ok.inj h
    exact keep init q _ (by simp [Allocated,init]) ok
  · contradiction

/-- All recorded uses of a successfully collected rule have arguments
from its own telescope, at any choice of endpoint constraints. -/
theorem allocated [DecidableEq V] {d : Declarations H} {r : Rule (Ty H V)}
    {p : Problem H V} {where_ : Position} (read : constraints d r where_ = .ok p) :
    Allocated p := by
  unfold constraints at read
  cases h : collect d r with
  | error msg => rw [h] at read; contradiction
  | ok q =>
    rw [h] at read
    obtain rfl : q.atPosition where_ = p := Except.ok.inj read
    exact collected (p := q) h

open Unification (close? close?_iff)

private theorem total {xs : List α} {f : α → Option β} (ok : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,first⟩ := ok x List.mem_cons_self
    obtain ⟨rest,next⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    exact ⟨a :: rest,by simp [List.mapM_cons,first,next]⟩

theorem Allocated.reads {p : Problem H V} (ok : Allocated p) {ts : List (Ty H V)}
    (len : ts.length = p.next) :
    ∃ uses, p.uses.reverse.mapM (readUse (assignment ts)) = some uses := by
  apply total
  intro u mem
  have fields : ∃ fs, u.arguments.mapM (fun pair => do
      return (pair.1, ← close? (Unification.apply (assignment ts) pair.2))) = some fs := by
    apply total
    intro field here
    obtain ⟨i,lt,eq⟩ := ok u (List.mem_reverse.mp mem) field here
    have inside : i < ts.length := lt.trans_eq len.symm
    have fixed : close? (Unification.apply (assignment ts) field.2) = some ts[i] := by
      rw [close?_iff,eq]
      change assignment ts i = _
      simp [assignment,inside]
    exact ⟨(field.1,ts[i]),by simp [fixed]⟩
  obtain ⟨fs,seen⟩ := fields
  exact ⟨⟨u.label,fs⟩,by simp only [readUse,seen]; rfl⟩

private theorem order {xs : List (Use (Open H V))} {ys : List (Use (Ty H V))}
    (spelling : V → String) {σ : Unification.Assignment H V}
    (seen : xs.mapM (readUse σ) = some ys) :
    (ys.map (project spelling)).map (fun g => (g.1,g.2.length)) =
      xs.map (fun u => (u.label,u.arguments.length)) := by
  have matched := List.mapM_eq_some_iff_forall₂.mp seen
  clear seen
  induction matched with
  | nil => rfl
  | @cons u v _ _ head _ ih =>
    unfold readUse at head
    obtain ⟨fs,fields,out⟩ := Option.bind_eq_some_iff.mp head
    cases Option.some.inj out
    have size := (List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp fields)).1
    simp only [List.map_cons,project,List.length_map,ih,size]

/-- Every checked assignment replays. The resulting labels and the
number of arguments at each use agree in order, even for repeats. -/
theorem replay_ordered (d : Declarations H) (t : FamilyFormation.Site d) :
    ∃ gs, replayRule d (d.rules.get t.position) t.arguments = .ok gs ∧
      ∀ p, constraints d (d.rules.get t.position).body = .ok p →
        gs.map (fun g => (g.1,g.2.length)) =
          p.uses.reverse.map (fun u => (u.label,u.arguments.length)) := by
  obtain ⟨⟨p,read,valid⟩,typed⟩ := (FamilyFormation.validate_iff ..).mp t.checked
  obtain ⟨uses,seen⟩ := (allocated read).reads valid.1
  have ok := (FamilyFormation.solved_iff ..).mp valid
  refine ⟨uses.map (project Subtype.val),?_,?_⟩
  · simp only [replayRule,read,groups,ok,seen,typed,ite_true,bind,Except.bind,pure,Except.pure]
  · intro q another
    obtain rfl := Except.ok.inj (read.symm.trans another)
    exact order _ seen

theorem replay_site (d : Declarations H) (t : FamilyFormation.Site d) :
    ∃ gs, replayRule d (d.rules.get t.position) t.arguments = .ok gs :=
  (replay_ordered d t).imp fun _ h => h.1

theorem replay_iff (d : Declarations H) (i : FamilyFormation.Position d)
    (ts : FamilyFormation.Arguments d i) :
    (∃ gs, replayRule d (d.rules.get i) ts = .ok gs) ↔
      ∃ b, FamilyFormation.Formed d i ts b := by
  constructor
  · rintro ⟨gs,ok⟩
    unfold replayRule at ok
    obtain ⟨p,read,next⟩ := ModuleGrammar.Proofs.linked ok
    obtain ⟨_,accepted,next⟩ := ModuleGrammar.Proofs.linked next
    obtain ⟨body,typed,_⟩ := ModuleGrammar.Proofs.linked next
    refine ⟨body,⟨p,read,(FamilyFormation.solved_iff ..).mpr ?_⟩,typed⟩
    by_contra refused
    simp only [groups,ite_eq_right refused] at accepted
    contradiction
  · rintro ⟨b,ok⟩
    exact replay_site d ⟨i,ts,b,(FamilyFormation.validate_iff ..).mpr ok⟩

#print axioms allocated
#print axioms replay_ordered
#print axioms replay_iff

end Mettapedia.GSLT.Compilation.Correctness.SortEvidence

namespace Mettapedia.GSLT.Compilation.Correctness.InferenceVisits

theorem Visit.replays {s : ModuleGrammar.Proofs.Assembly} {i : Position s} (v : Visit s i) :
    ∃ gs, v.replay = .ok gs := SortEvidence.replay_site _ v.site

#print axioms Visit.replays

end Mettapedia.GSLT.Compilation.Correctness.InferenceVisits
