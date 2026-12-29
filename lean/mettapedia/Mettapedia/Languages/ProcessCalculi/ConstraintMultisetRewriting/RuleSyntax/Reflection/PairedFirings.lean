module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Beside

/-!
# An inside firing and an outside firing

Each copy has a distinct identifier. It is reserved on the outside as
long as the corresponding transform is available. The only other
difference in the two selections is the self-clause. Consequently the
same opening, selection of data, and claimed answers to collections
work on both sides. A one-shot transform retires just the chosen copy.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.Pair

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled mem_fire)

universe u v w e i
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {O : Type i} {E : Extensions.{u,w,e} Hom}
  {L : Language X} {t : Transform X} [DecidableEq O] (p : Pair L O)
  (d : t.Choice O E p.frame)

theorem enabled_iff (s : Finset O) (c : Selection O) :
    Enabled (fun _ : O => ()) s (c.commit (T := Unit)) ↔
      (∀ o ∈ c.taken, o ∈ s) ∧ (∀ o ∈ c.read, o ∈ s) ∧
      (∀ o ∈ c.taken, o ∉ c.read) ∧ (∀ o ∈ c.made, o ∉ s) := by
  constructor
  · intro h
    exact ⟨fun _ m => h.taken_subset (List.mem_toFinset.mpr m),
      fun _ m => h.kept_subset (List.mem_toFinset.mpr m),
      fun _ m n => Finset.disjoint_left.mp h.apart (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr n),
      fun _ m => Finset.disjoint_left.mp h.fresh (List.mem_toFinset.mpr m)⟩
  · rintro ⟨take, read, apart, fresh⟩
    exact ⟨fun _ m => take _ (List.mem_toFinset.mp m), fun _ m => read _ (List.mem_toFinset.mp m),
      Finset.disjoint_left.mpr fun _ m n => apart _ (List.mem_toFinset.mp m) (List.mem_toFinset.mp n),
      Finset.disjoint_left.mpr fun _ m => fresh _ (List.mem_toFinset.mp m), fun _ m => nomatch m⟩

omit [DecidableEq O] in
theorem selected {α : Type*} {xs : List α} {os : List O} (length : xs.length = os.length)
    {o : O} (m : o ∈ os) : ∃ x, (x,o) ∈ xs.zip os := by
  have inside : o ∈ (xs.zip os).map Prod.snd := by rw [List.map_snd_zip length.ge]; exact m
  obtain ⟨⟨x,o'⟩,pair,eq⟩ := List.mem_map.mp inside
  obtain rfl : o' = o := eq
  exact ⟨x,pair⟩

def Avoids : Prop :=
  (∀ o ∈ d.selection.taken, o ∉ p.hidden) ∧ (∀ o ∈ d.selection.read, o ∉ p.hidden)

def Reserved : Prop := ∀ o ∈ d.selection.made, o ∉ p.hidden

theorem avoids_outside (ad : d.beside.Admits X p.outside) : p.Avoids d :=
  ⟨fun _ h => Finset.disjoint_left.mp p.apart (ad.2.1.taken_subset (List.mem_toFinset.mpr h)),
   fun _ h => Finset.disjoint_left.mp p.apart (ad.2.1.kept_subset (List.mem_toFinset.mpr h))⟩

theorem lengths (shapes : d.firing.Shapes X p.inside) :
    t.rule.body.take.length = d.selection.taken.length ∧
      t.rule.body.read.length = d.selection.read.length := by
  have length := shapes.2.2.2
  cases h : t.mode <;>
    simp only [Transform.Choice.firing, Transform.stored, Transform.Choice.withOwn, h,
      List.length_cons, Nat.succ.injEq] at length <;> exact ⟨length.1,length.2.1⟩

/-- An inside firing cannot use another copy of a transform as data. -/
theorem avoids_inside (patterns : DataPatterns L t.rule) (self : p.label d.own = t.atom p.frame)
    (ad : d.firing.Admits X p.inside) : p.Avoids d := by
  obtain ⟨b, σ, solution⟩ := ad.2.2.1
  have solved := ((p.information d self).models σ).mp solution
  have lens := p.lengths d ad.1
  constructor
  · intro o mem hidden
    have length : (d.beside.opened X).take.length = d.selection.taken.length :=
      by simp [Firing.opened, RuleInstance.map, Transform.Choice.beside, lens.1]
    obtain ⟨x, pair⟩ := selected length mem
    have matched := d.beside.take_solved (s := p.outside) solved pair
    obtain ⟨term, inside, eq⟩ := List.mem_map.mp (List.of_mem_zip pair).1
    have data : Data L x := by rw [← eq]; exact Data.act (patterns.take term inside) d.opening
    have bad := p.rejects (Data.act data σ) (X.comp σ (E.weaken d.ext)) hidden
    erw [X.act_comp] at bad
    exact bad matched
  · intro o mem hidden
    have length : (d.beside.opened X).read.length = d.selection.read.length :=
      by simp [Firing.opened, RuleInstance.map, Transform.Choice.beside, lens.2]
    obtain ⟨x, pair⟩ := selected length mem
    have matched := d.beside.read_solved (s := p.outside) solved pair
    obtain ⟨term, inside, eq⟩ := List.mem_map.mp (List.of_mem_zip pair).1
    have data : Data L x := by rw [← eq]; exact Data.act (patterns.read term inside) d.opening
    have bad := p.rejects (Data.act data σ) (X.comp σ (E.weaken d.ext)) hidden
    erw [X.act_comp] at bad
    exact bad matched

theorem shapes (own : d.own ∈ p.hidden) (away : p.Avoids d) :
    d.firing.Shapes X p.inside ↔ d.beside.Shapes X p.outside := by
  unfold Firing.Shapes
  refine and_congr (p.fresh d) ?_
  have spare : d.own ∉ d.selection.taken := fun mem => away.1 d.own mem own
  cases h : t.mode <;>
    simp [Transform.Choice.firing, Transform.Choice.beside, Transform.stored,
      Transform.Choice.withOwn, h, spare]

theorem resources (own : d.own ∈ p.hidden) (away : p.Avoids d) :
    Enabled (fun _ : O => ()) p.inside.present (d.firing.selection.commit (T := Unit)) ↔
      Enabled (fun _ : O => ()) p.outside.present (d.beside.selection.commit (T := Unit)) ∧
        p.Reserved d := by
  rw [enabled_iff, enabled_iff]
  have taken : d.own ∉ d.selection.taken := fun m => away.1 _ m own
  have read : d.own ∉ d.selection.read := fun m => away.2 _ m own
  cases h : t.mode <;>
    simp only [inside, outside, Transform.Choice.firing, Transform.Choice.beside,
      Transform.Choice.withOwn, Reserved, h, List.mem_cons, Finset.mem_union, forall_eq_or_imp,
      not_or, forall_and, own, read, or_true, not_false_eq_true, true_and] <;> grind [Avoids]

/-- At a reserved copy of a transform, every choice is admitted inside
exactly when the ordinary transform admits it beside the space and the
allocation stays out of the reserved identifiers. -/
theorem admits (patterns : DataPatterns L t.rule) (own : d.own ∈ p.hidden)
    (self : p.label d.own = t.atom p.frame) :
    d.firing.Admits X p.inside ↔ d.beside.Admits X p.outside ∧ p.Reserved d := by
  have info := p.information d self
  constructor
  · intro ad
    have away := p.avoids_inside d patterns self ad
    obtain ⟨enabled,reserved⟩ := (p.resources d own away).mp ad.2.1
    obtain ⟨b,σ,solved⟩ := ad.2.2.1
    exact ⟨⟨(p.shapes d own away).mp ad.1, enabled, ⟨b, σ, (info.models σ).mp solved⟩,
      fun _ τ h => (p.holds d patterns τ).mp (ad.2.2.2 _ τ ((info.models τ).mpr h))⟩, reserved⟩
  · rintro ⟨ad,reserved⟩
    have away := p.avoids_outside d ad
    obtain ⟨b,σ,solved⟩ := ad.2.2.1
    exact ⟨(p.shapes d own away).mpr ad.1, (p.resources d own away).mpr ⟨ad.2.1,reserved⟩,
      ⟨b, σ, (info.models σ).mpr solved⟩,
      fun _ τ h => (p.holds d patterns τ).mpr (ad.2.2.2 _ τ ((info.models τ).mp h))⟩

/-- A one-shot copy disappears from the inventory. -/
def remaining (hidden : Finset O) (own : O) : Mode → Finset O
  | .await => hidden.erase own
  | .whenever => hidden

theorem remaining_subset (hidden : Finset O) (own : O) (m : Mode) :
    remaining hidden own m ⊆ hidden := by
  cases m
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.refl _

theorem resulting_slots (own : d.own ∈ p.hidden) (ad : d.beside.Admits X p.outside) :
    (d.firing.result X p.inside).present =
      (d.beside.result X p.outside).present ∪ remaining p.hidden d.own t.mode := by
  have away := p.avoids_outside d ad
  have not_here := Finset.disjoint_right.mp p.apart own
  ext o
  rw [Finset.mem_union]
  erw [mem_fire, mem_fire]
  cases h : t.mode <;>
    simp only [Transform.Choice.firing, Transform.Choice.withOwn, Transform.Choice.beside, inside,
      outside, h, remaining, Selection.commit, Finset.mem_union, Finset.mem_erase, List.mem_toFinset,
      List.mem_cons] <;> grind [Avoids]

theorem resulting_labels :
    (d.firing.result X p.inside).label = (d.beside.result X p.outside).label := by
  cases h : t.mode <;>
    simp only [Firing.result, Firing.opened, RuleInstance.map, inside, outside,
      Transform.Choice.firing, Transform.Choice.withOwn, Transform.Choice.beside, Transform.stored, h] <;> rfl

/-- The two results are again a pair. This transports the entire knowledge,
not only one solution chosen for this firing. -/
def after (self : p.label d.own = t.atom p.frame) (reserved : p.Reserved d) : Pair L O where
  frame := E.target d.ext
  label := (d.beside.result X p.outside).label
  present := (d.beside.result X p.outside).present
  hidden := remaining p.hidden d.own t.mode
  apart := by
    refine Finset.disjoint_left.mpr fun o mem h => ?_
    have old := remaining_subset _ _ _ h
    rcases mem_fire.mp mem with ⟨here,_⟩ | made
    · exact Finset.disjoint_left.mp p.apart here old
    · exact reserved o (List.mem_toFinset.mp made) old
  plain := d.beside.information X p.outside
  marked := d.firing.information X p.inside
  extra := p.information d self
  code := by
    intro o h
    have old := remaining_subset _ _ _ h
    obtain ⟨r, hr, eq⟩ := p.code o old
    have safe : o ∉ d.beside.selection.made := fun made => reserved _ made old
    refine ⟨r,hr,?_⟩
    erw [d.beside.result_label_other (X := X) (s := p.outside) safe]
    change X.act (E.weaken d.ext) (p.label o) = r.atom _
    rw [eq, r.closed]

theorem results (own : d.own ∈ p.hidden) (self : p.label d.own = t.atom p.frame)
    (ad : d.beside.Admits X p.outside) (reserved : p.Reserved d) :
    (p.after d self reserved).outside = d.beside.result X p.outside ∧
      (p.after d self reserved).inside = d.firing.result X p.inside := by
  refine ⟨rfl, ?_⟩
  have present := p.resulting_slots d own ad
  have labels := p.resulting_labels d
  change State.mk _ _ ((d.beside.result X p.outside).present ∪ remaining p.hidden d.own t.mode)
    (d.beside.result X p.outside).label = _
  erw [← present, ← labels]
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.Pair
