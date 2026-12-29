module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionCover

/-!
# Projecting a group before or after substitution

A name can be hidden from the requests without being removed from
the common declaration context. Projection retains the original
order, repetitions and the bracketing of surviving observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope.Group.Projection

open Cover

variable {H : Type} {n m : Nat}

def combine : Option (Grouped H n) → Option (Grouped H n) → Option (Grouped H n)
  | none, b => b
  | a, none => a
  | some l, some r => some (.both l r)

def select (p : Reading H n → Bool) : Grouped H n → Option (Grouped H n)
  | .one c => if p c then some (.one c) else none
  | .both l r => combine (select p l) (select p r)

def rows (a : Option (Grouped H n)) : List (Reading H n) :=
  a.toList.flatMap Grouped.entries


variable {p r : Reading H n → Bool} {q : Reading H m → Bool}
    {a b : Grouped H n} {σ : Sub H n m}

theorem rows_combine (l r : Option (Grouped H n)) :
    rows (combine l r) = rows l ++ rows r := by
  cases l <;> cases r <;> simp [combine,rows,Grouped.entries]

theorem selected (p : Reading H n → Bool) (a : Grouped H n) :
    rows (select p a) = a.entries.filter p := by
  induction a with
  | one x => cases h : p x <;> simp [select,h,rows,Grouped.entries]
  | both l r left right =>
    rw [select,rows_combine,left,right,Grouped.entries,List.filter_append]

theorem rows_move (σ : Sub H n m) (l : Option (Grouped H n)) :
    rows (l.map (move σ)) = (rows l).map (inst σ) := by
  cases l <;> simp [rows,move_entries]

theorem compose (p r : Reading H n → Bool) (a : Grouped H n) :
    (select p a).bind (select r) = select (fun x => p x && r x) a := by
  induction a with
  | one x => cases h : p x <;> simp [select,h]
  | both l t left right =>
    rw [select,select,← left,← right]
    cases select p l <;> cases select p t <;> try rfl
    rename_i node
    change select r node = combine (select r node) none
    cases select r node <;> rfl

theorem restrict_observation [DecidableEq H]
    {has checks : Tm H n → Tm H n → Prop}
    {opens : Tm H n → Tm H n → Tm H (n+1) → Prop}
    (seen : Observations has opens checks a.source a.shape a.heads a.report)
    (choice : select p a = some b) :
    Observations has opens checks b.source b.shape b.heads b.report := by
  apply submit
  intro c e
  have h : c ∈ rows (select p a) := by simp [choice,rows,e]
  rw [selected] at h
  exact (valid_iff a).mp seen c (List.mem_filter.mp h).1


theorem move_select (agree : ∀ c ∈ a.entries, p c = q (inst σ c)) :
    (select p a).map (move σ) = select q (move σ a) := by
  induction a with
  | one x =>
    simp [select,move,agree x List.mem_cons_self]
  | both l t left right =>
    have hl := left fun x e => agree x (List.mem_append_left _ e)
    have ht := right fun x e => agree x (List.mem_append_right _ e)
    rw [select,move,select,← hl,← ht]
    cases select p l <;> cases select p t <;> rfl

/-- Even equality of the ordered rows, ignoring the binary grouping,
forces agreement at *each original occurrence*. A collision does not
license giving one of the occurrences to the other client. -/
theorem rows_iff :
    rows ((select p a).map (move σ)) = rows (select q (move σ a)) ↔
      ∀ c ∈ a.entries, p c = q (inst σ c) := by
  refine ⟨?_,fun h => congrArg rows (move_select h)⟩
  intro same
  rw [rows_move, selected, selected, move_entries] at same
  have sub : (a.entries.filter p).filter (q ∘ inst σ) = a.entries.filter p := by
    apply List.filter_eq_self.mpr
    intro x h
    have mem : inst σ x ∈ (a.entries.map (inst σ)).filter q := by
      rw [← same]
      exact List.mem_map.mpr ⟨x,h,rfl⟩
    exact (List.mem_filter.mp mem).2
  have back : ((a.entries.filter (q ∘ inst σ)).filter p).length =
      (a.entries.filter (q ∘ inst σ)).length := by
    rw [List.filter_comm,sub]
    rw [List.filter_map] at same
    simpa only [List.length_map] using congrArg List.length same
  intro x e
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => List.filter_eq_self.mp sub x (List.mem_filter.mpr ⟨e,h⟩),
    fun h => List.length_filter_eq_length_iff.mp back x (List.mem_filter.mpr ⟨e,h⟩)⟩


variable [DecidableEq H]

/-- Send every image having a selected preimage. This is the least
choice that does not lose any selected occurrence. -/
def possible (σ : Sub H n m) (a : Grouped H n) (p : Reading H n → Bool)
    (y : Reading H m) : Bool :=
  decide (y ∈ (a.entries.filter p).map (inst σ))

/-- Withhold a reading whenever even one preimage is withheld. -/
def safe (σ : Sub H n m) (a : Grouped H n) (p : Reading H n → Bool)
    (y : Reading H m) : Bool :=
  !possible σ a (fun x => !p x) y

theorem allows_iff :
    (∀ y, possible σ a p y = true → q y = true) ↔
      ∀ x ∈ a.entries, p x = true → q (inst σ x) = true := by
  simp only [possible,decide_eq_true_eq,List.mem_map,List.mem_filter]
  constructor
  · intro h x mem ok
    exact h _ ⟨x,⟨mem,ok⟩,rfl⟩
  · rintro h _ ⟨x,⟨mem,ok⟩,rfl⟩
    exact h x mem ok

theorem safe_iff :
    (∀ y, q y = true → safe σ a p y = true) ↔
      ∀ x ∈ a.entries, q (inst σ x) = true → p x = true := by
  rw [← show (∀ y, possible σ a (fun x => !p x) y = true → (!q y) = true) ↔
          (∀ x ∈ a.entries, q (inst σ x) = true → p x = true) from by
       rw [allows_iff]
       refine forall_congr' fun x => forall_congr' fun _ => ?_
       cases p x <;> cases q (inst σ x) <;> decide]
  unfold safe
  refine forall_congr' fun y => ?_
  cases q y <;> cases possible σ a (fun x => !p x) y <;> decide


/-- A reader seeing only the substituted reading can implement
the original choice exactly iff that choice was constant on every
fibre actually present. No global injectivity assumption is needed. -/
theorem descends_iff :
    (∃ q, rows ((select p a).map (move σ)) = rows (select q (move σ a))) ↔
      ∀ x ∈ a.entries, ∀ y ∈ a.entries, inst σ x = inst σ y → p x = p y := by
  constructor
  · rintro ⟨choice,equal⟩ x hx y hy same
    have agree := rows_iff.mp equal
    exact (agree x hx).trans ((congrArg choice same).trans (agree y hy).symm)
  intro stable
  refine ⟨possible σ a p,rows_iff.mpr ?_⟩
  intro x hx
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact (allows_iff (a := a) (σ := σ) (p := p) (q := possible σ a p)).mp
      (fun _ h => h) x hx
  · intro h
    obtain ⟨y,hit,same⟩ := List.mem_map.mp (of_decide_eq_true h)
    obtain ⟨hy,kept⟩ := List.mem_filter.mp hit
    exact (stable x hx y hy same.symm).trans kept

omit [DecidableEq H] in
/-- If a post-substitution reader can match even the list of
answers, that same reader also preserves the surviving grouping. -/
theorem coherent :
    rows ((select p a).map (move σ)) = rows (select q (move σ a)) ↔
      (select p a).map (move σ) = select q (move σ a) :=
  ⟨fun h => move_select (rows_iff.mp h),congrArg rows⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope.Group.Projection
