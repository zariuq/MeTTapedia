module

public import Mettapedia.Validation.MeTTa.Relay.MaterialWitness
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyRevision

/-!
# Completeness for the ground constructor fragment

For each supplied constructor witness there are finite depth and
arithmetic bounds for reading its word. This concerns a word in
hand, not the discovery of a witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.MaterialWitness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily IndexedSource Ground
open ProductRecursion (Meter)
open Mettapedia.Languages.MeTTa.Relay

variable {n count : Nat} {Γ : Context 0 n} {axes : List (Axis 0)}
    {roles : Roles 0}


theorem digits_numeral (i : ℕ) :
    digits (ProductRecursion.numeral i) = some ⟨i,rfl⟩ := by
  induction i with
  | zero => simp [ProductRecursion.numeral,digits]
  | succ i ih => simp [ProductRecursion.numeral,digits,ih]

theorem tuple_numerals (xs : List ℕ) :
    tuple (xs.map ProductRecursion.numeral) = some ⟨xs,rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    change tuple (ProductRecursion.numeral i :: l.map ProductRecursion.numeral) = _
    rw [tuple,digits_numeral]
    simp [ih]

variable {label : Fin count → DeclName} {d : Rows roles axes count}

theorem locate_constructor (inj : Function.Injective label) (tag : Fin count) (xs : List Raw) :
    locate label (applyArgs (.const (label tag)) xs) = some ⟨(tag,xs),rfl⟩ := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (List.mem_finRange tag)
  apply List.findSome?_eq_some_iff.mpr
  refine ⟨pre,tag,post,eq,?_,?_⟩
  · simp [Paths.spine_apply,Paths.spine]
  · have nodup := List.nodup_finRange count
    rw [eq,List.nodup_append] at nodup
    intro x h
    have ne : label x ≠ label tag := fun e => nodup.2.2 x h tag List.mem_cons_self (inj e)
    simp [Paths.spine_apply,Paths.spine,ne]

def Returns {P : List ℕ → Prop} (x : Except Stop (Report P)) (want : List ℕ) (extra : ℕ) :=
  ∃ r, x = .ok r ∧ r.result = want ∧ r.remaining = extra

def needed : List Raw → ℕ
  | [] => 0
  | x :: xs => max (height x) (needed xs)

theorem enough (xs : List Raw) (f : Raw) :
    max (height f) (needed xs + 1) ≤ height (applyArgs f xs) := by
  induction xs generalizing f with
  | nil =>
    rw [applyArgs,needed]
    cases f <;> simp [height]
  | cons x xs ih =>
    rw [applyArgs_cons,needed]
    have h := ih (.app f x)
    rw [height] at h
    omega

def Reads (h : ℕ) (want : List ℕ) {P : List ℕ → Prop}
    (read : ℕ → ℕ → Except Stop (Report P)) : Prop :=
  ∃ cost : ℕ, (∀ k ≥ h, ∀ extra : ℕ, Returns (read k (cost+extra)) want extra) ∧
    ∀ k ≥ h, ∀ t < cost, read k t = .error .clock

variable {b : Base.{0} 0} {i : Indices b axes} {e : Values b Γ} {r : Row axes Γ}

def Word (label : Fin count → DeclName) (w : Witness b d i) :=
  Reads (height (w.term label)) (vector b i) (fun k => inspect d label k (w.term label))

def Fields (label : Fin count → DeclName) (s : Supply b d r e i) :=
  Reads (needed (s.terms label)) (vector b i)
    (fun k => gather d label (inspect d label k) r (numbers e) (s.terms label))

theorem finished (target : Target Γ axes) (env : Values b Γ) :
    Fields label (.finish (d := d) (e := env) target) := by
  obtain ⟨cost,spec⟩ := values_exact env target
  refine ⟨cost,?_⟩
  constructor
  case right =>
    intro k _ t h
    have eq := spec t
    rw [ite_eq_right (not_le_of_gt h)] at eq
    dsimp only
    rw [Supply.terms,gather.eq_1]
    split
    · rfl
    · rename_i run; rw [eq] at run; contradiction
  intro k _ extra
  have eq := spec (cost + extra)
  rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left] at eq
  dsimp only
  rw [Supply.terms,gather.eq_1]
  split
  · rename_i h; rw [eq] at h; contradiction
  · rename_i a t h
    rw [eq] at h
    cases h
    exact ⟨_,rfl,rfl,rfl⟩

theorem numbered (x : ℕ) {rest : Row axes (push Γ .number)}
    (s : Supply b d rest (extendValues (k := .number) e ⟨x⟩) i)
    (ih : Fields label s) :
    Fields label (.number (e := e) x s) := by
  obtain ⟨cost,run,short⟩ := ih
  refine ⟨cost,?_⟩
  constructor
  case right =>
    intro k h t lt
    rw [Supply.terms,needed] at h
    have fail := short k (le_trans (le_max_right ..) h) t lt
    dsimp only at fail ⊢
    erw [numbers_extend] at fail
    erw [Supply.terms,gather.eq_2,digits_numeral]
    dsimp only
    erw [fail]
    rfl
  intro k h extra
  rw [Supply.terms,needed] at h
  have ready := run k (le_trans (le_max_right ..) h) extra
  dsimp only at ready ⊢
  erw [numbers_extend] at ready
  obtain ⟨u,ok,ans,left⟩ := ready
  erw [Supply.terms,gather.eq_2,digits_numeral]
  dsimp only
  erw [ok]
  exact ⟨_,rfl,ans,left⟩

theorem subtree (t : Target Γ axes) {rest : Row axes (push Γ .other)}
    (w : Witness b d (t.run e)) (s : Supply b d rest (extendValues (k := .other) e PUnit.unit) i)
    (ih : Word label w) (more : Fields label s) :
    Fields label (.child (e := e) (t := t) w s) := by
  obtain ⟨cl,run,early⟩ := ih
  obtain ⟨cr,tail,late⟩ := more
  obtain ⟨ct,spec⟩ := values_exact e t
  refine ⟨cl+(ct+cr),?_⟩
  constructor
  case right =>
    intro k le fuel lt
    rw [Supply.terms,needed] at le
    dsimp only
    rw [Supply.terms,gather.eq_4]
    by_cases small : fuel < cl
    · have h := early k (le_trans (le_max_left ..) le) fuel small
      dsimp only at h
      rw [h]
      rfl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    obtain ⟨a,ok,ans,left⟩ := run k (le_trans (le_max_left ..) le) m
    dsimp only at ok
    rw [ok]
    simp only [Except.bind,bind]
    split
    · rfl
    · rename_i v f h
      rw [left,spec] at h
      split at h
      · cases h
        rw [dite_eq_left ans]
        have fail := late k (le_trans (le_max_right ..) le) (m-ct) (by omega)
        dsimp only at fail
        erw [numbers_extend] at fail
        erw [fail]
      · contradiction
  intro k le extra
  rw [Supply.terms,needed] at le
  obtain ⟨a,ok,ans,left⟩ := run k (le_trans (le_max_left ..) le) (ct+(cr+extra))
  have ready := tail k (le_trans (le_max_right ..) le) extra
  dsimp only at ok ready ⊢
  erw [numbers_extend] at ready
  obtain ⟨u,last,endAt,saved⟩ := ready
  have eq := spec (ct+(cr+extra))
  rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left] at eq
  rw [Nat.add_assoc,Nat.add_assoc,Supply.terms,gather.eq_4]
  erw [ok]
  simp only [Except.bind,bind]
  split
  · rename_i h; rw [left,eq] at h; contradiction
  · rename_i v f h
    rw [left,eq] at h
    cases h
    rw [dite_eq_left ans]
    erw [last]
    exact ⟨_,rfl,endAt,saved⟩

theorem cited (inj : Function.Injective label) (tag : Fin count)
    (fields : Supply b d (d tag) (available roles b) i)
    (ih : Fields label fields) :
    Word label (Witness.cite tag fields) := by
  obtain ⟨cost,run,short⟩ := ih
  refine ⟨cost,?_⟩
  constructor
  case right =>
    intro k h t lt
    rw [Witness.term] at h
    have lower := le_trans (enough (fields.terms label) (.const (label tag))) h
    cases k with
    | zero => omega
    | succ k =>
      have fail := short k (by omega) t lt
      dsimp only at fail ⊢
      rw [Witness.term,inspect.eq_2]
      simp only [locate_constructor inj]
      have empty : (fun i => i.elim0 : Env roles.context) = numbers (available roles b) := by
        funext i; exact i.elim0
      rw [← empty] at fail
      erw [fail]
      rfl
  intro k h extra
  rw [Witness.term] at h
  have lower := le_trans (enough (fields.terms label) (.const (label tag))) h
  cases k with
  | zero => omega
  | succ k =>
    have ready := run k (by omega) extra
    dsimp only at ready ⊢
    rw [Witness.term,inspect.eq_2]
    simp only [locate_constructor inj]
    have empty : (fun i => i.elim0 : Env roles.context) = numbers (available roles b) := by
      funext i; exact i.elim0
    rw [← empty] at ready
    obtain ⟨r,ok,ans,left⟩ := ready
    erw [ok]
    exact ⟨_,rfl,ans,left⟩

theorem word (inj : Function.Injective label) (w : Witness b d i) : Word label w := by
  refine Witness.rec
    (motive_1 := fun _ p => Word label p)
    (motive_2 := fun _ _ _ l => Fields label l)
    ?_ ?_ ?_ ?_ w
  · intro tag _ fields ih
    exact cited inj tag fields ih
  · intro _ _ env t
    exact finished t env
  · intro _ _ _ _ _ x rest ih
    exact numbered x rest ih
  · intro _ _ _ _ _ t x rest head tail
    exact subtree t x rest head tail

def Eventually (family : DeclName) (d : Rows roles axes count)
    (label : Fin count → DeclName) (t T : Raw) : Prop :=
  ∃ cost : ℕ, ∀ k ≥ height t,
    (∀ visits ≥ cost, (check d label family k visits t T).isOk = true) ∧
    ∀ visits < cost, check d label family k visits t T = .error .clock

theorem eventual (inj : Function.Injective label) (family : DeclName) (w : Witness b d i) :
    Eventually family d label (w.term label)
      (applyArgs (.const family) ((vector b i).map ProductRecursion.numeral)) := by
  obtain ⟨cost,proof,early⟩ := word inj w
  refine ⟨cost,fun k h => ?_⟩
  constructor
  case right =>
    intro t small
    have ran := early k h t small
    dsimp only at ran
    unfold check
    split
    · rename_i eq
      simp [Paths.spine_apply,Paths.spine] at eq
    · rename_i xs eq
      simp [Paths.spine_apply,Paths.spine] at eq
      subst xs
      rw [tuple_numerals]
      simp only [ran,bind,Except.bind]
  intro t enough
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le enough
  obtain ⟨r,ran,ans,_⟩ := proof k h m
  dsimp only at ran
  unfold check
  split
  · rename_i h
    simp [Paths.spine_apply,Paths.spine] at h
  · rename_i xs h
    simp [Paths.spine_apply,Paths.spine] at h
    subst xs
    rw [tuple_numerals]
    simp only [ran,bind,Except.bind,ans,dite_true]
    rfl

open InductionArticle (Article)

theorem names {a : Article} (c : MaterialFormation.Compiled a) :
    Function.Injective (fun tag : MaterialFormation.Case a => a.constructors[tag].label) := by
  have h := c.checked
  unfold InductionArticle.verify at h
  split at h
  · contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.nodup_cons] at h
  have unique : (a.constructors.map InductionArticle.Entry.label).Nodup := h.1.2.2
  intro i j e
  apply Fin.ext
  exact unique.getElem_inj_iff (hi := by simp) (hj := by simp) |>.mp
    (by simpa using e)

open Mettapedia.TypeTheory.MaterialSets.Hypersets

/-- At every compiled declaration, eventual success of this reader
is equivalent to a ground witness with the indicated word and type.
Declarations with parameters are outside this reader. -/
theorem exact_threshold {a : Article} (c : MaterialFormation.Compiled a) (t T : Raw) :
    (∃ limit, (∀ visits ≥ limit, (verify visits t T a c).isOk = true) ∧
      ∀ visits < limit, verify visits t T a c = .error .clock) ↔ Meaning a c t T := by
  constructor
  · rintro ⟨limit,event,_⟩
    have run := event limit le_rfl
    cases eq : verify limit t T a c with
    | error err => rw [eq] at run; contradiction
    | ok evidence => exact evidence.down
  · intro h
    cases a with | mk name count kind cs =>
      cases count with
      | succ => exact False.elim h
      | zero =>
        let model : Base.{0} 0 := .plain Fin.elim0 Catalogue.finite
        obtain ⟨i,w,k,word,_,_⟩ := h model
        subst t
        subst T
        obtain ⟨bound,runs⟩ := eventual (names c) name w
        exact ⟨bound,runs _ le_rfl⟩

/-- The arithmetic bound may change with a program edit. Eventual
replay at the requested root depends precisely on the new endpoints
of the edges visited by this proof, not on all rows in the table. -/
theorem after_edit (f : Edit axes count) (inj : Function.Injective label)
    (name : DeclName) (w : Witness b d i) (j : Indices b axes) :
    Eventually name (f.rows d) label (w.term label)
      (applyArgs (.const name) ((vector b j).map ProductRecursion.numeral)) ↔
      w.boundary.Fits f j := by
  rw [← w.recheck_iff f inj]
  constructor
  · rintro ⟨cost,runs⟩
    have run := (runs _ le_rfl).1 _ (le_refl cost)
    generalize check _ _ _ _ _ _ _ = answer at run
    cases answer with
    | error err => contradiction
    | ok evidence =>
      obtain ⟨k,v,eq,h,_⟩ := evidence.down b
      have keys := congrArg (fun t => Paths.spine name t []) eq
      simp only [Paths.spine_apply,Paths.spine,ite_true,List.append_nil,Option.some.injEq] at keys
      obtain rfl := vector_injective b ((List.map_injective_iff.mpr numeral_injective) keys)
      exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    rw [← h]
    exact eventual inj name v

end Mettapedia.Validation.MeTTa.Relay.MaterialWitness
