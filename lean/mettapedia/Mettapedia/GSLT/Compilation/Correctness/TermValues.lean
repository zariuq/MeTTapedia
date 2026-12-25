module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionValues
public import Mettapedia.GSLT.Compilation.Correctness.DisplayCongruence
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawPreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution

/-!
# Terms that display one another have the same value

A term is evaluated together with the operations that wait for its
value: applications, projections, and operators on collections that
have a law. An operator with a law gathers the values of its members,
and each member is evaluated under the operations that wait for the
collection. The value has one order for the members of a bag and one
list for the members of a set.

If two terms display one another, then in all surroundings either both
have the same value or neither has one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff collOf? collNilName collConsName
  collTag collOf_nil collOf_cons subst_collLit)

namespace Values

variable {n m : Nat}

/-! ### Evaluation -/

/-- An operation that waits for the value of a term. -/
inductive Frame (n : Nat) where
  | arg (x : Term n)
  | first
  | second
  | gather (o : CollectionLaw) (xs : List (Term n))

abbrev Stack (n : Nat) := List (Frame n)

abbrev Evaluator := (n : Nat) → Term n → Stack n → Option (Term n)

/-- Apply a term. A new member of a literal collection takes its place
in the list chosen for the members. -/
noncomputable def join (f x : Term n) : Term n :=
  match f with
  | .app (.app (.const c) a) y => match collOf? collConsName c, unfoldCollLit x with
    | some k, some (j,b,xs) => if j = k ∧ b = a then collLit k a (arrange k (y :: xs)) else .app f x
    | _, _ => .app f x
  | _ => .app f x

/-- These members before an unknown rest. -/
noncomputable def cells (o : CollectionLaw) (vs : List (Term n)) (r : Term n) : Term n :=
  vs.foldr
    (fun v r => join (.app (.app (.const (collConsName o.kind)) (liftClosed o.element)) v) r) r

/-- Complete a term with the values of what surrounds it. -/
noncomputable def rebuild (e : Evaluator) : Term n → Stack n → Option (Term n)
  | t, [] => some t
  | t, .arg x :: K => (e n x []).bind fun v => rebuild e (join t v) K
  | t, .first :: K => rebuild e (.fst t) K
  | t, .second :: K => rebuild e (.snd t) K
  | t, .gather o xs :: K => (xs.mapM fun x => e n x []).bind fun vs =>
      rebuild e (.app (.const o.carrier) (cells o vs t)) K

/-- An operator with a law meets the end or a member of a literal. -/
inductive Visit (n : Nat) where
  | close (k : CollType) (a : Term n) (o : CollectionLaw) (xs : List (Term n)) (K : Stack n)
  | cell (k : CollType) (a x r : Term n) (o : CollectionLaw) (xs : List (Term n)) (K : Stack n)

def visit? (c : DeclName) : Stack n → Option (Visit n)
  | .arg a :: .gather o xs :: K => (collOf? collNilName c).map fun k => .close k a o xs K
  | .arg a :: .arg x :: .arg r :: .gather o xs :: K =>
    (collOf? collConsName c).map fun k => .cell k a x r o xs K
  | _ => none

section Evaluate

variable (L : List CollectionLaw)

/-- No operator with a law is applied to a literal collection. -/
def loose (t : Term n) : Bool := L.all fun o => (o.members? t).isNone

/-- The value of a term at which nothing computes. -/
noncomputable def plug (e : Evaluator) (t : Term n) (K : Stack n) : Option (Term n) :=
  (rebuild e t K).filter (loose L)

noncomputable def constant (e : Evaluator) (c : DeclName) (K : Stack n) : Option (Term n) :=
  match lawAt L c with
  | some o => match K with
    | [] => some (.const c)
    | .arg x :: K => e n x (.gather o [] :: K)
    | _ => none
  | none =>
    if unitIn L c then some (.const c) else
    match visit? c K with
    | some (.close k a o xs K') => (e n a []).bind fun t =>
        if o ∈ L ∧ k = o.kind ∧ t = liftClosed o.element then
          (xs.mapM fun x => e n x K').map o.value
        else plug L e (.const c) K
    | some (.cell k a x r o xs K') => (e n a []).bind fun t =>
        if o ∈ L ∧ k = o.kind ∧ t = liftClosed o.element then
          e n r (.gather o (xs ++ [x]) :: K')
        else plug L e (.const c) K
    | none => plug L e (.const c) K

noncomputable def step (e : Evaluator) : {n : Nat} → Term n → Stack n → Option (Term n)
  | _, .var i, K => plug L e (.var i) K
  | _, .const c, K => constant L e c K
  | _, .head u, [] => some (.head (leveled u))
  | n, .pi a b, [] => (e n a []).bind fun a => (e (n+1) b []).map (.pi a)
  | n, .sigma a b, [] => (e n a []).bind fun a => (e (n+1) b []).map (.sigma a)
  | n, .id a x y, [] =>
    (e n a []).bind fun a => (e n x []).bind fun x => (e n y []).map (.id a x)
  | n, .refl x, [] => (e n x []).map .refl
  | n, .lam b, [] => (e (n+1) b []).map .lam
  | n, .lam b, .arg x :: K => e n (inst0 x b) K
  | n, .pair x y, [] => (e n x []).bind fun x => (e n y []).map (.pair x)
  | n, .pair x _, .first :: K => e n x K
  | n, .pair _ y, .second :: K => e n y K
  | n, .app f x, K => e n f (.arg x :: K)
  | n, .fst p, K => e n p (.first :: K)
  | n, .snd p, K => e n p (.second :: K)
  | _, _, _ => none

/-- Evaluation in this number of rounds. -/
noncomputable def eval : Nat → Evaluator
  | 0 => fun _ _ _ => none
  | k+1 => fun _ => step L (eval k)

end Evaluate

/-! ### Related terms in related surroundings -/

section Over

inductive FrameOver (R : (n : Nat) → Term n → Term n → Prop) : Frame n → Frame n → Prop where
  | arg {x y : Term n} (h : R n x y) : FrameOver R (.arg x) (.arg y)
  | first : FrameOver R .first .first
  | second : FrameOver R .second .second
  | gather (o : CollectionLaw) {xs ys : List (Term n)} (h : List.Forall₂ (R n) xs ys) :
      FrameOver R (.gather o xs) (.gather o ys)

abbrev StackOver (R : (n : Nat) → Term n → Term n → Prop) : Stack n → Stack n → Prop :=
  List.Forall₂ (FrameOver R)

inductive VisitOver (R : (n : Nat) → Term n → Term n → Prop) :
    Option (Visit n) → Option (Visit n) → Prop where
  | none : VisitOver R none none
  | close (k : CollType) {a a' : Term n} (o : CollectionLaw) {xs xs' : List (Term n)}
      {K K' : Stack n}
      (ha : R n a a') (hx : List.Forall₂ (R n) xs xs') (hK : StackOver R K K') :
      VisitOver R (some (.close k a o xs K)) (some (.close k a' o xs' K'))
  | cell (k : CollType) {a a' x x' r r' : Term n} (o : CollectionLaw) {xs xs' : List (Term n)}
      {K K' : Stack n} (ha : R n a a') (hx : R n x x') (hr : R n r r')
      (hxs : List.Forall₂ (R n) xs xs') (hK : StackOver R K K') :
      VisitOver R (some (.cell k a x r o xs K)) (some (.cell k a' x' r' o xs' K'))

variable {R : (n : Nat) → Term n → Term n → Prop}

theorem StackOver.same (all : ∀ n x, R n x x) (K : Stack n) : StackOver R K K := by
  refine List.forall₂_same.mpr fun f _ => ?_
  cases f with
  | arg x => exact .arg (all n x)
  | first => exact .first
  | second => exact .second
  | gather o xs => exact .gather o (List.forall₂_same.mpr fun x _ => all n x)

theorem StackOver.equal {K K' : Stack n} (h : StackOver (fun _ => Eq) K K') : K = K' := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    subst ih
    cases one with
    | arg h => rw [h]
    | first => rfl
    | second => rfl
    | gather o h =>
      have h : List.Forall₂ (· = ·) _ _ := h
      rw [List.forall₂_eq_eq_eq] at h
      rw [h]

theorem visit_over (c : DeclName) {K K' : Stack n} (s : StackOver R K K') :
    VisitOver R (visit? c K) (visit? c K') := by
  cases s with
  | nil => exact .none
  | cons one s =>
    cases one with
    | arg ha =>
      cases s with
      | nil => exact .none
      | cons two s =>
        cases two with
        | gather o hx =>
          simp only [visit?]
          cases collOf? collNilName c with
          | none => exact .none
          | some k => exact .close k o ha hx s
        | arg hx =>
          cases s with
          | nil => exact .none
          | cons three s =>
            cases three with
            | arg hr =>
              cases s with
              | nil => exact .none
              | cons four s =>
                cases four with
                | gather o hxs =>
                  simp only [visit?]
                  cases collOf? collConsName c with
                  | none => exact .none
                  | some k => exact .cell k o ha hx hr hxs s
                | _ => exact .none
            | _ => exact .none
        | _ => exact .none
    | _ => exact .none

variable {L : List CollectionLaw} {e e' : Evaluator}
  (le : ∀ {n : Nat} {x y : Term n} {K K' : Stack n} {v : Term n}, R n x y → StackOver R K K' →
    e n y K' = some v → e' n x K = some v)
include le

theorem mapM_over {xs ys : List (Term n)} (h : List.Forall₂ (R n) xs ys) {K K' : Stack n}
    (s : StackOver R K K') {vs : List (Term n)} (read : (ys.mapM fun y => e n y K') = some vs) :
    (xs.mapM fun x => e' n x K) = some vs := by
  rw [List.mapM_eq_some_iff_forall₂] at read ⊢
  induction h generalizing vs with
  | nil => cases read; exact .nil
  | cons one _ ih =>
    cases read with
    | cons first rest => exact .cons (le one s first) (ih rest)

theorem rebuild_over (t : Term n) {K K' : Stack n} (s : StackOver R K K') {v : Term n}
    (read : rebuild e t K' = some v) : rebuild e' t K = some v := by
  induction s generalizing t with
  | nil => exact read
  | cons one _ ih =>
    cases one with
    | arg h =>
      obtain ⟨w,found,rest⟩ := Option.bind_eq_some_iff.mp read
      exact Option.bind_eq_some_iff.mpr ⟨w,le h .nil found,ih _ rest⟩
    | first => exact ih _ read
    | second => exact ih _ read
    | gather o h =>
      obtain ⟨ws,found,rest⟩ := Option.bind_eq_some_iff.mp read
      exact Option.bind_eq_some_iff.mpr ⟨ws,mapM_over le h .nil found,ih _ rest⟩

theorem plug_over (t : Term n) {K K' : Stack n} (s : StackOver R K K') {v : Term n}
    (read : plug L e t K' = some v) : plug L e' t K = some v := by
  obtain ⟨found,free⟩ := Option.filter_eq_some_iff.mp read
  exact Option.filter_eq_some_iff.mpr ⟨rebuild_over le t s found,free⟩

theorem constant_over (c : DeclName) {K K' : Stack n} (s : StackOver R K K') {v : Term n}
    (read : constant L e c K' = some v) : constant L e' c K = some v := by
  unfold constant at read ⊢
  cases law : lawAt L c with
  | some o =>
    simp only [law] at read ⊢
    cases s with
    | nil => exact read
    | cons one rest =>
      cases one with
      | arg h => exact le h (.cons (.gather o .nil) rest) read
      | _ => cases read
  | none =>
    simp only [law] at read ⊢
    by_cases unit : unitIn L c
    · rw [ite_eq_left unit] at read ⊢
      exact read
    · rw [ite_eq_right unit] at read ⊢
      have seen := visit_over c s
      generalize visit? c K = w at seen ⊢
      generalize visit? c K' = w' at seen read
      cases seen with
      | none => exact plug_over le _ s read
      | close k o ha hx hK =>
        obtain ⟨t,found,rest⟩ := Option.bind_eq_some_iff.mp read
        refine Option.bind_eq_some_iff.mpr ⟨t,le ha .nil found,?_⟩
        split at rest
        · rename_i fits
          rw [ite_eq_left fits]
          obtain ⟨vs,values,rfl⟩ := Option.map_eq_some_iff.mp rest
          exact Option.map_eq_some_iff.mpr ⟨vs,mapM_over le hx hK values,rfl⟩
        · rename_i other
          rw [ite_eq_right other]
          exact plug_over le _ s rest
      | cell k o ha hx hr hxs hK =>
        obtain ⟨t,found,rest⟩ := Option.bind_eq_some_iff.mp read
        refine Option.bind_eq_some_iff.mpr ⟨t,le ha .nil found,?_⟩
        split at rest
        · rename_i fits
          rw [ite_eq_left fits]
          exact le hr (.cons (.gather o (List.rel_append hxs (.cons hx .nil))) hK) rest
        · rename_i other
          rw [ite_eq_right other]
          exact plug_over le _ s rest

/-- One round of evaluation gives related terms in related surroundings
the same value, if the calls that it makes do. -/
theorem step_over (inst : ∀ {n : Nat} {b b' : Term (n+1)} {x x' : Term n}, R (n+1) b b' →
      R n x x' → R n (inst0 x b) (inst0 x' b'))
    {x y : Term n} (h : Layer R x y) {K K' : Stack n} (s : StackOver R K K') {v : Term n}
    (read : step L e y K' = some v) : step L e' x K = some v := by
  cases h with
  | var i => exact plug_over le _ s read
  | const c => exact constant_over le c s read
  | app hf hx => exact le hf (.cons (.arg hx) s) read
  | fst hp => exact le hp (.cons .first s) read
  | snd hp => exact le hp (.cons .second s) read
  | head u =>
    cases s with
    | nil => exact read
    | cons one _ => cases one <;> cases read
  | pi ha hb =>
    cases s with
    | nil =>
      obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b,two,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr
        ⟨a,le ha .nil one,Option.map_eq_some_iff.mpr ⟨b,le hb .nil two,rfl⟩⟩
    | cons one _ => cases one <;> cases read
  | sigma ha hb =>
    cases s with
    | nil =>
      obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b,two,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr
        ⟨a,le ha .nil one,Option.map_eq_some_iff.mpr ⟨b,le hb .nil two,rfl⟩⟩
    | cons one _ => cases one <;> cases read
  | id ha hx hy =>
    cases s with
    | nil =>
      obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b,two,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨c,three,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨a,le ha .nil one,Option.bind_eq_some_iff.mpr
        ⟨b,le hx .nil two,Option.map_eq_some_iff.mpr ⟨c,le hy .nil three,rfl⟩⟩⟩
    | cons one _ => cases one <;> cases read
  | refl hx =>
    cases s with
    | nil =>
      obtain ⟨a,one,rfl⟩ := Option.map_eq_some_iff.mp read
      exact Option.map_eq_some_iff.mpr ⟨a,le hx .nil one,rfl⟩
    | cons one _ => cases one <;> cases read
  | lam hb =>
    cases s with
    | nil =>
      obtain ⟨b,one,rfl⟩ := Option.map_eq_some_iff.mp read
      exact Option.map_eq_some_iff.mpr ⟨b,le hb .nil one,rfl⟩
    | cons one rest =>
      cases one with
      | arg hx => exact le (inst hb hx) rest read
      | _ => cases read
  | pair hx hy =>
    cases s with
    | nil =>
      obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b,two,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr
        ⟨a,le hx .nil one,Option.map_eq_some_iff.mpr ⟨b,le hy .nil two,rfl⟩⟩
    | cons one rest =>
      cases one with
      | first => exact le hx rest read
      | second => exact le hy rest read
      | _ => cases read

end Over

/-! ### The value of a term -/

section Run

variable (L : List CollectionLaw)

theorem step_mono {e e' : Evaluator}
    (le : ∀ {n : Nat} {x : Term n} {K : Stack n} {v : Term n}, e n x K = some v → e' n x K = some v)
    {x : Term n} {K : Stack n} {v : Term n} (read : step L e x K = some v) :
    step L e' x K = some v := by
  refine step_over (R := fun _ => Eq) ?_ ?_ (Layer.same (fun _ _ => rfl) x)
    (StackOver.same (fun _ _ => rfl) K) read
  · rintro n x _ K K' v rfl s read
    obtain rfl := s.equal
    exact le read
  · rintro n b _ x _ rfl rfl
    rfl

theorem eval_le {i j : Nat} (le : i ≤ j) {x : Term n} {K : Stack n} {v : Term n}
    (read : eval L i n x K = some v) : eval L j n x K = some v := by
  induction i generalizing n j x K v with
  | zero => cases read
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact step_mono L (fun read => ih (by omega) read) read

open Classical in
/-- The value of a term among these surroundings, if it has one. -/
noncomputable def run : Evaluator := fun n x K =>
  if h : ∃ v k, eval L k n x K = some v then some h.choose else none

variable {L}

theorem run_iff {x : Term n} {K : Stack n} {v : Term n} :
    run L n x K = some v ↔ ∃ k, eval L k n x K = some v := by
  unfold run
  constructor
  · intro read
    split at read
    · rename_i h
      cases read
      exact h.choose_spec
    · cases read
  · rintro ⟨k,read⟩
    have h : ∃ v k, eval L k n x K = some v := ⟨v,k,read⟩
    rw [dite_eq_left h]
    obtain ⟨j,other⟩ := h.choose_spec
    exact (eval_le L (Nat.le_max_left j k) other).symm.trans (eval_le L (Nat.le_max_right j k) read)

/-- Finitely many rounds are enough for the result. -/
def Finitary (L : List CollectionLaw) {α : Type} (g : Evaluator → Option α) : Prop :=
  ∀ v, g (run L) = some v → ∃ k, ∀ j ≥ k, g (eval L j) = some v

namespace Finitary

variable {α β : Type} {g h : Evaluator → Option α}

theorem call (x : Term n) (K : Stack n) : Finitary L fun e => e n x K := by
  intro _ read
  obtain ⟨k,read⟩ := run_iff.mp read
  exact ⟨k,fun _ le => eval_le L le read⟩

theorem fixed (a : Option α) : Finitary L fun _ => a := fun _ read => ⟨0,fun _ _ => read⟩

theorem bind {h : α → Evaluator → Option β} (first : Finitary L g) (next : ∀ a, Finitary L (h a)) :
    Finitary L fun e => (g e).bind fun a => h a e := by
  intro v read
  obtain ⟨a,one,two⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨i,one⟩ := first a one
  obtain ⟨j,two⟩ := next a v two
  exact ⟨max i j,fun k le =>
    Option.bind_eq_some_iff.mpr ⟨a,one k (by omega),two k (by omega)⟩⟩

theorem map (first : Finitary L g) (f : α → β) : Finitary L fun e => (g e).map f := by
  intro v read
  obtain ⟨a,one,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨i,one⟩ := first a one
  exact ⟨i,fun k le => Option.map_eq_some_iff.mpr ⟨a,one k le,rfl⟩⟩

theorem filter (first : Finitary L g) (p : α → Bool) : Finitary L fun e => (g e).filter p := by
  intro v read
  obtain ⟨one,free⟩ := Option.filter_eq_some_iff.mp read
  obtain ⟨i,one⟩ := first v one
  exact ⟨i,fun k le => Option.filter_eq_some_iff.mpr ⟨one k le,free⟩⟩

theorem choose {p : Prop} [Decidable p] (yes : Finitary L g) (no : Finitary L h) :
    Finitary L fun e => if p then g e else h e := by
  by_cases here : p
  · simpa only [here,ite_true] using yes
  · simpa only [here,ite_false] using no

theorem mapM (xs : List (Term n)) (K : Stack n) : Finitary L fun e => xs.mapM fun x => e n x K := by
  induction xs with
  | nil => exact fixed (some [])
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (call x K).bind fun v => ih.bind fun vs => fixed (some (v :: vs))

theorem rebuild (t : Term n) (K : Stack n) : Finitary L fun e => Values.rebuild e t K := by
  induction K generalizing t with
  | nil => exact fixed (some t)
  | cons f K ih =>
    cases f with
    | arg x => exact (call x []).bind fun v => ih (join t v)
    | first => exact ih (.fst t)
    | second => exact ih (.snd t)
    | gather o xs => exact (mapM xs []).bind fun vs => ih (.app (.const o.carrier) (cells o vs t))

theorem plug (t : Term n) (K : Stack n) : Finitary L fun e => Values.plug L e t K :=
  (rebuild t K).filter (loose L)

theorem constant (c : DeclName) (K : Stack n) : Finitary L fun e => Values.constant L e c K := by
  unfold Values.constant
  cases lawAt L c with
  | some o =>
    cases K with
    | nil => exact fixed _
    | cons f K =>
      cases f with
      | arg x => exact call x _
      | _ => exact fixed none
  | none =>
    refine choose (fixed _) ?_
    rcases visit? c K with _ | ⟨k,a,o,xs,K'⟩ | ⟨k,a,x,r,o,xs,K'⟩
    · exact plug _ K
    · exact (call a []).bind fun t => choose ((mapM xs K').map _) (plug _ K)
    · exact (call a []).bind fun t => choose (call r _) (plug _ K)

theorem step (x : Term n) (K : Stack n) : Finitary L fun e => Values.step L e x K := by
  cases x with
  | var i => exact plug _ K
  | const c => exact constant c K
  | app f x => exact call f _
  | fst p => exact call p _
  | snd p => exact call p _
  | head u =>
    cases K with
    | nil => exact fixed _
    | cons f K => cases f <;> exact fixed none
  | pi a b =>
    cases K with
    | nil => exact (call a []).bind fun _ => (call b []).map _
    | cons f K => cases f <;> exact fixed none
  | sigma a b =>
    cases K with
    | nil => exact (call a []).bind fun _ => (call b []).map _
    | cons f K => cases f <;> exact fixed none
  | id a x y =>
    cases K with
    | nil => exact (call a []).bind fun _ => (call x []).bind fun _ => (call y []).map _
    | cons f K => cases f <;> exact fixed none
  | refl x =>
    cases K with
    | nil => exact (call x []).map _
    | cons f K => cases f <;> exact fixed none
  | lam b =>
    cases K with
    | nil => exact (call b []).map _
    | cons f K =>
      cases f with
      | arg x => exact call (inst0 x b) K
      | _ => exact fixed none
  | pair x y =>
    cases K with
    | nil => exact (call x []).bind fun _ => (call y []).map _
    | cons f K =>
      cases f with
      | first => exact call x K
      | second => exact call y K
      | _ => exact fixed none

end Finitary

/-- Values satisfy the equations of evaluation. -/
theorem run_step (x : Term n) (K : Stack n) : run L n x K = step L (run L) x K := by
  refine Option.ext fun v => ⟨fun read => ?_,fun read => ?_⟩
  · obtain ⟨k,read⟩ := run_iff.mp read
    cases k with
    | zero => cases read
    | succ k => exact step_mono L (fun read => run_iff.mpr ⟨k,read⟩) read
  · obtain ⟨k,read⟩ := Finitary.step x K v read
    exact run_iff.mpr ⟨k+1,read k le_rfl⟩

end Run

end Values

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
