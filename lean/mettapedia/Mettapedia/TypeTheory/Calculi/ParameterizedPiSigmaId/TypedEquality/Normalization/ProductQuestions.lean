module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ProductExposure

/-!
# What must travel with a dependent question?

A written product already supplies the next binder. Only a computed
product must disclose it. This observation determines the successive
types, not whether another reader can justify those types. For a table
restriction that latter question has an exact answer, even if the
operand tests and the reduction budget have both changed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ProductExposure

open ScopedPrefix LateArguments

variable {H : Type} {n : Nat}

inductive Question (H : Type) (n : Nat) where
  | input (x A : ATm H n)
  | opened (x A : ATm H n) (B : ATm H (n+1))

def question (T x A : ATm H n) (B : ATm H (n+1)) : Question H n :=
  match written T with
  | some _ => .input x A
  | none => .opened x A B

def need : Question H n → Need H n
  | .input x A | .opened x A _ => (x,A)

def binder (T : ATm H n) : Question H n → Option (ATm H (n+1))
  | .input .. => (written T).map Prod.snd
  | .opened _ _ B => some B

def finish : ATm H n → List (Question H n) → Option (ATm H n)
  | T, [] => some T
  | T, q::qs => do
    let B ← binder T q
    finish (ATm.inst0 (need q).1 B) qs

variable {plan : Plan H n}

inductive Course (plan : Plan H n) (d : Table H n) (k : Nat) :
    ATm H n → List (ATm H n) → List (Question H n) → List (Fin n) → ATm H n → Prop where
  | done (T) : Course plan d k T [] [] [] T
  | ask {T x A B xs qs is js U} :
      walk plan d k (T,[]) = some (is,A,B) →
      Course plan d k (ATm.inst0 x B) xs qs js U →
      Course plan d k T (x::xs) (question T x A B :: qs) (is ++ js) U

variable {T A U V : ATm H n} {B : ATm H (n+1)} {xs : List (ATm H n)}
    {qs : List (Question H n)} {is : List (Fin n)} {d e : Table H n} {k : Nat}

theorem need_question (T x A : ATm H n) (B : ATm H (n+1)) :
    need (question T x A B) = (x,A) := by
  unfold question
  split <;> rfl

theorem binder_question (h : walk plan d k (T,[]) = some (is,A,B)) (x : ATm H n) :
    binder T (question T x A B) = some B := by
  unfold question
  split
  · rename_i ab old
    cases T <;> try contradiction
    cases k with
    | zero => contradiction
    | succ k =>
      simp [walk,inspect] at h
      simp [binder,written,h]
  · rfl

theorem Course.readback (p : Course plan d k T xs qs is U) :
    qs.map (Prod.fst ∘ need) = xs ∧ finish T qs = some U := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask first _ ih =>
    simp [finish,binder_question first,need_question,ih.1,ih.2]

theorem Course.domains (p : Course plan d k T xs qs is U) :
    Domains (expose plan d k) T xs (qs.map need) U := by
  induction p with
  | done => exact .nil _
  | ask first _ ih =>
    rw [List.map_cons, need_question]
    exact .pi (by simp [expose,first]) ih

theorem record {ds : List (Need H n)} (p : Domains (expose plan d k) T xs ds U) :
    ∃ qs is, Course plan d k T xs qs is U ∧ qs.map need = ds := by
  induction p with
  | nil => exact ⟨[],[],.done _,rfl⟩
  | pi h _ ih =>
    obtain ⟨⟨is,ab⟩,first,same⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := same
    obtain ⟨qs,js,rest,rfl⟩ := ih
    exact ⟨_,_,.ask first rest, by rw [List.map_cons, need_question]⟩

theorem Course.reads_used (p : Course plan d k T xs qs is U) :
    ∀ i ∈ is, (d i).isSome := by
  induction p with
  | done => simp
  | ask h _ ih =>
    exact fun i hi => (List.mem_append.mp hi).elim ((walk_move h).1 i) (ih i)

theorem Course.move (p : Course plan d k T xs qs is U) (same : Matches d e is) (extra : Nat) :
    Course plan e (k+extra) T xs qs is U := by
  induction p with
  | done => exact .done _
  | ask h _ ih =>
    exact .ask ((walk_move h).2 (fun i hi => same i (List.mem_append_left _ hi)) extra)
      (ih fun i hi => same i (List.mem_append_right _ hi))

theorem Course.unique {rs js} (p : Course plan d k T xs qs is U) (q : Course plan d k T xs rs js V) :
    qs = rs ∧ is = js ∧ U = V := by
  induction p generalizing rs js V with
  | done => cases q; exact ⟨rfl,rfl,rfl⟩
  | ask first _ ih =>
    cases q with
    | ask other next =>
      obtain ⟨rfl,same⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans other))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩

/-- A new test may be stricter or more generous. Under hiding, even
allowing a different budget and asking only for *some* completed
answer requires exactly the old head reads and passing the old domain
questions. A different implementation need not preserve this property. -/
theorem Course.accepts_iff (p : Course plan d k T xs qs is U) (keep : Fin n → Bool)
    (test : Need H n → Bool) :
    (∃ j V, advance (expose plan (restrict d keep) j) test T xs = (V,[])) ↔
      (∀ i ∈ is, keep i = true) ∧ (∀ q ∈ qs, test (need q) = true) := by
  constructor
  · rintro ⟨j,V,result⟩
    obtain ⟨ds,path,passed⟩ := complete.mp result
    obtain ⟨rs,js,new,rfl⟩ := record path
    have old := new.move (e := d) (fun i _ z atSlot => by
      unfold restrict at atSlot
      split at atSlot <;> first | assumption | contradiction) k
    rw [Nat.add_comm] at old
    have full := p.move (e := d) (fun _ _ _ a => a) j
    obtain ⟨rfl,rfl,rfl⟩ := full.unique old
    refine ⟨?_,fun q h => passed _ (List.mem_map_of_mem h)⟩
    intro i hi
    have used := new.reads_used i hi
    cases eq : keep i <;> simp [restrict,eq] at used ⊢
  · rintro ⟨covered,passed⟩
    have path := p.move (e := restrict d keep)
      (fun i hi z atSlot => by simpa [restrict,covered i hi] using atSlot) 0
    exact ⟨_,_,(path.domains.recheck_iff test).mpr (by simpa using passed)⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ProductExposure
