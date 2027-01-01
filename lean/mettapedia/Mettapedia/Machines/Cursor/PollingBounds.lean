module

public import Mettapedia.Machines.Cursor.PollingAdequacy

/-!
# Certifying exhaustiveness and the cost of a view

A sound provider may pause or fail. Successful completion still certifies
the exact captured list. Totality needs two additional implementation
obligations, absence of faults and a potential for silent work. A progress
step spends potential. Emitting an item may replenish it. Infinite sources
can instead use the finite prefix laws directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S A : Type} {p : Pull S A} {d : Demand} {s t : S}
    {n : Nat} {xs : List A} {r : Stop}

structure Sound (p : Pull S A) (view : S → List A) : Prop where
  progress : ∀ {s t}, p s = (.progress,t) → view s = view t
  item : ∀ {s t a}, p s = (.item a,t) → view s = a :: view t
  exhausted : ∀ {s t}, p s = (.exhausted,t) → view s = []

variable {view : S → List A}

/-- A fault never certifies a negative answer. Even on that path
every earlier item was a real occurrence in the captured order. -/
theorem Reads.observed (h : Reads p d s n xs r t) (laws : Sound p view) :
    match r with
    | .exhausted => view s = xs
    | .cut => view s = xs ++ view t
    | .failed _ => xs <+: view s := by
  induction h with
  | empty step => exact laws.exhausted step
  | fault => exact List.nil_prefix
  | first step => exact laws.item step
  | @progress _ _ _ _ _ _ reason step _ ih =>
    rw [laws.progress step]
    cases reason <;> exact ih
  | @item s t u n xs a r step _ ih =>
    rw [laws.item step]
    cases r with
    | exhausted | cut => exact congrArg (List.cons a) ih
    | failed =>
      obtain ⟨suffix,eq⟩ : xs <+: view t := ih
      exact ⟨suffix,congrArg (List.cons a) eq⟩

theorem Reads.first_shape {ys : List A} (h : Reads p .first s n ys r t) :
    (r = .cut ∧ ∃ x, ys = [x]) ∨ (r ≠ .cut ∧ ys = []) := by
  generalize which : Demand.first = d at h
  induction h with
  | first => exact Or.inl ⟨rfl,_,rfl⟩
  | empty | fault => exact Or.inr ⟨(by intro h; cases h),rfl⟩
  | progress _ _ ih => exact ih which
  | item => cases which

/-- An item is sufficient even if the remaining traversal later fails.
When there are no items, first demand inherits the very same terminal
state and fault, with no fabricated success. -/
theorem Reads.earlier (h : Reads p .all s n xs r t) :
    (xs = [] ∧ Reads p .first s n [] r t) ∨
    ∃ a as k u, xs = a::as ∧ k < n ∧ Reads p .first s k [a] .cut u := by
  generalize which : Demand.all = d at h
  induction h with
  | empty step => exact Or.inl ⟨rfl,.empty step⟩
  | fault step => exact Or.inl ⟨rfl,.fault step⟩
  | first => cases which
  | progress step _ ih =>
    rcases ih which with ⟨a,b⟩ | ⟨a,as,k,u,e,lt,read⟩
    · exact Or.inl ⟨a,.progress step b⟩
    · exact Or.inr ⟨a,as,k+1,u,e,Nat.succ_lt_succ lt,.progress step read⟩
  | @item _ _ _ n _ _ _ step tail _ =>
    have pos : 0 < n := by cases tail <;> exact Nat.succ_pos _
    exact Or.inr ⟨_,_,1,_,rfl,Nat.succ_lt_succ pos,.first step⟩

/-- The extra credit per hit pays for gaps opened up by the hit itself.
This does not require bounded latency between any pair of events. -/
structure Live (p : Pull S A) (view : S → List A) (potential : S → Nat)
    (credit : Nat) : Prop extends Sound p view where
  pay : ∀ {s t}, p s = (.progress,t) → potential t < potential s
  release : ∀ {s t a}, p s = (.item a,t) → potential t ≤ potential s + credit
  reliable : ∀ {s t e}, p s ≠ (.failed e,t)

variable {potential : S → Nat} {credit : Nat}

def budget (view : S → List A) (potential : S → Nat) (credit : Nat) (s : S) :=
  potential s + (credit + 1) * (view s).length

theorem Live.drain (laws : Live p view potential credit) (s : S) :
    ∃ n t, Reads p .all s n (view s) .exhausted t ∧ n ≤ budget view potential credit s + 1 := by
  have bounded (k : Nat) : ∀ s, budget view potential credit s < k →
      ∃ n t, Reads p .all s n (view s) .exhausted t ∧ n ≤ budget view potential credit s + 1 := by
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro s lt
      obtain ⟨a,t,e⟩ : ∃ a t, p s = (a,t) := ⟨_,_,rfl⟩
      cases a with
      | exhausted =>
        rw [laws.exhausted e]
        exact ⟨1,t,.empty e,by omega⟩
      | failed => exact (laws.reliable e).elim
      | progress =>
        have dec : budget view potential credit t < budget view potential credit s := by
          unfold budget
          rw [laws.progress e]
          exact Nat.add_lt_add_right (laws.pay e) _
        obtain ⟨n,u,obs,paid⟩ := ih t (by omega)
        rw [laws.progress e]
        exact ⟨n+1,u,.progress e obs,by omega⟩
      | item x =>
        have dec : budget view potential credit t < budget view potential credit s := by
          have drop := laws.release e
          unfold budget
          rw [laws.item e,List.length_cons,Nat.mul_succ]
          omega
        obtain ⟨n,u,obs,paid⟩ := ih t (by omega)
        rw [laws.item e]
        exact ⟨n+1,u,.item e obs,by omega⟩
  exact bounded _ s (Nat.lt_succ_self _)

/-- The whole prefix and its charge are independent of the allocation
of a sufficient budget across a pause. -/
theorem Live.resume_exact (laws : Live p view potential credit) (s : S) (a b : Nat)
    (enough : budget view potential credit s + 2 ≤ a+b) :
    ∃ n t, n ≤ budget view potential credit s + 1 ∧
      resume (provider p) (client A .all) (fun _ _ => 1) b (start p .all a s) =
        result p .all n (view s) .exhausted t := by
  obtain ⟨n,t,obs,le⟩ := laws.drain s
  exact ⟨n,t,le,(resumed_iff ..).mpr ⟨by omega,obs⟩⟩

theorem Live.first_exact (laws : Live p view potential credit) (s : S)
    {x : A} {tail : List A} (hit : view s = x::tail) :
    ∃ n t, n ≤ budget view potential credit s ∧ view t = tail ∧
      start p .first (n+1) s = result p .first n [x] .cut t := by
  obtain ⟨_,_,obs,le⟩ := laws.drain s
  rcases obs.earlier with ⟨none,_⟩ | ⟨a,as,n,t,e,lt,cut⟩
  · rw [hit] at none
    cases none
  · have eq := List.cons.inj (hit.symm.trans e)
    cases eq.1
    have suffix : view s = x::view t := cut.observed laws.toSound
    exact ⟨n,t,by omega,(List.cons.inj (suffix.symm.trans hit)).2,cut.exact⟩

end Mettapedia.Machines.Cursor.Polling
