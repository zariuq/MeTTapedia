module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingInput

/-!
# Closure under specialized constructor discovery

The first scan uses the source telescopes in declaration order. The
subsequent scans consume a growing book at successive positions.
Each visited row is loaded by the ordinary declaration reader and is
specialized in parallel with its source spelling.

Agreement is conditional on complete material and one spelling per
semantic key through the entire closure, including all mutual siblings.
The conditions concern the terms before any queue or name allocation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

def declaredRows (src : InductDecl) := src.types.map (sourceRow src)

def declaredBodies (src : InductDecl) := (declaredRows src).flatMap Row.ctors

def track (E : Env) (src : InductDecl) (fuel : Nat) :
    List Term → Book → Except Error Book
  | [],q => .ok q
  | t :: ts,q => do
    let (_,next) ← (visit E src (assign E fuel) 0 t).run q
    track E src fuel ts next

def finish (input : Input) (E : Env) (src : InductDecl) (fuel : Nat) :
    Nat → Nat → Book → Except Error Book
  | 0,i,q => if i = q.entries.length then .ok q else .error .exhausted
  | n+1,i,q =>
    match q.entries[i]? with
    | none => .ok q
    | some e => do
      let d ← load E src e.request
      let ts ← input.later E e d
      let next ← track E src fuel ts q
      finish input E src fuel n (i+1) next

def discover (input : Input) (E : Env) (src : InductDecl) (fuel : Nat) : Except Error Book := do
  let ts ← input.first src (declaredBodies src)
  let q ← track E src fuel ts {}
  finish input E src fuel fuel 0 q

variable {input : Input} {E : Env} {src : InductDecl} {q q' : Book} {fuel n i : Nat}
    {ts : List Term} {old : List Telescope} {χ : Decoder}

theorem track_growth (ok : track E src fuel ts q = .ok q') : Growth E src q q' := by
  induction ts generalizing q with
  | nil => cases ok; exact .refl _
  | cons t ts ih =>
    rw [track] at ok
    obtain ⟨⟨_,mid⟩,start,rest⟩ := bind_ok.mp ok
    exact (visit_growth E src fuel 0 t start).trans (ih rest)

theorem finish_growth (ok : finish input E src fuel n i q = .ok q') :
    Growth E src q q' ∧ q'.entries.length ≤ i + n := by
  induction n generalizing q i with
  | zero =>
    rw [finish] at ok
    split at ok
    · cases ok
      exact ⟨.refl _,by omega⟩
    · contradiction
  | succ n ih =>
    rw [finish] at ok
    split at ok
    · rename_i noneAt
      cases ok
      have := List.getElem?_eq_none_iff.mp noneAt
      exact ⟨.refl _,by omega⟩
    · obtain ⟨d,_,ok⟩ := bind_ok.mp ok
      obtain ⟨xs,_,ok⟩ := bind_ok.mp ok
      obtain ⟨mid,issued,rest⟩ := bind_ok.mp ok
      obtain ⟨more,bound⟩ := ih rest
      exact ⟨(track_growth issued).trans more, by omega⟩

theorem discover_valid (ok : discover input E src fuel = .ok q) :
    Valid E src q ∧ q.entries.length ≤ fuel := by
  unfold discover at ok
  obtain ⟨ts,_,ok⟩ := bind_ok.mp ok
  obtain ⟨start,first,rest⟩ := bind_ok.mp ok
  obtain ⟨later,bound⟩ := finish_growth rest
  exact ⟨later.2 ((track_growth first).2 initial),by simpa using bound⟩

/-- All operator heads stay exposed and each queried spelling, including
the other members of the declaration, can be recovered. -/
def Readable (χ : Decoder) (E : Env) (src : InductDecl) (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.visible = true ∧ ∀ k ∈ sites E src 0 t, k.supported E χ

structure Complete (input : Input) (E : Env) (src : InductDecl) (χ : Decoder) : Prop where
  stated : ∃ ts, input.first src (declaredBodies src) = .ok ts ∧ Readable χ E src ts
  installed : ∀ e : Entry, e.request.container.args = e.written.map Term.erase →
    χ e.request.container = some e.written → ∀ d, load E src e.request = .ok d →
    ∃ ts, input.later E e d = .ok ts ∧ Readable χ E src ts

theorem track_agrees (supported : q.supported χ) (readable : Readable χ E src ts)
    (aligned : ts.map Term.erase = old.map Telescope.body) :
    (track E src fuel ts q).map Book.erase = scan E src fuel old q.erase ∧
    ∀ q', track E src fuel ts q = .ok q' → q'.supported χ := by
  induction ts generalizing old q with
  | nil =>
    cases old with
    | cons => contradiction
    | nil =>
      refine ⟨rfl,?_⟩
      intro q' answer
      cases answer
      exact supported
  | cons t ts ih =>
    cases old with
    | nil => contradiction
    | cons row rest =>
      obtain ⟨first,tail⟩ := List.forall_mem_cons.mp readable
      simp only [List.map_cons,List.cons.injEq] at aligned
      obtain ⟨eq,next⟩ := visit_assign (fuel := fuel) first.1 first.2 q supported
      rw [track,scan,← aligned.1,← eq]
      cases atTerm : (visit E src (assign E fuel) 0 t).run q with
      | error err => exact ⟨rfl,fun _ e => nomatch e⟩
      | ok pair =>
        obtain ⟨value,mid⟩ := pair
        exact ih (next value mid atTerm) tail aligned.2

def requests (q : Book) := q.erase.requests

theorem finish_agrees (complete : Complete input E src χ) (valid : Valid E src q)
    (supported : q.supported χ) :
    (finish input E src fuel n i q).map requests = close E src fuel n i q.erase := by
  induction n generalizing q i with
  | zero =>
    rw [finish,close]
    have count : q.erase.requests.length = q.entries.length := List.length_map _
    rw [count]
    split <;> rfl
  | succ n ih =>
    rw [finish,close]
    have lookup : q.erase.requests[i]? = q.entries[i]?.map Entry.request := List.getElem?_map
    rw [lookup]
    cases row : q.entries[i]? with
    | none => rfl
    | some entry =>
      simp only [Option.map_some]
      cases loaded : load E src entry.request with
      | error err => rfl
      | ok d =>
        have mem := List.mem_of_getElem? row
        obtain ⟨texts,written,clear⟩ := complete.installed entry (valid.paired entry mem)
          (supported entry mem) d loaded
        obtain ⟨eq,next⟩ := track_agrees (fuel := fuel) supported clear
          (later_body valid mem loaded written)
        simp only [Bind.bind, Except.bind,written,← eq]
        cases scanned : track E src fuel texts q with
        | error err => rfl
        | ok mid => exact ih ((track_growth scanned).2 valid) (next _ scanned)

theorem discover_agrees (complete : Complete input E src χ) (fuel : Nat) :
    (discover input E src fuel).map requests = gather E src fuel := by
  obtain ⟨texts,written,clear⟩ := complete.stated
  have empty : ({} : Book).supported χ := fun _ h => nomatch h
  obtain ⟨eq,next⟩ := track_agrees (fuel := fuel) empty clear (first_body written)
  change (track E src fuel texts {}).map Book.erase =
    scan E src fuel ((src.types.map (sourceRow src)).flatMap Row.ctors) {} at eq
  rw [discover,gather,written,← eq]
  simp only [Bind.bind,Except.bind]
  cases scanned : track E src fuel texts {} with
  | error err => rfl
  | ok mid => exact finish_agrees complete ((track_growth scanned).2 initial) (next _ scanned)

theorem discover_iff (complete : Complete input E src χ) {rs : List Request} :
    gather E src fuel = .ok rs ↔
      ∃ q, discover input E src fuel = .ok q ∧ requests q = rs := by
  rw [← discover_agrees complete]
  cases discover input E src fuel <;> simp [Except.map]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
