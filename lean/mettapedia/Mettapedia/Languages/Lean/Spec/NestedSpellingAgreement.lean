module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingBook

/-!
# When the spelling can be recovered

A semantic key determines the complete prefix exactly when the observed
correspondence is single-valued. Include siblings introduced by a mutual
group when forming this test. No freestanding decoder for arbitrary
erased terms is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

abbrev Decoder := Container → Option (List Term)

def Unambiguous (xs : List (Container × List Term)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.1 = b.1 → a.2 = b.2

def decoder (xs : List (Container × List Term)) : Decoder :=
  fun c => (xs.find? (fun p => sameKey c p.1)).map Prod.snd

theorem decoder_iff (xs : List (Container × List Term)) :
    Unambiguous xs ↔ ∃ lookup : Decoder, ∀ p ∈ xs, lookup p.1 = some p.2 := by
  constructor
  · intro unique
    refine ⟨decoder xs,fun p used => ?_⟩
    unfold decoder
    cases found : xs.find? (fun a => sameKey p.1 a.1) with
    | none => exact (List.find?_eq_none.mp found p used (sameKey_iff.mpr rfl)).elim
    | some a =>
      have same : p.1 = a.1 := sameKey_iff.mp
        (List.find?_some (p := fun b : Container × List Term => sameKey p.1 b.1) found)
      exact congrArg some (unique a (List.mem_of_find?_eq_some found) p used same.symm)
  · rintro ⟨read,seen⟩ a ma b mb same
    exact Option.some.inj ((seen a ma).symm.trans (by rw [same,seen b mb]))

def Book.supported (lookup : Decoder) (q : Book) : Prop :=
  ∀ e ∈ q.entries, lookup e.request.container = some e.written

def Key.supported (E : Env) (lookup : Decoder) (k : Key) : Prop :=
  ∀ c ∈ k.candidates E, lookup c = some k.args

def together (E : Env) (q : Book) (keys : List Key) : List (Container × List Term) :=
  q.entries.map Entry.pair ++
    keys.flatMap fun k => (k.candidates E).map fun c => (c,k.args)

theorem together_iff (E : Env) (q : Book) (keys : List Key) :
    Unambiguous (together E q keys) ↔
      ∃ read : Decoder, q.supported read ∧ ∀ k ∈ keys, k.supported E read := by
  rw [decoder_iff]
  apply exists_congr
  intro read
  simp only [together,Book.supported,Key.supported,Entry.pair,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_flatMap]

variable {E : Env} {k : Key} {q q' : Book} {fuel : Nat} {read : Decoder}

/-- No row of the old book is hidden at this lookup precisely when
every earlier occurrence of a candidate has the required spelling. -/
theorem view_iff :
    q.view E k = q.erase ↔ ∀ e ∈ q.entries,
      e.request.container ∈ k.candidates E → e.written = k.args := by
  constructor
  · intro same
    have length := congrArg (fun u : Queue => u.requests.length) same
    simp only [Book.view,Book.erase,List.length_map,List.length_filter_eq_length_iff] at length
    exact fun e mem => Key.keep_iff.mp (length e mem)
  · intro agree
    have kept : q.entries.filter (k.keep E) = q.entries :=
      List.filter_eq_self.mpr fun e mem => Key.keep_iff.mpr (agree e mem)
    rw [Book.view,kept,Book.erase]

theorem visible (past : q.supported read) (selected : k.supported E read) :
    q.view E k = q.erase :=
  view_iff.mpr fun e mem trigger =>
    Option.some.inj ((past e mem).symm.trans (selected _ trigger))

theorem supports_after {n : _root_.Lean.Name}
    (past : q.supported read) (selected : k.supported E read)
    (ok : (assign E fuel k).run q = .ok (n,q')) : q'.supported read := by
  obtain ⟨_,added,grew,keys,_⟩ := assigned ok
  intro entry mem
  rw [grew] at mem
  rcases List.mem_append.mp mem with prior | more
  · exact past entry prior
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp more
  have addedKey : r.container ∈ added.map Request.container := List.mem_map_of_mem m
  rw [keys] at addedKey
  split at addedKey
  · contradiction
  · exact selected _ (List.mem_cons_of_mem _ addedKey)

abbrev Process (σ α : Type) := StateT σ (Except Error) α

/-- The returned object and the complete ordered queue agree under
erasure, including failures. Success also preserves the decoding
invariant needed by the next step. -/
def Commutes (read : Decoder) {α : Type} (x : Process Book α) (y : Process Queue α) : Prop :=
  ∀ q : Book, q.supported read →
    (x.run q).map (fun p => (p.1,p.2.erase)) = y.run q.erase ∧
    ∀ a q', x.run q = .ok (a,q') → q'.supported read

namespace Commutes

variable {α β : Type}

theorem done (a : α) : Commutes read (pure a) (pure a) := by
  intro q old
  refine ⟨rfl,?_⟩
  intro b next step
  cases step
  exact old

theorem fail (e : Error) :
    Commutes read (throwThe Error e : Process Book α) (throwThe Error e : Process Queue α) :=
  fun _ _ => ⟨rfl,fun _ _ h => nomatch h⟩

theorem bind {x : Process Book α} {y : Process Queue α}
    {f : α → Process Book β} {g : α → Process Queue β}
    (first : Commutes read x y) (rest : ∀ a, Commutes read (f a) (g a)) :
    Commutes read (x >>= f) (y >>= g) := by
  intro q valid
  obtain ⟨eq,next⟩ := first q valid
  constructor
  · rw [StateT.run_bind,StateT.run_bind,← eq]
    cases h : x.run q with
    | error e => rfl
    | ok pair =>
      obtain ⟨a,mid⟩ := pair
      exact (rest a mid (next a mid h)).1
  · intro b final ok
    rw [StateT.run_bind] at ok
    obtain ⟨⟨a,mid⟩,start,finish⟩ := bind_ok.mp ok
    exact (rest a mid (next _ _ start)).2 b final finish

theorem entry (fit : k.supported E read) (fuel : Nat) :
    Commutes read (assign E fuel k) (register E fuel k.erase) := by
  intro q valid
  refine ⟨?_,fun _ _ ok => supports_after valid fit ok⟩
  rw [← visible valid fit, ← assign_view]
  cases h : (assign E fuel k).run q with
  | error e => rfl
  | ok pair =>
    obtain ⟨n,later⟩ := pair
    rw [Except.map,Except.map,visible (supports_after valid fit h) fit]

end Commutes

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
