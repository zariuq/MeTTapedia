module

public import Mettapedia.Languages.MeTTa.Relay.InductionPrinciple

/-!
# Revising an indexed family's induction principle

One constructor method sees only the family name and parameter count,
the arguments, the motive and its own entry. Reuse that open term in
the same context width. Rebuild the surrounding telescope and check
the new article independently, even on a hit for every constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InductionRevision

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle InductionPrinciple

variable {n : Nat}

theorem branch_reads {d f : Article} (hn : d.name = f.name) (hp : d.params = f.params)
    (qs : List Shape) (t ctor motive : Term n) (hs : List (Term n)) :
    branch d qs t ctor motive hs = branch f qs t ctor motive hs := by
  induction qs generalizing n with
  | nil => simp only [branch, hn, hp]
  | cons q qs ih =>
    cases t <;> simp only [branch, hn, hp, ih]

theorem method_reads {d f : Article} (hn : d.name = f.name) (hp : d.params = f.params)
    (args : List (Term n)) (motive : Term n) (e : Entry) :
    method d args motive e = method f args motive e := by
  unfold method
  simp only [branch_reads hn hp]

deriving instance DecidableEq for Entry

structure Input (n : Nat) where
  name : DeclName
  params : Nat
  args : List (Term n)
  motive : Term n
  entry : Entry
  deriving DecidableEq

/-- Store no previous siblings, kind or decision about admission. -/
structure Compiled (i : Input n) where
  term : Term n
  origin : ∀ d : Article, d.name = i.name → d.params = i.params →
    method d i.args i.motive i.entry = some term

abbrev Saved := Σ n, Σ i : Input n, Compiled i

def lookup (i : Input n) : List Saved → Option (Compiled i)
  | [] => none
  | ⟨m, j, v⟩ :: rest =>
    if h : m = n then
      if same : h ▸ j = i then some (by subst m; change j = i at same; exact same ▸ v) else lookup i rest
    else lookup i rest

structure Piece (n : Nat) where
  input : Input n
  code : Compiled input
  reused : Bool

def Piece.save (p : Piece n) : Saved := ⟨n, p.input, p.code⟩
def Piece.value (p : Piece n) : Term n := p.code.term

def prepare (old : List Saved) (d : Article) (args : List (Term n))
    (motive : Term n) (e : Entry) : Option (Piece n) :=
  let i : Input n := ⟨d.name, d.params, args, motive, e⟩
  match lookup i old with
  | some code => some ⟨i, code, true⟩
  | none =>
    match h : method d args motive e with
    | none => none
    | some t => some ⟨i, ⟨t, fun _ hn hp => (method_reads hn hp args motive e).trans h⟩, false⟩

theorem prepare_exact (old : List Saved) (d : Article) (args : List (Term n))
    (motive : Term n) (e : Entry) :
    (prepare old d args motive e).map Piece.value = method d args motive e := by
  unfold prepare
  dsimp only
  split
  · rename_i code _
    exact (code.origin d rfl rfl).symm
  · split <;> rename_i h <;> exact h.symm

theorem prepare_all (old : List Saved) (d : Article) (args : List (Term n))
    (motive : Term n) (es : List Entry) :
    (es.mapM (prepare old d args motive)).map (List.map Piece.value) =
      es.mapM (method d args motive) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.mapM_cons, List.mapM_cons, ← ih, ← prepare_exact old d args motive e]
    cases prepare old d args motive e <;> cases es.mapM (prepare old d args motive) <;> rfl

structure Plan (n : Nat) where
  type : Term n
  saved : List Saved
  reused : List DeclName

def rebuild (old : List Saved) (d : Article) (level : Nat) :
    Nat → {n : Nat} → Term n → List (Term n) → Option (Plan n)
  | p+1,_,.pi a b,args => do
      let tail ← rebuild old d level p b (args.map (rename wk) ++ [.var 0])
      return ⟨.pi a tail.type, tail.saved, tail.reused⟩
  | 0,_,indices,args => do
      let family := applyArgs (.const d.name) args
      let motive ← overIndices level indices family none
      let cases ← d.constructors.mapM (prepare old d (args.map (rename wk)) (.var 0))
      let result ← overIndices level (rename wk indices) (rename wk family) (some (.var 0))
      return ⟨.pi motive (domains (cases.map Piece.value) result), cases.map Piece.save,
        (cases.filter Piece.reused).map fun c => c.input.entry.label⟩
  | _+1,_,_,_ => none

theorem rebuild_exact (old : List Saved) (d : Article) (level p : Nat)
    (t : Term n) (args : List (Term n)) :
    (rebuild old d level p t args).map Plan.type = principleAux d level p t args := by
  induction p generalizing n with
  | zero =>
    rw [rebuild, principleAux, ← prepare_all old]
    cases overIndices level t (applyArgs (.const d.name) args) none
    · rfl
    cases d.constructors.mapM (prepare old d (args.map (rename wk)) (.var 0))
    · rfl
    cases overIndices level (rename wk t) (rename wk (applyArgs (.const d.name) args)) (some (.var 0)) <;> rfl
  | succ p ih =>
    cases t <;> try rfl
    rename_i a b
    rw [rebuild, principleAux, ← ih]
    cases rebuild old d level p b (args.map (rename wk) ++ [.var 0]) <;> rfl

def revise (old : List Saved) (d : Article) (level : Nat) : Option (Plan 0) :=
  if verify d then rebuild old d level d.params d.kind [] else none

theorem revise_exact (old : List Saved) (d : Article) (level : Nat) :
    (revise old d level).map Plan.type =
      if verify d then principle d level else none := by
  unfold revise principle
  split
  · exact rebuild_exact ..
  · rfl

theorem accepted_iff (old : List Saved) (d : Article) (level : Nat) :
    (revise old d level).isSome = true ↔ Valid d := by
  rw [← Option.isSome_map (f := Plan.type), revise_exact, ← verify_iff]
  split
  · rename_i h
    exact iff_of_true (generate ((verify_iff _).mp h) level) h
  · simp_all

/-- An unsuccessful edit leaves the previous plans available. -/
def history (old : List Saved) : List (Article × Nat) → List (Option (Term 0))
  | [] => []
  | (d,l) :: ds =>
    match revise old d l with
    | none => none :: history old ds
    | some p => some p.type :: history p.saved ds

theorem history_exact (old : List Saved) (ds : List (Article × Nat)) :
    history old ds = ds.map (fun p => if verify p.1 then principle p.1 p.2 else none) := by
  induction ds generalizing old with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨d,l⟩ := x
    simp only [history, List.map_cons]
    rw [← revise_exact old d l]
    cases revise old d l <;> simp only [ih, Option.map_some, Option.map_none]

abbrev Key := Σ n, Input n

def Saved.key (s : Saved) : Key := ⟨s.1, s.2.1⟩

theorem lookup_iff (i : Input n) (old : List Saved) :
    (lookup i old).isSome = true ↔ (⟨n, i⟩ : Key) ∈ old.map Saved.key := by
  induction old with
  | nil => simp [lookup]
  | cons s old ih =>
    obtain ⟨m, j, v⟩ := s
    by_cases h : m = n
    · subst m
      by_cases same : j = i
      · subst j; simp [lookup, Saved.key]
      · simp [lookup, Saved.key, same, Ne.symm same, ih, Sigma.mk.injEq]
    · simp [lookup, Saved.key, h, Ne.symm h, ih, Sigma.mk.injEq]

def inputs (d : Article) (args : List (Term n)) (m : Term n) (es : List Entry) : List Key :=
  es.map fun e => ⟨n, d.name, d.params, args, m, e⟩

def hits (old ks : List Key) : List DeclName :=
  (ks.filter fun k => decide (k ∈ old)).map fun k => k.2.entry.label

theorem batch_keys (old : List Saved) (d : Article) (args : List (Term n)) (m : Term n)
    (es : List Entry) (cs : List (Piece n))
    (ok : es.mapM (prepare old d args m) = some cs) :
    (cs.map Piece.save).map Saved.key = inputs d args m es ∧
    (cs.filter Piece.reused).map (fun c => c.input.entry.label) =
      hits (old.map Saved.key) (inputs d args m es) := by
  induction es generalizing cs with
  | nil => simp [List.mapM_nil] at ok; subst cs; simp [inputs, hits]
  | cons e es ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x, hx, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp more
    change some (x :: tail) = some cs at eq
    cases eq
    obtain ⟨keys, report⟩ := ih tail ht
    let i : Input n := ⟨d.name, d.params, args, m, e⟩
    change _ = (⟨n, i⟩ : Key) :: inputs d args m es ∧
      _ = hits _ (⟨n, i⟩ :: inputs d args m es)
    have mem := lookup_iff i old
    unfold hits at report ⊢
    unfold prepare at hx
    dsimp only at hx
    split at hx
    · rename_i code found
      have present := mem.mp (by rw [show lookup i old = some code from found]; rfl)
      cases hx
      simp only [List.map_cons, Piece.save, Saved.key, keys, List.filter_cons, present,
        decide_true, ↓reduceIte, report]
      exact ⟨rfl, rfl⟩
    · rename_i missed
      have gone : (⟨n, i⟩ : Key) ∉ old.map Saved.key := by
        intro h
        have := mem.mpr h
        rw [show lookup i old = none from missed] at this
        contradiction
      split at hx
      · contradiction
      · cases hx
        simp only [List.map_cons, Piece.save, Saved.key, keys, List.filter_cons, gone,
          decide_false, Bool.false_eq_true, ↓reduceIte, report]
        exact ⟨rfl, trivial⟩

def telescope (d : Article) : Nat → {n : Nat} → List (Term n) → List Key
  | p+1, _, args => telescope d p (args.map (rename wk) ++ [.var 0])
  | 0, _, args => inputs d (args.map (rename wk)) (.var 0) d.constructors

theorem rebuild_keys (old : List Saved) (d : Article) (level p : Nat)
    (t : Term n) (args : List (Term n)) (r : Plan n)
    (ok : rebuild old d level p t args = some r) :
    r.saved.map Saved.key = telescope d p args ∧
    r.reused = hits (old.map Saved.key) (telescope d p args) := by
  induction p generalizing n with
  | zero =>
    rw [rebuild] at ok
    obtain ⟨_, _, rem⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cs, methods, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rem
    cases eq
    exact batch_keys old d _ _ _ cs methods
  | succ p ih =>
    cases t <;> rw [rebuild] at ok <;> try contradiction
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ih _ _ tail ht

def keys (d : Article) : List Key := telescope d d.params (n := 0) []

theorem revise_keys {old : List Saved} {d : Article} {level : Nat} {p : Plan 0}
    (ok : revise old d level = some p) :
    p.saved.map Saved.key = keys d ∧ p.reused = hits (old.map Saved.key) (keys d) := by
  unfold revise at ok
  split at ok
  · exact rebuild_keys old d level _ _ _ p ok
  · contradiction

def changes (d f : Article) (l k : Nat) : Option (List DeclName) := do
  let before ← revise [] d l
  let after ← revise before.saved f k
  return after.reused

theorem changes_exact (d f : Article) (l k : Nat) :
    changes d f l k = if verify d && verify f then some (hits (keys d) (keys f)) else none := by
  have status (old : List Saved) (a : Article) (lev : Nat) :
      (revise old a lev).isSome = verify a :=
    Bool.eq_iff_iff.mpr ((accepted_iff ..).trans (verify_iff _).symm)
  unfold changes
  rw [← status [] d l]
  cases hd : revise [] d l with
  | none => rfl
  | some x =>
    dsimp only [bind, Option.bind]
    rw [← status x.saved f k]
    cases hf : revise x.saved f k with
    | none => rfl
    | some y =>
      have reuse := (revise_keys hf).2
      rw [(revise_keys hd).1] at reuse
      exact congrArg some reuse

namespace Controls

def base : Entry := ⟨`root, .const `Tree, []⟩
def step : Entry := ⟨`grow, .pi (.const `Tree) (.const `Tree), [.child]⟩
def extra : Entry := ⟨`tagged, .pi (.const `Data) (.const `Tree), [.data]⟩
def tree (entries : List Entry) : Article := ⟨`Tree, 0, .head 0, entries⟩

def change (entries : List Entry) :=
  changes (tree [base, step]) (tree entries) 0 1

theorem extended : change [step, extra, base] = some [`grow, `root] := by
  simp [change, changes_exact, verify, tree, arity, absent, checkRow, agrees, step, base, extra,
    fields, scan, terminal, full, spine, uniform, hits, keys, telescope, inputs, Sigma.mk.injEq]
theorem field_changed :
    change [base, { extra with label := `grow }] = some [`root] := by
  simp [change, changes_exact, verify, tree, arity, absent, checkRow, agrees, step, base, extra,
    fields, scan, terminal, full, spine, uniform, hits, keys, telescope, inputs, Sigma.mk.injEq]

theorem duplicate : change [base, step, step] = none := by
  simp [change, changes_exact, verify, tree, arity, absent, checkRow, agrees, step, base,
    fields, scan, terminal, full, spine, uniform]

theorem wrong_hypothesis :
    change [base, { step with printed := [.data] }] = none := by
  simp [change, changes_exact, verify, tree, arity, absent, checkRow, agrees, step, base,
    fields, scan, terminal, full, spine, uniform]

end Controls

end Mettapedia.Languages.MeTTa.Relay.InductionRevision
