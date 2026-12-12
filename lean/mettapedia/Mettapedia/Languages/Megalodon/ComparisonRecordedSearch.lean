module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedPaths
public import Mettapedia.GSLT.Control.FinitePathSearch
meta import Mettapedia.Tools.ExposedRepr

@[expose] public section

/-! # Finite search for a transcript made of recorded firings

The search counts uses of primitive equations. An immediate child is paired
with the frame that reconstructs its parent. Enumerating all descendants
therefore retains distinct positions when two children contain the same term.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open RecordedMeaning (sides)
open RecordedMeaning.Wire

def children : Atom → List (Frame × Atom)
  | binary "App" f x => [(.function x,f),(.argument f,x)]
  | binary "TypeApp" f a => [(.typeFunction a,f)]
  | binary "Lam" a (record "lam" [.symbol "none",b]) => [(.lambdaBody a,b)]
  | unary "TypeLam" (record "lam" [.symbol "none",b]) => [(.typeLambdaBody,b)]
  | binary "Imp" p q => [(.antecedent q,p),(.consequent p,q)]
  | binary "All" a (record "lam" [.symbol "none",b]) => [(.forallBody a,b)]
  | unary "TypeAll" (record "lam" [.symbol "none",b]) => [(.typeForallBody,b)]
  | _ => []

private theorem child_of_frame (f : Frame) (t : Atom) : (f,t) ∈ children (f.fill t) := by
  cases f <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem parent_eq {t p} (h : p ∈ children t) : p.1.fill p.2 = t := by
  unfold children at h
  split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals first | obtain rfl := h; rfl | rcases h with rfl | rfl <;> rfl

private theorem child_smaller (f : Frame) (t : Atom) : sizeOf t < sizeOf (f.fill t) := by
  cases f <;> simp [Frame.fill,app,typeApp,lam,typeLam,imp,all,typeAll,con,ap,
    Mettapedia.GSLT.Compilation.EvaluationLocalWords.PortRules.cells,
    Mettapedia.GSLT.Compilation.EvaluationLocalWords.Publication.form] <;> omega

def sites (t : Atom) : List (List Frame × Atom) :=
  ([],t) :: (children t).attach.flatMap fun p =>
    (sites p.val.2).map fun (ctx,u) => (ctx ++ [p.val.1],u)
termination_by sizeOf t
decreasing_by exact lt_of_lt_of_eq (child_smaller p.val.1 p.val.2) (congrArg sizeOf (parent_eq p.property))

private theorem sites_good (t : Atom) : ∀ p ∈ sites t, fill p.1 p.2 = t := by
  intro p found
  rw [sites] at found
  rcases List.mem_cons.mp found with rfl | more
  · rfl
  obtain ⟨⟨⟨f,x⟩,child⟩,_,local_⟩ := List.mem_flatMap.mp more
  obtain ⟨⟨c,u⟩,inside,rfl⟩ := List.mem_map.mp local_
  have sub := sites_good x _ inside
  change fill c u = x at sub
  change fill (c ++ [f]) u = t
  simpa [fill,List.foldl_append] using (congrArg f.fill sub).trans (parent_eq child)
termination_by sizeOf t
decreasing_by exact lt_of_lt_of_eq (child_smaller f x) (congrArg sizeOf (parent_eq child))

private theorem sites_complete (c : List Frame) (x : Atom) : (c,x) ∈ sites (fill c x) := by
  induction c using List.reverseRecOn with
  | nil => rw [sites]; exact List.mem_cons_self
  | append_singleton c f ih =>
    have parent : fill (c ++ [f]) x = f.fill (fill c x) := by simp [fill]
    rw [parent,sites]
    apply List.mem_cons_of_mem; apply List.mem_flatMap.mpr
    let child := child_of_frame f (fill c x)
    exact ⟨⟨(f,fill c x),child⟩,List.mem_attach ..,List.mem_map.mpr ⟨(c,x),ih,rfl⟩⟩

/-- The ground record, its orientation and the surrounding guest fields. -/
structure Move where
  record : Atom
  backwards : Bool
  context : List Frame
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths.Move

def Move.ends (m : Move) : Option (Atom × Atom) := do
  let (a,b) ← sides m.record
  let (x,y) := if m.backwards then (b,a) else (a,b)
  return (fill m.context x,fill m.context y)

def atSite (record : Atom) (backwards : Bool) (c : List Frame) (t : Atom) : Option (Move × Atom) := do
  let (a,b) ← sides record
  let (x,y) := if backwards then (b,a) else (a,b)
  guard (x == t)
  return (⟨record,backwards,c⟩,fill c y)

def movesFrom (rows : List Atom) (t : Atom) : List (Move × Atom) :=
  (sites t).flatMap fun (c,sub) => rows.flatMap fun row => [false,true].filterMap fun back => atSite row back c sub

private theorem atSite_iff {row back c t m u} : atSite row back c t = some (m,u) ↔
    ∃ a b, sides row = some (a,b) ∧ (if back then b else a) = t ∧ m = ⟨row,back,c⟩ ∧ u = fill c (if back then a else b) := by
  cases eq : sides row with
  | none => simp [atSite,eq]
  | some p => obtain ⟨a,b⟩ := p; cases back <;> by_cases h : a = t <;> by_cases j : b = t <;> simp_all [atSite] <;> grind

theorem movesFrom_iff {rows t m u} : (m,u) ∈ movesFrom rows t ↔ m.record ∈ rows ∧ m.ends = some (t,u) := by
  constructor
  · intro inside
    obtain ⟨⟨c,x⟩,site,more⟩ := List.mem_flatMap.mp inside
    obtain ⟨row,stored,hit⟩ := List.mem_flatMap.mp more
    obtain ⟨back,_,applied⟩ := List.mem_filterMap.mp hit
    obtain ⟨a,b,eq,rfl,rfl,rfl⟩ := atSite_iff.mp applied
    have outer := sites_good t _ site
    cases back <;> exact ⟨stored,by simp_all [Move.ends]⟩
  · rintro ⟨stored,applied⟩
    obtain ⟨row,back,c⟩ := m
    cases eq : sides row with
    | none => simp [Move.ends,eq] at applied
    | some p =>
      obtain ⟨a,b⟩ := p
      cases back <;> simp [Move.ends,eq] at applied <;> obtain ⟨rfl,rfl⟩ := applied
      · exact List.mem_flatMap.mpr ⟨(c,a),sites_complete c a,List.mem_flatMap.mpr ⟨row,stored,
          List.mem_filterMap.mpr ⟨false,by simp,(atSite_iff.mpr ⟨a,b,eq,rfl,rfl,rfl⟩)⟩⟩⟩
      · exact List.mem_flatMap.mpr ⟨(c,b),sites_complete c b,List.mem_flatMap.mpr ⟨row,stored,
          List.mem_filterMap.mpr ⟨true,by simp,(atSite_iff.mpr ⟨a,b,eq,rfl,rfl,rfl⟩)⟩⟩⟩

private theorem neighbors {rows : List Atom} {t u} :
    (∃ m, (m,u) ∈ movesFrom rows t) ↔ Relation.SymmGen (Use {x | x ∈ rows}) t u := by
  constructor
  · rintro ⟨⟨row,back,c⟩,ok⟩
    obtain ⟨stored,eq⟩ := movesFrom_iff.mp ok
    cases e : sides row with
    | none => simp [Move.ends,e] at eq
    | some ab =>
      obtain ⟨a,b⟩ := ab
      cases back <;> simp [Move.ends,e] at eq
      · exact .inl ⟨row,stored,a,b,e,c,eq.1.symm,eq.2.symm⟩
      · exact .inr ⟨row,stored,a,b,e,c,eq.2.symm,eq.1.symm⟩
  · rintro (⟨row,stored,a,b,e,c,rfl,rfl⟩ | ⟨row,stored,a,b,e,c,rfl,rfl⟩)
    · exact ⟨⟨row,false,c⟩,movesFrom_iff.mpr ⟨stored,by simp [Move.ends,e]⟩⟩
    · exact ⟨⟨row,true,c⟩,movesFrom_iff.mpr ⟨stored,by simp [Move.ends,e]⟩⟩

/-- Replay the named records at their exact occurrences. -/
def replay (rows : List Atom) (t : Atom) : List Move → Option Atom
  | [] => some t
  | m :: rest => do
    guard (m.record ∈ rows)
    let (a,b) ← m.ends
    guard (a = t)
    replay rows b rest

open Mettapedia.GSLT.Control.FinitePathSearch (Walk)
open Mettapedia.GSLT.Control

/-- A reference explanation search with an explicit primitive-use budget. -/
abbrev search (rows : List Atom) := FinitePathSearch.find (movesFrom rows)

private theorem walk_iff {rows a b ms} : Walk (movesFrom rows) a ms b ↔ replay rows a ms = some b := by
  constructor
  · intro walk
    induction walk with
    | nil => rfl
    | cons edge _ ih =>
      obtain ⟨stored,eq⟩ := movesFrom_iff.mp edge
      simp [replay,stored,eq,ih]
  · intro valid
    induction ms generalizing a with
    | nil => obtain rfl : a = b := Option.some.inj valid; exact .nil _
    | cons m rest ih =>
      by_cases h : m.record ∈ rows
      · cases eq : m.ends with
        | none => simp [replay,h,eq] at valid
        | some ends_ =>
          obtain ⟨x,y⟩ := ends_
          by_cases aligned : x = a
          · subst x; exact .cons (movesFrom_iff.mpr ⟨h,eq⟩) (ih (by simpa [replay,h,eq] using valid))
          · simp [replay,h,eq,aligned] at valid
      · simp [replay,h] at valid

theorem search_replays {rows : List Atom} {a b moves} (n : Nat) (ok : search rows b n a = some moves) :
    moves.length ≤ n ∧ replay rows a moves = some b :=
  ⟨(FinitePathSearch.found ok).1,walk_iff.mp (FinitePathSearch.found ok).2⟩

theorem eventually_iff (rows : List Atom) (a b : Atom) :
    (∃ n, (search rows b n a).isSome) ↔ Path {x | x ∈ rows} a b := by
  rw [Path,←Relation.EqvGen.reflTransGen_symmGen,search,FinitePathSearch.eventually]
  have edge : (fun a b => ∃ m, (m,b) ∈ movesFrom rows a) = Relation.SymmGen (Use {x | x ∈ rows}) :=
    funext fun _ => funext fun _ => propext neighbors
  rw [edge]

/-- Drop the ordinary comparison rows before searching. A use requires its
record to have two endpoints, so filtering preserves all contextual paths. -/
def equations (rows : List Atom) := rows.filter fun row => (sides row).isSome

theorem equations_path (rows : List Atom) (a b) : Path {x | x ∈ equations rows} a b ↔ Path {x | x ∈ rows} a b := by
  have same : Use {x | x ∈ equations rows} = Use {x | x ∈ rows} := by
    funext x y; apply propext
    constructor <;> rintro ⟨r,mem,p,q,eq,c,hx,hy⟩
    · exact ⟨r,(List.mem_filter.mp mem).1,p,q,eq,c,hx,hy⟩
    · exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [eq]⟩,p,q,eq,c,hx,hy⟩
  simp only [Path,same]

open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)
open Mettapedia.GSLT.Compilation.EvaluationLocalWords.Payload (raw)

theorem replay_equations (rows : List Atom) (a : Atom) (ms : List Move) :
    replay (equations rows) a ms = replay rows a ms := by
  induction ms generalizing a with
  | nil => rfl
  | cons m rest ih =>
    by_cases inside : m.record ∈ rows
    · cases e : sides m.record with
      | none => simp [replay,equations,inside,Move.ends,e]
      | some ab =>
        have kept : m.record ∈ equations rows := List.mem_filter.mpr ⟨inside,by simp [e]⟩
        simp [replay,inside,kept,ih]
    · simp [replay,equations,inside]

/-- The witness of existence is a proof and is erased at execution. The
least sufficient depth is found by testing bounded searches. -/
def shortest (rows : List Atom) (a b : Atom) (exists_ : Path {x | x ∈ rows} a b) : List Move :=
  let found := (eventually_iff rows a b).mpr exists_
  let limit := Nat.find found
  (search rows b limit a).get (Nat.find_spec found)

theorem shortest_spec (rows : List Atom) (a b : Atom) (exists_ : Path {x | x ∈ rows} a b) :
    replay rows a (shortest rows a b exists_) = some b ∧
      ∀ ms, replay rows a ms = some b → (shortest rows a b exists_).length ≤ ms.length := by
  have found := (eventually_iff rows a b).mpr exists_
  have exact_ : search rows b (Nat.find found) a = some (shortest rows a b exists_) := (Option.some_get _).symm
  obtain ⟨cost,sound⟩ := search_replays _ exact_
  exact ⟨sound,fun _ h => cost.trans (Nat.find_min' found (FinitePathSearch.complete (walk_iff.mpr h) le_rfl))⟩

/-- Execute on a qualified delivered yes. The evidence search needs neither a
caller-supplied path nor an allowance. Its cost counts uses at distinct
term positions, including repeated uses of one stored primitive equation. -/
def recover {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) : List Move :=
  shortest (equations rows) (raw (w.write s a)) (raw (w.write s b))
    ((equations_path ..).mpr (of_delivery qualified finished positive))

theorem recover_spec {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) :
    let ms := recover qualified finished positive
    replay rows (raw (w.write s a)) ms = some (raw (w.write s b)) ∧ ∀ other,
      replay rows (raw (w.write s a)) other = some (raw (w.write s b)) → ms.length ≤ other.length := by
  simpa only [recover,replay_equations] using shortest_spec (equations rows) _ _ ((equations_path ..).mpr
    (of_delivery qualified finished positive))

end Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths
