module

public import Mettapedia.Machines.TIsa.Derivation.ColumnKeys

/-! A prepared projection uses the same uncertain-candidate contract as a
single column. Hashing the projected key preserves the ordered firings. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.ColumnKeys

namespace Projection

/-- Sequence column projections. Uncertainty before a later miss still
offers the occurrence to the authoritative matcher. -/
def collect {Key : Type*} : List (Projection Key) → Projection (List Key)
  | [] => .key []
  | .key value :: rest => (collect rest).map (value :: ·)
  | .uncertain :: _ => .uncertain
  | .miss :: _ => .miss

theorem collect_wanted {Key : Type*} {columns : List (Projection Key)} {wanted : List Key}
    (admitted : List.Forall₂ (fun p key => p = .key key ∨ p = .uncertain) columns wanted) :
    collect columns = .key wanted ∨ collect columns = .uncertain := by
  induction admitted with
  | nil => exact .inl rfl
  | cons head _ tail =>
    rcases head with rfl | rfl
    · rcases tail with same | unknown
      · exact .inl (by simp [collect, same, map])
      · exact .inr (by simp [collect, unknown, map])
    · exact .inr rfl

end Projection

namespace Keys

variable {T V B Position Key : Type*} {M : Matcher T V B}

theorem requested_columns_sound (keys : Keys M Position Key)
    (bindings : B) (pattern : T) (value : V) {next : B}
    (hit : M.extend bindings pattern value = some next) (columns : List Position)
    {wanted : List Key} (request : columns.mapM (keys.request bindings pattern) = some wanted) :
    List.Forall₂ (fun p key => p = .key key ∨ p = .uncertain)
      (columns.map (keys.project value)) wanted := by
  induction columns generalizing wanted with
  | nil =>
    simp at request
    subst wanted
    exact .nil
  | cons column rest ih =>
    cases first : keys.request bindings pattern column with
    | none => simp [List.mapM_cons, first] at request
    | some key =>
      cases remaining : rest.mapM (keys.request bindings pattern) with
      | none => simp [List.mapM_cons, first, remaining] at request
      | some tail =>
        have same : key :: tail = wanted := by simpa [List.mapM_cons, first, remaining] using request
        subst wanted
        exact .cons (keys.sound hit first) (ih remaining)

/-- A family of projections. Each probe can use any mask whose coordinates
are available in its current bindings. -/
def compositeMasks {Mask : Type*} (keys : Keys M Position Key)
    (columns : Mask → List Position) : Keys M Mask (List Key) where
  project value mask := Projection.collect ((columns mask).map (keys.project value))
  request bindings pattern mask := (columns mask).mapM (keys.request bindings pattern)
  sound := fun {bindings pattern value _ mask _} hit request =>
    Projection.collect_wanted (requested_columns_sound keys bindings pattern value hit (columns mask) request)

/-- One projection key for a fixed list of positions. -/
def composite (keys : Keys M Position Key) (columns : List Position) : Keys M Unit (List Key) :=
  keys.compositeMasks fun _ => columns

/-- Index admission can choose different coordinate masks at different
premises, including a strict subset of the available columns. The scan
still returns exactly the ordered firings. -/
theorem composite_mask_firings_exact {Mask Hash : Type*} [DecidableEq Hash] [DecidableEq V]
    (keys : Keys M Position Key) (columns : Mask → List Position) (hash : List Key → Hash)
    (choose : Store V → B → T → Option Mask) (program : List (Rule T)) (store : Store V) :
    firingsUsing M (((keys.compositeMasks columns).map hash).access choose) program store =
      firings M program store :=
  ((keys.compositeMasks columns).map hash).firings_exact choose program store

theorem composite_hashed_firings_exact {Hash : Type*} [DecidableEq Hash] [DecidableEq V]
    (keys : Keys M Position Key) (columns : List Position) (hash : List Key → Hash)
    (choose : Store V → B → T → Option Unit) (program : List (Rule T)) (store : Store V) :
    firingsUsing M (((keys.composite columns).map hash).access choose) program store =
      firings M program store :=
  ((keys.composite columns).map hash).firings_exact choose program store

end Keys

example : Projection.collect [.key 7, .key 3] = .key ([7, 3] : List Nat) := rfl
example : (Projection.collect [.key 7, .key 5]).admits ([7, 3] : List Nat) = false := rfl
example : (Projection.collect [.key 7, .uncertain]).admits ([7, 3] : List Nat) = true := rfl

end Mettapedia.Machines.TIsa.Derivation.ColumnKeys
