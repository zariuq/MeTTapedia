module

public import Mettapedia.Machines.AssignableArguments.MarksOnCycles
public import Mettapedia.Machines.AssignableArguments.CollectedRecords

/-!
# Terms that get their locations later

A program asks for a term whose arguments it can assign, and often it assigns none. The machine need
not give this term its locations when it builds it. It can share the arguments, and give the term its
locations when the program first assigns one, or whenever it likes. **No program can tell**, if the
machine does this:

* When it builds the term, it leaves numbers free: the next ones, one for each argument. A new
  variable among the arguments has the number for its own. The locations get these numbers later.
* The term raises the bar as soon as it is stored for good, just as it would with its locations, also
  when no variable stands in it.
* Two terms that wait are one if they wait for the same numbers.
* It assigns to no term that waits. It gives the term its locations first.
* When it gives them, it does so for every reference to this term: in the registers, in the kept
  values, in the contents, in the records, and in the registers of the alternatives. The locations
  hold the arguments as the term was built with them. This needs no record, and no retry undoes it.

It does not matter when a term gets its locations, nor in which order the terms do, nor whether an
alternative was opened, retried or cut in the meantime. A collection may come in between: it keeps
the numbers of a term that waits as it would keep the locations, and moves them with the term.

* `Postponing.Run.outs_eq`: the outputs of such a run are those of the machine that gives each term
  its locations at once, and so are the outputs of whatever program follows.
* `Postponing.Fits.exists_compact`: the collector is there. In any state of such a run it can keep
  only what a reader can get at, on the first places.
* `Postponing.lazyOuts_eq`: so it is for the machine that waits until the first assignment.
* `Postponing.given_give`: the reason. Fill in the locations of all terms that wait. The result is
  the same before some of them get their locations, and afterwards.
* `Gives.free_step`, `Layered.Fits.step`: each operation comes to the same with the locations filled
  in and without them. An argument is one step further away behind its location, so following
  variables has to end.

What the machine holds has to fit for this (`Ref.Fits`). A reader that has a term which waits has its
numbers below its frontier too, and each of them is still free, for this term and for this argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedCycles (Heap)
open Mettapedia.Machines.CellHeapPacking (rank)

universe u

variable {T F : Type u}

/-! ## Terms that wait -/

mutual
/-- **A term that has got its locations**, and so has each term in it. `cells t` are the numbers that
were left free for the term with the name `t`, and `functor t` is its functor. The arguments stay
shared if none were left free. -/
def Ref.given (cells : T → List ℕ) (functor : T → F) : Ref T → Ref F
  | .var v => .var v
  | .shared t args =>
    if cells t = [] then .shared (functor t) (Ref.allGiven cells functor args)
    else .located (functor t) (cells t)
  | .located t ws => .located (functor t) ws
def Ref.allGiven (cells : T → List ℕ) (functor : T → F) : List (Ref T) → List (Ref F)
  | [] => []
  | r :: rest => r.given cells functor :: Ref.allGiven cells functor rest
end

/-- **The numbers that are left free**: each has the name of its term, and the argument that the
location will hold. -/
abbrev Reserved (T : Type u) : Type u := ℕ → Option (T × Ref T)

/-- What a variable holds when the numbers left free are filled in. -/
def Reserved.filled (held : Reserved T) (σ : ℕ → Option (Ref T)) (v : ℕ) : Option (Ref T) :=
  ((held v).map Prod.snd).or (σ v)

/-- The numbers from `a` on and below `b` are taken for something else. -/
def Reserved.clear (held : Reserved T) (a b : ℕ) : Reserved T := fun v =>
  if a ≤ v ∧ v < b then none else held v

/-- **What a reader holds fits its frontier `b`**: its variables lie below `b`, and none of them is a
number left free. For each term that waits there is one number below `b` for each argument, and it is
left free for this argument, or the argument is a new variable with this number. -/
inductive Ref.Fits (cells : T → List ℕ) (held : Reserved T) (b : ℕ) : Ref T → Prop
  | var {v : ℕ} : v < b → held v = none → Fits cells held b (.var v)
  | located {t : T} {ws : List ℕ} : (∀ w ∈ ws, w < b ∧ held w = none) →
      Fits cells held b (.located t ws)
  | shared {t : T} {args : List (Ref T)} : (∀ r ∈ args, Fits cells held b r) →
      (cells t ≠ [] → List.Forall₂ (fun w r => w < b ∧ (held w = some (t, r) ∨ r = .var w))
        (cells t) args) → Fits cells held b (.shared t args)

section Given

variable {cells : T → List ℕ} {functor : T → F} {held held' : Reserved T} {t : T}
  {args : List (Ref T)} {r : Ref T} {b b' : ℕ}

theorem Ref.allGiven_eq_map (args : List (Ref T)) :
    Ref.allGiven cells functor args = args.map (Ref.given cells functor) := by
  induction args with
  | nil => rfl
  | cons r rest ih => exact congrArg (r.given cells functor :: ·) ih

theorem Ref.given_shares (none : cells t = []) : (Ref.shared t args).given cells functor =
    .shared (functor t) (args.map (Ref.given cells functor)) := by
  rw [Ref.given, ite_eq_left none, Ref.allGiven_eq_map]

theorem Ref.given_waits (some : cells t ≠ []) :
    (Ref.shared t args).given cells functor = .located (functor t) (cells t) := by
  rw [Ref.given, ite_eq_right some]

theorem Ref.given_var {v : ℕ} : r.given cells functor = .var v ↔ r = .var v := by
  cases r with
  | var w => exact ⟨fun eq => by cases eq; rfl, fun eq => by cases eq; rfl⟩
  | located => exact ⟨nofun, nofun⟩
  | shared t args =>
    refine ⟨fun eq => ?_, nofun⟩
    rw [Ref.given] at eq
    split at eq <;> cases eq

mutual
/-- A term in which no variable stands, with its locations too, has no part that waits. -/
theorem Ref.fits_of_fixed (held : Reserved T) (b : ℕ) : ∀ r : Ref T,
    (r.given cells functor).fixed = true → r.fixed = true ∧ r.Fits cells held b
  | .var _, fixed => nomatch fixed
  | .located _ ws, fixed => ⟨fixed, .located (by rw [List.isEmpty_iff.1 fixed]; exact nofun)⟩
  | .shared t args, fixed => by
    rw [Ref.given] at fixed
    split at fixed
    · next none =>
      obtain ⟨all, fits⟩ := Ref.allFits_of_fixed held b args fixed
      exact ⟨all, .shared fits fun some => (some none).elim⟩
    · next some => exact (some (List.isEmpty_iff.1 fixed)).elim
theorem Ref.allFits_of_fixed (held : Reserved T) (b : ℕ) : ∀ args : List (Ref T),
    Ref.allFixed (Ref.allGiven cells functor args) = true →
      Ref.allFixed args = true ∧ ∀ r ∈ args, r.Fits cells held b
  | [], _ => ⟨rfl, nofun⟩
  | r :: rest, fixed => by
    rw [Ref.allGiven, Ref.allFixed, Bool.and_eq_true] at fixed
    obtain ⟨one, fits⟩ := Ref.fits_of_fixed held b r fixed.1
    obtain ⟨all, rest⟩ := Ref.allFits_of_fixed held b rest fixed.2
    exact ⟨by rw [Ref.allFixed, one, all]; rfl, List.forall_mem_cons.2 ⟨fits, rest⟩⟩
end

theorem Ref.Fits.mono (fits : r.Fits cells held b) (le : b ≤ b')
    (same : ∀ v < b, held' v = held v) : r.Fits cells held' b' := by
  induction fits with
  | var lt free => exact .var (lt.trans_le le) ((same _ lt).trans free)
  | located all => exact .located fun w mem =>
      ⟨(all w mem).1.trans_le le, (same w (all w mem).1).trans (all w mem).2⟩
  | shared _ waits ih => exact .shared ih fun some => (waits some).imp fun w r ⟨lt, h⟩ =>
      ⟨lt.trans_le le, h.imp_left (same w lt).trans⟩

theorem Reserved.clear_of_le (held : Reserved T) (le : b' ≤ b) : held.clear b b' = held :=
  funext fun _ => ite_eq_right fun h => Nat.not_lt.2 (le.trans h.1) h.2

theorem Reserved.clear_self (held : Reserved T) (a : ℕ) : held.clear a a = held :=
  held.clear_of_le (Nat.le_refl a)

theorem Reserved.clear_next (held : Reserved T) (lt : b < b') :
    Reserved.clear (Function.update held b none) (b + 1) b' = held.clear b b' := by
  funext v
  by_cases here : v = b
  · subst here
    rw [clear, clear, ite_eq_right fun h => Nat.not_succ_le_self v h.1, Function.update_self,
      ite_eq_left ⟨Nat.le_refl v, lt⟩]
  · rw [clear, clear, Function.update_of_ne here]
    exact if_congr (by omega) rfl rfl

theorem Reserved.clear_one (held : Reserved T) (b : ℕ) :
    held.clear b (b + 1) = Function.update held b none :=
  (held.clear_next (Nat.lt_succ_self b)).symm.trans (Reserved.clear_self _ _)

/-- Following variables comes to the same in both stores. The second one may have the locations of some
terms only, with the numbers `cells'`. -/
theorem chase_given {cells' : T → List ℕ} {σ : ℕ → Option (Ref T)} {σ' : ℕ → Option (Ref F)}
    (same : ∀ v, held v = none → σ' v = (σ v).map (Ref.given cells' functor))
    (closed : ∀ v < b, ∀ r, held.filled σ v = some r → r.Fits cells held b) :
    ∀ (n : ℕ) (r : Ref T), r.Fits cells held b →
      chase σ' n (r.given cells' functor) = (chase σ n r).given cells' functor ∧
        (chase σ n r).Fits cells held b
  | 0, _, fits => ⟨rfl, fits⟩
  | n + 1, .var v, fits => by
    obtain ⟨lt, free⟩ : v < b ∧ held v = none := by cases fits with | var lt free => exact ⟨lt, free⟩
    simp only [Ref.given, chase, same v free]
    cases found : σ v with
    | none => exact ⟨rfl, fits⟩
    | some r =>
      exact chase_given same closed n r (closed v lt r (by rw [Reserved.filled, free]; exact found))
  | _ + 1, .shared t args, fits => by
    refine ⟨?_, fits⟩
    by_cases none : cells' t = []
    · rw [Ref.given_shares none]; exact (Ref.given_shares none).symm
    · rw [Ref.given_waits none]; exact (Ref.given_waits none).symm
  | _ + 1, .located .., fits => ⟨rfl, fits⟩

end Given

/-! ## What the computation holds -/

/-- What a reader sees when the locations are filled in. -/
def View.given (cells : T → List ℕ) (functor : T → F) (held : Reserved T) (c : View T) : View F where
  next := c.next
  store v := (held.filled c.store v).map (Ref.given cells functor)
  regs := c.regs.map (Ref.given cells functor)
  kept k := (c.kept k).map (Ref.given cells functor)

/-- All that a reader holds fits. -/
structure View.Fits (cells : T → List ℕ) (held : Reserved T) (c : View T) : Prop where
  regs : ∀ r ∈ c.regs, r.Fits cells held c.next
  kept : ∀ k r, c.kept k = some r → r.Fits cells held c.next
  store : ∀ v < c.next, ∀ r, held.filled c.store v = some r → r.Fits cells held c.next

/-- **`c'` is `c` with the locations filled in**, and all that `c` holds fits. -/
structure Gives (cells : T → List ℕ) (functor : T → F) (held : Reserved T) (c : State T)
    (c' : State F) : Prop where
  view : c'.view = c.view.given cells functor held
  fits : c.view.Fits cells held

/-- An operation with other names for the functors. -/
def Op.map (functor : T → F) : Op T → Op F
  | .fresh => .fresh
  | .build named t args => .build named (functor t) args
  | .bind x y => .bind x y
  | .assign undone x i y => .assign undone x i y
  | .arg x i => .arg x i
  | .look x => .look x
  | .same x y => .same x y
  | .older x y => .older x y
  | .save => .save
  | .retry => .retry
  | .cut n => .cut n
  | .put k x => .put k x
  | .get k => .get k

/-- An output with other names for the functors. -/
def Out.map (functor : T → F) : Out T → Out F
  | .ok => .ok
  | .no => .no
  | .free => .free
  | .term t n => .term (functor t) n
  | .unnamed => .unnamed

/-- What a register holds, without the locations and with them. -/
inductive Shape (cells : T → List ℕ) (functor : T → F) (held : Reserved T) (b : ℕ) :
    Option (Ref T) → Option (Ref F) → Prop
  | none : Shape cells functor held b none none
  | var {v : ℕ} : v < b → held v = .none → Shape cells functor held b (some (.var v)) (some (.var v))
  | located {t : T} {ws : List ℕ} : (∀ w ∈ ws, w < b ∧ held w = .none) →
      Shape cells functor held b (some (.located t ws)) (some (.located (functor t) ws))
  | shares {t : T} {args : List (Ref T)} : cells t = [] → (∀ r ∈ args, r.Fits cells held b) →
      Shape cells functor held b (some (.shared t args))
        (some (.shared (functor t) (args.map (Ref.given cells functor))))
  | waits {t : T} {args : List (Ref T)} : cells t ≠ [] → (∀ r ∈ args, r.Fits cells held b) →
      List.Forall₂ (fun w r => w < b ∧ (held w = some (t, r) ∨ r = .var w)) (cells t) args →
      Shape cells functor held b (some (.shared t args)) (some (.located (functor t) (cells t)))

section Gives

variable {cells : T → List ℕ} {functor : T → F} {held : Reserved T} {c d : State T} {c' d' : State F}
  {r : Ref T}

theorem Ref.older_given (a b : Ref T) :
    (a.given cells functor).older (b.given cells functor) = (a.older b).map functor := by
  have no {r s : Ref F} (term : (∀ v, r ≠ .var v) ∨ ∀ v, s ≠ .var v) : r.older s = .no := by
    cases r with
    | var v => cases s with
      | var w => exact (term.elim (· v rfl) (· w rfl)).elim
      | _ => rfl
    | _ => rfl
  cases a with
  | var v => cases b with
    | var w =>
      show (if v < w then Out.ok else .no) = (if v < w then Out.ok else .no).map functor
      split <;> rfl
    | _ => exact no (.inr fun _ eq => nomatch Ref.given_var.1 eq)
  | _ => exact no (.inl fun _ eq => nomatch Ref.given_var.1 eq)

theorem Gives.next (gives : Gives cells functor held c c') : c'.next = c.next :=
  congrArg View.next gives.view

theorem Gives.store (gives : Gives cells functor held c c') (v : ℕ) :
    c'.heap.store v = (held.filled c.heap.store v).map (Ref.given cells functor) :=
  congrFun (congrArg View.store gives.view) v

theorem Gives.deref (gives : Gives cells functor held c c') (fits : r.Fits cells held c.next) :
    c'.deref (r.given cells functor) = (c.deref r).given cells functor ∧
      (c.deref r).Fits cells held c.next := by
  rw [State.deref, State.deref, gives.next]
  exact chase_given (fun v free => (gives.store v).trans (by rw [Reserved.filled, free]; rfl))
    gives.fits.store _ r fits

theorem Gives.value (gives : Gives cells functor held c c') (x : ℕ) :
    c'.value x = (c.value x).map (Ref.given cells functor) ∧
      ∀ r, c.value x = some r → r.Fits cells held c.next := by
  have regs : c'.regs = c.regs.map (Ref.given cells functor) := congrArg View.regs gives.view
  rw [State.value, State.value, regs, List.getElem?_map]
  cases at_x : c.regs[x]? with
  | none => exact ⟨rfl, nofun⟩
  | some r =>
    have ⟨same, fits⟩ := gives.deref (gives.fits.regs r (List.mem_of_getElem? at_x))
    exact ⟨congrArg some same, fun _ eq => Option.some.inj eq ▸ fits⟩

theorem Gives.shape (gives : Gives cells functor held c c') (x : ℕ) :
    Shape cells functor held c.next (c.value x) (c'.value x) := by
  obtain ⟨at_x', fits⟩ := gives.value x
  rw [at_x']
  cases at_x : c.value x with
  | none => exact .none
  | some r =>
    cases fits r at_x with
    | var lt free => exact .var lt free
    | located all => exact .located all
    | @shared t args all waits =>
      by_cases never : cells t = []
      · rw [Option.map_some, Ref.given_shares never]; exact .shares never all
      · rw [Option.map_some, Ref.given_waits never]; exact .waits never all (waits never)

theorem Gives.push (gives : Gives cells functor held c c') (fits : r.Fits cells held c.next) :
    Gives cells functor held (c.push r) (c'.push (r.given cells functor)) where
  view := by
    show ({c'.view with regs := c'.view.regs ++ [r.given cells functor]} : View F) =
      ⟨_, _, (c.regs ++ [r]).map _, _⟩
    rw [gives.view, List.map_append]
    rfl
  fits := {gives.fits with
    regs := fun s mem => (List.mem_append.1 mem).elim (gives.fits.regs s) fun mem =>
      List.mem_singleton.1 mem ▸ fits}

/-- One number is filled: with a new variable, with an argument that waits, or with what an operation
writes. -/
theorem Gives.fill (gives : Gives cells functor held c c') {w n : ℕ} (entry : Option (T × Ref T))
    (content : Option (Ref T)) (le : c.next ≤ n) (below : ∀ v < n, v < c.next ∨ v = w)
    (same : ∀ v < c.next, Function.update held w entry v = held v)
    (fits : ∀ r, (entry.map Prod.snd).or content = some r → r.Fits cells held c.next)
    (view : d.view = {c.view with next := n, store := Function.update c.heap.store w content})
    (view' : d'.view = {c'.view with
      next := n
      store := Function.update c'.heap.store w
        (((entry.map Prod.snd).or content).map (Ref.given cells functor))}) :
    Gives cells functor (Function.update held w entry) d d' := by
  have found (v : ℕ) : Reserved.filled (Function.update held w entry)
      (Function.update c.heap.store w content) v =
        if v = w then (entry.map Prod.snd).or content else held.filled c.heap.store v := by
    by_cases here : v = w
    · subst here
      rw [ite_eq_left rfl, Reserved.filled, Function.update_self, Function.update_self]
    · rw [ite_eq_right here, Reserved.filled, Function.update_of_ne here, Function.update_of_ne here]
      rfl
  have grow {r : Ref T} (fits : r.Fits cells held c.next) :
      r.Fits cells (Function.update held w entry) n := fits.mono le same
  refine ⟨view'.trans ?_, ?_⟩
  · show ({c'.view with next := n, store := Function.update c'.view.store w _} : View F) = _
    rw [gives.view, view]
    refine congrArg (fun store => (⟨n, store, _, _⟩ : View F)) (funext fun v => ?_)
    refine Eq.trans ?_ (congrArg (Option.map _) (found v).symm)
    by_cases here : v = w
    · rw [ite_eq_left here, here]
      exact Function.update_self ..
    · rw [ite_eq_right here]
      exact Function.update_of_ne here _ _
  · rw [view]
    refine ⟨fun r mem => grow (gives.fits.regs r mem), fun k r eq => grow (gives.fits.kept k r eq),
      fun v lt r eq => ?_⟩
    have eq := (found v).symm.trans eq
    by_cases here : v = w
    · rw [ite_eq_left here] at eq
      exact grow (fits r eq)
    · rw [ite_eq_right here] at eq
      exact grow (gives.fits.store v ((below v lt).resolve_right here) r eq)

/-- The next number is taken. -/
theorem Gives.allocate (gives : Gives cells functor held c c') (entry : Option (T × Ref T))
    (content : Option (Ref T))
    (fits : ∀ r, (entry.map Prod.snd).or content = some r → r.Fits cells held c.next)
    (view : d.view = {c.view with
      next := c.next + 1, store := Function.update c.heap.store c.next content})
    (view' : d'.view =
      (c'.new (((entry.map Prod.snd).or content).map (Ref.given cells functor))).view) :
    Gives cells functor (Function.update held c.next entry) d d' :=
  gives.fill entry content (Nat.le_succ _)
    (fun _ lt => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt))
    (fun _ lt => Function.update_of_ne (Nat.ne_of_lt lt) _ _) fits view
    (by rw [view', ← gives.next]; rfl)

/-- A variable is written. -/
theorem Gives.overwrite (gives : Gives cells functor held c c') {w : ℕ} (free : held w = none)
    (content : Option (Ref T)) (fits : ∀ r, content = some r → r.Fits cells held c.next)
    (view : d.view = {c.view with store := Function.update c.heap.store w content})
    (view' : d'.view = {c'.view with
      store := Function.update c'.heap.store w (content.map (Ref.given cells functor))}) :
    Gives cells functor held d d' := by
  have same : Function.update held w none = held := free ▸ Function.update_eq_self w held
  exact same ▸ gives.fill none content (Nat.le_refl _) (fun _ => .inl) (fun _ _ => by rw [same]) fits
    view (by rw [view', ← gives.next]; rfl)

theorem Gives.put (gives : Gives cells functor held c c') (fits : r.Fits cells held c.next) (k : ℕ) :
    Gives cells functor held {c with kept := Function.update c.kept k (some r)}
      {c' with kept := Function.update c'.kept k (some (r.given cells functor))} where
  view := by
    show ({c'.view with kept := Function.update c'.view.kept k _} : View F) = _
    rw [gives.view]
    exact congrArg (fun kept => (⟨_, _, _, kept⟩ : View F))
      (Function.comp_update (Option.map (Ref.given cells functor)) c.kept k (some r)).symm
  fits := {gives.fits with
    kept := fun k' s found => by
      have found : Function.update c.kept k (some r) k' = some s := found
      by_cases here : k' = k
      · subst here
        rw [Function.update_self] at found
        exact Option.some.inj found ▸ fits
      · rw [Function.update_of_ne here] at found
        exact gives.fits.kept k' s found}

/-! ### Building -/

theorem Gives.variable (gives : Gives cells functor held c c') :
    Gives cells functor (Function.update held c.next none) ((c.new none).push (.var c.next))
      ((c'.new none).push (.var c'.next)) := by
  rw [gives.next]
  exact (gives.allocate (d' := c'.new none) none none nofun rfl rfl).push
    (.var (Nat.lt_succ_self _) (Function.update_self ..))

theorem Gives.cleared {e : State T} {e' : State F} (lt : c.next < e.next)
    (gives : Gives cells functor
      (Reserved.clear (Function.update held c.next none) (c.next + 1) e.next) e e') :
    Gives cells functor (held.clear c.next e.next) e e' := held.clear_next lt ▸ gives

theorem Gives.locate (gives : Gives cells functor held c c') (args : List (Option ℕ)) :
    (c'.locate args).2 = (c.locate args).2 ∧ Gives cells functor
      (held.clear c.next (c.locate args).1.next) (c.locate args).1 (c'.locate args).1 := by
  induction args generalizing c c' held with
  | nil => exact ⟨rfl, (held.clear_self _).symm ▸ gives⟩
  | cons arg rest ih =>
    cases arg with
    | none =>
      have first : Gives cells functor (Function.update held c.next none)
          ((c.newLocation none).push (.var c.next)) ((c'.newLocation none).push (.var c'.next)) :=
        ⟨gives.variable.view, gives.variable.fits⟩
      obtain ⟨same, last⟩ := ih first
      exact ⟨congrArg₂ List.cons gives.next same,
        last.cleared (Grown.locate ((c.newLocation none).push (.var c.next)) rest).next⟩
    | some x =>
      have first : Gives cells functor (Function.update held c.next none)
          (c.newLocation (c.value x)) (c'.newLocation (c'.value x)) :=
        gives.allocate none (c.value x) (gives.value x).2 rfl (by rw [(gives.value x).1]; rfl)
      obtain ⟨same, last⟩ := ih first
      exact ⟨congrArg₂ List.cons gives.next same,
        last.cleared (Grown.locate (c.newLocation (c.value x)) rest).next⟩

theorem Gives.share (gives : Gives cells functor held c c') (args : List (Option ℕ)) :
    (c'.share args).2 = (c.share args).2.map (Ref.given cells functor) ∧
      (∀ r ∈ (c.share args).2,
        r.Fits cells (held.clear c.next (c.share args).1.next) (c.share args).1.next) ∧
      Gives cells functor (held.clear c.next (c.share args).1.next) (c.share args).1
        (c'.share args).1 := by
  induction args generalizing c c' held with
  | nil => exact ⟨rfl, nofun, (held.clear_self _).symm ▸ gives⟩
  | cons arg rest ih =>
    -- A new variable comes first, in a register or not.
    have new {e : State T} {e' : State F} (next : e.next = c.next + 1)
        (first : Gives cells functor (Function.update held c.next none) e e') :
        (.var c'.next :: (e'.share rest).2 : List (Ref F)) =
            (.var c.next :: (e.share rest).2).map (Ref.given cells functor) ∧
          (∀ r ∈ (.var c.next :: (e.share rest).2 : List (Ref T)),
            r.Fits cells (held.clear c.next (e.share rest).1.next) (e.share rest).1.next) ∧
          Gives cells functor (held.clear c.next (e.share rest).1.next) (e.share rest).1
            (e'.share rest).1 := by
      have lt : c.next < (e.share rest).1.next :=
        (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) next.symm).trans_le (Grown.share _ rest).next
      obtain ⟨same, fits, last⟩ := ih first
      rw [next, held.clear_next lt] at fits last
      exact ⟨congrArg₂ List.cons (congrArg Ref.var gives.next) same, List.forall_mem_cons.2
        ⟨.var lt (ite_eq_left ⟨Nat.le_refl _, lt⟩), fits⟩, last⟩
    cases arg with
    | none => exact new rfl gives.variable
    | some x =>
      obtain ⟨value, known⟩ := gives.value x
      cases found : c.value x with
      | none =>
        rw [found] at value
        simp only [State.share, found, value, Option.map_none]
        exact new rfl (gives.allocate none none nofun rfl rfl)
      | some r =>
        rw [found] at value
        simp only [State.share, found, value, Option.map_some]
        obtain ⟨same, fits, last⟩ := ih gives
        exact ⟨congrArg _ same, List.forall_mem_cons.2 ⟨(known r found).mono (Grown.share _ rest).next
          fun v lt => ite_eq_right fun h => Nat.not_le.2 lt h.1, fits⟩, last⟩

/-! ### Following an argument that waits -/

/-- Variables on the way lie below the frontier. -/
theorem Gives.path (gives : Gives cells functor held c c') {s t : Ref F} {l : List ℕ}
    (path : Leads c'.heap.store s l t) :
    ∀ r : Ref T, r.Fits cells held c.next → r.given cells functor = s → ∀ v ∈ l, v < c.next := by
  induction path with
  | free | shared | located => exact fun _ _ _ => nofun
  | @bound v s t l found _ ih =>
    intro r fits eq
    obtain rfl := Ref.given_var.1 eq
    obtain ⟨r, at_v, eq⟩ := Option.map_eq_some_iff.1 ((gives.store v).symm.trans found)
    have lt : v < c.next := by cases fits with | var lt => exact lt
    exact List.forall_mem_cons.2 ⟨lt, ih r (gives.fits.store v lt r at_v) eq⟩

/-- An argument that waits is found behind its location, one step further. -/
theorem Gives.deref_held (gives : Gives cells functor held c c') (ends : Ends c') {w : ℕ} {t : T}
    (read : Reads c' (.var w)) (lt : w < c.next) (fits : r.Fits cells held c.next)
    (which : held w = some (t, r) ∨ r = .var w) :
    c'.deref (.var w) = (c.deref r).given cells functor := by
  rcases which with waits | rfl
  · have found : c'.heap.store w = some (r.given cells functor) := by
      rw [gives.store, Reserved.filled, waits]; rfl
    obtain ⟨l, t, path⟩ := ends _ read
    cases path with
    | free free => cases found.symm.trans free
    | bound found' path =>
      obtain rfl := Option.some.inj (found.symm.trans found')
      have enough := Leads.length_le (.bound found path) (n := c'.next)
        (List.forall_mem_cons.2 ⟨lt.trans_eq gives.next.symm, fun v mem =>
          (gives.path path r fits rfl v mem).trans_eq gives.next.symm⟩)
      rw [← (gives.deref fits).1, State.deref, State.deref, Leads.chase_eq (.bound found path) enough,
        path.chase_eq (Nat.le_of_succ_le enough)]
  · exact (gives.deref fits).1

/-! ### Writing -/

section Bind

variable {x y v : ℕ}

theorem step_bind_none (none : ∀ v r, c.value x = some (.var v) → c.value y ≠ some r) :
    step c (.bind x y) = (c, .no) ∧ written c (.bind x y) = .none := by
  cases at_x : c.value x with
  | none => simp only [step, written, at_x, and_self]
  | some a => cases a with
    | var v => cases at_y : c.value y with
      | none => simp only [step, written, at_x, at_y, and_self]
      | some r => exact (none v r at_x at_y).elim
    | _ => simp only [step, written, at_x, and_self]

theorem step_bind_self (at_x : c.value x = some (.var v)) (at_y : c.value y = some (.var v)) :
    step c (.bind x y) = (c, .ok) ∧ written c (.bind x y) = none := by
  simp only [step, written, at_x, at_y, ite_true, and_self]

theorem step_bind_some (at_x : c.value x = some (.var v)) (at_y : c.value y = some r)
    (other : r ≠ .var v) :
    step c (.bind x y) = ({c with heap := c.heap.write v (some r)}, .ok) ∧
      written c (.bind x y) = some (v, true) := by
  cases r with
  | var w =>
    have other : w ≠ v := fun same => other (same ▸ rfl)
    simp only [step, written, at_x, at_y, other, ite_false, and_self]
  | _ => simp only [step, written, at_x, at_y, and_self]

end Bind

theorem Gives.bind (gives : Gives cells functor held c c') (x y : ℕ) :
    (Gives cells functor (held.clear c.next (step c (.bind x y)).1.next) (step c (.bind x y)).1
        (step c' (.bind x y)).1 ∧ (step c' (.bind x y)).2 = (step c (.bind x y)).2.map functor) ∧
      written c' (.bind x y) = written c (.bind x y) ∧
      ∀ w undone, written c (.bind x y) = some (w, undone) → held w = none := by
  obtain ⟨at_x', fits_x⟩ := gives.value x
  obtain ⟨at_y', fits_y⟩ := gives.value y
  by_cases both : ∃ v r, c.value x = some (.var v) ∧ c.value y = some r
  · obtain ⟨v, r, at_x, at_y⟩ := both
    rw [at_x] at at_x'
    rw [at_y] at at_y'
    by_cases one : r = .var v
    · subst one
      obtain ⟨eq, unwritten⟩ := step_bind_self at_x at_y
      obtain ⟨eq', unwritten'⟩ := step_bind_self at_x' at_y'
      rw [eq, eq', unwritten, unwritten']
      exact ⟨⟨(held.clear_self c.next).symm ▸ gives, rfl⟩, rfl, nofun⟩
    · obtain ⟨eq, wrote⟩ := step_bind_some at_x at_y one
      obtain ⟨eq', wrote'⟩ := step_bind_some at_x' at_y' (mt Ref.given_var.1 one)
      have free : held v = none := by cases fits_x _ at_x with | var _ free => exact free
      have last : Gives cells functor held {c with heap := c.heap.write v (some r)}
          {c' with heap := c'.heap.write v (some (r.given cells functor))} :=
        gives.overwrite free (some r) (fun _ same => Option.some.inj same ▸ fits_y r at_y) rfl rfl
      rw [eq, eq', wrote, wrote']
      exact ⟨⟨(held.clear_self c.next).symm ▸ last, rfl⟩, rfl,
        fun _ _ same => by cases same; exact free⟩
  · obtain ⟨eq, unwritten⟩ := step_bind_none fun v r at_x at_y => both ⟨v, r, at_x, at_y⟩
    obtain ⟨eq', unwritten'⟩ := step_bind_none (c := c') (x := x) (y := y) fun v r at_x at_y => by
      obtain ⟨a, at_x, var⟩ := Option.map_eq_some_iff.1 (at_x'.symm.trans at_x)
      obtain ⟨b, at_y, _⟩ := Option.map_eq_some_iff.1 (at_y'.symm.trans at_y)
      exact both ⟨v, b, Ref.given_var.1 var ▸ at_x, at_y⟩
    rw [eq, eq', unwritten, unwritten']
    exact ⟨⟨(held.clear_self c.next).symm ▸ gives, rfl⟩, rfl, nofun⟩

theorem Gives.content (gives : Gives cells functor held c c') (w : ℕ) (y : Option ℕ) :
    AssignableArguments.content c' w y =
        (AssignableArguments.content c w y).map (Ref.given cells functor) ∧
      ∀ r, AssignableArguments.content c w y = some r → r.Fits cells held c.next := by
  refine ⟨?_, fun r found => have ⟨x, _, value, _⟩ := content_some found; (gives.value x).2 r value⟩
  cases y with
  | none => rfl
  | some x =>
    simp only [AssignableArguments.content, Option.bind_some, (gives.value x).1]
    cases c.value x with
    | none => rfl
    | some a => cases a with
      | var v =>
        show (if v = w then none else some (Ref.var v)) =
          Option.map _ (if v = w then none else some (Ref.var v))
        split <;> rfl
      | located => rfl
      | shared t args =>
        show (match some ((Ref.shared t args).given cells functor) with
          | some (.var v) => if v = w then none else some (.var v)
          | other => other) = some ((Ref.shared t args).given cells functor)
        by_cases never : cells t = []
        · rw [Ref.given_shares never]
        · rw [Ref.given_waits never]

/-! ### One operation -/

/-- The operation leaves the terms that wait alone: it assigns to none of them. It gives a term that
it builds its locations, unless this term never waits. A comparison goes another way. -/
def Op.Plain (cells : T → List ℕ) (c : State T) : Op T → Prop
  | .build false t _ => cells t = []
  | .assign _ x _ _ => ∀ t args, c.value x = some (.shared t args) → cells t = []
  | .same _ _ => False
  | _ => True

/-- **What it writes** is the same with the locations and without them, and it is no number left
free. -/
theorem Gives.written (gives : Gives cells functor held c c') {op : Op T} (plain : op.Plain cells c) :
    AssignableArguments.written c' (op.map functor) = AssignableArguments.written c op ∧
      ∀ w undone, AssignableArguments.written c op = some (w, undone) → held w = none := by
  cases op with
  | bind x y => exact (gives.bind x y).2
  | assign undone x i y =>
    have shape := gives.shape x
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at shape
    simp only [Op.map, AssignableArguments.written, at_x, at_x']
    cases shape with
    | none | var | shares => exact ⟨rfl, nofun⟩
    | waits some => exact (some (plain _ _ at_x)).elim
    | located all =>
      refine ⟨rfl, fun w undone wrote => ?_⟩
      obtain ⟨_, at_i, eq⟩ := Option.map_eq_some_iff.1 wrote
      cases eq
      exact (all w (List.mem_of_getElem? at_i)).2
  | _ => exact ⟨rfl, nofun⟩

/-- **One operation, with the locations and without them**: they come to the same, and so does what the
program learns. Following variables has to end where the locations are, because an argument is one step
further there. -/
theorem Gives.free_step (gives : Gives cells functor held c c') (ends : Ends c') {op : Op T}
    (free : ¬ op.Controls) (plain : op.Plain cells c) :
    Gives cells functor (held.clear c.next (step c op).1.next) (step c op).1
        (step c' (op.map functor)).1 ∧ (step c' (op.map functor)).2 = (step c op).2.map functor := by
  have pushed {r : Ref T} {r' : Ref F} (fits : r.Fits cells held c.next)
      (same : r' = r.given cells functor) :
      Gives cells functor (held.clear c.next (c.push r).next) (c.push r) (c'.push r') :=
    (held.clear_self c.next).symm ▸ same ▸ gives.push fits
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | same => exact plain.elim
  | fresh => exact ⟨(held.clear_one c.next).symm ▸ gives.variable, rfl⟩
  | build named t args =>
    cases named with
    | true =>
      obtain ⟨same, last⟩ := gives.locate args
      have new := c.locate_cells args
      refine ⟨?_, rfl⟩
      show Gives _ _ _ _ ((c'.locate args).1.push (.located (functor t) (c'.locate args).2))
      rw [same]
      exact last.push (.located fun w mem =>
        ⟨(new w mem).2.1, ite_eq_left ⟨(new w mem).1, (new w mem).2.1⟩⟩)
    | false =>
      have never : cells t = [] := plain
      obtain ⟨same, fits, last⟩ := gives.share args
      have last := last.push (.shared (t := t) fits fun some => (some never).elim)
      refine ⟨?_, rfl⟩
      show Gives _ _ _ _ ((c'.share args).1.push (.shared (functor t) (c'.share args).2))
      rw [same, ← Ref.given_shares never]
      exact last
  | bind x y => exact (gives.bind x y).1
  | assign undone x i y =>
    have shape := gives.shape x
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at shape
    cases shape with
    | none | var =>
      simp only [Op.map, step, at_x, at_x', held.clear_self]
      exact ⟨gives, rfl⟩
    | shares =>
      simp only [Op.map, step, at_x, at_x', held.clear_self, List.length_map]
      exact ⟨gives, by split <;> rfl⟩
    | waits some => exact (some (plain _ _ at_x)).elim
    | @located t ws all =>
      cases at_i : ws[i]? with
      | none =>
        simp only [Op.map, step, at_x, at_x', at_i, held.clear_self]
        exact ⟨gives, rfl⟩
      | some w =>
        obtain ⟨same, fits⟩ := gives.content w y
        have unheld := (all w (List.mem_of_getElem? at_i)).2
        simp only [Op.map, step, at_x, at_x', at_i, same]
        refine ⟨?_, rfl⟩
        cases undone <;>
          exact (held.clear_self c.next).symm ▸ gives.overwrite unheld _ fits rfl rfl
  | arg x i =>
    have shape := gives.shape x
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at shape
    cases shape with
    | none | var =>
      simp only [Op.map, step, at_x, at_x', held.clear_self]
      exact ⟨gives, rfl⟩
    | @located t ws all =>
      cases at_i : ws[i]? with
      | none =>
        simp only [Op.map, step, at_x, at_x', at_i, held.clear_self]
        exact ⟨gives, rfl⟩
      | some w =>
        obtain ⟨lt, free⟩ := all w (List.mem_of_getElem? at_i)
        obtain ⟨same, fits⟩ := gives.deref (.var lt free)
        simp only [Op.map, step, at_x, at_x', at_i]
        exact ⟨pushed fits same, rfl⟩
    | @shares t args _ all =>
      cases at_i : args[i]? with
      | none =>
        simp only [Op.map, step, at_x, at_x', List.getElem?_map, at_i, Option.map_none,
          held.clear_self]
        exact ⟨gives, rfl⟩
      | some r =>
        obtain ⟨same, fits⟩ := gives.deref (all r (List.mem_of_getElem? at_i))
        simp only [Op.map, step, at_x, at_x', List.getElem?_map, at_i, Option.map_some]
        exact ⟨pushed fits same, rfl⟩
    | @waits t args _ all waits =>
      obtain ⟨length, each⟩ := forall₂_iff_getElem?.1 waits
      cases at_i : args[i]? with
      | none =>
        have at_i' : (cells t)[i]? = none :=
          List.getElem?_eq_none (length ▸ List.getElem?_eq_none_iff.1 at_i)
        simp only [Op.map, step, at_x, at_x', at_i, at_i', held.clear_self]
        exact ⟨gives, rfl⟩
      | some r =>
        obtain ⟨w, at_i'⟩ := getElem?_partner length.symm at_i
        obtain ⟨lt, which⟩ := each i w r at_i' at_i
        have fits := all r (List.mem_of_getElem? at_i)
        have read : Reads c' (.var w) :=
          (State.reads_value at_x').trans (.cell (List.mem_of_getElem? at_i') .here)
        simp only [Op.map, step, at_x, at_x', at_i, at_i']
        exact ⟨pushed (gives.deref fits).2 (gives.deref_held ends read lt fits which), rfl⟩
  | look x =>
    refine ⟨(held.clear_self c.next).symm ▸ gives, ?_⟩
    have shape := gives.shape x
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at shape
    simp only [Op.map, step, at_x, at_x']
    cases shape with
    | none | var | located => rfl
    | shares => exact congrArg (Out.term _) (List.length_map _)
    | waits _ _ waits => exact congrArg (Out.term _) waits.length_eq
  | older x y =>
    refine ⟨(held.clear_self c.next).symm ▸ gives, ?_⟩
    simp only [Op.map, step, (gives.value x).1, (gives.value y).1]
    cases c.value x with
    | none => rfl
    | some a => cases c.value y with
      | none => rfl
      | some b => exact Ref.older_given a b
  | put k x =>
    obtain ⟨at_x', fits⟩ := gives.value x
    cases at_x : c.value x with
    | none =>
      rw [at_x, Option.map_none] at at_x'
      simp only [Op.map, step, at_x, at_x', held.clear_self]
      exact ⟨gives, rfl⟩
    | some r =>
      rw [at_x, Option.map_some] at at_x'
      simp only [Op.map, step, at_x, at_x', held.clear_self]
      exact ⟨gives.put (fits r at_x) k, rfl⟩
  | get k =>
    have at_k' : c'.kept k = (c.kept k).map (Ref.given cells functor) :=
      congrFun (congrArg View.kept gives.view) k
    cases at_k : c.kept k with
    | none =>
      rw [at_k, Option.map_none] at at_k'
      simp only [Op.map, step, at_k, at_k', held.clear_self]
      exact ⟨gives, rfl⟩
    | some r =>
      rw [at_k, Option.map_some] at at_k'
      obtain ⟨same, fits⟩ := gives.deref (gives.fits.kept k r at_k)
      simp only [Op.map, step, at_k, at_k']
      exact ⟨pushed fits same, rfl⟩

/-! ### What is stored for good -/

/-- **What the rule says of a term that waits**: it passes if it does with its locations. -/
def Rule.postponed (cells : T → List ℕ) (functor : T → F) (rule : Rule F) : Rule T where
  exempt op r :=
    (r.given cells functor).fixed && rule.exempt (op.map functor) (r.given cells functor)
  older := rule.older

theorem Gives.stored (gives : Gives cells functor held c c') (ends : Ends c') {op : Op T}
    (plain : op.Plain cells c) :
    (op.map functor).stored c' = (op.stored c).map (Ref.given cells functor) := by
  have stores : (op.map functor).stores = op.stores := by
    cases op with
    | assign undone => cases undone <;> rfl
    | _ => rfl
  cases found : op.stores with
  | none =>
    have no {F : Type u} {c : State F} {op : Op F} (no : op.stores = none) : op.stored c = none := by
      rw [Op.stored, no]; split <;> rfl
    rw [no found, no (stores.trans found)]; rfl
  | some x =>
    have free : ¬ op.Controls := by cases op <;> first | exact id | cases found
    rw [Op.stored, Op.stored, (gives.free_step ends free plain).2, stores, found]
    cases (AssignableArguments.step c op).2 with
    | ok => exact (gives.value x).1
    | _ => rfl

theorem Gives.raises (gives : Gives cells functor held c c') (ends : Ends c') {op : Op T}
    (plain : op.Plain cells c) (rule : Rule F) :
    rule.raises c' (op.map functor) = (rule.postponed cells functor).raises c op := by
  rw [Rule.raises, Rule.raises, gives.stored ends plain]
  cases op.stored c with
  | none => rfl
  | some r =>
    have back : refersBack c' (op.map functor) (r.given cells functor) = refersBack c op r := by
      cases r with
      | var v => exact congrArg (Option.any _) (gives.written plain).1
      | located => rfl
      | shared t args =>
        by_cases never : cells t = []
        · rw [Ref.given_shares never]; rfl
        · rw [Ref.given_waits never]; rfl
    have fixed : (r.given cells functor).fixed = true → r.fixed = true :=
      fun fixed => (Ref.fits_of_fixed held 0 r fixed).1
    show (!((r.given cells functor).fixed && rule.exempt _ _ || (rule.older && _))) =
      !(r.fixed && ((r.given cells functor).fixed && rule.exempt _ _) || (rule.older && _))
    rw [back]
    cases open_ : (r.given cells functor).fixed with
    | true => rw [fixed open_]; rfl
    | false => rw [Bool.false_and, Bool.and_false]

end Gives

/-! ## The alternatives -/

/-- The machine with its alternatives when the locations are filled in. -/
def Layered.given (cells : T → List ℕ) (functor : T → F) (held : Reserved T) (rule : Rule F)
    (l : Layered T) : Layered F where
  toView := l.toView.given cells functor held
  layers := l.layers.map (Layer.map (List.map (Ref.given cells functor)) (Ref.given cells functor))
  bar := l.bar
  rule := rule
  tidy := l.tidy

/-- **All that the readers hold fits**, and no alternative gives back anything for a number left
free. -/
structure Layered.Fits (cells : T → List ℕ) (held : Reserved T) (l : Layered T) : Prop where
  readers : ∀ j ≤ l.layers.length, (l.reader j).Fits cells held
  back : ∀ e ∈ l.layers, ∀ v, e.back v ≠ none → held v = none

section Alternatives

variable {cells : T → List ℕ} {functor : T → F} {held held' : Reserved T} {rule : Rule F}
  {l : Layered T} {op : Op T} {j v : ℕ} {r : Ref T}

theorem Layered.Fits.now (fits : l.Fits cells held) : l.toView.Fits cells held := by
  have now := fits.readers 0 (Nat.zero_le _)
  rwa [Layered.reader, View.reader_zero] at now

theorem Layered.Fits.gives (fits : l.Fits cells held) (rule : Rule F) :
    Gives cells functor held l.state (l.given cells functor held rule).state := ⟨rfl, fits.now⟩

/-- What a reader finds below the frontier of the computation fits this frontier. -/
theorem Layered.Fits.found (fits : l.Fits cells held) (ordered : l.InOrder)
    (inside : j ≤ l.layers.length) (lt : v < l.next)
    (found : held.filled (l.reader j).store v = some r) : r.Fits cells held l.next := by
  induction j with
  | zero =>
    rw [Layered.reader, View.reader_zero] at found
    exact fits.now.store v lt r found
  | succ j ih =>
    have at_j := List.getElem?_eq_getElem inside
    have bound : (l.reader (j + 1)).next = max (l.layers[j]).own l.bar := by
      rw [Layered.reader, View.reader_succ at_j]; rfl
    cases back : (l.layers[j]).back v with
    | none =>
      refine ih (Nat.le_of_succ_le inside) (.trans ?_ found)
      rw [Reserved.filled, Reserved.filled, Layered.reader, Layered.reader, View.reader_succ at_j]
      show _ = Option.or _ (((l.layers[j]).back v).getD _)
      rw [back]
      rfl
    | some =>
      have low := ordered.low _ (List.getElem_mem inside) v (back ▸ nofun)
      have least := ordered.next_le (Nat.zero_le _) inside
      rw [Layered.reader, Layered.reader, View.reader_zero] at least
      exact ((fits.readers _ inside).store v (bound ▸ low) r found).mono least fun _ _ => rfl

/-- **An operation that opens no alternative and closes none**, with the locations and without
them. -/
theorem Layered.Fits.free (fits : l.Fits cells held) (ordered : l.InOrder)
    (is : l.rule = rule.postponed cells functor)
    (ends : Ends (l.given cells functor held rule).state) (free : ¬ op.Controls)
    (plain : op.Plain cells l.state) :
    (l.given cells functor held rule).out (op.map functor) = (l.out op).map functor ∧
      (l.given cells functor held rule).step (op.map functor) =
        (l.step op).given cells functor (held.clear l.next (l.step op).next) rule ∧
      (l.step op).Fits cells (held.clear l.next (l.step op).next) := by
  have gives := fits.gives (functor := functor) rule
  obtain ⟨wrote, unheld⟩ := gives.written plain
  obtain ⟨next, answer⟩ := gives.free_step ends free plain
  have raises : (l.given cells functor held rule).rule.raises (l.given cells functor held rule).state
      (op.map functor) = l.rule.raises l.state op := is ▸ gives.raises ends plain rule
  obtain ⟨out, step⟩ := l.step_of_free free
  obtain ⟨out', step'⟩ := (l.given cells functor held rule).step_of_free (op := op.map functor)
    (by cases op <;> exact free)
  have table : held.clear l.next (l.step op).next =
      held.clear l.state.next (AssignableArguments.step l.state op).1.next :=
    congrArg (fun l' : Layered T => held.clear l.next l'.next) step
  generalize eq : held.clear l.next (l.step op).next = held' at *
  rw [← table] at next
  have same v (lt : v < l.next) : held' v = held v :=
    eq ▸ ite_eq_right fun h => Nat.not_le.2 lt h.1
  have still v (free : held v = none) : held' v = none := by
    rw [← eq, Reserved.clear, free, ite_self]
  refine ⟨out'.trans (answer.trans (congrArg _ out.symm)), ?_, fun j le => ?_, fun e mem v some => ?_⟩
  · have layers : (l.given cells functor held rule).recorded (written l.state op) =
        (l.recorded (written l.state op)).map
          (Layer.map (List.map (Ref.given cells functor)) (Ref.given cells functor)) := by
      cases w : written l.state op with
      | none => rfl
      | some write =>
        obtain ⟨w', undone⟩ := write
        cases undone with
        | false => rfl
        | true =>
          refine Eq.trans ?_ (record_map _ _ l.bar w' (l.store w') l.layers).symm
          show record l.bar w' ((held.filled l.store w').map _) _ = _
          rw [Reserved.filled, unheld _ _ w]
          rfl
    rw [step', raises, wrote, layers, next.view, step]
    rfl
  · cases j with
    | zero =>
      rw [Layered.reader, View.reader_zero, step]
      exact next.fits
    | succ j =>
      have lt : j < l.layers.length := (l.length_free free) ▸ le
      obtain ⟨e, _, was, now, regs⟩ := l.reader_free free lt
      have top := ordered.next_free free lt
      have reader := fits.readers _ lt
      have grows : (l.reader (j + 1)).next ≤ ((l.step op).reader (j + 1)).next := by
        rw [was, now]
        split
        · exact max_le_max_left _ ordered.bar
        · exact Nat.le_refl _
      have old {r : Ref T} (fits : r.Fits cells held (l.reader (j + 1)).next) :
          r.Fits cells held' ((l.step op).reader (j + 1)).next :=
        fits.mono grows fun v lt => same v (lt.trans_le (grows.trans top))
      -- When the bar goes up, all that fits the computation fits.
      have raised {r : Ref T} (up : l.rule.raises l.state op = true) (fits : r.Fits cells held l.next) :
          r.Fits cells held' ((l.step op).reader (j + 1)).next :=
        fits.mono (by rw [now, up]; exact Nat.le_max_right ..) same
      have stored {r : Ref T} (value : op.stored l.state = some r)
          (low : ∀ u w, r = .var u → written l.state op = some (w, false) → u ≤ w →
            u < ((l.step op).reader (j + 1)).next) :
          r.Fits cells held' ((l.step op).reader (j + 1)).next := by
        obtain ⟨x, _, at_x⟩ := stores_of_stored value
        have here := (gives.value x).2 r at_x
        cases up : l.rule.raises l.state op with
        | true => exact raised up here
        | false =>
          rcases Rule.low (raises.trans up) ((gives.stored ends plain).trans (congrArg _ value))
            with fixed | ⟨u, w, eq, wrote', le⟩
          · exact (Ref.fits_of_fixed _ _ r fixed).2
          · obtain rfl := Ref.given_var.1 eq
            cases here with
            | var lt' free => exact .var (low u w rfl (wrote ▸ wrote') le) ((same u lt').trans free)
      refine ⟨fun r mem => old (reader.regs r (regs ▸ mem)), fun k r found => ?_,
        fun v lt' r found => ?_⟩
      · rw [View.reader_kept] at found
        rcases l.kept_free free found with before | ⟨value, unwritten⟩
        · exact old (reader.kept k r (by rw [View.reader_kept]; exact before))
        · exact stored value fun _ _ _ wrote => nomatch unwritten.symm.trans wrote
      · have below := lt'.trans_le top
        have before (found : held.filled (l.reader (j + 1)).store v = some r) :
            r.Fits cells held' ((l.step op).reader (j + 1)).next := by
          cases up : l.rule.raises l.state op with
          | true => exact raised up (fits.found ordered lt below found)
          | false =>
            rw [now, up, ite_eq_right Bool.false_ne_true, ← was] at lt'
            exact old (reader.store v lt' r found)
        rw [Reserved.filled, same v below] at found
        cases waits : held v with
        | some entry => exact before (by rw [Reserved.filled, waits]; rw [waits] at found; exact found)
        | none =>
          rw [waits] at found
          rcases ordered.store_free free lt lt' found with eq | ⟨value, wrote⟩
          · exact before (by rw [Reserved.filled, waits]; exact eq)
          · exact stored value fun u w _ wrote' le => by
              cases wrote.symm.trans wrote'
              exact Nat.lt_of_le_of_lt le lt'
  · rw [congrArg Layered.layers step] at mem
    have before (mem : e ∈ l.layers) : held' v = none := still v (fits.back e mem v some)
    cases w : written l.state op with
    | none => exact before (by rw [w] at mem; exact mem)
    | some write =>
      obtain ⟨w', undone⟩ := write
      cases undone with
      | false => exact before (by rw [w] at mem; exact mem)
      | true =>
        have mem : e ∈ record l.bar w' (l.store w') l.layers := by rw [w] at mem; exact mem
        cases at_l : l.layers with
        | nil => rw [at_l] at mem; cases mem
        | cons top older =>
          rw [at_l] at mem
          rcases List.mem_cons.1 mem with rfl | mem
          · by_cases here : v = w'
            · exact still v (here ▸ unheld _ _ w)
            · refine still v (fits.back top (at_l ▸ List.mem_cons_self) v fun none => some ?_)
              show (top.back v).or (if v = w' ∧ _ then _ else _) = _
              rw [none, ite_eq_right fun h => here h.1]
              rfl
          · exact before (at_l ▸ List.mem_cons_of_mem _ mem)

/-- What comes back is the same with the locations and without them. -/
theorem View.given_returned {e : Layer T} (back : ∀ v, e.back v ≠ none → held v = none)
    (c : View T) (b : ℕ) :
    (c.given cells functor held).returned
        (e.map (List.map (Ref.given cells functor)) (Ref.given cells functor)) b =
      (c.returned e b).given cells functor held := by
  refine congrArg (fun store => (⟨b, store, _, _⟩ : View F)) (funext fun v => ?_)
  show ((e.back v).map (Option.map _)).getD ((held.filled c.store v).map _) =
    (((held v).map Prod.snd).or ((e.back v).getD (c.store v))).map _
  cases found : e.back v with
  | none => rfl
  | some => rw [back v (found ▸ nofun)]; rfl

/-- And so is what a reader sees. -/
theorem Layered.given_reader (back : ∀ e ∈ l.layers, ∀ v, e.back v ≠ none → held v = none)
    (inside : j ≤ l.layers.length) :
    (l.given cells functor held rule).reader j = (l.reader j).given cells functor held := by
  induction j with
  | zero => rw [Layered.reader, Layered.reader, View.reader_zero, View.reader_zero]; rfl
  | succ j ih =>
    have at_j := List.getElem?_eq_getElem inside
    have at_j' : (l.given cells functor held rule).layers[j]? = some _ :=
      List.getElem?_map.trans (congrArg _ at_j)
    have now : l.reader (j + 1) = (l.reader j).returned _ _ := View.reader_succ at_j
    have now' : (l.given cells functor held rule).reader (j + 1) =
        ((l.given cells functor held rule).reader j).returned _ _ := View.reader_succ at_j'
    rw [now', now, ih (Nat.le_of_succ_le inside)]
    exact View.given_returned (back _ (List.getElem_mem inside)) _ _

/-- **Saves, retries and cuts**, with the locations and without them. -/
theorem Layered.Fits.control (fits : l.Fits cells held) (ordered : l.InOrder)
    (controls : op.Controls) :
    (l.given cells functor held rule).out (op.map functor) = (l.out op).map functor ∧
      (l.given cells functor held rule).step (op.map functor) =
        (l.step op).given cells functor held rule ∧
      (l.step op).Fits cells held ∧ (l.step op).next ≤ l.next := by
  obtain ⟨was, same, eqs, _⟩ := ordered.control controls
  have readers j (le : j ≤ (l.step op).layers.length) : ((l.step op).reader j).Fits cells held := by
    obtain ⟨next, regs⟩ := eqs j le
    have before := fits.readers _ (same.inside j le)
    refine ⟨fun r mem => next ▸ before.regs r (regs ▸ mem), fun k r found => ?_, fun v lt r found => ?_⟩
    · rw [View.reader_kept, same.kept] at found
      exact next ▸ before.kept k r (by rw [View.reader_kept]; exact found)
    · rw [Reserved.filled, same.store j le v (next ▸ lt)] at found
      exact next ▸ before.store v (next ▸ lt) r found
  have least : (l.step op).next ≤ l.next := by
    have now := (eqs 0 (Nat.zero_le _)).1
    have top := ordered.next_le (Nat.zero_le _) (same.inside 0 (Nat.zero_le _))
    rwa [← now, Layered.reader, Layered.reader, View.reader_zero, View.reader_zero] at top
  cases op with
  | save => exact ⟨rfl, rfl, ⟨readers, List.forall_mem_cons.2 ⟨fun _ some => (some rfl).elim,
      fits.back⟩⟩, least⟩
  | retry =>
    obtain ⟨c, ls, bar, _, tidy⟩ := l
    cases ls with
    | nil => exact ⟨rfl, rfl, fits, least⟩
    | cons e older =>
      obtain ⟨first, all⟩ := List.forall_mem_cons.1 fits.back
      exact ⟨rfl, congrArg (fun c : View F => (⟨c, _, bar, rule, tidy⟩ : Layered F))
        (View.given_returned first c _), ⟨readers, all⟩, least⟩
  | cut n =>
    have cuts : ∀ (n : ℕ) (ls : List (Layer T)), (∀ e ∈ ls, ∀ v, e.back v ≠ none → held v = none) →
        ∀ e ∈ (cutNewest l.tidy l.bar)^[n] ls, ∀ v, e.back v ≠ none → held v = none := by
      intro n
      induction n with
      | zero => exact fun _ => id
      | succ n ih =>
        refine fun ls all => ih _ ?_
        match ls, all with
        | [], _ | [_], _ => exact nofun
        | newer :: older :: rest, all =>
          obtain ⟨first, all⟩ := List.forall_mem_cons.1 all
          obtain ⟨second, all⟩ := List.forall_mem_cons.1 all
          refine List.forall_mem_cons.2 ⟨fun v some => ?_, all⟩
          have some : (if l.tidy = true ∧ max older.own l.bar ≤ v then none
            else (older.back v).or (newer.back v)) ≠ none := some
          by_cases back : older.back v = none
          · refine first v fun none => some ?_
            rw [back, none]
            exact ite_self _
          · exact second v back
    exact ⟨rfl, congrArg (fun ls => (⟨_, ls, l.bar, rule, l.tidy⟩ : Layered F))
      (Function.Semiconj.iterate_right (fun ls => cutNewest_map _ _ l.tidy l.bar ls) n l.layers).symm,
      ⟨readers, cuts n _ fits.back⟩, least⟩
  | _ => exact controls.elim

/-- **One operation of the machine, with the locations and without them.** -/
theorem Layered.Fits.step (fits : l.Fits cells held) (ordered : l.InOrder)
    (is : l.rule = rule.postponed cells functor)
    (ends : Ends (l.given cells functor held rule).state) (plain : op.Plain cells l.state) :
    (l.given cells functor held rule).out (op.map functor) = (l.out op).map functor ∧
      (l.given cells functor held rule).step (op.map functor) =
        (l.step op).given cells functor (held.clear l.next (l.step op).next) rule ∧
      (l.step op).Fits cells (held.clear l.next (l.step op).next) := by
  by_cases controls : op.Controls
  · obtain ⟨out, step, last, le⟩ := fits.control (functor := functor) (rule := rule) ordered controls
    rw [held.clear_of_le le]
    exact ⟨out, step, last⟩
  · exact fits.free ordered is ends controls plain

/-- **The older readers do not notice what is new.** -/
theorem Layered.Fits.grown (fits : l.Fits cells held) (ordered : l.InOrder) {c d : State T}
    (shows : c.view = l.toView) (grown : Grown c d) (same : ∀ v < l.next, held' v = held v)
    (now : d.view.Fits cells held') : Layered.Fits cells held' {l with toView := d.view} := by
  have next : c.next = l.next := congrArg View.next shows
  refine ⟨fun j le => ?_, fun e mem v some => ?_⟩
  · cases j with
    | zero => rwa [Layered.reader, View.reader_zero]
    | succ j =>
      have at_j := List.getElem?_eq_getElem (l := l.layers) le
      have before := fits.readers (j + 1) le
      have top := ordered.next_le (Nat.zero_le _) le
      rw [Layered.reader, Layered.reader, View.reader_zero] at top
      have store v (lt : v < (l.reader (j + 1)).next) :
          (d.view.reader l.bar l.layers (j + 1)).store v = (l.reader (j + 1)).store v := by
        rw [Layered.reader, View.reader_found, View.reader_found]
        exact congrArg _ ((grown.store v (next ▸ lt.trans_le top)).trans
          (congrFun (congrArg View.store shows) v))
      have eqs : (d.view.reader l.bar l.layers (j + 1)).next = (l.reader (j + 1)).next ∧
          (d.view.reader l.bar l.layers (j + 1)).regs = (l.reader (j + 1)).regs := by
        rw [Layered.reader, View.reader_succ at_j, View.reader_succ at_j]
        exact ⟨rfl, rfl⟩
      have old {r : Ref T} (fits : r.Fits cells held (l.reader (j + 1)).next) :
          r.Fits cells held' (d.view.reader l.bar l.layers (j + 1)).next :=
        eqs.1 ▸ fits.mono (Nat.le_refl _) fun v lt => same v (lt.trans_le top)
      refine ⟨fun r mem => old (before.regs r (eqs.2 ▸ mem)), fun k r found => old (before.kept k r ?_),
        fun v lt r found => ?_⟩
      · have found : (d.view.reader l.bar l.layers (j + 1)).kept k = some r := found
        rw [View.reader_kept] at found ⊢
        exact (congrFun (grown.kept.trans (congrArg View.kept shows)) k).symm.trans found
      · have lt := lt.trans_eq eqs.1
        rw [Reserved.filled, same v (lt.trans_le top)] at found
        exact old (before.store v lt r (by rw [Reserved.filled, ← store v lt]; exact found))
  · have lt := (ordered.low e mem v some).trans_le
      (max_le ((List.pairwise_cons.1 ordered.own).1 _ (List.mem_map_of_mem mem)) ordered.bar)
    exact (same v lt).trans (fits.back e mem v some)

end Alternatives

/-! ## Letting a term wait -/

/-- **Room for the arguments of a term that waits**: each takes a number. A new variable has the
number for its own. For any other argument the number is left free, with the name of the term and the
argument. -/
def State.room (t : T) : State T → Reserved T → List (Option ℕ) → State T × Reserved T × List (Ref T)
  | c, held, [] => (c, held, [])
  | c, held, arg :: rest =>
    match arg.bind c.value with
    | some r =>
      let last := State.room t {c with next := c.next + 1}
        (Function.update held c.next (some (t, r))) rest
      (last.1, last.2.1, r :: last.2.2)
    | none =>
      let last := State.room t (if arg.isSome then c.new none else (c.new none).push (.var c.next))
        (Function.update held c.next none) rest
      (last.1, last.2.1, .var c.next :: last.2.2)

section Room

variable {cells : T → List ℕ} {functor : T → F} {held : Reserved T} {c : State T} {c' : State F}

/-- The machine that gives the locations at once takes the same numbers. -/
theorem Gives.room (gives : Gives cells functor held c c') (t : T) (args : List (Option ℕ)) :
    let last := c.room t held args
    Grown c last.1 ∧ (∀ v < c.next, last.2.1 v = held v) ∧
      Gives cells functor last.2.1 last.1 (c'.locate args).1 ∧
      (∀ r ∈ last.2.2, r.Fits cells last.2.1 last.1.next) ∧
      List.Forall₂ (fun w r => w < last.1.next ∧ (last.2.1 w = some (t, r) ∨ r = .var w))
        (c'.locate args).2 last.2.2 := by
  induction args generalizing c c' held with
  | nil => exact ⟨.refl c, fun _ _ => rfl, gives, nofun, .nil⟩
  | cons arg rest ih =>
    -- One number is taken, and then the others.
    have one {entry : Option (T × Ref T)} {r : Ref T} {d : State T} {d' : State F} (grown : Grown c d)
        (next : d.next = c.next + 1)
        (first : Gives cells functor (Function.update held c.next entry) d d')
        (fits : r.Fits cells (Function.update held c.next entry) (c.next + 1))
        (which : entry = some (t, r) ∨ r = .var c.next) :
        let last := d.room t (Function.update held c.next entry) rest
        Grown c last.1 ∧ (∀ v < c.next, last.2.1 v = held v) ∧
          Gives cells functor last.2.1 last.1 (d'.locate rest).1 ∧
          (∀ s ∈ r :: last.2.2, s.Fits cells last.2.1 last.1.next) ∧
          List.Forall₂ (fun w r => w < last.1.next ∧ (last.2.1 w = some (t, r) ∨ r = .var w))
            (c'.next :: (d'.locate rest).2) (r :: last.2.2) := by
      obtain ⟨grown', same, gives', all, each⟩ := ih first
      have lt : c.next < d.next := next ▸ Nat.lt_succ_self _
      refine ⟨grown.trans grown', fun v lt' =>
          (same v (lt'.trans lt)).trans (Function.update_of_ne (Nat.ne_of_lt lt') _ _), gives',
        List.forall_mem_cons.2 ⟨fits.mono (next ▸ grown'.next) fun v lt => same v (next ▸ lt), all⟩,
        .cons ⟨gives.next ▸ lt.trans_le grown'.next, which.imp (fun eq => ?_) fun eq => ?_⟩ each⟩
      · rw [gives.next, same _ lt, Function.update_self]
        exact eq
      · rw [gives.next]
        exact eq
    have fresh : (Ref.var c.next : Ref T).Fits cells (Function.update held c.next none) (c.next + 1) :=
      .var (Nat.lt_succ_self _) (Function.update_self ..)
    cases arg with
    | none =>
      exact one (d' := (c'.newLocation none).push (.var c'.next))
        ((Grown.new c none).trans (.push _ _)) rfl ⟨gives.variable.view, gives.variable.fits⟩ fresh
        (.inr rfl)
    | some x =>
      obtain ⟨value, known⟩ := gives.value x
      cases found : c.value x with
      | none =>
        rw [found] at value
        simp only [State.room, Option.bind_some, found]
        exact one (d' := c'.newLocation (c'.value x)) (.new c none) rfl
          (gives.allocate none none nofun rfl (by rw [value]; rfl)) fresh (.inr rfl)
      | some r =>
        rw [found] at value
        simp only [State.room, Option.bind_some, found]
        exact one (d' := c'.newLocation (c'.value x))
          ⟨Nat.le_succ _, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, List.prefix_rfl⟩ rfl
          (gives.allocate (some (t, r)) (c.heap.store c.next)
            (fun s eq => Option.some.inj eq ▸ known r found)
            (by rw [Function.update_eq_self]; rfl) (by rw [value]; rfl))
          ((known r found).mono (Nat.le_succ _) fun v lt => Function.update_of_ne (Nat.ne_of_lt lt) _ _)
          (.inl rfl)

/-- **A term that waits, and the same term with its locations.** -/
theorem Gives.waits (gives : Gives cells functor held c c') {t : T} {args : List (Option ℕ)}
    (some : args ≠ []) (at_t : cells t = List.range' c.next args.length) :
    let last := c.room t held args
    Gives cells functor last.2.1 (last.1.push (.shared t last.2.2))
      (step c' (.build true (functor t) args)).1 := by
  obtain ⟨_, _, last, all, each⟩ := gives.room t args
  have same : (c'.locate args).2 = cells t := by rw [c'.locate_range, gives.next, at_t]
  have waits : cells t ≠ [] := by
    rw [at_t]
    exact fun none => some (List.length_eq_zero_iff.1 ((List.length_range' ..).symm.trans
      (congrArg List.length none)))
  show Gives _ _ _ _ ((c'.locate args).1.push (.located (functor t) (c'.locate args).2))
  rw [same] at each ⊢
  rw [← Ref.given_waits (functor := functor) (args := (c.room t held args).2.2) waits]
  exact last.push (.shared all fun _ => each)

end Room

/-! ## Giving some terms their locations -/

/-- The numbers of the terms that get their locations `now`. -/
def chosen (cells : T → List ℕ) (now : T → Bool) (t : T) : List ℕ := if now t then cells t else []

/-- The numbers that are left free for these terms. -/
def Reserved.of (held : Reserved T) (now : T → Bool) : Reserved T := fun v =>
  (held v).filter fun entry => now entry.1

/-- The numbers that stay free, for the other terms. In their arguments the locations are given as
well. -/
def Reserved.left (cells : T → List ℕ) (now : T → Bool) (held : Reserved T) : Reserved T := fun v =>
  (held.of (!now ·) v).map (Prod.map id (Ref.given (chosen cells now) id))

section Chosen

variable {cells : T → List ℕ} {functor : T → F} {now : T → Bool} {held : Reserved T} {t : T}
  {r : Ref T} {b v : ℕ}

theorem chosen_or (cells : T → List ℕ) (now : T → Bool) (t : T) :
    now t = true ∧ chosen cells now t = cells t ∨ now t = false ∧ chosen cells now t = [] := by
  unfold chosen
  cases now t
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem Reserved.of_none (free : held v = none) : held.of now v = none := by rw [of, free]; rfl

theorem Reserved.of_some (taken : held v = some (t, r)) (at_t : now t = true) :
    held.of now v = some (t, r) := by
  rw [of, taken, Option.filter_some, ite_eq_left at_t]

theorem Reserved.left_none (free : held v = none) : Reserved.left cells now held v = none := by
  rw [left, of_none free]; rfl

theorem Reserved.left_given (taken : held v = some (t, r)) (at_t : now t = true) :
    Reserved.left cells now held v = none := by
  rw [left, of, taken, Option.filter_some, at_t]; rfl

theorem Reserved.left_some (taken : held v = some (t, r)) (at_t : now t = false) :
    Reserved.left cells now held v = some (t, r.given (chosen cells now) id) := by
  rw [left, of_some taken (by rw [at_t]; rfl)]; rfl

mutual
/-- **The rest of the locations can be given later.** -/
theorem Ref.given_later : ∀ r : Ref T,
    (r.given (chosen cells now) id).given cells functor = r.given cells functor
  | .var _ | .located .. => rfl
  | .shared t args => by
    rcases chosen_or cells now t with ⟨_, same⟩ | ⟨_, same⟩
    · by_cases none : cells t = []
      · rw [Ref.given, ite_eq_left (same.trans none), id, Ref.given, ite_eq_left none,
          Ref.allGiven_later args, Ref.given, ite_eq_left none]
      · rw [Ref.given_waits (same ▸ none), Ref.given_waits none, same]; rfl
    · rw [Ref.given, ite_eq_left same, id, Ref.given, Ref.allGiven_later args, Ref.given]
theorem Ref.allGiven_later : ∀ args : List (Ref T),
    Ref.allGiven cells functor (Ref.allGiven (chosen cells now) id args) =
      Ref.allGiven cells functor args
  | [] => rfl
  | r :: rest => congrArg₂ List.cons (Ref.given_later r) (Ref.allGiven_later rest)
end

theorem Ref.Fits.left (fits : r.Fits cells held b) :
    (r.given (chosen cells now) id).Fits cells (held.left cells now) b := by
  induction fits with
  | var lt free => exact .var lt (Reserved.left_none free)
  | located all => exact .located fun w mem => ⟨(all w mem).1, Reserved.left_none (all w mem).2⟩
  | @shared t args all waits ih =>
    have shares (at_t : now t = false ∨ cells t = []) (none : chosen cells now t = []) :
        ((Ref.shared t args).given (chosen cells now) id).Fits cells (held.left cells now) b := by
      rw [Ref.given_shares none]
      refine .shared (List.forall_mem_map.2 ih) fun some => List.forall₂_map_right_iff.2 ?_
      exact (waits some).imp fun w r ⟨lt, h⟩ => ⟨lt, h.imp
        (fun taken => Reserved.left_some taken (at_t.resolve_right some))
        (congrArg (Ref.given (chosen cells now) id))⟩
    rcases chosen_or cells now t with ⟨at_t, same⟩ | ⟨at_t, none⟩
    · by_cases none : cells t = []
      · exact shares (.inr none) (same.trans none)
      · rw [Ref.given_waits (same ▸ none), same]
        refine .located fun w mem => ?_
        obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
        obtain ⟨length, each⟩ := forall₂_iff_getElem?.1 (waits none)
        obtain ⟨r, at_i'⟩ := getElem?_partner length at_i
        obtain ⟨lt, which⟩ := each i w r at_i at_i'
        refine ⟨lt, which.elim (Reserved.left_given · at_t) fun eq => Reserved.left_none ?_⟩
        cases eq ▸ all r (List.mem_of_getElem? at_i') with
        | var _ free => exact free
    · exact shares (.inl at_t) none

/-- What a variable holds is the same, whether the number left free is filled now or later. -/
theorem Reserved.left_filled (σ : ℕ → Option (Ref T)) (v : ℕ) :
    Reserved.filled (held.left cells now)
        (fun v => ((held.of now).filled σ v).map (Ref.given (chosen cells now) id)) v =
      (held.filled σ v).map (Ref.given (chosen cells now) id) := by
  show ((held.left cells now v).map Prod.snd).or ((((held.of now v).map Prod.snd).or (σ v)).map _) =
    (((held v).map Prod.snd).or (σ v)).map _
  cases taken : held v with
  | none => rw [left_none taken, of_none taken]; rfl
  | some entry =>
    obtain ⟨t, r⟩ := entry
    cases at_t : now t with
    | true => rw [left_given taken at_t, of_some taken at_t]; rfl
    | false => rw [left_some taken at_t]; rfl

/-- **All fits still** when some terms have got their locations. -/
theorem Layered.Fits.left {l : Layered T} (fits : l.Fits cells held) (rule : Rule T) :
    (l.given (chosen cells now) id (held.of now) rule).Fits cells (held.left cells now) where
  readers j le := by
    have le : j ≤ l.layers.length := le.trans_eq (List.length_map _)
    have before := fits.readers j le
    rw [Layered.given_reader (fun e mem v some => Reserved.of_none (fits.back e mem v some)) le]
    refine ⟨fun r mem => ?_, fun k r found => ?_, fun v lt r found => ?_⟩
    · obtain ⟨s, before', rfl⟩ := List.mem_map.1 mem
      exact (before.regs s before').left
    · obtain ⟨s, before', rfl⟩ := Option.map_eq_some_iff.1 found
      exact (before.kept k s before').left
    · obtain ⟨s, before', rfl⟩ :=
        Option.map_eq_some_iff.1 ((Reserved.left_filled _ v).symm.trans found)
      exact (before.store v lt s before').left
  back := List.forall_mem_map.2 fun e mem v some => Reserved.left_none <|
    fits.back e mem v fun nothing => some (congrArg (Option.map _) nothing)

end Chosen

/-! ## The machine in which terms wait -/

/-- The machine that decides at the retry when the locations are filled in everywhere: in the
registers, in the kept values, in the contents and in the records. -/
def Late.given (cells : T → List ℕ) (functor : T → F) (held : Reserved T) (rule : Rule F)
    (m : Late T) : Late F where
  next := m.next
  heap := mapped (Ref.given cells functor) ⟨held.filled m.heap.store, m.heap.log⟩
  regs := m.regs.map (Ref.given cells functor)
  kept k := (m.kept k).map (Ref.given cells functor)
  live := m.live.map fun e => ⟨e.mark, e.regs.map (Ref.given cells functor)⟩
  location := m.location
  own := m.own
  bar := m.bar
  rule := rule
  notes := m.notes

/-- **A machine in which terms may wait for their locations.** It is the machine that decides at the
retry, with a table of the numbers that it left free. -/
structure Postponing (T : Type u) extends Late T where
  held : Reserved T := fun _ => none

/-- The same machine with all the locations. -/
def Postponing.given (cells : T → List ℕ) (functor : T → F) (rule : Rule F) (p : Postponing T) :
    Late F := p.toLate.given cells functor p.held rule

/-- An operation. It takes new numbers from the frontier on. -/
def Postponing.step (p : Postponing T) (op : Op T) : Postponing T where
  toLate := p.toLate.step op
  held := p.held.clear p.next (p.toLate.step op).next

/-- A term is built, and it waits. -/
def Postponing.wait (p : Postponing T) (t : T) (args : List (Option ℕ)) : Postponing T :=
  let last := p.toState.room t p.held args
  {p with toState := last.1.push (.shared t last.2.2), held := last.2.1}

/-- **Some terms get their locations**, everywhere at once. The numbers left free for them are filled
with the arguments. -/
def Postponing.give (cells : T → List ℕ) (now : T → Bool) (p : Postponing T) : Postponing T where
  toLate := p.toLate.given (chosen cells now) id (p.held.of now) p.rule
  held := p.held.left cells now

/-- **A comparison goes by the numbers**, also if they are left free. -/
def Postponing.compare (cells : T → List ℕ) (functor : T → F) (p : Postponing T) (x y : ℕ) : Out F :=
  match p.value x, p.value y with
  | some r, some s => (r.given cells functor).same (s.given cells functor)
  | _, _ => .no

/-- The notes say enough, and all that the readers hold fits. -/
structure Postponing.Fits (cells : T → List ℕ) (p : Postponing T) : Prop where
  noted : p.Noted
  layered : p.layered.Fits cells p.held

section Postponing

variable {cells : T → List ℕ} {functor : T → F} {held : Reserved T} {rule : Rule F}
  {p : Postponing T}

theorem Late.given_layered (m : Late T) : (m.given cells functor held rule).layered =
    m.layered.given cells functor held rule :=
  congrArg (fun ls => (⟨_, ls, m.bar, rule, true⟩ : Layered F))
    ((congrArg (layersOf _ _ · _ _) (List.length_map _)).trans
      (layersOf_map _ _ _ m.heap.log _ m.live m.own).symm)

theorem Late.given_noted {m : Late T} : (m.given cells functor held rule).Noted ↔ m.Noted :=
  have marks : (m.given cells functor held rule).live.map Choice.mark = m.live.map Choice.mark :=
    List.map_map
  ⟨fun noted => noted.of_same (Nat.le_refl _) rfl rfl rfl (List.length_map _).symm marks.symm,
    fun noted => noted.of_same (Nat.le_refl _) rfl rfl rfl (List.length_map _) marks⟩

/-- **Giving terms their locations changes nothing** in the machine with all the locations. -/
theorem Postponing.given_give (now : T → Bool) :
    (p.give cells now).given cells functor rule = p.given cells functor rule := by
  have later : Ref.given cells functor ∘ Ref.given (chosen cells now) id = Ref.given cells functor :=
    funext Ref.given_later
  have twice {o : Option (Ref T)} : (o.map (Ref.given (chosen cells now) id)).map
      (Ref.given cells functor) = o.map (Ref.given cells functor) := by rw [Option.map_map, later]
  have all {rs : List (Ref T)} : (rs.map (Ref.given (chosen cells now) id)).map
      (Ref.given cells functor) = rs.map (Ref.given cells functor) := by rw [List.map_map, later]
  have store := funext fun v => (congrArg (Option.map (Ref.given cells functor))
    (Reserved.left_filled (cells := cells) (now := now) (held := p.held) p.heap.store v)).trans twice
  have log : (p.heap.log.map (mapRecord (Ref.given (chosen cells now) id))).map
      (mapRecord (Ref.given cells functor)) = p.heap.log.map (mapRecord (Ref.given cells functor)) := by
    rw [List.map_map]
    exact List.map_congr_left fun record _ => congrArg (Sigma.mk record.1) twice
  have live : (p.live.map fun e : Choice T => (⟨e.mark, e.regs.map (Ref.given (chosen cells now) id)⟩ :
        Choice T)).map (fun e => (⟨e.mark, e.regs.map (Ref.given cells functor)⟩ : Choice F)) =
      p.live.map fun e => ⟨e.mark, e.regs.map (Ref.given cells functor)⟩ := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => congrArg (Choice.mk e.mark) all
  let made store log regs kept live : Late F :=
    ⟨⟨⟨p.next, ⟨store, log⟩, regs, kept, live, p.location⟩, p.own, p.bar, rule⟩, p.notes⟩
  have eq := congr (congr (congr (congr (congrArg made store) log) (all (rs := p.regs)))
    (funext fun k => twice (o := p.kept k))) live
  exact eq

theorem Postponing.Fits.give (fits : p.Fits cells) (now : T → Bool) : (p.give cells now).Fits cells :=
  ⟨Late.given_noted.2 fits.noted, (Late.given_layered _).symm ▸ fits.layered.left p.rule⟩

theorem Postponing.Fits.gives (fits : p.Fits cells) (rule : Rule F) : Gives cells functor p.held
    p.toState (p.given cells functor rule).layered.state := ⟨rfl, fits.layered.now⟩

theorem Postponing.Fits.step {op : Op T} (fits : p.Fits cells)
    (is : p.rule = rule.postponed cells functor)
    (ends : Ends (p.given cells functor rule).layered.state) (plain : op.Plain cells p.toState) :
    (p.given cells functor rule).layered.out (op.map functor) =
        (AssignableArguments.step p.toState op).2.map functor ∧
      (p.given cells functor rule).layered.step (op.map functor) =
        ((p.step op).given cells functor rule).layered ∧ (p.step op).Fits cells := by
  obtain ⟨out, step⟩ := Late.layered_step fits.noted op
  have plain : op.Plain cells p.layered.state := by cases op <;> exact plain
  have given : (p.given cells functor rule).layered = p.layered.given cells functor p.held rule :=
    Late.given_layered _
  rw [given] at ends ⊢
  obtain ⟨out', step', fits'⟩ := fits.layered.step fits.noted.inOrder is ends plain
  rw [step] at step' fits'
  exact ⟨out'.trans (congrArg _ out), step'.trans (Late.given_layered _).symm, fits.noted.step op,
    fits'⟩

theorem Postponing.Fits.wait (fits : p.Fits cells) {t : T} {args : List (Option ℕ)}
    (some : args ≠ []) (at_t : cells t = List.range' p.next args.length) :
    (p.given cells functor rule).layered.step (.build true (functor t) args) =
        ((p.wait t args).given cells functor rule).layered ∧ (p.wait t args).Fits cells := by
  have gives := fits.gives (functor := functor) rule
  have last := gives.waits some at_t
  obtain ⟨grown, same, _⟩ := gives.room t args
  have grown : Grown p.toState (p.wait t args).toState := grown.trans (.push _ _)
  have layered : (p.wait t args).layered = {p.layered with toView := (p.wait t args).toState.view} := by
    show (⟨_, layersOf _ (p.wait t args).heap.log (p.wait t args).heap.log.length
      (p.wait t args).live p.own, p.bar, p.rule, true⟩ : Layered T) = _
    rw [grown.log, grown.live]
    rfl
  refine ⟨?_, fits.noted.of_same grown.next rfl rfl rfl (congrArg List.length grown.log)
    (congrArg _ grown.live), layered ▸ fits.layered.grown fits.noted.inOrder rfl grown same last.fits⟩
  rw [(Layered.step_of_free (op := .build true (functor t) args) _ not_false).2,
    Rule.raises_of_none rfl, last.view, Postponing.given, Late.given_layered, Postponing.given,
    Late.given_layered, layered]
  rfl

theorem Postponing.Fits.same (fits : p.Fits cells) (x y : ℕ) :
    (p.given cells functor rule).layered.out (.same x y) = p.compare cells functor x y ∧
      (p.given cells functor rule).layered.step (.same x y) =
        (p.given cells functor rule).layered := by
  have gives := fits.gives (functor := functor) rule
  constructor
  · show (match (p.given cells functor rule).layered.state.value x,
        (p.given cells functor rule).layered.state.value y with
      | some r, some s => r.same s
      | _, _ => .no) = _
    rw [(gives.value x).1, (gives.value y).1, Postponing.compare]
    cases p.value x <;> cases p.value y <;> rfl
  · rw [(Layered.step_of_free (op := .same x y) _ not_false).2, Rule.raises_of_none rfl]
    rfl

end Postponing

/-! ## Runs -/

/-- **A run in which terms wait.** With the program `ops` still to run, `p` gives the outputs `out` and
comes to `q` with `rest` still to run.
* A term that is to have locations may wait. Its numbers are the next ones, one for each argument.
* Terms that wait may get their locations at any time, in any choice.
* An assignment to an argument needs a term that has its locations.
* A comparison goes by the numbers.
* A collector may do with terms that wait whatever it may do with terms that have their locations, as
  long as all fits (`Postponing.Fits.exists_compact`). The names of the terms may change with the
  numbers. -/
inductive Postponing.Run (cells : T → List ℕ) (functor : T → F) (rule : Rule F) :
    Postponing T → List (Op F) → List (Out F) → Postponing T → List (Op F) → Prop
  | done {p : Postponing T} {rest : List (Op F)} : Run cells functor rule p rest [] p rest
  | step {p q : Postponing T} {op : Op T} {ops rest : List (Op F)} {out : List (Out F)} :
      op.Plain cells p.toState → Run cells functor rule (p.step op) ops out q rest →
      Run cells functor rule p (op.map functor :: ops)
        ((AssignableArguments.step p.toState op).2.map functor :: out) q rest
  | wait {p q : Postponing T} {t : T} {args : List (Option ℕ)} {ops rest : List (Op F)}
      {out : List (Out F)} : args ≠ [] → cells t = List.range' p.next args.length →
      Run cells functor rule (p.wait t args) ops out q rest →
      Run cells functor rule p (.build true (functor t) args :: ops) (.ok :: out) q rest
  | give {p q : Postponing T} {ops rest : List (Op F)} {out : List (Out F)} (now : T → Bool) :
      Run cells functor rule (p.give cells now) ops out q rest →
      Run cells functor rule p ops out q rest
  | same {p q : Postponing T} {x y : ℕ} {ops rest : List (Op F)} {out : List (Out F)} :
      Run cells functor rule p ops out q rest →
      Run cells functor rule p (.same x y :: ops) (p.compare cells functor x y :: out) q rest
  | collect {p p' q : Postponing T} {ops rest : List (Op F)} {out : List (Out F)} :
      (p.given cells functor rule).Run ops [] (p'.given cells functor rule) ops →
      p'.layered.Fits cells p'.held → p'.rule = p.rule →
      Run cells functor rule p' ops out q rest → Run cells functor rule p ops out q rest

section Run

variable {cells : T → List ℕ} {functor : T → F} {rule : Rule F} {p q : Postponing T}
  {ops rest : List (Op F)} {out : List (Out F)}

/-- **A machine in the midst of a run in which terms wait**, with the program `ops` still to run: all
fits, the rule minds the locations, and with the locations it differs in the numbers alone from a
machine in which following variables ends. -/
structure Postponing.Ready (cells : T → List ℕ) (functor : T → F) (rule : Rule F) (p : Postponing T)
    (ops : List (Op F)) : Prop where
  fits : p.Fits cells
  minds : p.rule = rule.postponed cells functor
  ends : ∃ l : Layered F, l.Renumbered (p.given cells functor rule).layered ∧ l.Follows ops

theorem Postponing.Ready.empty (ends : Layered.Follows {rule := rule} ops) :
    Postponing.Ready cells functor rule {rule := rule.postponed cells functor} ops :=
  ⟨⟨.empty, fun _ _ => ⟨nofun, nofun, nofun⟩, nofun⟩, rfl, _, .empty rule, ends⟩

theorem Postponing.Ready.outs_eq (ready : p.Ready cells functor rule ops) :
    (p.given cells functor rule).layered.outs ops = (p.given cells functor rule).outs ops :=
  Late.layered_outs (Late.given_noted.2 ready.fits.noted) ops

/-- **Whatever waits, and whenever it gets its locations, the outputs are those of the machine with all
the locations.** And the machine that is left is as good as the first one. -/
theorem Postponing.Run.given (run : Postponing.Run cells functor rule p ops out q rest)
    (ready : p.Ready cells functor rule ops) :
    (p.given cells functor rule).outs ops = out ++ (q.given cells functor rule).outs rest ∧
      q.Ready cells functor rule rest := by
  -- An operation of the machine with all the locations.
  have next {p p' q : Postponing T} {op : Op F} {o : Out F} {ops rest : List (Op F)}
      {out : List (Out F)} (ready : p.Ready cells functor rule (op :: ops))
      (same : (p.given cells functor rule).layered.out op = o)
      (step : (p.given cells functor rule).layered.step op = (p'.given cells functor rule).layered)
      (fits : p'.Fits cells) (is : p'.rule = p.rule)
      (ih : p'.Ready cells functor rule ops → (p'.given cells functor rule).outs ops =
        out ++ (q.given cells functor rule).outs rest ∧ q.Ready cells functor rule rest) :
      (p.given cells functor rule).outs (op :: ops) =
        o :: out ++ (q.given cells functor rule).outs rest ∧ q.Ready cells functor rule rest := by
    obtain ⟨l, like, ends⟩ := ready.ends
    have ready' : p'.Ready cells functor rule ops :=
      ⟨fits, is.trans ready.minds, _, step ▸ (like.step ends.1 op).2, ends.2⟩
    refine (ih ready').imp_left fun eq => ?_
    rw [← ready.outs_eq, Layered.outs, same, step, ready'.outs_eq, eq]
    rfl
  induction run with
  | done => exact ⟨rfl, ready⟩
  | step plain _ ih =>
    obtain ⟨l, like, ends⟩ := ready.ends
    obtain ⟨out, step, fits⟩ := ready.fits.step ready.minds (like.follows ends).1 plain
    exact next ready out step fits rfl ih
  | wait some at_t _ ih =>
    obtain ⟨step, fits⟩ := ready.fits.wait (functor := functor) (rule := rule) some at_t
    exact next ready rfl step fits rfl ih
  | same _ ih =>
    obtain ⟨out, step⟩ := ready.fits.same (functor := functor) (rule := rule) _ _
    exact next ready out step ready.fits rfl ih
  | give now _ ih =>
    rw [← Postponing.given_give (cells := cells) now]
    exact ih ⟨ready.fits.give now, ready.minds, by rw [Postponing.given_give]; exact ready.ends⟩
  | @collect p p' _ ops _ _ collected fits' same _ ih =>
    obtain ⟨l, like, ends⟩ := ready.ends
    obtain ⟨run, noted⟩ := collected.layered (Late.given_noted.2 ready.fits.noted)
    obtain ⟨first, eq, _, gone, l', spares, forgotten, like', ends'⟩ := run.renumbered like ends
    obtain rfl : first = [] := List.self_eq_append_left.1 eq
    have ready' : p'.Ready cells functor rule ops :=
      ⟨⟨Late.given_noted.1 noted, fits'⟩, same.trans ready.minds, l', like', ends'⟩
    refine (ih ready').imp_left fun eq => .trans ?_ eq
    rw [← ready.outs_eq, ← ready'.outs_eq, ← (like.outs_eq ends).1, ← (like'.outs_eq ends').1]
    exact (forgotten.outs_eq spares).symm

/-- **A program cannot tell when its terms get their locations.** The outputs of a run in which terms
wait are those of the machine that gives each term its locations at once, and so are the outputs of
whatever program comes afterwards. -/
theorem Postponing.Run.outs_eq
    (run : Postponing.Run cells functor rule {rule := rule.postponed cells functor} ops out q rest)
    (ends : Layered.Follows {rule := rule} ops) :
    out ++ (q.given cells functor rule).outs rest = Late.outs {rule := rule} ops :=
  (run.given (.empty ends)).1.symm

end Run

/-! ## A collector for terms that wait -/

/-- The registers of each reader are those of the computation, or those that its alternative saved. -/
theorem Late.Noted.reader_regs {m : Late F} (noted : m.Noted) {j : ℕ} (inside : j ≤ m.live.length) :
    (m.regs :: m.live.map Choice.regs)[j]? = some (m.layered.reader j).regs := by
  cases j with
  | zero => rw [Layered.reader, View.reader_zero]; rfl
  | succ j =>
    have at_j := List.getElem?_eq_getElem (l := m.layered.layers)
      (inside.trans_eq (length_layersOf noted.length).symm)
    obtain ⟨_, e, _, _, at_e, _, eq⟩ := layersOf_getElem? at_j
    rw [Layered.reader, View.reader_succ at_j, List.getElem?_cons_succ, List.getElem?_map, at_e]
    exact congrArg (some <| Layer.regs ·) eq.symm

/-- The name of a term that waits, when the numbers that were left free for it have moved. -/
abbrev movedName (place : ℕ → ℕ) : F × List ℕ → F × List ℕ := Prod.map id (List.map place)

/-- A term that has moved, and with it the numbers that were left free for the terms in it. -/
def Ref.moveNamed (place : ℕ → ℕ) (r : Ref (F × List ℕ)) : Ref (F × List ℕ) :=
  (r.move place).given (fun _ => []) (movedName place)

/-- **What the collector makes of a machine in which terms wait.** It treats the numbers left free as
it treats the locations: they go to their places, in the table and in the names of the terms. -/
def Postponing.compact (p : Postponing (F × List ℕ)) (now : ℕ → Option (Ref (F × List ℕ)))
    (keeps : ℕ → Bool) (place back boundary : ℕ → ℕ) (next : ℕ) :
    Postponing (F × List ℕ) where
  next := next
  heap := movedHeap (Ref.moveNamed place) p.heap now keeps place back
  regs := p.regs.map (Ref.moveNamed place)
  kept k := (p.kept k).map (Ref.moveNamed place)
  live := p.live.map fun e =>
    ⟨(e.compact p.heap.log keeps place).mark, e.regs.map (Ref.moveNamed place)⟩
  location v := p.location (back v)
  own := p.own.map fun b => boundary (max b p.bar)
  rule := p.rule
  held v := if v < next then
    (p.held (back v)).map (Prod.map (movedName place) (Ref.moveNamed place)) else none

section Collector

variable {cells : T → List ℕ} {functor : T → F} {rule : Rule F} {place : ℕ → ℕ} {b b' : ℕ}

theorem Ref.moveNamed_shared (t : F × List ℕ) (args : List (Ref (F × List ℕ))) :
    (Ref.shared t args).moveNamed place =
      .shared (movedName place t) (args.map (Ref.moveNamed place)) := by
  rw [Ref.moveNamed, Ref.move, moveAll_eq_map, Ref.given_shares rfl, List.map_map]
  rfl

/-- With the locations filled in it is the term that has moved. -/
theorem Ref.given_moveNamed (place : ℕ → ℕ) : ∀ r : Ref (F × List ℕ),
    (r.moveNamed place).given Prod.snd Prod.fst = (r.given Prod.snd Prod.fst).move place
  | .var _ | .located .. => rfl
  | .shared t args => by
    rw [Ref.moveNamed_shared]
    by_cases none : t.2 = []
    · rw [Ref.given_shares (show (movedName place t).2 = [] from congrArg (List.map place) none),
        Ref.given_shares none, Ref.move, moveAll_eq_map, List.map_map, List.map_map]
      exact congrArg (Ref.shared t.1) (List.map_congr_left fun r mem => Ref.given_moveNamed place r)
    · have some : (movedName place t).2 ≠ [] := fun eq => none (List.map_eq_nil_iff.1 eq)
      rw [Ref.given_waits none, Ref.given_waits some]
      rfl

/-- What fits below a frontier lies below it, with its locations too. -/
theorem Ref.Fits.within {held : Reserved T} {r : Ref T} (fits : r.Fits cells held b) :
    (r.given cells functor).Within (· < b) (· < b) := by
  induction fits with
  | var lt => exact .var lt
  | located all => exact .located fun w mem => ⟨(all w mem).1, (all w mem).1⟩
  | @shared t args _ waits ih =>
    by_cases none : cells t = []
    · rw [Ref.given_shares none]
      exact .shared (List.forall_mem_map.2 ih)
    · rw [Ref.given_waits none]
      refine .located fun w mem => ?_
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨length, each⟩ := forall₂_iff_getElem?.1 (waits none)
      obtain ⟨r, at_i'⟩ := getElem?_partner length at_i
      have lt := (each i w r at_i at_i').1
      exact ⟨lt, lt⟩

/-- **What fits before the collection fits afterwards**, if the numbers left free have moved with the
variables. `reached` has what one can get at when the locations are filled in. -/
theorem Ref.Fits.moved {held held' : Reserved (F × List ℕ)} {r : Ref (F × List ℕ)}
    {reached : ℕ → Prop} (fits : r.Fits Prod.snd held b)
    (closed : ∀ v t a, reached v → held v = some (t, a) →
      (a.given Prod.snd Prod.fst).Within reached reached)
    (moves : ∀ v, reached v → place v < b' ∧
      held' (place v) = (held v).map (Prod.map (movedName place) (Ref.moveNamed place)))
    (within : (r.given Prod.snd Prod.fst).Within reached reached) :
    (r.moveNamed place).Fits Prod.snd held' b' := by
  induction fits with
  | @var v _ free =>
    cases within with | var at_v =>
    exact .var (moves v at_v).1 ((moves v at_v).2.trans (by rw [free]; rfl))
  | located all =>
    cases within with | located inside =>
    exact .located (List.forall_mem_map.2 fun w mem => ⟨(moves w (inside w mem).1).1,
      (moves w (inside w mem).1).2.trans (by rw [(all w mem).2]; rfl)⟩)
  | @shared t args _ waits ih =>
    rw [Ref.moveNamed_shared]
    by_cases none : t.2 = []
    · rw [Ref.given_shares none] at within
      cases within with | shared inside =>
      exact .shared (List.forall_mem_map.2 fun r mem =>
        ih r mem (inside _ (List.mem_map_of_mem mem)))
          fun some => (some (congrArg (List.map place) none)).elim
    · rw [Ref.given_waits none] at within
      cases within with | located inside =>
      obtain ⟨length, each⟩ := forall₂_iff_getElem?.1 (waits none)
      refine .shared (List.forall_mem_map.2 fun r mem => ih r mem ?_) fun _ =>
        forall₂_iff_getElem?.2
          ⟨(List.length_map _).trans (length.trans (List.length_map _).symm), ?_⟩
      · obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
        obtain ⟨w, at_i'⟩ := getElem?_partner length.symm at_i
        have at_w := (inside w (List.mem_of_getElem? at_i')).1
        rcases (each i w r at_i' at_i).2 with taken | rfl
        · exact closed w t r at_w taken
        · exact .var at_w
      · intro i _ _ at_i at_i'
        obtain ⟨w, at_w, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans at_i)
        obtain ⟨r, at_r, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans at_i')
        obtain ⟨lt, same⟩ := moves w (inside w (List.mem_of_getElem? at_w)).1
        exact ⟨lt, (each i w r at_w at_r).2.imp (fun taken => same.trans (by rw [taken]; rfl))
          (congrArg (Ref.moveNamed place))⟩

/-- Where all fits, all that a reader can get at is allocated. -/
theorem Postponing.Fits.allocated {p : Postponing T} (fits : p.Fits cells) (functor : T → F)
    (rule : Rule F) : (p.given cells functor rule).layered.Allocated := by
  rw [Postponing.given, Late.given_layered]
  intro j v got
  let l := p.layered.given cells functor p.held rule
  refine Covers.gets (reached := fun j v => v < (l.reader j).next) ⟨fun j le => ?_,
    fun j e at_j v _ below => ?_⟩ (fun _ _ => id) got
  · have le : j ≤ p.layered.layers.length := le.trans_eq (List.length_map _)
    show (l.reader j).Closed fun v => v < (l.reader j).next
    rw [Layered.given_reader fits.layered.back le]
    have fits := fits.layered.readers j le
    refine ⟨List.forall_mem_map.2 fun r mem => (fits.regs r mem).within, fun k r found => ?_,
      fun v r lt _ found => ?_⟩ <;> obtain ⟨s, at_s, rfl⟩ := Option.map_eq_some_iff.1 found
    · exact (fits.kept k s at_s).within
    · exact (fits.store v lt s at_s).within
  · show v < (l.toView.reader l.bar l.layers (j + 1)).next
    rw [View.reader_succ at_j]
    exact below

/-- An alternative brings back the same variables with the locations filled in. -/
theorem Postponing.given_back (cells : T → List ℕ) (functor : T → F) (rule : Rule F)
    {p : Postponing T} :
    (∀ e ∈ (p.given cells functor rule).layered.layers, ∀ v,
        e.back v ≠ none → p.held v = none) ↔
      ∀ e ∈ p.layered.layers, ∀ v, e.back v ≠ none → p.held v = none := by
  rw [Postponing.given, Late.given_layered]
  exact List.forall_mem_map.trans (forall₃_congr fun e _ v =>
    imp_congr_left (not_congr Option.map_eq_none_iff))

/-- With the locations filled in, it is what the collector makes of the machine that has them. -/
theorem Postponing.given_compact {p : Postponing (F × List ℕ)}
    {now : ℕ → Option (Ref (F × List ℕ))} {keeps : ℕ → Bool} {back boundary : ℕ → ℕ}
    {next : ℕ}
    (filled : ∀ v t a, p.held v = some (t, a) → now v = some a) :
    (p.compact now keeps place back boundary next).given Prod.snd Prod.fst rule =
      (p.given Prod.snd Prod.fst rule).compact (fun v => (now v).map (Ref.given Prod.snd Prod.fst))
        keeps place back boundary next := by
  let given : Ref (F × List ℕ) → Ref F := Ref.given Prod.snd Prod.fst
  have move (rs : List (Ref (F × List ℕ))) :
      (rs.map (Ref.moveNamed place)).map given = (rs.map given).map (Ref.move place) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun r _ => Ref.given_moveNamed place r
  have store : (p.compact now keeps place back boundary next).held.filled
      (p.compact now keeps place back boundary next).heap.store =
        fun v => (now (back v)).map (Ref.moveNamed place) := by
    funext v
    show ((if v < next then (p.held (back v)).map _ else none).map Prod.snd).or _ = _
    split
    · cases taken : p.held (back v) with
      | none => rfl
      | some entry => rw [filled _ entry.1 entry.2 taken]; rfl
    · rfl
  have heap := (congrArg (fun store => mapped given ⟨store, _⟩) store).trans
    (movedHeap_same (m := p.given Prod.snd Prod.fst rule) (keeps := keeps) (boundary := boundary)
      (next := next) (H := ⟨p.held.filled p.heap.store, p.heap.log⟩) rfl
        (Ref.given_moveNamed place))
  have kept : (fun k => ((p.kept k).map (Ref.moveNamed place)).map given) =
      fun k => ((p.kept k).map given).map (Ref.move place) := by
    funext k
    cases p.kept k with
    | none => rfl
    | some r => exact congrArg some (Ref.given_moveNamed place r)
  have live : (p.live.map fun e => (⟨(e.compact p.heap.log keeps place).mark,
        e.regs.map (Ref.moveNamed place)⟩ : Choice (F × List ℕ))).map
          (fun e => (⟨e.mark, e.regs.map given⟩ : Choice F)) =
      (p.live.map fun e => (⟨e.mark, e.regs.map given⟩ : Choice F)).map
        (Choice.compact (p.heap.log.map (mapRecord given)) keeps place) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    refine congrArg₂ Choice.mk ?_ (move e.regs)
    show (List.map _ (selected _ 0 _)).length =
      (List.map _ (selected _ 0 ((List.map _ _).take _))).length
    rw [List.length_map, List.length_map, ← List.map_take, selected_map, List.length_map]
  let made heap regs kept live : Late F := ⟨⟨⟨next, heap, regs, kept, live, fun v =>
    p.location (back v)⟩, p.own.map fun b => boundary (max b p.bar), 0, rule⟩, []⟩
  have eq := congr (congr (congr (congrArg made heap) (move p.regs)) kept) live
  exact eq

/-- **Terms go on waiting when the machine is collected**, in every state in which all fits. The
collector treats the numbers left free as the locations that they stand for: all stays that a reader
can get at when the locations are filled in, on the first places and in the old order. At their new
places the numbers are free again, for the same terms. And the run may go on from there. -/
theorem Postponing.Fits.exists_compact {p : Postponing (F × List ℕ)} (fits : p.Fits Prod.snd)
    (rule : Rule F) : let got := (p.given Prod.snd Prod.fst rule).layered.InReach
    ∃ (retained : Finset ℕ) (p' : Postponing (F × List ℕ)),
      (∀ v, v ∈ retained ↔ ∃ j, got j v) ∧ p'.next = retained.card ∧
      (∀ v ∈ retained, p'.held (rank retained v) = (p.held v).map
        (Prod.map (movedName (rank retained)) (Ref.moveNamed (rank retained)))) ∧
      ∀ {ops rest : List (Op F)} {out : List (Out F)} {q : Postponing (F × List ℕ)},
        Postponing.Run Prod.snd Prod.fst rule p' ops out q rest →
          Postponing.Run Prod.snd Prod.fst rule p ops out q rest := by
  intro got
  let given : Ref (F × List ℕ) → Ref F := Ref.given Prod.snd Prod.fst
  let m : Late F := p.given Prod.snd Prod.fst rule
  let H : Heap ℕ (Ref (F × List ℕ)) := ⟨p.held.filled p.heap.store, p.heap.log⟩
  have noted : m.Noted := Late.given_noted.2 fits.noted
  have allocated : m.layered.Allocated := fits.allocated Prod.fst rule
  have layers : m.layered.layers = p.layered.layers.map (Layer.map (List.map given) given) :=
    congrArg Layered.layers (Late.given_layered _)
  have length : m.layered.layers.length = p.layered.layers.length :=
    (congrArg List.length layers).trans (List.length_map _)
  -- What a reader finds, before the locations are filled in and afterwards.
  have finds (j v : ℕ) : (m.contents H).finds j v = p.held.filled (p.layered.reader j).store v := by
    have now : (m.contents H).finds j v =
        (givenBack (p.layered.layers.take j) v).getD (p.held.filled p.heap.store v) :=
      congrArg (Option.getD · _) (givenBack_layersOf (fun _ _ _ => rfl) j _ p.own List.map_map)
    have before : (p.layered.reader j).store v =
        (givenBack (p.layered.layers.take j) v).getD (p.heap.store v) := View.reader_found ..
    rw [now, Reserved.filled, Reserved.filled, before]
    cases taken : p.held v with
    | none => rfl
    | some entry =>
      have nothing : givenBack (p.layered.layers.take j) v = none := by
        by_contra some
        obtain ⟨s, back⟩ := Option.ne_none_iff_exists'.1 some
        obtain ⟨e, mem, back⟩ := exists_of_givenBack back
        exact nomatch taken.symm.trans
          (fits.layered.back e (List.mem_of_mem_take mem) v (back ▸ nofun))
      rw [nothing]
      rfl
  have given_finds (j v : ℕ) :
      (m.layered.reader j).store v = ((m.contents H).finds j v).map given :=
    (Layered.finds_eq ..).symm.trans
      ((congrArg (Contents.finds · j v) (Late.contents_map H).symm).trans (Contents.finds_map ..))
  obtain ⟨retained, upTo, _, keeps, enough, newest, stay, _⟩ :=
    noted.toNested.exists_retained _ allocated
  let now := fun v => (m.contents H).finds (upTo v) v
  let p' := p.compact now keeps (rank retained) (unrank retained) (rank retained) retained.card
  have places := places_rank retained m.next
  have enough := {enough with content := fun _ v _ => (given_finds (upTo v) v).symm}
  obtain ⟨collected, noted'⟩ := noted.compact enough places
  obtain ⟨_, _, _, length', _, levels⟩ := collected.readers.readers
  have place_of {q : ℕ} (lt : q < retained.card) : ∃ v ∈ retained, rank retained v = q :=
    ⟨_, CellHeapPacking.original_kept retained ⟨q, lt⟩,
      CellHeapPacking.rank_original_address ..⟩
  have eq : p'.given Prod.snd Prod.fst rule = m.compact (fun v => (now v).map given) keeps
      (rank retained) (unrank retained) (rank retained) retained.card :=
    Postponing.given_compact fun v t a taken => by
      show (m.contents H).finds (upTo v) v = some a
      rw [finds, Reserved.filled, taken]
      rfl
  have held {v : ℕ} (mem : v ∈ retained) : p'.held (rank retained v) = (p.held v).map
      (Prod.map (movedName (rank retained)) (Ref.moveNamed (rank retained))) := by
    show (if rank retained v < retained.card then _ else _) = _
    rw [ite_eq_left (unrank_rank mem).2, (unrank_rank mem).1]
  have fits' : p'.layered.Fits Prod.snd p'.held := by
    have back : ∀ e ∈ p'.layered.layers, ∀ q, e.back q ≠ none → p'.held q = none := by
      refine (Postponing.given_back Prod.snd Prod.fst rule).1 fun l' mem q some => ?_
      by_contra taken
      have lt : q < retained.card := not_le.1 fun le => taken (ite_eq_right (not_lt.2 le))
      obtain ⟨v, at_v, rfl⟩ := place_of lt
      rw [held at_v] at taken
      rw [eq] at mem
      obtain ⟨j, at_j'⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨l, at_j⟩ := getElem?_partner length' at_j'
      rw [enough.given_back noted.toNested places noted.takenBack_low (again := takenBack [])
        (fun _ _ _ _ => Bool.or_false _) (Ref.move (rank retained)) rfl ((stay v).1 at_v)
          at_j at_j'] at some
      refine taken (Option.map_eq_none_iff.2 ((Postponing.given_back Prod.snd Prod.fst rule).2
        fits.layered.back l (List.mem_of_getElem? at_j) v fun nothing => some ?_))
      rw [nothing]
      split <;> rfl
    have noted'' : p'.Noted :=
      Late.given_noted.1 (show (p'.given Prod.snd Prod.fst rule).Noted from eq ▸ noted')
    have length₀ : p.layered.layers.length = p.live.length := length_layersOf fits.noted.length
    have length₁ : p'.layered.layers.length = p.live.length :=
      (length_layersOf noted''.length).trans (List.length_map _)
    have reader {j : ℕ} (inside : j ≤ p.live.length) :
        m.layered.reader j = (p.layered.reader j).given Prod.snd Prod.fst p.held := by
      rw [show m.layered = _ from Late.given_layered _]
      exact Layered.given_reader fits.layered.back (inside.trans_eq length₀.symm)
    have level {j v : ℕ} (inside : j ≤ p.live.length) (mem : v ∈ retained) :
        v < (m.layered.reader j).next ↔ rank retained v < (p'.layered.reader j).next := by
      have same : (p'.layered.reader j).next =
          ((p'.given Prod.snd Prod.fst rule).layered.reader j).next := by
        rw [Postponing.given, Late.given_layered,
          Layered.given_reader back (inside.trans_eq length₁.symm)]
        rfl
      rw [same, eq]
      cases j with
      | zero =>
        obtain ⟨j, got⟩ := (stay v).1 mem
        have lt := (allocated j v got).trans_le (noted.inOrder.next_le (Nat.zero_le j) got.inside)
        refine iff_of_true lt ?_
        rw [Layered.reader, View.reader_zero]
        exact (unrank_rank mem).2
      | succ j => exact levels j (inside.trans_eq (length₀.symm.trans length.symm)) v mem
    have within {i v : ℕ} {r : Ref (F × List ℕ)} (got : m.layered.InReach i v)
        (found : (m.contents H).finds i v = some r) :
        (given r).Within (m.layered.InReach i) (m.layered.InReach i) :=
      Gets.within got (show (m.layered.reader i).store v = _ by rw [given_finds, found]; rfl)
    -- What an older reader finds fits the newer ones too.
    have moved {i j : ℕ} (older : j ≤ i) (inside : i ≤ p.live.length) {r : Ref (F × List ℕ)}
        (fits : r.Fits Prod.snd p.held (p.layered.reader i).next)
        (at_r : (given r).Within (m.layered.InReach i) (m.layered.InReach i)) :
        (r.moveNamed (rank retained)).Fits Prod.snd p'.held (p'.layered.reader j).next :=
      fits.moved (fun v t a got taken => within got (by
          rw [finds, Reserved.filled, taken]
          rfl))
        (fun v got => ⟨(level (older.trans inside) ((stay v).2 ⟨i, got⟩)).1
          ((allocated i v got).trans_le
            (noted.inOrder.next_le older (inside.trans_eq (length₀.symm.trans length.symm)))),
              held ((stay v).2 ⟨i, got⟩)⟩) at_r
    refine ⟨fun j le => ?_, back⟩
    have inside : j ≤ p.live.length := le.trans_eq length₁
    have before := fits.layered.readers j (inside.trans_eq length₀.symm)
    have closed := (Gets.covers m.layered.bar m.layered.toView m.layered.layers).closed j
      (inside.trans_eq (length₀.symm.trans length.symm))
    rw [show View.reader _ _ _ j = (p.layered.reader j).given Prod.snd Prod.fst p.held from
      reader inside] at closed
    refine ⟨fun r' mem => ?_, fun k r' found => ?_, fun q lt r' found => ?_⟩
    · have at_j := fits.noted.reader_regs inside
      have at_j' := noted''.reader_regs (inside.trans_eq (List.length_map _).symm)
      have regs : p'.regs :: p'.live.map Choice.regs = (p.regs :: p.live.map Choice.regs).map
          (List.map (Ref.moveNamed (rank retained))) := by
        show _ :: List.map _ (List.map _ _) = _ :: List.map _ (List.map _ _)
        rw [List.map_map, List.map_map]
        rfl
      rw [regs, List.getElem?_map, at_j] at at_j'
      rw [← Option.some.inj at_j'] at mem
      obtain ⟨r, at_r, rfl⟩ := List.mem_map.1 mem
      exact moved (Nat.le_refl j) inside (before.regs r at_r)
        (closed.regs _ (List.mem_map_of_mem at_r))
    · rw [View.reader_kept] at found
      obtain ⟨r, at_k, rfl⟩ := Option.map_eq_some_iff.1 found
      have at_k : (p.layered.reader j).kept k = some r :=
        (congrFun (View.reader_kept ..) k).trans at_k
      exact moved (Nat.le_refl j) inside (before.kept k r at_k)
        (closed.kept k _ (congrArg (Option.map given) at_k))
    · have below : (p'.layered.reader j).next ≤ retained.card :=
        (noted''.inOrder.next_le (Nat.zero_le j) le).trans_eq
          (congrArg View.next (View.reader_zero ..))
      obtain ⟨v, mem, rfl⟩ := place_of (lt.trans_le below)
      obtain ⟨k, reached⟩ := (stay v).1 mem
      have got : m.layered.InReach (max j (upTo v)) v := by
        rcases Nat.le_total (upTo v) j with older | newer
        · rw [Nat.max_eq_left older]
          exact noted.inOrder.older (newest k v reached) older
            (inside.trans_eq (length₀.symm.trans length.symm)) ((level inside mem).2 lt)
        · rw [Nat.max_eq_right newer]
          exact newest k v reached
      have inside' := got.inside.trans_eq (length.trans length₀)
      have now' : p'.held.filled (p'.layered.reader j).store (rank retained v) =
          ((m.contents H).finds (max j (upTo v)) v).map (Ref.moveNamed (rank retained)) := by
        have at_v := noted.finds_moved (H := H) (Ref.moveNamed (rank retained)) rfl enough
          (fun _ _ _ => rfl) places reached (inside.trans_eq (List.length_map _).symm)
        have store : (p'.layered.reader j).store (rank retained v) =
            ((m.contents H).finds (max j (upTo v)) v).map (Ref.moveNamed (rank retained)) := by
          rw [← at_v, ← Layered.finds_eq]
          show _ = Contents.finds (Late.contents (m.compact _ _ _ _ _ _) p'.heap) j _
          rw [← eq]
          exact congrArg (Option.getD · _) (givenBack_layersOf (fun _ _ _ => rfl) j _ p'.own
            (Eq.symm (List.map_map (l := p'.live))))
        rw [Reserved.filled, held mem, store]
        cases taken : p.held v with
        | none => rfl
        | some entry =>
          rw [finds, Reserved.filled, taken]
          rfl
      obtain ⟨r, at_r, rfl⟩ := Option.map_eq_some_iff.1 (now'.symm.trans found)
      refine moved (Nat.le_max_left ..) inside' ?_ (within got at_r)
      exact (fits.layered.readers _ (inside'.trans_eq length₀.symm)).store v
        ((allocated _ v got).trans_eq (congrArg View.next (reader inside'))) r
          ((finds _ v).symm.trans at_r)
  exact ⟨retained, p', stay, rfl, fun _ => held, .collect (eq ▸ .collect collected noted' .done)
    fits' rfl⟩

end Collector

/-! ## Waiting for the first assignment -/

/-- **One operation of the machine that waits as long as it can.** The name of a term is its functor
with the numbers that were left free. Each term that is to have locations waits, until the program
assigns one of its arguments. -/
def Postponing.lazily (p : Postponing (F × List ℕ)) : Op F → Postponing (F × List ℕ) × Out F
  | .build true f (arg :: args) =>
    (p.wait (f, List.range' p.next (args.length + 1)) (arg :: args), .ok)
  | .assign undone x i y =>
    let q := p.give Prod.snd fun t => match p.value x with
      | some (.shared s _) => t.2 == s.2
      | _ => false
    (q.step (.assign undone x i y),
      (AssignableArguments.step q.toState (.assign undone x i y)).2.map Prod.fst)
  | .same x y => (p, p.compare Prod.snd Prod.fst x y)
  | op => (p.step (op.map (·, [])),
      (AssignableArguments.step p.toState (op.map (·, []))).2.map Prod.fst)

/-- All that a program learns from this machine. -/
def Postponing.lazyOuts (p : Postponing (F × List ℕ)) : List (Op F) → List (Out F)
  | [] => []
  | op :: rest => (p.lazily op).2 :: (p.lazily op).1.lazyOuts rest

section Lazy

variable {rule : Rule F} {ops : List (Op F)}

/-- What a register holds when some terms have got their locations. -/
theorem Postponing.Fits.value_give {cells : T → List ℕ} {p : Postponing T} (fits : p.Fits cells)
    (now : T → Bool) (x : ℕ) : (p.give cells now).value x =
      (p.value x).map (Ref.given (chosen cells now) id) := by
  have regs : (p.give cells now).regs = p.regs.map (Ref.given (chosen cells now) id) := rfl
  rw [State.value, State.value, regs, List.getElem?_map]
  cases at_x : p.regs[x]? with
  | none => rfl
  | some r =>
    refine congrArg some (chase_given (cells := cells) (held := p.held) (b := p.next) (fun v free => ?_)
      fits.layered.now.store _ r (fits.layered.now.regs r (List.mem_of_getElem? at_x))).1
    show ((((p.held.of now) v).map Prod.snd).or (p.heap.store v)).map _ = _
    rw [Reserved.of_none free]
    rfl

/-- What it does is a run. -/
theorem Postponing.lazily_run {p : Postponing (F × List ℕ)} (fits : p.Fits Prod.snd) (op : Op F)
    (rest : List (Op F)) : Postponing.Run Prod.snd Prod.fst rule p (op :: rest) [(p.lazily op).2]
      (p.lazily op).1 rest := by
  have named (op : Op F) : (op.map (·, ([] : List ℕ))).map Prod.fst = op := by cases op <;> rfl
  have plain (op : Op F) (plain : (op.map (·, ([] : List ℕ))).Plain Prod.snd p.toState) :
      Postponing.Run Prod.snd Prod.fst rule p (op :: rest)
        [(AssignableArguments.step p.toState (op.map (·, []))).2.map Prod.fst]
        (p.step (op.map (·, []))) rest := by
    have run := Postponing.Run.step (functor := Prod.fst) (rule := rule) plain (.done (rest := rest))
    rwa [named] at run
  cases op with
  | build named f args =>
    cases named with
    | false => exact plain (.build false f args) rfl
    | true => cases args with
      | nil => exact plain (.build true f []) trivial
      | cons arg args =>
        exact .wait (t := (f, List.range' p.next (args.length + 1))) nofun rfl .done
  | assign undone x i y =>
    refine .give _ (.step (op := .assign undone x i y) (fun t args at_x => ?_) .done)
    rw [fits.value_give] at at_x
    obtain ⟨r, found, eq⟩ := Option.map_eq_some_iff.1 at_x
    cases r with
    | var | located => cases eq
    | shared s args' =>
      rw [found] at eq
      by_cases waits : chosen Prod.snd (fun t : F × List ℕ => t.2 == s.2) s = []
      · rw [Ref.given_shares waits] at eq
        cases eq
        rwa [chosen, ite_eq_left (beq_self_eq_true _)] at waits
      · rw [Ref.given_waits waits] at eq
        cases eq
  | same x y => exact .same .done
  | _ => exact plain _ trivial

/-- In the midst of a run the machine may go on like this. -/
theorem Postponing.Ready.lazyOuts_eq {p : Postponing (F × List ℕ)}
    (ready : p.Ready Prod.snd Prod.fst rule ops) :
    p.lazyOuts ops = (p.given Prod.snd Prod.fst rule).outs ops := by
  induction ops generalizing p with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨eq, ready'⟩ := (Postponing.lazily_run ready.fits op rest).given ready
    exact (congrArg _ (ih ready')).trans eq.symm

/-- **A term may wait for its locations until the program assigns one of its arguments.** No program
can tell this machine from the one that gives each term its locations at once. -/
theorem Postponing.lazyOuts_eq (ends : Layered.Follows {rule := rule} ops) :
    Postponing.lazyOuts {rule := rule.postponed Prod.snd Prod.fst} ops =
      Late.outs {rule := rule} ops := (Postponing.Ready.empty ends).lazyOuts_eq

end Lazy

end Mettapedia.Machines.AssignableArguments
