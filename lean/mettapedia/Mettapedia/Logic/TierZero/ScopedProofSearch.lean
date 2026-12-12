module

public import Mettapedia.Logic.TierZero.ScopedFrames

/-! # Backward search on a scoped frame machine

A provider may propose witnesses in any order, including ones from cyclic
search neighborhoods. Only the original frame step authorizes a transition.
The budget counts commands on a path, including returns. Failure to find a
script at one budget makes no claim about greater budgets. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Frames.Search
universe u
variable {T : Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]

abbrev Offers (T : Theory) := Sequent T → List (Source T.Rule)

def moves (offers : Offers T) : Stack T → List (Command T.Rule)
  | [] => []
  | [] :: _ => [.ret]
  | (g :: _) :: _ => (offers g).map .enter

def find (lib : List (Sequent T)) (offers : Offers T) : Nat → Stack T → Option (List (Command T.Rule))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, h :: rest => (moves offers (h::rest)).findSome? (fun cmd => do
    let next ← step lib (h::rest) cmd
    let suffix ← find lib offers fuel next
    return cmd :: suffix)

inductive Path (lib : List (Sequent T)) (offers : Offers T) :
    Nat → Stack T → List (Command T.Rule) → Prop
  | done {n} : Path lib offers n [] []
  | more {n h rest cmd next cs} : cmd ∈ moves offers (h::rest) →
    step lib (h::rest) cmd = some next → Path lib offers n next cs →
    Path lib offers (n+1) (h::rest) (cmd::cs)

theorem found_path (lib : List (Sequent T)) (offers : Offers T) (n : Nat) (s : Stack T)
    {cs} (ok : find lib offers n s = some cs) : Path lib offers n s cs := by
  induction n generalizing s cs with
  | zero => cases s <;> cases ok; exact .done
  | succ n ih =>
    cases s with
    | nil => cases ok; exact .done
    | cons h rest =>
      obtain ⟨cmd,mem,result⟩ := List.exists_of_findSome?_eq_some ok
      obtain ⟨next,legal,after⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨tail,done,eq⟩ := Option.bind_eq_some_iff.mp after
      obtain rfl := Option.some.inj eq
      exact .more mem legal (ih _ done)

theorem path_exec {lib : List (Sequent T)} {offers : Offers T} {n s cs}
    (path : Path lib offers n s cs) : exec lib s cs = some [] := by
  induction path with
  | done => rfl
  | more _ legal _ ih => simp only [exec,legal,Option.bind_some]; exact ih

theorem path_found {lib : List (Sequent T)} {offers : Offers T} {n s cs}
    (path : Path lib offers n s cs) : (find lib offers n s).isSome := by
  induction path with
  | @done budget => cases budget <;> rfl
  | @more n h rest cmd next cs mem legal tail ih =>
    by_contra no
    have failed : find lib offers (n+1) (h::rest) = none := by
      cases eq : find lib offers (n+1) (h::rest) <;> simp_all
    rw [find,List.findSome?_eq_none_iff] at failed
    specialize failed cmd mem
    cases checked : find lib offers n next <;> simp_all [Option.bind,bind]

theorem path_iff (lib : List (Sequent T)) (offers : Offers T) (n : Nat) (s : Stack T) :
    (find lib offers n s).isSome ↔ ∃ script, Path lib offers n s script := by
  constructor
  · intro yes
    cases ok : find lib offers n s with
    | none => simp [ok] at yes
    | some cs => exact ⟨cs,found_path lib offers n s ok⟩
  · rintro ⟨_,h⟩; exact path_found h

theorem search_sound {lib : List (Sequent T)} {offers : Offers T} {n g code}
    (ok : find lib offers n [[g]] = some code) : Derives T lib g :=
  (frames_iff ..).mp ⟨code,path_exec (found_path lib offers n _ ok)⟩

def Covers (lib : List (Sequent T)) (offers : Offers T) :=
  ∀ g r ps, premises lib g r = some ps → r ∈ offers g

private theorem enabled_mem {lib : List (Sequent T)} {offers : Offers T}
    (covers : Covers lib offers) {h : List (Sequent T)} {rest next : Stack T} {cmd}
    (ok : step lib (h::rest) cmd = some next) : cmd ∈ moves offers (h::rest) := by
  cases h with
  | nil => cases cmd <;> simp_all [step,moves]
  | cons g siblings =>
    cases cmd with
    | ret => contradiction
    | enter r =>
      change (premises lib g r).map _ = some next at ok
      obtain ⟨ps,hit,_⟩ := Option.map_eq_some_iff.mp ok
      exact List.mem_map.mpr ⟨r,covers _ _ _ hit,rfl⟩

theorem path_of_exec {lib : List (Sequent T)} {offers : Offers T} (covers : Covers lib offers)
    (s : Stack T) (cs : List (Command T.Rule)) (ok : exec lib s cs = some []) :
    Path lib offers cs.length s cs := by
  induction cs generalizing s with
  | nil => cases ok; exact .done
  | cons cmd cs ih =>
    cases s with
    | nil => simp [exec,step] at ok
    | cons h rest =>
      obtain ⟨next,legal,after⟩ := Option.bind_eq_some_iff.mp ok
      exact .more (enabled_mem covers legal) legal (ih _ after)

/-- Under a complete finite witness provider, increasing the budget can find
every derivable judgment, regardless of the ordering of the candidates. -/
theorem eventual_iff (lib : List (Sequent T)) (offers : Offers T) (covers : Covers lib offers) (g : Sequent T) :
    (∃ n cs, find lib offers n [[g]] = some cs) ↔ Derives T lib g := by
  constructor
  · rintro ⟨_,_,ok⟩; exact search_sound ok
  · intro d
    obtain ⟨cs,ok⟩ := (frames_iff ..).mpr d
    have yes := path_found (path_of_exec covers [[g]] cs ok)
    cases hit : find lib offers cs.length [[g]] with
    | none => simp [hit] at yes
    | some script => exact ⟨cs.length,script,hit⟩

end Mettapedia.Logic.TierZero.Scoped.Frames.Search
