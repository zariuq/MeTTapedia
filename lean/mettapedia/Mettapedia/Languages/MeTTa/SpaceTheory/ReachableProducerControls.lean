module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableCreatedValues
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableLatentControls

/-!
# Controls for dynamic call names

An initial filter can certify one set of rows and miss a later
producer. Even two filters of the same size in the same store need
not be interchangeable. A type is also a possible source of a
callable name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Producers.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run bind)
open Latent.Controls (grade weighted fetch)
open Atoms (Content)

def pair (key value : String) : Atom := .expression [.symbol key,.symbol value]

def first : HeadFilter := .names {"pick","quiet"}
def second : HeadFilter := .names {"next","rest"}
def both : HeadFilter := .names {"pick","quiet","next","rest"}

def names : Finset String := {"pick","quiet","hop","next","rest","safe"}
def rows := [pair "pick" "hop",pair "quiet" "safe",pair "next" "heads"]

theorem selection :
    first.scan (check names) rows = (true,3) ∧ second.scan (check names) rows = (false,3) ∧
    both.scan (check (insert "heads" names)) rows = (true,3) := by
  decide

theorem cannot_share {K : Type*} (key : HeadFilter → K) (aliases : key first = key second) :
    ¬ (∀ x y, key x = key y → ∀ p good, x.Clear p good → y.Clear p good) := by
  intro valid
  have known := (HeadFilter.scan_iff first (check names) rows).mp (congrArg Prod.fst selection.1)
  have impossible := (HeadFilter.scan_iff second (check names) rows).mpr
    (valid _ _ aliases _ _ known)
  rw [selection.2.1] at impossible
  contradiction

theorem skip_old_rows :
    first.Clear rows (fun x => check names x = true) ∧
    ¬ first.Clear (rows ++ [pair "pick" "heads"]) (fun x => check names x = true) := by
  have good := (HeadFilter.scan_iff first (check names) rows).mp (congrArg Prod.fst selection.1)
  refine ⟨good,?_⟩
  rw [good.delta (g := first) (fun _ m => m) (fun _ _ _ h => h),← HeadFilter.scan_iff]
  decide

def select (head : String) : Query (Option String) :=
  .read (.rows (.data head)) fun
    | .rows (.expression [.symbol _,.symbol name] :: _) => .pure (some name)
    | _ => .pure none

def chain : Query (Option (String × Reply)) :=
  bind (select "pick") fun
    | some "hop" => bind (select "next") fun
      | some name => fetch name
      | none => .pure none
    | _ => .pure none

/-- Two indirect calls with different row selectors. Even a failed
lookup for the grade is an observable dependency. -/
theorem later_read :
    (run (read rows) chain).answer = some ("heads",.rows []) ∧
    (run (read (rows ++ [weighted "heads"])) chain).answer =
      some ("heads",.rows [weighted "heads"]) ∧
    Unreached rows [weighted "heads"] (select "pick") ∧
    ¬ Unreached rows [weighted "heads"] chain := by
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [← trace_iff]; rfl
  · intro no
    have same := (answer_and_work _ _ _ no indexedPrice).1
    change some ("heads",Reply.rows [weighted "heads"]) = some ("heads",Reply.rows []) at same
    cases same

def typeOf (x : Atom) : Query (Option (String × Reply)) :=
  .read (.rows (.judgment x)) fun
    | .rows (.expression [.symbol ":",_,.symbol name] :: _) => fetch name
    | _ => .pure none

def declared (name : String) := (Content.assignment (.symbol "box") (.symbol name)).syntax

theorem type_supplies_any_name (name : String) :
    (grade name, .rows []) ∈
      (run (read [declared name]) (typeOf (.symbol "box"))).reads := by
  change (grade name,Reply.rows []) ∈
    [(Request.rows (.judgment (.symbol "box")), Reply.rows [declared name]),
      (grade name, Reply.rows [])]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem typed (region : Latent.Region) (valid : Latent.Mask)
    (holds : ∀ name, Latent.Models [declared name] valid region)
    (post : Option (String × Reply) → Prop)
    (covered : Latent.Covers valid region post (typeOf (.symbol "box"))) :
    ∀ name, region (grade name) :=
  fun name => (covered.sound (holds name)).2 _ (type_supplies_any_name name)

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Producers.Controls
