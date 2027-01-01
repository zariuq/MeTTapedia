module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePacket
public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentRetain

/-!
# Selecting a rule and remembering its typed evidence

The proof of the caller and the packet of the receiving program are
recorded before erasure. Forgetting them recovers the local path-valued
menu at every index.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Route.Proposal

open Ordered.Native.Copying.Converting (Packet)
open TypedOccurrences (Sites)
open Engine (RelationEnv)
open Prefixes Independent
open Independent (Reader)

abbrev Evidence (I J : Type) := TypedConversion.Tree I × Packet J

variable {L K : LanguageDef.Source} (term : Pattern → Pattern) (law : SyntaxAction term)
    (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K) [DecidableEq T.Site]
    (direct : S.direct) (target : T.direct)
    (right : Installed B F K) (left : Installed A E L)
    (plans : Event → List (Proposal S.Site T.Site))

/-- The locator can change as new proposals arrive. Retain the selected
input proof, with its provider replies, and the complete server packet. -/
def recorded : Independent.Reader.Annotated (A := A) (B := B) term ℕ
    (Evidence S.Site T.Site) := fun e k => do
  let r ← (plans e.val)[k]?
  let b ← r.attempt term law E S F T direct target right left e
  return ((r.input.proof,r.received),b)

theorem at_key (e : Firing A) (k : ℕ) (u : Evidence S.Site T.Site)
    (b : Online.Output (A := A) (B := B) term e) :
    recorded term law E S F T direct target right left plans e k = some (u,b) ↔
      ∃ r, (plans e.val)[k]? = some r ∧ r.accept term law E S F T e.val ∧
        word b.val = r.printed term S T ∧ u = (r.input.proof,r.received) := by
  constructor
  · intro step
    obtain ⟨r,atK,rest⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨q,yes,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨accept,proof⟩ := (r.attempted ..).mp yes
    exact ⟨_,atK,accept,proof,rfl⟩
  · rintro ⟨r,atK,yes,proof,rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,atK,
      Option.bind_eq_some_iff.mpr ⟨b,(r.attempted ..).mpr ⟨yes,proof⟩,rfl⟩⟩

theorem erasure :
    Independent.Reader.forget (recorded term law E S F T direct target right left plans) =
      Menu.atIndex (menu term law E S F T direct target right left plans) := by
  funext e i
  apply Option.ext
  intro b
  refine Iff.trans ?_ (at_position term law E S F T direct target right left plans e i b).symm
  constructor
  · intro h
    obtain ⟨⟨a,z⟩,found,eq⟩ := Option.map_eq_some_iff.mp h
    change z = b at eq
    subst z
    obtain ⟨r,hit,yes,how,_⟩ := (at_key ..).mp found
    exact ⟨r,hit,yes,how⟩
  · rintro ⟨r,hit,yes,how⟩
    exact Option.map_eq_some_iff.mpr ⟨(_,b),(at_key ..).mpr ⟨_,hit,yes,how,rfl⟩,rfl⟩

end Route.Proposal

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
