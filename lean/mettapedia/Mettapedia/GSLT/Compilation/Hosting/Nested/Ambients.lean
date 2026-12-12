module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Store
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Placement

/-!
# Mobile ambients on nested worlds

Mobile ambients with restriction (`Ambient.Full.AmbNuRawStep`, read through the ambient canonical form
`Ambient.Decoding.canonA`) are hosted on the store of nested worlds (`Nested.Store`). An ambient is a world, its name
on the world's boundary, and an ambient moves as a world, with everything inside it.

* **Atoms** are closed ambient processes over names. A world's atoms are the processes inside the ambient, and its
  worlds the ambients inside it.
* **Seven rules** (`AmbientRule`). Heating takes processes apart: `split` takes a bag and makes its members, `clear`
  takes inaction, `issue` takes a restriction and makes its body at a name the ledger issues, and `enclose` takes an
  ambient and makes a world holding its content. Reactions move worlds: `open` takes the capability `open n.P` and a
  world named `n` beside it and makes `P` with the world's contents, `enter` takes a world named `n` holding
  `in m.P` and a world named `m` beside it and makes the second holding the first, and `exit` takes a world named `m`
  holding a world named `n` holding `out m.P` and makes the two side by side.
* **A state reads back as an ambient process** (`toProcess`, `readback`, `Shows`): a world is its atoms beside the
  ambients its worlds are, and the issued names are restricted around the root's process.
* **The potential** (`potential`) is the size of the atoms heating takes apart.
* **Placements** (`Placed`, `Placement`, `namedBlock`): worlds have no names of their own. A placement gives each a
  location, a name apart from every name of the state, as a concrete place graph gives its nodes identities. Its
  located atoms are the flat located store's: a world's marker, sitting at its parent's location, and its atoms
  located at its location. With the names and locations closed they make a located block (`Nested.blockOf`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars instantiateBVar)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex size labels)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (encode procType)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (canonA)

/-! ## The rules -/

/-- **The rules of mobile ambients on nested worlds**, with the names each issues: `split`, `clear`, `issue` (a name
that is not public), `enclose`, `open`, `enter` and `exit`. -/
def AmbientRule (publicNames : Finset String) (rule : Rule Pattern) (fresh : List String) : Prop :=
  (∃ elements : List Pattern,
      rule = { take := [.collection .hashBag elements none], make := elements } ∧ fresh = []) ∨
    (rule = { take := [.apply "AZero" []] } ∧ fresh = []) ∨
    (∃ (binder : Option String) (body : Pattern) (name : String), name ∉ publicNames ∧
      rule = { take := [.apply "ANu" [.lambda binder body]], make := [instantiateBVar (.fvar name) body] } ∧
        fresh = [name]) ∨
    (∃ name content : Pattern,
      rule = { take := [.apply "AAmb" [name, content]], makeWorlds := [.mk [name] [content] []] } ∧ fresh = []) ∨
    (∃ (name process : Pattern) (atoms : List Pattern) (worlds : List (World Pattern)),
      rule = { take := [.apply "AOpen" [name, process]]
               takeWorlds := [.mk [name] atoms worlds]
               make := process :: atoms
               makeWorlds := worlds } ∧ fresh = []) ∨
    (∃ (name target process : Pattern) (atoms targetAtoms : List Pattern) (worlds targetWorlds : List (World Pattern)),
      rule = { takeWorlds := [.mk [name] (.apply "AIn" [target, process] :: atoms) worlds,
                 .mk [target] targetAtoms targetWorlds]
               makeWorlds := [.mk [target] targetAtoms (.mk [name] (process :: atoms) worlds :: targetWorlds)] } ∧
        fresh = []) ∨
    ∃ (name parent process : Pattern) (atoms parentAtoms : List Pattern) (worlds parentWorlds : List (World Pattern)),
      rule = { takeWorlds := [.mk [parent] parentAtoms
                 (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds :: parentWorlds)]
               makeWorlds := [.mk [name] (process :: atoms) worlds, .mk [parent] parentAtoms parentWorlds] } ∧
        fresh = []

/-- A state of the store: a root world and the names issued so far. -/
abbrev State := World Pattern × Set String

/-- **The store as a system**: its firings under the ambient rules. -/
def target (publicNames : Finset String) : GSLT := equalityGSLT State (Step (AmbientRule publicNames))

/-- **The state of a process**: the process alone at the root, nothing issued. -/
def initial (process : Pattern) : State := (.mk [] [process] [], ∅)

/-! ## What a state holds -/

/-- **The atoms of a world**, every depth. -/
def allAtoms : World Pattern → List Pattern
  | .mk _ atoms worlds => atoms ++ allAtomsList worlds
where
  /-- The atoms of a list of worlds, every depth. -/
  allAtomsList : List (World Pattern) → List Pattern
    | [] => []
    | world :: worlds => allAtoms world ++ allAtomsList worlds

/-- **The worlds inside a world**, every depth. -/
def inner : World Pattern → List (World Pattern)
  | .mk _ _ worlds => innerList worlds
where
  /-- The worlds of a list of worlds and the worlds inside them, every depth. -/
  innerList : List (World Pattern) → List (World Pattern)
    | [] => []
    | world :: worlds => world :: inner world ++ innerList worlds

/-- **The names of a world**: the free names of its boundary atoms and atoms, every depth. -/
def namesOf : World Pattern → List String
  | .mk boundary atoms worlds => boundary.flatMap freeVars ++ atoms.flatMap freeVars ++ namesList worlds
where
  /-- The names of a list of worlds. -/
  namesList : List (World Pattern) → List String
    | [] => []
    | world :: worlds => namesOf world ++ namesList worlds

/-- **A sound state**: the root has no boundary and every world inside is named by one name; its atoms are closed
typed ambient processes without replication; no issued name is public, and every name it holds is public or issued. -/
structure Sound (publicNames : Finset String) (σ : State) : Prop where
  rootUnnamed : σ.1.boundary = []
  named : ∀ world ∈ inner σ.1, ∃ name : String, world.boundary = [.fvar name]
  typed : ∀ atom ∈ allAtoms σ.1, HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true
  plain : ∀ atom ∈ allAtoms σ.1, "ARep" ∉ labels atom
  issuedHidden : ∀ name ∈ σ.2, name ∉ publicNames
  known : ∀ name ∈ namesOf σ.1, name ∈ publicNames ∨ name ∈ σ.2

/-! ## Reading a state back -/

/-- **The process of a world**: its atoms beside the ambients its worlds are, each world's name around its own
process. -/
def toProcess : World Pattern → Pattern
  | .mk _ atoms worlds => .collection .hashBag (atoms ++ ambientsOf worlds) none
where
  /-- The ambients a list of worlds are. -/
  ambientsOf : List (World Pattern) → List Pattern
    | [] => []
    | world :: worlds => .apply "AAmb" [world.boundary.headD (.apply "AZero" []), toProcess world] :: ambientsOf worlds

/-- **The process a world reads back as, under its issued names**: the world's process with the names restricted, the
first outermost. -/
def readback (names : List String) (world : World Pattern) : Pattern :=
  Prenex.restricts ambientBlock names.length (closeNamesAt 0 names (toProcess world))

/-- **A state shows a source state** when, under an enumeration of its issued names, it reads back as a process with
that key. -/
def Shows (a : Pattern) (σ : State) : Prop :=
  ∃ names : List String, names.Nodup ∧ (∀ name, name ∈ names ↔ name ∈ σ.2) ∧ canonA (readback names σ.1) = a

/-- **A state of the store related to a source state**: a sound state that shows it. -/
structure Related (publicNames : Finset String) (a : Pattern) (σ : State) : Prop where
  sound : Sound publicNames σ
  shows : Shows a σ

/-! ## The potential -/

/-- **A process heating takes apart**: a bag, inaction, a restriction, an ambient. -/
def Heatable : Pattern → Prop
  | .collection .hashBag _ _ => True
  | .apply label [] => label = "AZero"
  | .apply label [.lambda _ _] => label = "ANu"
  | .apply label [_, _] => label = "AAmb"
  | _ => False

/-- **A heated state**: no atom heating takes apart. -/
def Heated (σ : State) : Prop := ∀ atom ∈ allAtoms σ.1, ¬ Heatable atom

/-- **The potential of a state**: the size of its atoms heating takes apart. -/
noncomputable def potential (σ : State) : Nat :=
  haveI := Classical.decPred Heatable
  ((allAtoms σ.1).map fun atom => if Heatable atom then size atom else 0).sum

/-! ## Placing worlds at locations -/

/-- **A placed world**: a world standing at a location, its worlds placed too. -/
inductive Placed where
  | mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed)

namespace Placed

/-- The location of a placed world. -/
def location : Placed → String
  | mk location _ _ _ => location

/-- **The world a placed world places.** -/
def erase : Placed → World Pattern
  | mk _ boundary atoms worlds => .mk boundary atoms (eraseList worlds)
where
  /-- The worlds a list of placed worlds places. -/
  eraseList : List Placed → List (World Pattern)
    | [] => []
    | world :: worlds => erase world :: eraseList worlds

/-- **The locations of the worlds inside a placed world**, every depth in preorder, its own excluded. -/
def labels : Placed → List String
  | mk _ _ _ worlds => labelsList worlds
where
  /-- The locations of a list of placed worlds and of the worlds inside them. -/
  labelsList : List Placed → List String
    | [] => []
    | world :: worlds => world.location :: labels world ++ labelsList worlds

end Placed

/-- **The marker of a world** at `location` sitting at `parent`, when one name on its boundary names it. -/
def markerAt (parent location : String) : List Pattern → List Pattern
  | [name] => [.apply "LAmb" [.fvar parent, .fvar location, name]]
  | _ => []

/-- **An atom located at a location.** -/
def locate (location : String) (atom : Pattern) : Pattern := encode id (.fvar location) atom

/-- **The located atoms of a placed world** sitting at `parent`: its marker, its atoms at its location, and the
located atoms of its worlds, which sit at its location. -/
def locatedAtoms (parent : String) : Placed → List Pattern
  | .mk location boundary atoms worlds =>
      markerAt parent location boundary ++ atoms.map (locate location) ++ locatedList location worlds
where
  /-- The located atoms of a list of placed worlds sitting at `parent`. -/
  locatedList (parent : String) : List Placed → List Pattern
    | [] => []
    | world :: worlds => locatedAtoms parent world ++ locatedList parent worlds

/-- **The located atoms of a root**: its atoms at its location, and the located atoms of its worlds. -/
def rootLocated : Placed → List Pattern
  | .mk location _ atoms worlds => atoms.map (locate location) ++ locatedAtoms.locatedList location worlds

/-- **A placement of a world under names**: its worlds placed at distinct locations, apart from the names and from
every name the world holds. -/
structure Placement (names : List String) (world : World Pattern) (placed : Placed) : Prop where
  places : placed.erase = world
  apart : (placed.location :: placed.labels ++ names).Nodup
  fresh : ∀ location ∈ placed.location :: placed.labels, location ∉ namesOf world

/-- **The located block of a placement**: its located atoms, the root's location, the names and the locations of the
worlds closed, every name and location restricted but the root's. -/
def namedBlock (names : List String) (placed : Placed) : Prenex :=
  blockOf placed.location (names ++ placed.labels) (rootLocated placed)

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
