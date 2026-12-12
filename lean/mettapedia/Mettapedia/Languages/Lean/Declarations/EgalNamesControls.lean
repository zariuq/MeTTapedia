module

public import Mettapedia.Languages.Lean.Declarations.EgalNames
public meta import Mettapedia.Languages.Lean.Declarations.EgalNames
public meta import Mettapedia.Languages.Lean.Declarations.Terms
-- The control names omega's private copy of List.mem_cons_self, which only the full upstream module provides.
import all Init.Omega.IntList

/-!
# Controls: Egal names over this environment

Spelled alike, `Nat.succ.inj` (an implication) and `Nat.succ_inj` (an iff) state different things:
the first keeps the spelling and the second is told apart.  The constructor `Nat.le.refl` keeps its
spelling against the theorem `Nat.le_refl`.  A private copy of `List.mem_cons_self` in omega's module
states the lemma itself and merges with it.  A name no other constant spells alike is its spelling.
-/

@[expose] public section

open Lean Meta
open Mettapedia.Languages.Lean.Declarations
open Mettapedia.Languages.Lean.Declarations.EgalNames

/-- `_private.Init.Omega.IntList.0.List.mem_cons_self`, the private copy in omega's module. -/
meta def privateMemConsSelf : Name :=
  (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr .anonymous "_private") "Init")
    "Omega") "IntList") 0) ++ `List.mem_cons_self

run_meta do
  let env ← getEnv
  let index ← match Index.build env with
    | .ok index => pure index
    | .error why => throwError why
  let name (n : Name) : MetaM String := match index.name env n with
    | .ok s => pure s
    | .error why => throwError why
  unless (← name ``Nat.succ.inj) == "Lean_Nat_succ_inj" do
    throwError "the constructor's implication lost its spelling: {← name ``Nat.succ.inj}"
  let iff ← name ``Nat.succ_inj
  unless iff.startsWith "Lean_Nat_succ_inj'" && iff.length > "Lean_Nat_succ_inj'".length do
    throwError "the iff spelled alike was not told apart: {iff}"
  unless (← name ``Nat.le.refl) == "Lean_Nat_le_refl" do
    throwError "the constructor lost its spelling: {← name ``Nat.le.refl}"
  unless (← name ``Nat.le_refl).startsWith "Lean_Nat_le_refl'" do
    throwError "the theorem spelled like the constructor was not told apart"
  unless env.contains privateMemConsSelf do
    throwError "the private copy is not in this environment"
  unless (← name privateMemConsSelf) == (← name ``List.mem_cons_self) do
    throwError "the private copy did not merge: {← name privateMemConsSelf}"
  unless (← name ``Nat.add_zero) == "Lean_Nat_add_zero" do
    throwError "a name nothing shares changed: {← name ``Nat.add_zero}"
  -- every name told apart carries a tag no spelling contains
  unless !(egalIdent "Nat.succ'inj").contains '\'' do
    throwError "a spelling wrote a prime"
