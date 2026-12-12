module

public import Mettapedia.Languages.MeTTa.SpaceKindViews
public import Mettapedia.Languages.MeTTa.SpaceTheory.Renaming

/-!
# `import-as!` on MeTTa atoms

`import-as!` presents a module's instance under a renaming of the module's
symbols, keeping variables and grounded values. A renaming of symbols, an
injection of names with its partial inverse (`SpaceKindViews.Renaming String
String`), renames MeTTa atoms (`onAtoms`). Its forward map is the symbol
renaming of the space theory, `SpaceTheory.Renaming.atom` (`onAtoms_out`). Its
inverse renames an atom back exactly when every symbol in it has a preimage:
a symbol through the names' inverse (`onAtoms_back_symbol`), an expression
exactly when each child renames back (`onAtoms_back_expression`), and an atom
outside the image never (`back_eq_none_iff`). A permutation of names refuses
nothing, and renames atoms as `SpaceTheory.Renaming.acts` (`ofPerm`,
`onAtoms_ofPerm_out`, `onAtoms_ofPerm_back`).

**Sharing on atoms.** In a store whose instances hold atoms, a fact written
through one name of an instance is read through every other name of it in that
name's spelling (`renamed_write_read`); after `import-as!` the new name and the
source share the instance (`importAs_write_read`); and over a whole history the
instance has run every name's writes, each renamed back, in order
(`renamed_instance_writes`).

**When a prefix renaming is lawful.** Putting a prefix before a module's names
while keeping every other symbol renames two atoms alike when some other symbol
already spells a prefixed name, and then no renaming of atoms has it as its
forward map (`Controls.prefix_collision`). Prefixing every name is lawful
(`Controls.prefixAll`), and refuses a write that spells a name without the
prefix (`Controls.prefixAll_refuses`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceKindAtoms

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SpaceKindRefinement
open Mettapedia.Languages.MeTTa.SpaceKindTheories
open Mettapedia.Languages.MeTTa.SpaceKindViews

/-! ## Renaming atoms back -/

mutual
/-- Rename an atom's symbols back: none when some symbol has no preimage. -/
def atomBack (back : String → Option String) : Atom → Option Atom
  | .symbol name => (back name).map .symbol
  | .var name => some (.var name)
  | .grounded value => some (.grounded value)
  | .expression children => (childrenBack back children).map .expression

/-- Rename a list of atoms back: none when some atom does not rename back. -/
def childrenBack (back : String → Option String) : List Atom → Option (List Atom)
  | [] => some []
  | first :: rest => (atomBack back first).bind fun atom => (childrenBack back rest).map (atom :: ·)
end

mutual
theorem atomBack_eq_some (ρ : Renaming String String) (a b : Atom) :
    atomBack ρ.back b = some a ↔ SpaceTheory.Renaming.atom ρ.out a = b := by
  cases b with
  | symbol t =>
      cases a with
      | symbol s => simp [atomBack, SpaceTheory.Renaming.atom, ρ.back_eq_some]
      | var _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | grounded _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | expression _ => simp [atomBack, SpaceTheory.Renaming.atom]
  | var name =>
      cases a with
      | var other => simp [atomBack, SpaceTheory.Renaming.atom, eq_comm]
      | symbol _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | grounded _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | expression _ => simp [atomBack, SpaceTheory.Renaming.atom]
  | grounded value =>
      cases a with
      | grounded other => simp [atomBack, SpaceTheory.Renaming.atom, eq_comm]
      | symbol _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | var _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | expression _ => simp [atomBack, SpaceTheory.Renaming.atom]
  | expression children =>
      cases a with
      | expression others =>
          simp [atomBack, SpaceTheory.Renaming.atom, childrenBack_eq_some ρ others children]
      | symbol _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | var _ => simp [atomBack, SpaceTheory.Renaming.atom]
      | grounded _ => simp [atomBack, SpaceTheory.Renaming.atom]
termination_by sizeOf b

theorem childrenBack_eq_some (ρ : Renaming String String) (as bs : List Atom) :
    childrenBack ρ.back bs = some as ↔ SpaceTheory.Renaming.childrenWith ρ.out as = bs := by
  cases bs with
  | nil =>
      cases as with
      | nil => simp [childrenBack, SpaceTheory.Renaming.childrenWith]
      | cons _ _ => simp [childrenBack, SpaceTheory.Renaming.childrenWith]
  | cons first rest =>
      cases as with
      | nil =>
          simp [childrenBack, SpaceTheory.Renaming.childrenWith, Option.bind_eq_some_iff,
            Option.map_eq_some_iff]
      | cons a others =>
          simp [childrenBack, SpaceTheory.Renaming.childrenWith, Option.bind_eq_some_iff,
            Option.map_eq_some_iff, atomBack_eq_some ρ a first, childrenBack_eq_some ρ others rest]
termination_by sizeOf bs
end

/-- **A renaming of symbols renames atoms**: symbols are renamed, variables
and grounded values kept; an atom renames back when each of its symbols has a
preimage. -/
def onAtoms (ρ : Renaming String String) : Renaming Atom Atom where
  out := SpaceTheory.Renaming.atom ρ.out
  back := atomBack ρ.back
  back_eq_some a b := atomBack_eq_some ρ a b

/-- The forward map is the space theory's symbol renaming. -/
theorem onAtoms_out (ρ : Renaming String String) :
    (onAtoms ρ).out = SpaceTheory.Renaming.atom ρ.out := rfl

/-- An atom renames back exactly when it is a renamed atom. -/
theorem back_eq_none_iff {α β : Type*} (ρ : Renaming α β) (b : β) :
    ρ.back b = none ↔ ∀ a, ρ.out a ≠ b := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun a => not_congr (ρ.back_eq_some a b)

/-- A symbol renames back through the names' inverse. -/
theorem onAtoms_back_symbol (ρ : Renaming String String) (name : String) :
    (onAtoms ρ).back (.symbol name) = (ρ.back name).map .symbol := rfl

theorem childrenBack_eq_none (ρ : Renaming String String) (children : List Atom) :
    childrenBack ρ.back children = none ↔ ∃ child ∈ children, atomBack ρ.back child = none := by
  induction children with
  | nil => simp [childrenBack]
  | cons first rest ih =>
      cases found : atomBack ρ.back first with
      | none => simp [childrenBack, found]
      | some atom => simp [childrenBack, found, ih]

/-- **An expression renames back exactly when each of its children does.** -/
theorem onAtoms_back_expression (ρ : Renaming String String) (children : List Atom) :
    (onAtoms ρ).back (.expression children) = none ↔
      ∃ child ∈ children, (onAtoms ρ).back child = none := by
  show (childrenBack ρ.back children).map Atom.expression = none ↔ _
  rw [Option.map_eq_none_iff]
  exact childrenBack_eq_none ρ children

/-! ## Permutations of names -/

/-- **A permutation of names** is a renaming that refuses nothing. -/
def ofPerm (names : Equiv.Perm String) : Renaming String String where
  out := names
  back name := some (names.symm name)
  back_eq_some a b := by
    rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]

/-- **A permutation renames atoms as the space theory's action.** -/
theorem onAtoms_ofPerm_out (names : Equiv.Perm String) :
    (onAtoms (ofPerm names)).out = SpaceTheory.Renaming.acts names := rfl

theorem onAtoms_ofPerm_back (names : Equiv.Perm String) (b : Atom) :
    (onAtoms (ofPerm names)).back b = some ((SpaceTheory.Renaming.acts names).symm b) :=
  ((onAtoms (ofPerm names)).back_eq_some _ b).mpr
    ((SpaceTheory.Renaming.acts names).apply_symm_apply b)

/-! ## `import-as!` shares on atoms -/

section Sharing

variable {Name : Type*} [DecidableEq Name]

theorem through_step_of_put {α β : Type*} {M : Machine (Command α) (List α)} {V : View α β}
    (state : M.State) {command : Command β} {sent : Command α} (put : V.put command = some sent) :
    (through M V).step state command = M.step state sent := by
  show (match V.put command with
    | some sent => M.step state sent
    | none => state) = _
  rw [put]

theorem renamed_put (ρ : Renaming String String) (a : Atom) :
    (onAtoms ρ).view.put (.add (SpaceTheory.Renaming.atom ρ.out a)) = some (.add a) := by
  show ((onAtoms ρ).back ((onAtoms ρ).out a)).map Command.add = _
  rw [(onAtoms ρ).back_out]
  rfl

omit [DecidableEq Name] in
/-- **A fact written through one name of an instance is read through every
other name in that name's spelling.** -/
theorem renamed_write_read (σ : Store (logMachine (α := Atom) .front) Name Atom) {name other : Name}
    {i : ℕ} {ρ ρ' : Renaming String String} (bound : σ.binding name = some (i, (onAtoms ρ).view))
    (sharing : σ.binding other = some (i, (onAtoms ρ').view)) (a : Atom) :
    (σ.write name (.add (SpaceTheory.Renaming.atom ρ.out a))).read other =
      some (((logMachine (α := Atom) .front).observe (σ.instances i) ++ [a]).map
        (SpaceTheory.Renaming.atom ρ'.out)) := by
  rw [Store.read_write_shared σ bound sharing, through_step_of_put _ (renamed_put ρ a)]
  rfl

/-- **`import-as!` shares on atoms**: after `import-as!` binds a name to the
instance of a source under a renaming of symbols, a fact written through the
name is read through the source in the source's spelling. -/
theorem importAs_write_read (σ : Store (logMachine (α := Atom) .front) Name Atom)
    {name source : Name} {i : ℕ} {ρ ρ' : Renaming String String}
    (bound : σ.binding source = some (i, (onAtoms ρ').view)) (different : name ≠ source) (a : Atom) :
    ((σ.importAs name source (onAtoms ρ).view).write name
        (.add (SpaceTheory.Renaming.atom ρ.out a))).read source =
      some (((logMachine (α := Atom) .front).observe (σ.instances i) ++ [a]).map
        (SpaceTheory.Renaming.atom ρ'.out)) := by
  obtain ⟨named, kept, same⟩ := Store.importAs_shares σ (W := (onAtoms ρ).view) bound different
  rw [renamed_write_read _ named kept, same]

omit [DecidableEq Name] in
/-- **Over a whole history, an instance has run every name's writes, each
renamed back, in order.** -/
theorem renamed_instance_writes {M : Machine (Command Atom) (List Atom)} (σ : Store M Name Atom)
    (i : ℕ) (renamings : Name → Renaming String String) (ws : List (Name × Command Atom))
    (bound : ∀ w ∈ ws, σ.binding w.1 = some (i, (onAtoms (renamings w.1)).view)) :
    (σ.writes ws).instances i =
      (ws.filterMap fun w => (onAtoms (renamings w.1)).view.put w.2).foldl M.step (σ.instances i) :=
  Store.instance_writes σ i (fun name => (onAtoms (renamings name)).view) ws bound

end Sharing

/-! ## Examples -/

namespace Controls

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)

/-- The names a store binds: a module's own name, two `import-as!` names, and
`import!`'s copy. -/
inductive ModuleName where
  | own
  | t
  | u
  | copy
  deriving DecidableEq, Repr

/-- `(= (HEAD $x) (* 2 $x))`. -/
def twiceDef (head : String) : Atom :=
  .expression [.symbol "=", .expression [.symbol head, .var "x"],
    .expression [.symbol "*", .grounded (.int 2), .var "x"]]

/-- `(fact (HEAD 21))`. -/
def fact (head : String) : Atom :=
  .expression [.symbol "fact", .expression [.symbol head, .grounded (.int 21)]]

/-- The module's name under a prefix, exchanged with its prefixed spelling. -/
def under (spelled : String) : Renaming String String := ofPerm (Equiv.swap "twice" spelled)

/-- The module defines `twice`; `t` and `u` are `import-as!` names of its
instance; `copy` is `import!`'s copy, taken then. -/
def σ₀ : Store (logMachine (α := Atom) .front) ModuleName Atom :=
  (((((Store.empty _ ModuleName Atom).newSpace .own (View.id Atom)).write .own
    (.add (twiceDef "twice"))).importAs .t .own (onAtoms (under "t:twice")).view).importAs .u .own
      (onAtoms (under "u:twice")).view).importCopy .copy .own (onAtoms (under "c:twice")).view

/-- `t` learns `(fact (t:twice 21))`. -/
def σ₁ : Store (logMachine (α := Atom) .front) ModuleName Atom := σ₀.write .t (.add (fact "t:twice"))

/-- **`import-as!` shares on atoms**: the fact written through `t` is read
through the module's own name and through `u`, each in its spelling; the copy
does not see it. -/
theorem importAs_atoms_example :
    σ₁.read .own = some [twiceDef "twice", fact "twice"] ∧
      σ₁.read .u = some [twiceDef "u:twice", fact "u:twice"] ∧
      σ₁.read .copy = some [twiceDef "c:twice"] := by
  decide +kernel

/-- **A prefix before the module's names, keeping the other symbols, is not a
renaming when another symbol already spells a prefixed name**: it renames
`twice` and `t:twice` alike, and no renaming of atoms has it as its forward
map. -/
def prefixed (name : String) : String := if name = "twice" then "t:twice" else name

theorem prefix_collision :
    SpaceTheory.Renaming.atom prefixed (.symbol "twice") =
        SpaceTheory.Renaming.atom prefixed (.symbol "t:twice") ∧
      ¬ ∃ R : Renaming Atom Atom, R.out = SpaceTheory.Renaming.atom prefixed := by
  have same : SpaceTheory.Renaming.atom prefixed (.symbol "twice") =
      SpaceTheory.Renaming.atom prefixed (.symbol "t:twice") := by
    decide +kernel
  refine ⟨same, fun ⟨R, out⟩ => ?_⟩
  have images : R.out (.symbol "twice") = R.out (.symbol "t:twice") := by
    rw [out]
    exact same
  exact absurd (R.injective images) (by decide +kernel)

/-- **Prefixing every name** is a renaming of names: its inverse strips the
prefix and refuses a name without it. -/
def prefixAll : Renaming String String where
  out name := String.ofList ('t' :: ':' :: name.toList)
  back name := match name.toList with
    | 't' :: ':' :: rest => some (String.ofList rest)
    | _ => none
  back_eq_some a b := by
    constructor
    · intro found
      split at found
      · next rest spelled =>
          obtain rfl := Option.some_inj.mp found
          rw [String.toList_ofList, ← spelled, String.ofList_toList]
      · cases found
    · rintro rfl
      show (match (String.ofList ('t' :: ':' :: a.toList)).toList with
        | 't' :: ':' :: rest => some (String.ofList rest)
        | _ => none) = some a
      rw [String.toList_ofList]
      exact congrArg some String.ofList_toList

/-- **An atom spelling a name without the prefix does not rename back**, so its
write is refused (`View.put` of an add is the add of the atom renamed back); an
atom whose every name carries the prefix renames back. -/
theorem prefixAll_refuses :
    (onAtoms prefixAll).back (fact "twice") = none ∧
      (onAtoms prefixAll).back (fact "t:twice") = none ∧
      (onAtoms prefixAll).back (.expression [.symbol "t:fact",
        .expression [.symbol "t:twice", .grounded (.int 21)]]) = some (fact "twice") := by
  decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.SpaceKindAtoms
