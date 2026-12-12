module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Store

/-!
# A boundary with state: a port that can be shut and repaired

A cell has a port on its boundary, working or shut, and may hold a repair credit; a token is inside it or outside.
The token enters through a working port, a working port can be damaged, and repairing a shut port uses up the
credit. In membrane computing such a state of a membrane is its polarization.

* **Nested worlds host the cell in lockstep** (`realized_fires`, `fires_realized`). The port is an atom on the cell's
  boundary. Entry takes the cell whole and reads the port from outside, while damage and repair change it from
  inside.
* **Entry is not a function of the atoms and worlds without boundaries** (`entry_needs_boundary`,
  `no_test_without_boundaries`). Take a working port and a shut one, each with the token outside and no credit. They
  have the same atoms and worlds at every depth. The token enters through the first, and nothing fires at the second.
* **With its boundary, a world realizes at most one cell** (`realizes_unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Boundaries

open Mettapedia.GSLT.Compilation.Hosting.Nested

/-! ## The cell -/

/-- **A cell**: whether the token is inside it, whether its port works, and whether it holds a repair credit. -/
structure Cell where
  inside : Bool
  working : Bool
  credit : Bool
  deriving DecidableEq

/-- **The steps of a cell**: the token enters through a working port, a working port is damaged, and a shut port is
repaired with the credit, using it up. -/
inductive CellStep : Cell → Cell → Prop
  | enter (credit : Bool) : CellStep ⟨false, true, credit⟩ ⟨true, true, credit⟩
  | damage (inside credit : Bool) : CellStep ⟨inside, true, credit⟩ ⟨inside, false, credit⟩
  | repair (inside : Bool) : CellStep ⟨inside, false, true⟩ ⟨inside, true, false⟩

/-- **The token may enter**: a step takes it from outside the cell to inside. -/
def Enters (cell : Cell) : Prop := ∃ cell', CellStep cell cell' ∧ cell.inside = false ∧ cell'.inside = true

/-! ## The cell as nested worlds -/

/-- **The atoms**: the token, the credit, and the port working or shut. -/
inductive Matter where
  | token
  | credit
  | working
  | shut
  deriving DecidableEq

/-- The port as an atom. -/
def port : Bool → Matter
  | true => .working
  | false => .shut

/-- The token, when it is inside. -/
def tokenIn : Bool → List Matter
  | true => [.token]
  | false => []

/-- The token, when it is outside. -/
def tokenOut : Bool → List Matter
  | true => []
  | false => [.token]

/-- The credit, when there is one. -/
def creditIn : Bool → List Matter
  | true => [.credit]
  | false => []

/-- The atoms inside the cell. -/
def contentsOf (cell : Cell) : List Matter := tokenIn cell.inside ++ creditIn cell.credit

/-- **Entry**: the token enters a world whose boundary holds a working port. The rule takes that world whole, with
what is inside it. -/
def entryRule (atoms : List Matter) (worlds : List (World Matter)) : Rule Matter where
  take := [.token]
  takeWorlds := [.mk [.working] atoms worlds]
  makeWorlds := [.mk [.working] (.token :: atoms) worlds]

/-- **Damage**: a working port on the boundary is shut. -/
def damageRule : Rule Matter where
  takeBoundary := [.working]
  makeBoundary := [.shut]

/-- **Repair**: a shut port and the credit inside make a working port. -/
def repairRule : Rule Matter where
  takeBoundary := [.shut]
  take := [.credit]
  makeBoundary := [.working]

/-- **The rules**: entry, damage and repair. -/
def cellRules (rule : Rule Matter) (_ : List Empty) : Prop :=
  (∃ (atoms : List Matter) (worlds : List (World Matter)), rule = entryRule atoms worlds) ∨
    rule = damageRule ∨ rule = repairRule

/-- **A world realizing a cell**: the token outside it or inside it, the port on its boundary and the credit inside
it, each up to order. -/
def Realizes (cell : Cell) (world : World Matter) : Prop :=
  ∃ outside contents : List Matter, world = .mk [] outside [.mk [port cell.working] contents []] ∧
    outside.Perm (tokenOut cell.inside) ∧ contents.Perm (contentsOf cell)

/-- The world realizing a cell, in order. -/
def realize (cell : Cell) : World Matter :=
  .mk [] (tokenOut cell.inside) [.mk [port cell.working] (contentsOf cell) []]

theorem realizes_realize (cell : Cell) : Realizes cell (realize cell) :=
  ⟨_, _, rfl, .refl _, .refl _⟩

/-! ## Lockstep -/

/-- **A step of the cell is a firing** at every world realizing it. -/
theorem realized_fires {cell cell' : Cell} (step : CellStep cell cell') {world : World Matter}
    (realizes : Realizes cell world) (issued : Set Empty) :
    ∃ world', Fires cellRules issued world world' [] ∧ Realizes cell' world' := by
  obtain ⟨outside, contents, rfl, outsidePerm, contentsPerm⟩ := realizes
  cases step with
  | enter credit =>
      obtain rfl : outside = [.token] := List.perm_singleton.mp outsidePerm
      refine ⟨.mk [] [] [.mk [.working] (.token :: contents) []], .here ?_, [], .token :: contents, rfl, .refl _,
        .cons _ contentsPerm⟩
      exact Fire.mk (Rules := cellRules) (issued := issued) (rule := entryRule contents [])
        (boundaryRest := []) (atomsRest := []) (taken := [.mk [.working] contents []]) (worldsRest := [])
        (Or.inl ⟨contents, [], rfl⟩) List.nodup_nil (fun _ none => absurd none List.not_mem_nil) (.refl [])
        (.refl _) (.refl _) (.cons (World.Equiv.refl _) .nil)
  | damage inside credit =>
      refine ⟨.mk [] outside [.mk [.shut] contents []], .inside (worldsRest := []) (.here ?_) (.refl _), outside,
        contents, rfl, outsidePerm, contentsPerm⟩
      exact Fire.mk (Rules := cellRules) (issued := issued) (rule := damageRule)
        (boundaryRest := []) (atomsRest := contents) (taken := []) (worldsRest := [])
        (Or.inr (Or.inl rfl)) List.nodup_nil (fun _ none => absurd none List.not_mem_nil) (.refl _) (.refl _)
        (.refl []) .nil
  | repair inside =>
      refine ⟨.mk [] outside [.mk [.working] (tokenIn inside) []], .inside (worldsRest := []) (.here ?_) (.refl _),
        outside, tokenIn inside, rfl, outsidePerm, by simp [contentsOf, creditIn]⟩
      have taken : contents.Perm (.credit :: tokenIn inside) :=
        contentsPerm.trans (List.perm_append_singleton _ _)
      exact Fire.mk (Rules := cellRules) (issued := issued) (rule := repairRule)
        (boundaryRest := []) (atomsRest := tokenIn inside) (taken := []) (worldsRest := [])
        (Or.inr (Or.inr rfl)) List.nodup_nil (fun _ none => absurd none List.not_mem_nil) (.refl _) taken
        (.refl []) .nil

/-- A world among one world is that world. -/
theorem among_single {world inner : World Matter} {rest : List (World Matter)} (among : [world].Perm (inner :: rest)) :
    inner = world ∧ rest = [] := by
  have same := List.singleton_perm.mp among
  simp only [List.cons.injEq] at same
  exact ⟨same.1.symm, same.2.symm⟩

theorem port_working {working : Bool} (same : port working = .working) : working = true := by
  cases working
  · cases same
  · rfl

theorem port_shut {working : Bool} (same : port working = .shut) : working = false := by
  cases working
  · rfl
  · cases same

/-- **A firing inside the cell** is a step of the cell, and leaves the token outside as it was. -/
theorem cell_fires {cell : Cell} {contents : List Matter} {issued : Set Empty} {inner' : World Matter}
    {fresh : List Empty} (contentsPerm : contents.Perm (contentsOf cell))
    (fires : Fires cellRules issued (.mk [port cell.working] contents []) inner' fresh) :
    ∃ cell', CellStep cell cell' ∧ cell'.inside = cell.inside ∧
      ∃ contents', inner' = .mk [port cell'.working] contents' [] ∧ contents'.Perm (contentsOf cell') := by
  obtain ⟨inside, working, credit⟩ := cell
  cases fires with
  | inside _ among => exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm
  | here fire =>
      cases fire with
      | @mk rule _ _ _ _ boundaryRest atomsRest taken worldsRest admitted _ _ onBoundary onAtoms among matched =>
          rcases admitted with ⟨atoms, worlds, rfl⟩ | rfl | rfl <;>
            simp only [entryRule, damageRule, repairRule] at onBoundary onAtoms among matched ⊢
          · obtain ⟨_, _, _, _, rfl⟩ := List.forall₂_cons_right_iff.mp matched
            exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm
          · obtain ⟨portSame, rfl⟩ : port working = .working ∧ boundaryRest = [] := by
              simpa using List.singleton_perm.mp onBoundary
            obtain rfl := port_working portSame
            obtain ⟨rfl, rfl⟩ : taken = [] ∧ worldsRest = [] := by simpa using (List.Perm.nil_eq among).symm
            refine ⟨⟨inside, false, credit⟩, .damage inside credit, rfl, atomsRest, by simp [port], ?_⟩
            simpa [contentsOf] using onAtoms.symm.trans contentsPerm
          · obtain ⟨portSame, rfl⟩ : port working = .shut ∧ boundaryRest = [] := by
              simpa using List.singleton_perm.mp onBoundary
            obtain rfl := port_shut portSame
            obtain ⟨rfl, rfl⟩ : taken = [] ∧ worldsRest = [] := by simpa using (List.Perm.nil_eq among).symm
            have whole : (Matter.credit :: atomsRest).Perm (tokenIn inside ++ creditIn credit) := by
              simpa [contentsOf] using onAtoms.symm.trans contentsPerm
            cases credit with
            | false =>
                have member : Matter.credit ∈ tokenIn inside ++ creditIn false :=
                  whole.subset List.mem_cons_self
                cases inside <;> simp [tokenIn, creditIn] at member
            | true =>
                refine ⟨⟨inside, true, false⟩, .repair inside, rfl, atomsRest, by simp [port], ?_⟩
                have moved : (Matter.credit :: atomsRest).Perm (Matter.credit :: tokenIn inside) :=
                  whole.trans (List.perm_append_singleton _ _)
                simpa [contentsOf, creditIn] using moved.cons_inv

/-- **A firing at the root** is the token's entry. -/
theorem root_fires {cell : Cell} {outside contents : List Matter} {issued : Set Empty} {world' : World Matter}
    {fresh : List Empty} (outsidePerm : outside.Perm (tokenOut cell.inside))
    (contentsPerm : contents.Perm (contentsOf cell))
    (fire : Fire cellRules issued (.mk [] outside [.mk [port cell.working] contents []]) world' fresh) :
    ∃ cell', CellStep cell cell' ∧ Realizes cell' world' := by
  obtain ⟨inside, working, credit⟩ := cell
  cases fire with
  | @mk rule _ _ _ _ boundaryRest atomsRest taken worldsRest admitted _ _ onBoundary onAtoms among matched =>
      rcases admitted with ⟨atoms, worlds, rfl⟩ | rfl | rfl <;>
        simp only [entryRule, damageRule, repairRule] at onBoundary onAtoms among matched ⊢
      · obtain rfl : boundaryRest = [] := by simpa using (List.Perm.nil_eq onBoundary).symm
        obtain ⟨world, rest, equivalent, restMatched, rfl⟩ := List.forall₂_cons_right_iff.mp matched
        obtain rfl := List.forall₂_nil_right_iff.mp restMatched
        obtain ⟨rfl, rfl⟩ := among_single (by simpa using among)
        cases equivalent with
        | mk boundaryPerm atomsPerm worldsPerm deeper =>
            obtain portSame : port working = .working := by simpa using List.singleton_perm.mp boundaryPerm
            obtain rfl := port_working portSame
            obtain rfl := List.Perm.nil_eq worldsPerm
            obtain rfl := List.forall₂_nil_left_iff.mp deeper
            have outsideToken : outside.Perm (Matter.token :: atomsRest) := by simpa using onAtoms
            cases inside with
            | true =>
                have := outsideToken.symm.trans outsidePerm
                simp [tokenOut] at this
            | false =>
                have rest : atomsRest = [] := by
                  have := (outsideToken.symm.trans outsidePerm)
                  simpa [tokenOut] using this
                subst rest
                refine ⟨⟨true, true, credit⟩, .enter credit, [], .token :: atoms, by simp [port], by simp [tokenOut], ?_⟩
                exact .cons _ (by simpa [contentsOf, tokenIn] using atomsPerm.symm.trans contentsPerm)
      · have lengths := onBoundary.length_eq
        simp at lengths
      · have lengths := onBoundary.length_eq
        simp at lengths

/-- **A firing at a world realizing a cell is a step of the cell**, to a cell the next world realizes. -/
theorem fires_realized {cell : Cell} {world world' : World Matter} {issued : Set Empty} {fresh : List Empty}
    (realizes : Realizes cell world) (fires : Fires cellRules issued world world' fresh) :
    ∃ cell', CellStep cell cell' ∧ Realizes cell' world' := by
  obtain ⟨outside, contents, rfl, outsidePerm, contentsPerm⟩ := realizes
  cases fires with
  | here fire => exact root_fires outsidePerm contentsPerm fire
  | @inside inner inner' _ _ _ _ worldsRest innerFires among =>
      obtain ⟨rfl, rfl⟩ := among_single among
      obtain ⟨cell', step, sameSide, contents', rfl, perm⟩ := cell_fires contentsPerm innerFires
      exact ⟨cell', step, outside, contents', rfl, by rw [sameSide]; exact outsidePerm, perm⟩

/-- **With its boundary, a world realizes at most one cell.** -/
theorem realizes_unique {cell cell' : Cell} {world : World Matter} (first : Realizes cell world)
    (second : Realizes cell' world) : cell = cell' := by
  obtain ⟨outside, contents, rfl, outsidePerm, contentsPerm⟩ := first
  obtain ⟨outside', contents', same, outsidePerm', contentsPerm'⟩ := second
  simp only [World.mk.injEq, List.cons.injEq, and_true, true_and] at same
  obtain ⟨rfl, portSame, rfl⟩ := same
  have outsides := outsidePerm.symm.trans outsidePerm'
  have insides := contentsPerm.symm.trans contentsPerm'
  revert outsides insides portSame
  obtain ⟨_ | _, _ | _, _ | _⟩ := cell <;> obtain ⟨_ | _, _ | _, _ | _⟩ := cell' <;> decide

/-! ## Entry needs the boundary -/

/-- **A world without its boundaries**: the same atoms and worlds at every depth, and no atom on any boundary. -/
def withoutBoundaries : World Matter → World Matter
  | .mk _ atoms worlds => .mk [] atoms (withoutBoundaries.list worlds)
where
  /-- Worlds without their boundaries. -/
  list : List (World Matter) → List (World Matter)
    | [] => []
    | world :: worlds => withoutBoundaries world :: list worlds

/-- **A working port and a shut one look alike without boundaries**, yet the token enters through the first and
nothing fires at the second. -/
theorem entry_needs_boundary :
    withoutBoundaries (realize ⟨false, true, false⟩) = withoutBoundaries (realize ⟨false, false, false⟩) ∧
      Fires cellRules ∅ (realize ⟨false, true, false⟩) (realize ⟨true, true, false⟩) [] ∧
      ∀ (issued : Set Empty) (world' : World Matter) (fresh : List Empty),
        ¬ Fires cellRules issued (realize ⟨false, false, false⟩) world' fresh := by
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨world', fires, realizes⟩ := realized_fires (.enter false) (realizes_realize ⟨false, true, false⟩) ∅
    obtain ⟨outside, contents, rfl, outsidePerm, contentsPerm⟩ := realizes
    simp only [tokenOut, List.perm_nil] at outsidePerm
    simp only [contentsOf, tokenIn, creditIn, List.append_nil, List.perm_singleton] at contentsPerm
    subst outsidePerm contentsPerm
    exact fires
  · intro issued world' fresh fires
    obtain ⟨cell', step, -⟩ := fires_realized (realizes_realize _) fires
    cases step

/-- **No test of a world without its boundaries tells whether the token may enter.** -/
theorem no_test_without_boundaries :
    ¬ ∃ test : World Matter → Prop, ∀ cell : Cell, test (withoutBoundaries (realize cell)) ↔ Enters cell := by
  rintro ⟨test, decides⟩
  have working : Enters ⟨false, true, false⟩ := ⟨_, .enter false, rfl, rfl⟩
  have shut : ¬ Enters ⟨false, false, false⟩ := by
    rintro ⟨cell', step, -, entered⟩
    cases step
  rw [← decides, entry_needs_boundary.1, decides] at working
  exact shut working

#print axioms realized_fires
#print axioms fires_realized
#print axioms realizes_unique
#print axioms entry_needs_boundary
#print axioms no_test_without_boundaries

end Mettapedia.GSLT.Compilation.Hosting.Nested.Boundaries
