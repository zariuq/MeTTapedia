module

public import Mettapedia.GraphTheory.Representation.SourceComparison
public import Mettapedia.GraphTheory.Representation.Metagraph
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Lossless incidence for metagraphs

Nodes can themselves be associations. A slot, rather than a pair of
endpoints, is the unit of incidence. Its address is local to the source.
The three arrows expose owner, target and marked position, even for
loops, shared subgraphs and equal ports in a list. No well-foundedness
assumption is needed to reconstruct the graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GraphTheory.Representation.PortIncidence

open CategoryTheory Metagraph SourceAmalgamation

inductive SortName where
  | node | slot | mark

inductive Field : SortName → SortName → Type
  | owner : Field .slot .node
  | target : Field .slot .node
  | mark : Field .slot .mark

instance : Quiver SortName := ⟨Field⟩

abbrev Schema := Paths SortName

variable {N R E : Type} (G : Rep N R E)

abbrev Slot := Σ x, Fin (G.ports x).length

def port (s : Slot G) : Port N R E := (G.ports s.1).get s.2

def rows : SortName → Type
  | .node => N
  | .slot => Slot G
  | .mark => Nat × R × E

def fields : SortName ⥤q Type where
  obj := rows G
  map {x y} f := match x, y, (show Field x y from f) with
    | _, _, .owner => ↾(fun s : Slot G => s.1)
    | _, _, .target => ↾(fun s : Slot G => (port G s).target)
    | _, _, .mark => ↾(fun s : Slot G => (s.2.val, (port G s).label, (port G s).enrichment))

def table : Schema ⥤ Type := Paths.lift (fields G)

def arrow {x y : SortName} (f : Field x y) :
    (Paths.of SortName).obj x ⟶ (Paths.of SortName).obj y := (Paths.of SortName).map f

/-- This observation uses only the three arrows of the instance.
No list of the original ports is supplied to the reader. -/
def incidence (n : N) (k : Nat) (v : Port N R E) : Prop :=
  ∃ s : (table G).obj SortName.slot,
    (table G).map (arrow .owner) s = n ∧
    (table G).map (arrow .target) s = v.target ∧
    (table G).map (arrow .mark) s = (k, v.label, v.enrichment)

theorem read_iff (n : N) (k : Nat) (v : Port N R E) :
    incidence G n k v ↔ (G.ports n)[k]? = some v := by
  constructor
  · rintro ⟨⟨m, j⟩, h, dst, tag⟩
    change m = n at h
    subst m
    change ((G.ports n).get j).target = v.target at dst
    change (j.val, ((G.ports n).get j).label, ((G.ports n).get j).enrichment) =
      (k, v.label, v.enrichment) at tag
    obtain ⟨eq, hl, he⟩ := Prod.mk.inj tag |>.imp_right Prod.mk.inj
    rw [← eq, List.getElem?_eq_getElem j.isLt]
    congr 1
    have extPort {x y : Port N R E} (a : x.target = y.target) (b : x.label = y.label)
        (c : x.enrichment = y.enrichment) : x = y := by
      cases x; cases y; simp_all
    exact extPort dst hl he
  · intro h
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
    subst v
    exact ⟨⟨n, ⟨k, lt⟩⟩, rfl, rfl, rfl⟩

theorem reconstruct (H : Rep N R E) :
    (∀ n k v, incidence G n k v ↔ incidence H n k v) ↔ G = H := by
  constructor
  · intro h
    suffices G.ports = H.ports by cases G; cases H; congr
    funext x
    apply List.ext_getElem?
    intro k
    cases ex : (G.ports x)[k]? with
    | none =>
      cases ey : (H.ports x)[k]? with
      | none => rfl
      | some v =>
        have bad := (read_iff G x k v).mp ((h x k v).mpr ((read_iff H x k v).mpr ey))
        rw [ex] at bad
        contradiction
    | some v => exact ((read_iff H x k v).mp
        ((h x k v).mp ((read_iff G x k v).mpr ex))).symm
  · rintro rfl _ _ _
    rfl

section Many

variable {I : Type} {Nodes Roles Values : I → Type}
  (graphs : ∀ i, Rep (Nodes i) (Roles i) (Values i))

abbrev tables (i : I) := table (graphs i)

variable (L : Links (here Schema) (tables graphs))

/-- Read in the shared graph, restricting the *slot* to its source.
Restricting just the owner would also see new incoming data after a join. -/
def recorded (i : I) (x : Nodes i) (k : Nat) (p : Port (Nodes i) (Roles i) (Values i)) :=
  ∃ slot : (amalgam L).obj SortName.slot,
    (∃ localSlot, (includeSource L i).app SortName.slot localSlot = slot) ∧
    (amalgam L).map (arrow .owner) slot = (includeSource L i).app SortName.node x ∧
    (amalgam L).map (arrow .target) slot = (includeSource L i).app SortName.node p.target ∧
    (amalgam L).map (arrow .mark) slot =
      (includeSource L i).app SortName.mark (k, p.label, p.enrichment)

theorem recorded_iff (sep : Separated L) (i : I) (x : Nodes i) (k : Nat)
    (p : Port (Nodes i) (Roles i) (Values i)) :
    recorded graphs L i x k p ↔ ((graphs i).ports x)[k]? = some p := by
  rw [← read_iff]
  have field {a b : Schema} (f : a ⟶ b) (s : (tables graphs i).obj a)
      (v : (tables graphs i).obj b) :
      (amalgam L).map f ((includeSource L i).app a s) = (includeSource L i).app b v ↔
        (tables graphs i).map f s = v := by
    have e : (includeSource L i).app b ((tables graphs i).map f s) =
        (amalgam L).map f ((includeSource L i).app a s) :=
      ConcreteCategory.congr_hom ((includeSource L i).naturality f) s
    rw [← e]
    exact ((faithful_iff L).mpr sep i b).eq_iff
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, owner, target, mark⟩
    exact ⟨s, (field _ _ _).mp owner, (field _ _ _).mp target, (field _ _ _).mp mark⟩
  · rintro ⟨s, owner, target, mark⟩
    exact ⟨_, ⟨s, rfl⟩, (field (arrow .owner) s x).mpr owner,
      (field (arrow .target) s p.target).mpr target,
      (field (arrow .mark) s (k, p.label, p.enrichment)).mpr mark⟩

end Many

namespace Controls

/-- Two identical references, with a back edge to the association itself. -/
def shared : Rep Bool Bool Nat where
  ports x := if x then [⟨false, true, 7⟩] else [⟨true, false, 1⟩, ⟨true, false, 1⟩]

def copies (_ : Bool) := shared

abbrev sourceTables := tables (Nodes := fun _ => Bool) (Roles := fun _ => Bool)
  (Values := fun _ => Nat) copies

def compare (i : Bool) : sourceTables i ⟶ here Schema i ⋙ table shared where
  app _ := 𝟙 _
  naturality {_ _} _ := (Category.comp_id _).trans (Category.id_comp _).symm

def agree : Links (here Schema) sourceTables := kernel compare

theorem ok : Separated agree :=
  (kernel_separated_iff compare).mpr (fun _ _ _ _ e => e)

def ref (i x : Bool) := origin (here Schema) sourceTables i SortName.node x

theorem cross_source :
    position agree (ref true false) = position agree (ref false false) :=
  realize_injective compare _ (show (realize compare).app _ (position agree (ref true false)) =
    (realize compare).app _ (position agree (ref false false)) from rfl)

theorem repeats_and_cycle :
    recorded copies agree true false 0 ⟨true,false,1⟩ ∧
    recorded copies agree true false 1 ⟨true,false,1⟩ ∧
    recorded copies agree false true 0 ⟨false,true,7⟩ ∧
    ¬ recorded copies agree true false 2 ⟨true,false,1⟩ := by
  simp only [recorded_iff _ _ ok]
  decide

/-- The extra identification mentions two ports, not objects.
Together with the common origin of their owners it collapses both nodes. -/
inductive crossed : Links (here Schema) sourceTables
  | start : crossed SortName.node (ref true false) (ref false false)
  | port : crossed SortName.slot
      (origin (here Schema) sourceTables true SortName.slot ⟨false, ⟨0, by decide⟩⟩)
      (origin (here Schema) sourceTables false SortName.slot ⟨true, ⟨0, by decide⟩⟩)

theorem crossed_collapses : ¬ Separated crossed := by
  intro sep
  have pos {b} {p q : Ref (here Schema) sourceTables b} (e : crossed b p q) :
      position crossed p = position crossed q :=
    Quot.sound (by simpa using Equation.share (L := crossed) e (𝟙 b))
  have first := pos crossed.start
  have second := pos crossed.port
  have owner (i : Bool) (slot : Slot shared) :
      (amalgam crossed).map (arrow .owner) ((includeSource crossed i).app SortName.slot slot) =
        position crossed (ref i slot.1) :=
    (ConcreteCategory.congr_hom ((includeSource crossed i).naturality (arrow .owner)) slot).symm
  have same := congrArg ((amalgam crossed).map (arrow .owner)) second
  have collision : position crossed (ref false false) = position crossed (ref false true) :=
    first.symm.trans ((owner true ⟨false, ⟨0, by decide⟩⟩).symm.trans
      (same.trans (owner false ⟨true, ⟨0, by decide⟩⟩)))
  exact Bool.false_ne_true ((faithful_iff crossed).mpr sep false SortName.node collision)

end Controls

end Mettapedia.GraphTheory.Representation.PortIncidence
