module

public import Mettapedia.GSLT.Control.LocalStrategyCursor

/-!
# Executable transitions of a local strategy

The focus is a term or an outstanding root request. A field visit saves
the constructor context and the remaining instructions. The machine
returns the next choices in root occurrence order with their events.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Cursor

variable {T M F E : Type} {root : M}

abbrev Transition (language : Language T M F E) (focus : State language root) :=
  { result : List (T × E) × State language root // Step language focus result.1 result.2 }

def moves (language : Language T M F E) :
    (focus : State language root) → List (Transition language focus)
  | .eval t stack => [⟨([], .run t (language.word _ t) stack), .enter stack⟩]
  | .run (m := mode) t [] stack =>
    if ready : language.accepts mode t = true then [⟨([], .ret t stack), .finish stack ready⟩]
    else []
  | .run (m := mode) t (.field field sub :: rest) stack =>
    match found : language.locate t field with
    | none => []
    | some place =>
      [⟨([], .eval place.child (stack.push t field rest place found (sub.getD mode))),
        .visit stack rest found⟩]
  | .run t (.guarded guard field sub :: rest) stack =>
    match holds : test language t guard with
    | none => []
    | some true => [⟨([], .run t (.field field sub :: rest) stack), .guardYes stack rest holds⟩]
    | some false => [⟨([], .run t rest stack), .guardNo stack rest holds⟩]
  | .run t (.root :: rest) stack =>
    match roots : language.roots t with
    | _ :: _ => [⟨([], .request t stack), .ask stack rest roots⟩]
    | [] =>
      if closed : language.closed t = true then [⟨([], .run t rest stack), .miss stack rest roots closed⟩]
      else []
  | .request t stack =>
    (language.roots t).attach.map fun reply =>
      ⟨([(t, reply.val.1)], .eval reply.val.2 stack), .commit stack reply.property⟩
  | .ret _ .nil => []
  | .ret value (.push stack _parent _field rest place found sub) =>
    [⟨([], .run (place.put value) rest stack), .pop stack rest found sub value⟩]

theorem moves_exact (language : Language T M F E) {focus target : State language root}
    {events : List (T × E)} :
    (events, target) ∈ (moves language focus).map Subtype.val ↔
      Step language focus events target := by
  constructor
  · intro member
    obtain ⟨chosen, _, same⟩ := List.mem_map.mp member
    have allowed := chosen.property
    rw [same] at allowed
    exact allowed
  · intro transition
    cases transition with
    | enter => simp [moves]
    | finish _ ready => simp [moves, ready]
    | visit _ _ found =>
      simp only [moves]
      split
      · simp_all
      · rename_i place located
        have same := Option.some.inj (found.symm.trans located)
        cases same
        simp
    | guardYes _ _ holds => simp only [moves]; split <;> simp_all
    | guardNo _ _ holds => simp only [moves]; split <;> simp_all
    | miss _ _ empty closed => simp only [moves]; split <;> simp_all
    | ask _ _ present => simp only [moves]; split <;> simp_all
    | commit _ member =>
      simp only [moves, List.map_map]
      exact List.mem_map.mpr ⟨⟨_, member⟩, List.mem_attach _ _, rfl⟩
    | pop => simp [moves]

theorem root_choices (language : Language T M F E) {mode : M} (term : T) (stack : Saved language root mode) :
    (moves language (.request term stack)).length = (language.roots term).length := by
  simp [moves]

theorem pending_root (language : Language T M F E) {mode : M} (term : T) (stack : Saved language root mode)
    (tail : List (Item M F)) (empty : language.roots term = []) (open_ : language.closed term = false) :
    moves language (.run term (.root :: tail) stack) = [] := by
  simp only [moves]
  split <;> simp_all

#print axioms moves_exact

end Mettapedia.GSLT.Control.LocalStrategy.Cursor
