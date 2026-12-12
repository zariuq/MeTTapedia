module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedCollectionMovement

@[expose] public section

/-!
# Ambient capability steps as contained collection moves

The source rule is `Nested.Ambients.AmbientRule`. The two sides of the
body bag retain their respective occurrences: consume one capability,
insert its continuation, and move the resulting named compartment. The
observer compares collection values, not the physical order in which
the replacement is assembled.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
  (canon Same same_refl same_apply_congr same_collection_congr canon_collection arrange_perm forall₂_same_of_map)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug)
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Nested (Fire Fires Context)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (AmbientRule toProcess)
open CollectionGradeGeometry (memberAt afterTake)
open CollectionMovement (MemberId take place)
open ContainedCollectionMovement (Entry Departure enter exit enter_exact exit_exact replaceMember)

abbrev AmbientWorld := Nested.World Pattern

inductive Direction where
  | inward
  | outward
  deriving DecidableEq

def Direction.capability : Direction → String
  | .inward => "AIn"
  | .outward => "AOut"

def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def ambient (name contents : Pattern) : Pattern := .apply "AAmb" [name,contents]

def asAmbient (w : AmbientWorld) :=
  ambient (w.boundary.headD (.apply "AZero" [])) (toProcess w)

/-- A chosen capability and its unchanged companions. Descendants
stay in the moving world; the continuation takes the capability's place
up to the equations of the body bag. -/
structure Crossing where
  moverName : Pattern
  receiverName : Pattern
  beforeCap : List Pattern
  continuation : Pattern
  afterCap : List Pattern
  moverWorlds : List AmbientWorld
  receiverAtoms : List Pattern
  receiverWorlds : List AmbientWorld

def Crossing.cap (p : Crossing) (d : Direction) : Pattern :=
  .apply d.capability [p.receiverName,p.continuation]

def Crossing.mover (p : Crossing) (d : Direction) : AmbientWorld :=
  .mk [p.moverName] (p.beforeCap ++ p.cap d :: p.afterCap) p.moverWorlds

def Crossing.carried (p : Crossing) : AmbientWorld :=
  .mk [p.moverName] (p.continuation :: (p.beforeCap ++ p.afterCap)) p.moverWorlds

def Crossing.receiver (p : Crossing) : AmbientWorld :=
  .mk [p.receiverName] p.receiverAtoms p.receiverWorlds

def Crossing.receiving (p : Crossing) (w : AmbientWorld) : AmbientWorld :=
  .mk [p.receiverName] p.receiverAtoms (w :: p.receiverWorlds)

/-- The two selected worlds are at the front of the world list in
this representative. Arbitrary atoms and other worlds are retained. -/
structure Scene where
  boundary : List Pattern
  atoms : List Pattern
  others : List AmbientWorld

def Scene.before (s : Scene) (p : Crossing) : Direction → AmbientWorld
  | .inward => .mk s.boundary s.atoms (p.mover .inward :: p.receiver :: s.others)
  | .outward => .mk s.boundary s.atoms (p.receiving (p.mover .outward) :: s.others)

def Scene.after (s : Scene) (p : Crossing) : Direction → AmbientWorld
  | .inward => .mk s.boundary s.atoms (p.receiving p.carried :: s.others)
  | .outward => .mk s.boundary s.atoms (p.carried :: p.receiver :: s.others)

/-- The cited source step, not a second ambient transition relation.
It can be used beneath any number of containing worlds. -/
theorem source_step (names : Finset String) (issued : Set String) (s : Scene) (p : Crossing)
    (d : Direction) (ctx : Context Pattern) :
    Fires (AmbientRule names) issued (ctx.fill (s.before p d)) (ctx.fill (s.after p d)) [] := by
  apply Mettapedia.GSLT.Compilation.Hosting.Nested.Fires.within _ ctx
  have mover : Nested.World.Equiv (p.mover d)
      (.mk [p.moverName] (p.cap d :: (p.beforeCap ++ p.afterCap)) p.moverWorlds) := by
    exact .mk (.refl _) List.perm_middle (.refl _) (List.forall₂_same.mpr fun w _ => Nested.World.Equiv.refl w)
  cases d
  · apply Fires.here
    refine Fire.mk (rule := {
        takeWorlds := [.mk [p.moverName] (p.cap .inward :: (p.beforeCap ++ p.afterCap)) p.moverWorlds,p.receiver]
        makeWorlds := [p.receiving p.carried]}) (boundaryRest := s.boundary) (atomsRest := s.atoms)
        (taken := [p.mover .inward,p.receiver]) (worldsRest := s.others) ?_ .nil
        (by simp) (.refl _) (.refl _) (.refl _) (.cons mover (.cons (Nested.World.Equiv.refl _) .nil))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,_,_,_,_,_,rfl,rfl⟩)))))
  · apply Fires.here
    refine Fire.mk (rule := {
        takeWorlds := [p.receiving (.mk [p.moverName] (p.cap .outward :: (p.beforeCap ++ p.afterCap)) p.moverWorlds)]
        makeWorlds := [p.carried,p.receiver]}) (boundaryRest := s.boundary) (atomsRest := s.atoms)
        (taken := [p.receiving (p.mover .outward)]) (worldsRest := s.others) ?_ .nil
        (by simp) (.refl _) (.refl _) (.refl _) (.cons ?_ .nil)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,_,_,_,_,_,rfl,rfl⟩)))))
    · exact .mk (.refl _) (.refl _) (.refl _)
        (.cons mover (List.forall₂_same.mpr fun w _ => Nested.World.Equiv.refl w))

/-- Read one named ambient with a bag body. The selector never interprets
a name found inside some other constructor as a boundary. -/
def parts : Pattern → Option (Pattern × List Pattern)
  | .apply "AAmb" [name,.collection .hashBag xs none] => some (name,xs)
  | _ => none

theorem parts_exact (p n : Pattern) (body : List Pattern) :
    parts p = some (n,body) ↔ p = ambient n (bag body) := by
  constructor
  · intro h
    unfold parts at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    · cases h
  · rintro rfl; rfl

def capabilityParts : Pattern → Option (String × Pattern × Pattern)
  | .apply op [wanted,continuation] =>
    if op ∈ ["AIn","AOut","AOpen"] then some (op,wanted,continuation) else none
  | _ => none

theorem capabilityParts_exact (p : Pattern) (op : String) (n k : Pattern) :
    capabilityParts p = some (op,n,k) ↔ op ∈ ["AIn","AOut","AOpen"] ∧ p = .apply op [n,k] := by
  constructor
  · intro h
    unfold capabilityParts at h
    split at h
    · split at h
      · cases h
        exact ⟨‹_›,rfl⟩
      · cases h
    · cases h
  · rintro ⟨tag,rfl⟩
    simp [capabilityParts,tag]

/-- The old capability is inspected in the actual body, not supplied by
the caller as a replacement. Distinct indices distinguish equal copies. -/
def advance (d : Direction) (target : Pattern) (at_ : Nat) (w : Pattern) : Option Pattern :=
  (parts w).bind fun (name,xs) =>
    (xs[at_]?.bind capabilityParts).bind fun (cap,wanted,cont) =>
    if cap = d.capability ∧ wanted = target then
      some (ambient name (bag (cont :: xs.eraseIdx at_)))
    else none

private theorem split_read (pre post : List Pattern) (x : Pattern) :
    (pre++x::post)[pre.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem split_erase (pre post : List Pattern) (x : Pattern) :
    (pre++x::post).eraseIdx pre.length = pre++post := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]
  simp

private theorem split_replace (pre post : List Pattern) (old new_ : Pattern) :
    replaceMember (bag (pre++old::post)) (.slot pre.length) new_ =
      some (bag (pre++new_::post)) := by
  simp [bag,replaceMember,List.set_append_right]

theorem consume_capability (p : Crossing) (d : Direction) :
    advance d p.receiverName p.beforeCap.length (asAmbient (p.mover d)) =
      some (asAmbient p.carried) := by
  cases d <;> simp [advance,parts,capabilityParts,asAmbient,Crossing.mover,Crossing.cap,Crossing.carried,Direction.capability,
    toProcess,ambient,bag,List.append_assoc,split_read,split_erase]

def matchingReceiver (name : Pattern) (parent : Pattern) (i : Nat) : Bool :=
  ((memberAt parent (.slot i)).bind parts).any (fun b => decide (b.1 = name))

def arrivals (p : Crossing) (grant : Pattern → Pattern → Pattern → Pattern → Bool) (i j : Nat)
    (parent : Pattern) : List Entry :=
  if matchingReceiver p.receiverName parent j then
    (enter (advance .inward p.receiverName p.beforeCap.length) grant (.member (asAmbient (p.mover .inward)))
      .member (.slot j) [1] parent).filter (fun e => decide (e.move.origin = .slot i))
  else []

def departures (p : Crossing) (grant : Pattern → Pattern → Pattern → Pattern → Bool) (i j : Nat)
    (parent : Pattern) : List Departure :=
  if matchingReceiver p.receiverName parent i then
    (exit (advance .outward p.receiverName p.beforeCap.length) grant (.member (asAmbient (p.mover .outward)))
      .member (.slot i) [1] parent).filter (fun e => decide (e.pick.origin = .slot j))
  else []

def others (s : Scene) := toProcess.ambientsOf s.others

def entered (s : Scene) (p : Crossing) : Entry :=
  let m := asAmbient p.carried
  let delivered := bag (m :: (p.receiverAtoms ++ toProcess.ambientsOf p.receiverWorlds))
  { move := ⟨.slot s.atoms.length,asAmbient (p.mover .inward),m,
      bag (s.atoms ++ asAmbient p.receiver :: others s),delivered⟩
    receiver := asAmbient p.receiver
    oldDestination := toProcess p.receiver
    next := bag (s.atoms ++ ambient p.receiverName delivered :: others s) }

def departed (s : Scene) (p : Crossing) : Departure :=
  let old := p.receiving (p.mover .outward)
  let m := asAmbient p.carried
  let parent := s.atoms ++ asAmbient p.receiver :: others s
  { pick := ⟨.slot p.receiverAtoms.length,asAmbient (p.mover .outward),toProcess p.receiver⟩
    carried := m
    container := asAmbient old
    source := toProcess old
    residue := bag parent
    next := bag (m :: parent) }

private theorem in_receiver (s : Scene) (p : Crossing) :
    memberAt (toProcess (s.before p .inward)) (.slot (s.atoms.length+1)) =
      some (asAmbient p.receiver) := by
  change (s.atoms ++ asAmbient (p.mover .inward) :: asAmbient p.receiver :: others s)[s.atoms.length+1]? = _
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem out_receiver (s : Scene) (p : Crossing) :
    memberAt (toProcess (s.before p .outward)) (.slot s.atoms.length) =
      some (asAmbient (p.receiving (p.mover .outward))) := by
  exact split_read s.atoms (others s) (asAmbient (p.receiving (p.mover .outward)))

private theorem in_receiver_active (s : Scene) (p : Crossing) :
    matchingReceiver p.receiverName (toProcess (s.before p .inward)) (s.atoms.length+1) = true := by
  simp [matchingReceiver,in_receiver,parts,asAmbient,Crossing.receiver,ambient,toProcess]

private theorem out_receiver_active (s : Scene) (p : Crossing) :
    matchingReceiver p.receiverName (toProcess (s.before p .outward)) s.atoms.length = true := by
  simp [matchingReceiver,out_receiver,parts,asAmbient,Crossing.receiving,ambient,toProcess]

theorem realizes_entry (s : Scene) (p : Crossing)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (allowed : grant (toProcess (s.before p .inward)) (toProcess p.receiver)
      (asAmbient (p.mover .inward)) (asAmbient p.carried) = true) :
    entered s p ∈ arrivals p grant s.atoms.length (s.atoms.length+1) (toProcess (s.before p .inward)) := by
  simp only [arrivals,in_receiver_active,ite_true,List.mem_filter,decide_eq_true_eq]
  refine ⟨(enter_exact ..).mpr ⟨in_receiver s p,rfl,(CollectionMovement.moves_exact ..).mpr
      ⟨CollectionMovement.take_bag_at s.atoms (asAmbient p.receiver :: others s) _ _ rfl,
        consume_capability p .inward,allowed,rfl⟩,?_,_,rfl,?_⟩,rfl⟩
  · simp [entered]
  · change replaceMember (bag (s.atoms ++ asAmbient p.receiver :: others s))
      (afterTake (.slot s.atoms.length) (.slot (s.atoms.length+1)))
      (ambient p.receiverName (entered s p).move.destination) = some (entered s p).next
    rw [show afterTake (.slot s.atoms.length) (.slot (s.atoms.length+1)) = .slot s.atoms.length by simp [afterTake]]
    exact split_replace s.atoms (others s) (asAmbient p.receiver) (ambient p.receiverName (entered s p).move.destination)

theorem realizes_departure (s : Scene) (p : Crossing)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (allowed : grant (toProcess (p.receiving (p.mover .outward))) (toProcess (s.before p .outward))
      (asAmbient (p.mover .outward)) (asAmbient p.carried) = true) :
    departed s p ∈ departures p grant s.atoms.length p.receiverAtoms.length (toProcess (s.before p .outward)) := by
  simp only [departures,out_receiver_active,ite_true,List.mem_filter,decide_eq_true_eq]
  exact ⟨(exit_exact ..).mpr ⟨out_receiver s p,rfl,
    CollectionMovement.take_bag_at p.receiverAtoms (toProcess.ambientsOf p.receiverWorlds) _ _ rfl,
    consume_capability p .outward,allowed,
    ⟨asAmbient p.receiver,rfl,split_replace s.atoms (others s) _ _⟩,rfl⟩,rfl⟩

/-- In the selected presentation an accepted inward proposal has
exactly the chosen residue, even if a different slot has equal value. -/
theorem arrival_exact (s : Scene) (p : Crossing)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (e : Entry) :
    e ∈ arrivals p grant s.atoms.length (s.atoms.length+1) (toProcess (s.before p .inward)) ↔
      e = entered s p ∧ grant (toProcess (s.before p .inward)) (toProcess p.receiver)
        (asAmbient (p.mover .inward)) (asAmbient p.carried) = true := by
  constructor
  · intro picked
    rcases e with ⟨⟨slot,orig,sent,rest,delivery⟩,box,old,next⟩
    simp only [arrivals,in_receiver_active,ite_true,List.mem_filter,decide_eq_true_eq] at picked
    obtain ⟨receiver,dest,move,_,rebuild,updated,published⟩ := (enter_exact ..).mp picked.1
    have same := Option.some.inj (receiver.symm.trans (in_receiver s p))
    dsimp only at same
    subst box
    have oldDst : old = toProcess p.receiver := Option.some.inj dest.symm
    subst old
    obtain ⟨take_,carry,permit,place_⟩ := (CollectionMovement.moves_exact ..).mp move
    obtain ⟨slotEq,origEq,restEq⟩ := CollectionMovement.Pick.mk.inj
      (CollectionMovement.take_bag_slot s.atoms (asAmbient p.receiver :: others s) _ _ take_ picked.2)
    change slot = .slot s.atoms.length at slotEq
    change orig = asAmbient (p.mover .inward) at origEq
    change rest = bag (s.atoms ++ asAmbient p.receiver :: others s) at restEq
    subst slot; subst orig; subst rest
    have sentEq := Option.some.inj (carry.symm.trans (consume_capability p .inward))
    dsimp only at sentEq
    subst sent
    have deliveryEq : delivery = (entered s p).move.destination := Option.some.inj place_.symm
    subst delivery
    have rebuilt : rebuild = ambient p.receiverName (entered s p).move.destination :=
      Option.some.inj updated.symm
    subst rebuild
    have install := split_replace s.atoms (others s) (asAmbient p.receiver)
      (ambient p.receiverName (entered s p).move.destination)
    have published' : replaceMember (bag (s.atoms ++ asAmbient p.receiver :: others s))
        (.slot s.atoms.length) (ambient p.receiverName (entered s p).move.destination) = some next := by
      simpa [afterTake] using published
    have eq : next = (entered s p).next := Option.some.inj (published'.symm.trans install)
    subst next
    exact ⟨rfl,permit⟩
  · rintro ⟨rfl,allowed⟩
    exact realizes_entry s p grant allowed

theorem departure_exact (s : Scene) (p : Crossing)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (e : Departure) :
    e ∈ departures p grant s.atoms.length p.receiverAtoms.length (toProcess (s.before p .outward)) ↔
      e = departed s p ∧ grant (toProcess (p.receiving (p.mover .outward))) (toProcess (s.before p .outward))
        (asAmbient (p.mover .outward)) (asAmbient p.carried) = true := by
  constructor
  · intro picked
    rcases e with ⟨⟨slot,orig,rest⟩,sent,box,old,residue,next⟩
    simp only [departures,out_receiver_active,ite_true,List.mem_filter,decide_eq_true_eq] at picked
    obtain ⟨receiver,source,take_,carry,permit,rebuilt,placed⟩ := (exit_exact ..).mp picked.1
    have same := Option.some.inj (receiver.symm.trans (out_receiver s p))
    dsimp only at same
    subst box
    have oldSrc : old = toProcess (p.receiving (p.mover .outward)) := Option.some.inj source.symm
    subst old
    obtain ⟨slotEq,origEq,restEq⟩ := CollectionMovement.Pick.mk.inj
      (CollectionMovement.take_bag_slot p.receiverAtoms (toProcess.ambientsOf p.receiverWorlds)
        _ _ take_ picked.2)
    subst slot; subst orig; subst rest
    have sentEq := Option.some.inj (carry.symm.trans (consume_capability p .outward))
    dsimp only at sentEq
    subst sent
    obtain ⟨z,inside,installed⟩ := rebuilt
    have sameBox : z = asAmbient p.receiver := Option.some.inj inside.symm
    subst z
    have install := split_replace s.atoms (others s) (asAmbient (p.receiving (p.mover .outward))) (asAmbient p.receiver)
    have sameResidue := Option.some.inj (installed.symm.trans install)
    dsimp only at sameResidue
    subst residue
    have sameNext : next = (departed s p).next := Option.some.inj placed.symm
    subst next
    exact ⟨rfl,permit⟩
  · rintro ⟨rfl,allowed⟩
    exact realizes_departure s p grant allowed

private theorem bag_perm {a b : List Pattern} (perm : a.Perm b) : Same (bag a) (bag b) := by
  unfold Same bag
  rw [canon_collection,canon_collection,arrange_perm (by rfl) (perm.map canon)]

theorem entry_readback (s : Scene) (p : Crossing) :
    Same (entered s p).next (toProcess (s.after p .inward)) := by
  apply same_collection_congr
  have body : Same (entered s p).move.destination (toProcess (p.receiving p.carried)) :=
    bag_perm List.perm_middle.symm
  have target : Same (ambient p.receiverName (entered s p).move.destination)
      (asAmbient (p.receiving p.carried)) := same_apply_congr _ (.cons (same_refl _) (.cons body .nil))
  exact List.rel_append (R := Same) (forall₂_same_of_map rfl) (.cons target (forall₂_same_of_map rfl))

theorem departure_readback (s : Scene) (p : Crossing) :
    Same (departed s p).next (toProcess (s.after p .outward)) :=
  bag_perm List.perm_middle.symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility

end
