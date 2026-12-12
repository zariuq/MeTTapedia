module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilityPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrencePairs
public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldProcesses

@[expose] public section

/-!
# Open a compartment and release its contents

Opening consumes a selected capability and a selected boundary, but
keeps every occurrence inside the boundary. The two private takes are
from one parent bag. Only the enclosing result is published.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon canon_collection arrange_perm)
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Nested (Fires Fire Context)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (AmbientRule toProcess ambientOf ambientsOf_eq_map toProcess_mk)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open AmbientMobility (AmbientWorld bag ambient parts position embed publishLocal embed_readback)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)

abbrev Grant := Pattern → Pattern → Pattern → Bool

def contents (opener box : Pattern) : Option (Pattern × List Pattern) :=
  match opener with
  | .apply "AOpen" [wanted,continuation] =>
    (parts box).bind fun (name,inside) =>
      if wanted = name then some (continuation,inside) else none
  | _ => none

def keep (rest : List Pattern) (payload : Pattern × List Pattern) :=
  bag (payload.1 :: (payload.2 ++ rest))

/-- Eligibility does not build the enclosing replacement. Both
operands and the grant are read in the entry bag. -/
def admitPair (allow : Grant) (xs : List Pattern) (i j : Nat) : Option (Pattern × List Pattern) :=
  if i = j then none else
    xs[i]?.bind fun op => xs[j]?.bind fun box =>
      (contents op box).filter fun _ => allow (bag xs) op box

/-- Slot numbers specify occurrences in the actual parent, not
keys for all copies with equal values. After the first take the second
slot is translated by the existing collection-position law. -/
def release (allow : Grant) (i j : Nat) : Pattern → Option Pattern
  | .collection .hashBag xs none =>
    (admitPair allow xs i j).map (keep (BagOccurrencePairs.rest xs i j))
  | _ => none

def rule (allow : Grant) (i j : Nat) (parent : Pattern) : List Pattern :=
  (release allow i j parent).toList

structure Opening where
  name : Pattern
  continuation : Pattern
  boundary : List Pattern
  beforeCap : List Pattern
  afterCap : List Pattern
  beforeWorld : List AmbientWorld
  afterWorld : List AmbientWorld
  contents : List Pattern
  children : List AmbientWorld

def Opening.cap (p : Opening) : Pattern := .apply "AOpen" [p.name,p.continuation]
def Opening.box (p : Opening) : AmbientWorld := .mk [p.name] p.contents p.children

def Opening.before (p : Opening) : AmbientWorld :=
  .mk p.boundary (p.beforeCap ++ p.cap :: p.afterCap) (p.beforeWorld ++ p.box :: p.afterWorld)

def Opening.after (p : Opening) : AmbientWorld :=
  .mk p.boundary (p.continuation :: (p.contents ++ (p.beforeCap ++ p.afterCap)))
    (p.children ++ (p.beforeWorld ++ p.afterWorld))

def Opening.openerSlot (p : Opening) : Nat := p.beforeCap.length
def Opening.boxSlot (p : Opening) : Nat := p.beforeCap.length + 1 + p.afterCap.length + p.beforeWorld.length

def openedAtoms (p : Opening) := p.contents ++ p.children.map ambientOf
def peerAtoms (p : Opening) := p.beforeCap ++
  (p.afterCap ++ p.beforeWorld.map ambientOf)

def Opening.result (p : Opening) : Pattern :=
  bag (p.continuation :: (openedAtoms p ++ (peerAtoms p ++ p.afterWorld.map ambientOf)))

def Opening.allowed (p : Opening) (allow : Grant) : Bool :=
  allow (toProcess p.before) p.cap (ambientOf p.box)

theorem source_step (names : Finset String) (issued : Set String) (p : Opening) (ctx : Context Pattern) :
    Fires (AmbientRule names) issued (ctx.fill p.before) (ctx.fill p.after) [] := by
  apply Mettapedia.GSLT.Compilation.Hosting.Nested.Fires.within _ ctx
  apply Fires.here
  let r : Nested.Rule Pattern := {take := [p.cap], takeWorlds := [p.box],
                                  make := p.continuation :: p.contents, makeWorlds := p.children}
  have admitted : AmbientRule names r [] := .inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,rfl⟩))))
  have atoms : (p.beforeCap ++ p.cap :: p.afterCap).Perm (p.cap :: (p.beforeCap ++ p.afterCap)) :=
    List.perm_middle
  have worlds : (p.beforeWorld ++ p.box :: p.afterWorld).Perm (p.box :: (p.beforeWorld ++ p.afterWorld)) :=
    List.perm_middle
  have step := Fire.mk (rule := r) (issued := issued) (boundaryRest := p.boundary)
    (atomsRest := p.beforeCap ++ p.afterCap) (taken := [p.box]) (worldsRest := p.beforeWorld ++ p.afterWorld)
    admitted .nil (by simp) (.refl _) atoms worlds (.cons (Nested.World.Equiv.refl _) .nil)
  simpa only [r,Opening.before,Opening.after,List.nil_append,List.append_nil,List.cons_append] using step

private theorem split_read (l r : List Pattern) (a : Pattern) :
    (l++a::r)[l.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem split_erase (l r : List Pattern) (a : Pattern) :
    (l++a::r).eraseIdx l.length = l++r := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]
  simp

private theorem parent_shape (p : Opening) :
    toProcess p.before =
      bag (p.beforeCap ++ p.cap :: ((p.afterCap ++ p.beforeWorld.map ambientOf) ++
        ambientOf p.box :: p.afterWorld.map ambientOf)) := by
  simp [Opening.before,toProcess_mk,bag,List.append_assoc]

/-- This check is exact at the selected pair, with arbitrary atoms
and worlds on either side of the taken occurrences. -/
theorem release_exact (p : Opening) (allow : Grant) :
    release allow p.openerSlot p.boxSlot (toProcess p.before) =
      if p.allowed allow then some p.result else none := by
  have different : p.openerSlot ≠ p.boxSlot := by simp [Opening.openerSlot,Opening.boxSlot]; omega
  have shifted : BagOccurrencePairs.remainingSlot p.openerSlot p.boxSlot = (peerAtoms p).length := by
    have order : ¬p.boxSlot < p.openerSlot := by unfold Opening.boxSlot Opening.openerSlot; omega
    simp only [BagOccurrencePairs.remainingSlot,ite_eq_right order]
    simp only [Opening.boxSlot,
      peerAtoms,List.length_append,List.length_map]
    omega
  have oldBox : parts (ambientOf p.box) = some (p.name,openedAtoms p) := by
    simp [Opening.box,openedAtoms,parts,toProcess,ambientsOf_eq_map]
  have residual : p.beforeCap ++ ((p.afterCap ++ p.beforeWorld.map ambientOf) ++
      ambientOf p.box :: p.afterWorld.map ambientOf) = peerAtoms p ++ ambientOf p.box :: p.afterWorld.map ambientOf := by
    simp [peerAtoms,List.append_assoc]
  have opener : (p.beforeCap ++ p.cap :: ((p.afterCap ++ p.beforeWorld.map ambientOf) ++
      ambientOf p.box :: p.afterWorld.map ambientOf))[p.openerSlot]? = some p.cap := split_read ..
  have box : (p.beforeCap ++ p.cap :: ((p.afterCap ++ p.beforeWorld.map ambientOf) ++
      ambientOf p.box :: p.afterWorld.map ambientOf))[p.boxSlot]? = some (ambientOf p.box) := by
    let pre := p.beforeCap ++ p.cap :: (p.afterCap ++ p.beforeWorld.map ambientOf)
    have length : p.boxSlot = pre.length := by
      simp only [Opening.boxSlot,pre,List.length_append,List.length_cons,List.length_map]
      omega
    rw [length]
    simpa [pre,List.append_assoc] using split_read pre (p.afterWorld.map ambientOf) (ambientOf p.box)
  have erased : (p.beforeCap ++ p.cap :: ((p.afterCap ++ p.beforeWorld.map ambientOf) ++
      ambientOf p.box :: p.afterWorld.map ambientOf)).eraseIdx p.openerSlot =
        peerAtoms p ++ ambientOf p.box :: p.afterWorld.map ambientOf := (split_erase ..).trans residual
  rw [parent_shape p]
  simp only [bag,release,admitPair,ite_eq_right different]
  rw [opener,box]
  simp only [Opening.cap,Option.bind_some,contents,oldBox,ite_true,Option.filter_some]
  unfold Opening.cap at erased
  simp only [keep,BagOccurrencePairs.rest,shifted,erased,split_erase,Opening.allowed,parent_shape,Opening.result,
    bag,Opening.cap,Option.map_ite]

theorem results_exact (p : Opening) (allow : Grant) (u : Pattern) :
    u ∈ rule allow p.openerSlot p.boxSlot (toProcess p.before) ↔
      u = p.result ∧ p.allowed allow = true := by
  unfold rule
  rw [release_exact]
  cases p.allowed allow <;> simp

theorem local_readback (p : Opening) : Same p.result (toProcess p.after) := by
  have perm :
      (openedAtoms p ++ (peerAtoms p ++ p.afterWorld.map ambientOf)).Perm
        (p.contents ++ ((p.beforeCap ++ p.afterCap) ++
          (p.children ++ (p.beforeWorld ++ p.afterWorld)).map ambientOf)) := by
    simp only [openedAtoms,peerAtoms,List.map_append,List.append_assoc]
    apply List.Perm.append_left
    simpa only [List.append_assoc] using
      (List.Perm.append_right (p.beforeWorld.map ambientOf ++ p.afterWorld.map ambientOf)
        (List.perm_append_comm (l₁ := p.children.map ambientOf) (l₂ := p.beforeCap ++ p.afterCap)))
  unfold Same Opening.result
  rw [Opening.after,toProcess_mk]
  change canon (.collection .hashBag _ none) = canon (.collection .hashBag _ none)
  rw [canon_collection,canon_collection,arrange_perm (by rfl) ((perm.cons _).map canon)]
  simp only [List.append_assoc,List.cons_append]

theorem readback (p : Opening) (ctx : Context Pattern) :
    Same (embed ctx p.before p.result) (toProcess (ctx.fill p.after)) :=
  embed_readback ctx (w := p.before) (v := p.after) rfl (local_readback p)

/-- The selected opening has one ordinary addressed publication,
not two takes followed by a later forwarding step. -/
theorem publish {O : Type} [DecidableEq O] (p : Opening) (ctx : Context Pattern) (allow : Grant)
    (yes : p.allowed allow = true) (storage : Store O) (root : O) (live : root ∈ storage.live)
    (host : storage.label root = wire (toProcess (ctx.fill p.before))) (k : EquationStore Tree)
    (valid : ground.Models (a := ()) (b := ()) () k) (can : Write O → Bool) :
    ∃ path, CollectionWire.resolve (toProcess (ctx.fill p.before)) (position ctx) = some path ∧
      (can (.put (root,path) (wire p.result)) = true →
        RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
          (rule allow p.openerSlot p.boxSlot))) ground ⟨(),k,storage.live,storage.label⟩
          ⟨(),k++[(wire (toProcess p.before),wire (toProcess p.before))],storage.live,
            Function.update storage.label root (wire (embed ctx p.before p.result))⟩ can) :=
  publishLocal ctx p.before (rule allow p.openerSlot p.boxSlot) _ ((results_exact ..).mpr ⟨rfl,yes⟩)
    storage root live host k valid can

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening

end
