module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveScopedContainedMovement

/-!
# A shared open atom moves into a receiver and back

The receiver's parameter can have the same type as the parcel's
outside parameter. Copying an index without transport would then pass
type checking and still change what the moved atom denotes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open RuleDomains.Interchange (state)
open ScopedCollectionMovement (Port transferAt)
open ContextualMemberTransfer (Transport carry)
open ContainedCollectionMovement (Entry Departure)

protected def A : TypeExpr := .base "A"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (A)
protected def B : TypeExpr := .base "B"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (B)
protected def world : TypeExpr := .base "World"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (world)
protected def bagTy : TypeExpr := .collection .hashBag world
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (bagTy)
protected def seqTy : TypeExpr := .collection .vec world
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (seqTy)
protected def hostTy : TypeExpr := .arrow A bagTy
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (hostTy)

protected def receiverRule (dom : TypeExpr) : GrammarRule :=
  {label := "receiver", category := "World", params := [.simple "body" (.arrow dom seqTy)],
    syntaxPattern := []}
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (receiverRule)

protected def parcelRule : GrammarRule :=
  {label := "parcel", category := "World", params := [.simple "payload" (.arrow B A)], syntaxPattern := []}
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (parcelRule)

protected def lang (dom : TypeExpr) : LanguageDef.Source :=
  { LanguageDef.Source.empty "first-class receiver" with terms := [receiverRule dom, parcelRule] }
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (lang)

protected def free : FreeTypeContext := .empty
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (free)
protected def permissions : OperationalPermissions := .all
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (permissions)
protected def cargo : Pattern := .apply "parcel" [.lambda none (.bvar 1)]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (cargo)
protected def delivered : Pattern := .apply "parcel" [.lambda none (.bvar 2)]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (delivered)
protected def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (bag)
protected def vector (xs : List Pattern) : Pattern := .collection .vec xs none
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (vector)
protected def receiver (contents : Pattern) : Pattern := .apply "receiver" [.lambda none contents]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (receiver)
protected def vacant := receiver (vector [])
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (vacant)
protected def filled := receiver (vector [delivered])
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (filled)
protected def parent := bag [cargo,vacant,cargo,vacant]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (parent)
protected def moved := bag [filled,cargo,vacant]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (moved)
protected def wrap (p : Pattern) : Pattern := .lambda none p
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (wrap)
protected def parentAt (p : Pattern) := (SiteData.here [A] bagTy p).wrapLambda none A
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (parentAt)
protected def interior (dom : TypeExpr) (xs : List Pattern) :=
  ((SiteData.here [dom,A] seqTy (vector xs)).wrapLambda none dom).wrapApplication
    0 "receiver" [.lambda none (vector xs)] 0

protected def seed : Nested (lang A) free permissions (parentAt parent) :=
  ⟨.slot 1,vacant,world,rfl,Controls.interior A [],(generate_spec ..).mp (by decide_cbv)⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (seed)

protected def destination : Nested (lang A) free permissions (parentAt moved) :=
  ⟨.slot 0,filled,world,rfl,Controls.interior A [delivered],(generate_spec ..).mp (by decide_cbv)⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (destination)

protected def differentBinder : Nested (lang B) free permissions (parentAt parent) :=
  ⟨.slot 1,vacant,world,rfl,Controls.interior B [],(generate_spec ..).mp (by decide_cbv)⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (differentBinder)

protected def inward : Transport := ⟨[A],[.bvar 0],[.bvar 1]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (inward)
protected def outward : Transport := ⟨[A],[.bvar 1],[.bvar 0]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (outward)
protected def nearest : Transport := ⟨[A],[.bvar 0],[.bvar 0]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (nearest)
protected def missing : Transport := ⟨[],[],[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (missing)
protected def permit (_ _ _ _ : Pattern) : Bool := true
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (permit)

protected def first : Entry :=
  ⟨⟨.slot 0,cargo,delivered,bag [vacant,cargo,vacant],vector [delivered]⟩,vacant,vector [],moved⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (first)

protected def other : Entry :=
  ⟨⟨.slot 2,cargo,delivered,bag [cargo,vacant,vacant],vector [delivered]⟩,vacant,vector [],
    bag [cargo,filled,vacant]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (other)

protected def back : Departure :=
  ⟨⟨.slot 0,delivered,vector []⟩,cargo,filled,vector [delivered],bag [vacant,cargo,vacant],parent⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (back)

theorem selecting_one_occurrence_preserves_the_other :
    arrivals seed inward permit (.member cargo) (.gap 0) = [first,other] := by
  decide_cbv

theorem a_missing_dependency_or_wrong_sort_refuses :
    arrivals seed missing permit (.member cargo) (.gap 0) = [] ∧
    arrivals differentBinder nearest permit (.member cargo) (.gap 0) = [] ∧
    carry nearest 1 2 cargo = some cargo := by
  decide_cbv

/-- In the same-sort case the nearest binder is a legal explicit
argument, but not the outer parameter requested by `inward`. Scope
and typing alone cannot make copying a correct implementation. -/
theorem same_sort_does_not_make_outer_and_inner_equal :
    HasType (lang A) free [A,A] cargo world ∧
    HasType (lang A) free [A,A] delivered world ∧
    carry nearest 1 2 cargo = some cargo ∧ carry inward 1 2 cargo = some delivered ∧ cargo ≠ delivered :=
  ⟨checkHasType_sound (by decide_cbv),checkHasType_sound (by decide_cbv),
    by decide_cbv,by decide_cbv,by decide_cbv⟩

theorem departing_through_the_original_scope_restores_the_parent :
    departures destination outward permit (.field 0) .member = [back] ∧
    back.next = parent ∧
    departures destination missing permit (.field 0) .member = [] := by
  decide_cbv

protected def store (p : Pattern) : Store Nat :=
  ⟨{0},fun i => if i = 0 then wire (wrap p) else wire (.apply "inactive" [])⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (store)

private def outer (p : Pattern)
    (licensed : Licensed (lang A) free permissions [] hostTy (wrap p) (parentAt p)) :
    Port (lang A) free permissions (Controls.store p) :=
  ⟨0,⟨[],hostTy,wrap p⟩,parentAt p,licensed,[1],rfl,Finset.mem_singleton_self _,rfl⟩

private def arrivalPort := outer parent ((generate_spec ..).mp (by decide_cbv))
private def departurePort := outer moved ((generate_spec ..).mp (by decide_cbv))
protected def allow (_ : Write Nat) : Bool := true
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (allow)
protected def afterArrival := [(wire parent,wire parent)]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (afterArrival)

/-- Both witnesses use the same publication relation as ordinary
addressed firings. No private, partially evacuated atom is published. -/
theorem checked_excursion :
    HasType (lang A) free [] (wrap moved) hostTy ∧
    Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
      (ContainedCollectionMovement.localRule (transferAt inward (parentAt parent) seed.point)
        permit (.member cargo) (.gap 0) seed.key seed.point.address))) ground
      (state () [] (Controls.store parent)) (state () afterArrival (Controls.store moved)) allow ∧
    HasType (lang A) free [] (wrap parent) hostTy ∧
    Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
      (ContainedCollectionMovement.exitRule (transferAt outward destination.point (parentAt moved))
        permit (.field 0) .member destination.key destination.point.address))) ground
      (state () afterArrival (Controls.store moved))
      (state () (afterArrival ++ [(wire moved,wire moved)]) (Controls.store parent)) allow := by
  have arrival : first ∈ arrivals seed inward permit (.member cargo) (.gap 0) := by
    rw [selecting_one_occurrence_preserves_the_other]
    exact .head _
  have departure : back ∈ departures destination outward permit (.field 0) .member := by
    rw [departing_through_the_original_scope_restores_the_parent.1]
    exact .head _
  have initial : ground.Models (a := ()) (b := ()) () [] := by intro x h; cases h
  have subsequent : ground.Models (a := ()) (b := ()) () afterArrival := by
    intro x h
    have eq := List.mem_singleton.mp h
    subst x
    rfl
  have f := publish_arrival arrivalPort seed inward permit (.member cargo) (.gap 0) arrival [] initial allow rfl
  have b := publish_departure departurePort destination outward permit (.field 0) .member departure
    afterArrival subsequent allow rfl
  refine ⟨f.1,?_,b.1,?_⟩
  · have eq : Function.update (Controls.store parent).label 0 (wire (wrap moved)) = (Controls.store moved).label := by
      funext i
      -- Only the live root needs to agree, so the store gives both
      -- states a fixed label for unused handles.
      by_cases h : i = 0 <;> simp [h,Controls.store,Function.update]
    unfold state
    rw [← eq]
    exact f.2
  · have eq : Function.update (Controls.store moved).label 0 (wire (wrap parent)) = (Controls.store parent).label := by
      funext i
      by_cases h : i = 0 <;> simp [h,Controls.store,Function.update]
    unfold state
    rw [← eq]
    exact b.2

section Live

open LiveAddressed StrategyReads LiveScopedContainedMovement
open Mettapedia.Machines.ReadOnlyQuery (map)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

protected def shelter : TypeExpr := .base "Shelter"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (shelter)
protected def signTy : TypeExpr := .base "Sign"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (signTy)
protected def shelterRule (name : String) (dom : TypeExpr) : GrammarRule :=
  {label := name, category := "Shelter",
    params := [.simple "room" (.arrow dom bagTy),.simple "sign" signTy], syntaxPattern := []}
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (shelterRule)

protected def signRule (name : String) : GrammarRule :=
  {label := name, category := "Sign", params := [], syntaxPattern := []}
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (signRule)

protected def liveLang : LanguageDef.Source :=
  { LanguageDef.Source.empty "open shelter" with terms :=
    [receiverRule A,parcelRule,{parcelRule with params := [.simple "payload" (.arrow B B)]},
      shelterRule "house" A,shelterRule "room" B,signRule "old-sign",signRule "new-sign"] }
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (liveLang)

protected def sign (name : String) : Pattern := .apply name []
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (sign)
protected def shell (name : String) (p : Pattern) (marker : String) : Pattern :=
  .apply name [wrap p,sign marker]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (shell)

protected def shellAt (decl : Nat) (name : String) (dom : TypeExpr) (marker : String) (p : Pattern) :=
  ((SiteData.here [dom] bagTy p).wrapLambda none dom).wrapApplication decl name [wrap p,sign marker] 0
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (shellAt)

protected def startStore (name : String) (marker : String) : Store Nat :=
  ⟨{0,1,2,3},fun n => if n = 0 then wire (shell name parent marker) else wire (sign "permit")⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (startStore)

protected def reachedPort {s : Store Nat} (decl : Nat) (name : String) (dom : TypeExpr) (marker : String)
    (licensed : Licensed liveLang free permissions [] shelter (shell name parent marker)
      (shellAt decl name dom marker parent))
    (alive : 0 ∈ s.live) (read : s.label 0 = wire (shell name parent marker)) :
    Port liveLang free permissions s :=
  ⟨0,⟨[],shelter,shell name parent marker⟩,shellAt decl name dom marker parent,licensed,
    CollectionWire.port (shell name parent marker) 0 ++ [1],rfl,alive,read⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (reachedPort)

protected def preparedAt : Port liveLang free permissions (startStore "house" "old-sign") :=
  reachedPort 3 "house" A "old-sign" ((generate_spec ..).mp (by decide_cbv)) (by decide_cbv) rfl
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (preparedAt)

protected def receiverSite : Nested liveLang free permissions preparedAt.point :=
  ⟨.slot 1,vacant,world,rfl,Controls.interior A [],(generate_spec ..).mp (by decide_cbv)⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (receiverSite)

protected def step := arrival preparedAt receiverSite inward permit (.member cargo) (.gap 0)
  (e:=first) (by decide_cbv)

protected def allowedBy (o : Nat) : Q Nat Bool :=
  map (·.isSome) (TracedFiringPolicy.full (o,[]))
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (allowedBy)

protected def strategy : TracedFiringPolicy.Strategy Nat Bool where
  config := allowedBy 1
  descend := fun permits _ _ _ => .pure permits
  contracts := fun _ _ _ => allowedBy 2
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (strategy)

protected def writer (_ : Write Nat) : Q Nat Bool := allowedBy 3
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (writer)

protected def start : Checked.World Unit := ⟨[],startStore "house" "old-sign",[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (start)

protected def changeSign : Write Nat :=
  .put (0,CollectionWire.port (shell "house" parent "old-sign") 1) (wire (sign "new-sign"))
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (changeSign)

protected def signed := (stage (fun _ => true) start.storage [changeSign]).getD start.storage
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (signed)
protected def signedWorld : Checked.World Unit := ⟨[],signed,[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (signedWorld)

protected def signedPort : Port liveLang free permissions signed :=
  reachedPort 3 "house" A "new-sign" ((generate_spec ..).mp (by decide_cbv)) (by decide_cbv) (by decide_cbv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (signedPort)

private theorem after_sign_change :
    (Controls.step.fireAt strategy writer () signedWorld signedPort).map
      (fun s => s.storage.read (0,[])) = some (some (wire (shell "house" moved "new-sign"))) := by
  decide +kernel

theorem a_sibling_edit_survives_the_move :
    signed.read (0,[]) = some (wire (shell "house" parent "new-sign")) ∧
    ∃ t, Controls.step.fireAt strategy writer () signedWorld signedPort = some t ∧
      HasType liveLang free [] (shell "house" moved "new-sign") shelter ∧
      t.storage.read (0,[]) = some (wire (shell "house" moved "new-sign")) := by
  refine ⟨by decide_cbv,?_⟩
  cases h : Controls.step.fireAt strategy writer () signedWorld signedPort with
  | none => have hit := after_sign_change; rw [h] at hit; cases hit
  | some t =>
    have hit := after_sign_change
    rw [h] at hit
    exact ⟨t,rfl,(Controls.step.published_at_prefix strategy writer () signedWorld t signedPort h).2.2.1,
      Option.some.inj hit⟩

protected def erasePermit (k : Nat) : Store Nat :=
  (stage (fun _ => true) start.storage [.erase k]).getD start.storage
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (erasePermit)

protected def curtailed (k : Fin 3) : Checked.World Unit := ⟨[],erasePermit (k.1+1),[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (curtailed)

protected def curtailedPort (k : Fin 3) : Port liveLang free permissions (curtailed k).storage :=
  reachedPort 3 "house" A "old-sign" ((generate_spec ..).mp (by decide_cbv))
    (by
      have cases_ : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases cases_ with rfl | rfl | rfl <;> decide_cbv)
    (by
      have cases_ : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases cases_ with rfl | rfl | rfl <;> decide_cbv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (curtailedPort)

theorem stale_descent_readiness_and_writer_cannot_publish :
    (Controls.step.fireAt strategy writer () start preparedAt).isSome ∧
    Controls.step.fits (curtailedPort 0) = true ∧ Controls.step.fits (curtailedPort 1) = true ∧
      Controls.step.fits (curtailedPort 2) = true ∧
    (Controls.step.fireAt strategy writer () (curtailed 0) (curtailedPort 0)).isNone ∧
    (Controls.step.fireAt strategy writer () (curtailed 1) (curtailedPort 1)).isNone ∧
    (Controls.step.fireAt strategy writer () (curtailed 2) (curtailedPort 2)).isNone := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

protected def redeclared : Checked.World Unit :=
  ⟨[],(stage (fun _ => true) start.storage [.put (0,[]) (wire (shell "room" parent "old-sign"))]).getD
    start.storage,[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (redeclared)

protected def redeclaredPort : Port liveLang free permissions redeclared.storage :=
  reachedPort 4 "room" B "old-sign" ((generate_spec ..).mp (by decide_cbv)) (by decide_cbv) (by decide_cbv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls (redeclaredPort)

theorem equal_focus_does_not_certify_the_reached_binders :
    redeclaredPort.address = preparedAt.address ∧
    redeclaredPort.point.focus = preparedAt.point.focus ∧
    (Checked.fire (Controls.step.item strategy writer) () redeclared).isSome ∧
    Controls.step.fits redeclaredPort = false ∧
    (Controls.step.fireAt strategy writer () redeclared redeclaredPort).isNone := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide +kernel

end Live

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement.Controls
