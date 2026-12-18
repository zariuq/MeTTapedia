module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionProofTransport
public import Mettapedia.GSLT.Compilation.Correctness.FamilyVisitControls
meta import Mettapedia.GSLT.Compilation.Correctness.CollectionProofTransport
meta import Mettapedia.GSLT.Compilation.Correctness.FamilyVisitControls
import all Init.Data.Repr
import all Init.Data.String.Basic

/-!
# Replay before identifying two collection constructors

The receiver has a single collection head. It exchanges the positions
of the parent and child rules. Both children of the transported proof
therefore use rule one, and their source positions alone do not tell
whether the second call used the required formation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay.Merge

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar (Entry)
open AuthoredStages.Structural (Table)
open Conversion (Record Observed EqAt)
open ResolvedCollections (Visit)
open Family.Controls (ask proof atom group carrier constant select both script borrowed)

def together : RewriteRule :=
  {both with premises := [.congruence (group "Group") (atom "Chosen"),
    .congruence (group "Group") (atom "Chosen")]}

def receiving : Document :=
  let blocks : List Block :=
    [.types [.plain "Item",.plain "G"],
     .terms [constant "Seed", constant "Chosen", constant "Both", carrier "Group" "G"] ["Group"],
     .rewrites [together,select]]
  Document.mk ⟨[],"OneReading",[⟨"Choices",[],.extend none blocks⟩],some (["Choices"],[])⟩ []

def target : Option Family := do
  let e ← Entry.choose ⟨[],receiving⟩ .nominal
  (Family.read e []).toOption

def merge : Table where
  sorts := [("M","G")]
  constructors := [("More","Group")]
  positions := [1,0]

def earlier := Controls.read.toOption.get (by decide +kernel)
def later := target.get (by decide +kernel)

def query (a : Family) (xs : List a.Use) : Record (plain a) :=
  ⟨atom "Both",proof,atom "Chosen",xs.map Visit.offer,atom "Chosen"⟩

private theorem queried {a : Family} {xs : List a.Use} :
    Observed (plain a) ask (atom "Both") (query a xs) ↔
      a.Issued .empty ask (atom "Both") proof (atom "Chosen") xs := by
  rw [issued_iff]
  constructor
  · rintro ⟨_,_,_,_,tr,h⟩
    exact ⟨tr,a.decoded.mp h⟩
  · rintro ⟨tr,rfl⟩
    have valid := TypedOccurrences.Step.typed (step := ⟨tr⟩)
    exact ⟨valid.1,valid.2,(EqAt (plain a)).iseqv.refl _,(EqAt (plain a)).iseqv.refl _,tr,rfl⟩

theorem refuses {a b : Family} (f : SyntaxMap (plain a) (plain b)) {r x y : a.Use}
    (roles : a.word [r,x,y] = script) (n : ℕ) :
    run f ask (atom "Both") (query a [r,x,x]) n = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun _ hit => ?_
  exact (Controls.refuses .empty roles).2.1 (queried.mp (sound hit).source)

theorem delivers {a b : Family} (f : SyntaxMap (plain a) (plain b)) {r x y : a.Use} {ys : List b.Use}
    (declared : ∀ op ∈ Controls.signature, op ∈ a.signature.terms)
    (roles : a.word [r,x,y] = script) (targetWord : b.word ys = script.map (image f)) :
    let source := query a [r,x,y]
    Image f ask (atom "Both") source (send f source ys) := by
  have matched : Matches f [r,x,y] ys := (matches_iff ..).mpr
    (targetWord.trans (congrArg (List.map (image f)) roles.symm))
  exact ⟨queried.mpr (Controls.executes .empty declared roles),(EqAt (plain b)).iseqv.refl _,
    (EqAt (plain b)).iseqv.refl _,[r,x,y],ys,rfl,matched,rfl⟩

def sending : SyntaxMap (plain earlier) (plain later) :=
  (merge.read earlier.signature later.signature).get (by decide +kernel)

theorem terms : earlier.signature.terms = Controls.signature := by decide +kernel

theorem identified :
    sending.symbols.sort "M" = sending.symbols.sort "G" ∧
    sending.symbols.constructor "More" = sending.symbols.constructor "Group" ∧
    script.map (image sending) = borrowed.map (image sending) ∧
    (script.map (image sending)).map Instruction.ordinal = [0,1,1] :=
  by decide +kernel

theorem wrong_positions :
    ({merge with positions := []}.read earlier.signature later.signature).isNone :=
  by decide +kernel

attribute [local irreducible] earlier later sending

structure Calls where
  root : earlier.Use
  first : earlier.Use
  second : earlier.Use
  parent : later.Use
  child : later.Use
  roles : earlier.word [root,first,second] = script
  merged : later.word [parent,child,child] = script.map (image sending)

/-- Read both scripts independently, before the transport test. -/
def sample : Option Calls := do
  let [⟨_,_,src⟩] := earlier.search .empty ask (atom "Both") 2 | none
  let [r,x,y] ← src.mapM (ResolvedCollections.accept earlier.source.literals earlier.reading) | none
  let [⟨_,_,dst⟩] := later.search .empty ask (atom "Both") 2 | none
  let [p,c,_] ← dst.mapM (ResolvedCollections.accept later.source.literals later.reading) | none
  if left : earlier.word [r,x,y] = script then
    if right : later.word [p,c,c] = script.map (image sending) then
      return ⟨r,x,y,p,c,left,right⟩
    else none
  else none

namespace Calls

variable (d : Calls)

def genuine := query earlier [d.root,d.first,d.second]
def forged := query earlier [d.root,d.first,d.first]
def uses := [d.parent,d.child,d.child]
def receipt := send sending d.genuine d.uses

private theorem forged_word : earlier.word [d.root,d.first,d.first] = borrowed := by
  obtain ⟨parent,rest⟩ := List.cons.inj d.roles
  have first := (List.cons.inj rest).1
  exact congrArg₂ List.cons parent (congrArg₂ List.cons first (congrArg₂ List.cons first rfl))

theorem different : d.genuine.data ≠ d.forged.data := by
  intro eq
  have same : [d.root,d.first,d.second] = [d.root,d.first,d.first] := earlier.decoded.mp eq
  exact (by decide : script ≠ borrowed)
    (d.roles.symm.trans ((congrArg earlier.word same).trans d.forged_word))

/-- The receiving visits match even the forged source list. Removing
the source check would therefore transport it to a valid record. -/
theorem separates :
    Matches sending [d.root,d.first,d.first] d.uses ∧
    send sending d.forged d.uses = d.receipt ∧
    (let j := question sending.symbols ask
     let s := sending.term (atom "Both")
     ∃ k, ∀ n ≥ k, d.receipt ∈ run sending ask (atom "Both") d.genuine n ∧
       d.receipt ∈ Conversion.answers (plain later) j s n ∧
       (Conversion.replay (plain later) j s d.receipt).run n ∧
       Conversion.Executed (plain later) j s d.receipt
         (ResolvedEquations.level later.source.literals later.reading n)) ∧
    (∀ n, run sending ask (atom "Both") d.forged n = []) := by
  have good := delivers sending (fun _ h => terms.symm ▸ h) d.roles d.merged
  refine ⟨(matches_iff ..).mpr ?_,rfl,good.executes,refuses sending d.roles⟩
  exact (d.merged.trans identified.2.2.1).trans
    (congrArg (List.map (image sending)) d.forged_word.symm)

end Calls

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

/-- Visit the same language by two entries of a listing. Each route
must return the record once, including after a pause and resume. -/
def repeated : IndDiagram Stage where
  I := ℕ
  F := (Functor.const ℕ).obj (plain earlier)

def twice : ℕ → List (EffectivePaths.Visit (0 : ℕ))
  | 0 => [⟨0,𝟙 _⟩,⟨0,𝟙 _⟩]
  | _ => []

def check : Bool := Id.run do
  let some d := sample | return false
  let some submitted := Checked.read (plain earlier) ask (atom "Both") d.genuine 2 | return false
  let none := Checked.read (plain earlier) ask (atom "Both") d.forged 2 | return false
  unless Checked.compare [] (Arrow.identity (plain earlier)) submitted submitted do return false
  let cursor := Checked.Enumeration.start (Y := repeated) (j := (0 : ℕ))
    (Arrow.identity (plain earlier)) submitted twice
  let after := ((cursor.resume 1).resume 2).published
  unless after.map (fun x => x.1.2.val) == [0,1] do return false
  let some [out] := inspect merge earlier later ask (atom "Both") d.genuine 2 | return false
  let some [] := inspect merge earlier later ask (atom "Both") d.forged 2 | return false
  let some seen := decode (plain later) out | return false
  let .rule 0 [] [.premiseStep (.rule 1 [] []) left [] [],.premiseStep (.rule 1 [] []) right [] []] :=
    out.proof | return false
  return decide (later.word seen = later.word d.uses ∧ left = atom "Chosen" ∧ right = atom "Chosen"
    ∧ out.before = atom "Both" ∧ out.after = atom "Chosen" ∧ out.target = atom "Chosen")

#guard check

open CollectionSelections.Descent (Alignment)
open CollectionSelections.Descent.Alignment.Examples (two duplicate)

/-- Both calls select the same written rule and return Chosen, using
different formations. A shared receiving slot must reject those two
proofs. Copying one and dropping the other can still succeed. -/
def mixed : Bool := Id.run do
  let some d := sample | return false
  let atCall := fun (name sort : String) (u : earlier.Use) =>
    Checked.read (plain earlier) ⟨.empty,[],.base sort,Controls.item⟩ (group name)
      ⟨group name,.rule 0 [] [],atom "Chosen",[u.offer],atom "Chosen"⟩ 2
  let some x := atCall "Group" "G" d.first | return false
  let some y := atCall "More" "M" d.second | return false
  let a := Arrow.identity (plain earlier)
  let collapse := Alignment.Examples.merge
  let all : ∀ i : Bool, i ∈ [false,true] := by decide
  let some same := (Alignment.emit [] collapse [false,true] all a (two x x) 2).head? | return false
  unless (same.child 0).record == x.record do return false
  unless (Alignment.emit [] collapse [false,true] all a (two x y) 2).isEmpty do return false
  let some copied := (Alignment.emit [] duplicate (List.finRange 2) List.mem_finRange a (two x y) 2).head?
    | return false
  unless copied.position 0 == 1 && copied.position 1 == 0 do return false
  unless (copied.child 0).record == x.record && (copied.child 1).record == x.record do return false
  let noneLeft := collapse.comp Alignment.Examples.erase
  let empty : ∀ i : noneLeft.Use, i ∈ ([] : List noneLeft.Use) := fun i => Fin.elim0 i.val.2
  return (Alignment.emit [] noneLeft [] empty a (two x y) 2).length == 1

#guard mixed

#print axioms identified
#print axioms refuses
#print axioms delivers
#print axioms Calls.different
#print axioms Calls.separates

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay.Merge
