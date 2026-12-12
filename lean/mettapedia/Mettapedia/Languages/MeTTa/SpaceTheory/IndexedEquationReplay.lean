module

public import Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaFirstArgumentPostings

/-! # Indexed admission at the addressed equation ports
No body is evaluated to check a candidate. The existing HE comparison
retains a single correspondence for the entire word. PeTTa requires
recorded passivity *before* admitting the control for publication. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.IndexedEquationReplay

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RuleDomains.ClosedValues (ground)

section
open Mettapedia.Languages.MeTTa.HE
open HEAddressedEquationBranch (Call)
open HEEquationWordAlignment
open HEAlignedEquationPublication (retain publicNames)
variable {O : Type} [DecidableEq O] {n : Nat}

/-- The table is reusable on its captured space; allocating the fresh-name
batch still uses the caller's current live names, bindings and seed. -/
def compareWith (t : IndexedEquationFrontier.Prepared n) (c : Call)
    (extra : List String) (old : History) (seed depth : Nat) (id : Nat → O) (dst : Address O)
    (claim : List (Item O)) :=
  let names := EquationBatchAllocation.protectedNames (retain c extra) (c.expected::c.live)
    c.original.erase c.activation.bindings
  let a := EquationBatchAllocation.allocate t.snapshot names seed
  (IndexedEquationFrontier.scanWith t (fun _ => a.name) c.original.erase c.activation.bindings depth).map
    (fun ws => align (publicNames c extra) old (enter id dst ws) claim)

/-- Equality of the actual three outcomes (declined, rejected claim,
aligned claim with moves), hence usable in the premise of root_replay. -/
theorem he_comparison (hash : IndexedEquationFrontier.Shape → Fin n) (s : Space) (c : Call)
    (extra : List String) (old : History) (seed depth : Nat) (id : Nat → O) (dst : Address O)
    (claim : List (Item O)) :
    compareWith (IndexedEquationFrontier.compile hash s) c extra old seed depth id dst claim =
      HEAlignedEquationPublication.compare s c extra old seed depth id dst claim := by
  exact congrArg (Option.map (fun ws => align (publicNames c extra) old (enter id dst ws) claim))
    (IndexedEquationFrontier.allocated_exact hash s (retain c extra) (c.expected::c.live)
      c.original.erase c.activation.bindings seed depth)

end

section
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open PeTTaAddressedEquationBranch (roots reads packet)

theorem petta_authorized {n : Nat} (encode : PeTTaFirstArgumentPostings.Shape → Fin n)
    (log : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom) (c : Eval.Configuration)
    (head : String) (vs : List Atom) (result : Eval.Control) (can : Write Nat → Bool)
    {binds : Subst} {i : Nat} (site : c.control = .arguments binds (.function head) [] vs i)
    (io : Eval.ioHead head = false) (lib : StdLib.known head = false)
    (issued : PeTTaFirstArgumentPostings.checked (PeTTaFirstArgumentPostings.compile encode log atoms head) vs =
      some result) :
    let dst : Address Nat := (atoms.length,[])
    let st := roots atoms (packet c.control)
    let out := {st with label := Function.update st.label atoms.length (packet result)}
    (∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground)
      (.parts RulePositions.top (CataloguePublication.code ((reads id atoms).map Prod.snd)
        (packet c.control) (packet result))) ground (Interchange.state () [] st) (Interchange.state () k' out)
      (CataloguePublication.onlyAt dst can)) ↔ can (.put dst (packet result)) = true := by
  rw [PeTTaFirstArgumentPostings.checked_exact] at issued
  have observed := ((PeTTaHeadReplayAdmission.exact ..).mp issued).2
  have next := (PeTTaStoredApplication.dispatch_exact atoms head vs).trans observed
  have scheduled := PeTTaAddressedEquationBranch.schedules atoms c head vs site io lib
  clear observed
  subst result
  simpa only [scheduled,true_and] using
    (PeTTaAddressedEquationBranch.root_replay atoms c head vs site io lib can (PeTTaStoredApplication.dispatch atoms head vs))

end
end Mettapedia.Languages.MeTTa.SpaceTheory.IndexedEquationReplay

