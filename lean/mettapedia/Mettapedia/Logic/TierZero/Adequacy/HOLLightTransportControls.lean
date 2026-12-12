module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay

/-! # A shared HOL certificate, its transports and refusal controls

The certified root is P |- P. It uses ASSUME and REFL as ordered inputs to
EQ_MP. A second certificate reuses the same REFL receipt at both TRANS edges.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic
open ProofExecution (Receipt Origin)
open Scoped
open ProofExecution.Controls (proposition reflexivityTheorem reflexivity sharedTransitivity)

def p := proposition
def assumption : Theorem := Theorem.emptyResult {p} p
def origin (i : Nat) : Origin := ("tier0.hol",i)

def assumeP : Receipt := ⟨assumption,.inference (.assume p),[],origin 0⟩
def eqMp : Receipt := ⟨assumption,.inference (.eqMp reflexivityTheorem assumption),[1,0],origin 2⟩
def certificate : ProofSystem.Certificate := ([assumeP,reflexivity (origin 1),eqMp],2)
def shared : ProofSystem.Certificate := ([reflexivity (origin 0),sharedTransitivity (origin 1)],1)
abbrev hol := emptyAxiomPolicy

theorem scoped_accepts :
    checkGraph [] (graph hol certificate.1) (.node certificate.2) (closed hol assumption) = true := by decide +kernel

theorem reversed_edges_refused :
    let rs := [assumeP,reflexivity (origin 1),{eqMp with parents := [0,1]}]
    checkGraph [] (graph hol rs) (.node 2) (closed hol assumption) = false := by decide +kernel

theorem forged_hypotheses_refused :
    let forged := Theorem.emptyResult ∅ p
    let rs := [assumeP,reflexivity (origin 1),{eqMp with conclusion := forged}]
    checkGraph [] (graph hol rs) (.node 2) (closed hol forged) = false := by decide +kernel

theorem wrong_root_refused :
    checkGraph [] (graph hol certificate.1) (.node 1) (closed hol assumption) = false := by decide +kernel

theorem bad_suffix_refused :
    let rs := certificate.1 ++ [{eqMp with parents := [20,0]}]
    checkGraph [] (graph hol rs) (.node 2) (closed hol assumption) = false := by decide +kernel

theorem repeat_edge_flat :
    let T := theory hol
    let g := graph hol shared.1
    let rows := Flat.install T (Flat.keysOf T g)
    check (P := Flat.machine rows) [] (Flat.code rows (Flat.emit T 0 g)) (.node 1)
      (closed hol reflexivityTheorem) = true := by decide +kernel

/-- All representations below feed the *same* native writer; frames assign
new postorder origins. The claimed theorem includes the local hypothesis. -/
def dagCertificate? :=
  fromDAG? hol (graph hol certificate.1) (certificate.1.map (·.origin)) (.node 2) assumption

def flatCertificate? :=
  let T := theory hol
  let g := graph hol certificate.1
  fromFlat? hol (Flat.keysOf T g) (Flat.emit T 0 g) (certificate.1.map (·.origin)) (.node 2) assumption

def frameCertificate? := do
  let cs ← toFrames? hol certificate assumption
  fromFrames? hol cs origin assumption

theorem native_round_trips : dagCertificate?.isSome ∧ flatCertificate?.isSome ∧ frameCertificate?.isSome := by
  decide +kernel

theorem premature_return_refused : fromFrames? hol [.ret] origin assumption = none := by rfl

theorem unknown_flat_row_refused : fromFlat? hol [] [(0,[])] [origin 0] (.node 0) assumption = none := by rfl

end Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport.Controls
