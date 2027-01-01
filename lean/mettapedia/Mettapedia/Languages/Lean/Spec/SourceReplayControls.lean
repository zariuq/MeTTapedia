module

public import Mettapedia.Languages.Lean.Spec.ClosedSource
public import Mettapedia.Languages.Lean.Spec.JudgmentSupport
public import Mettapedia.Languages.Lean.Spec.SourceAdmissionControls

/-!
# Internal names, external names and a singleton partial block

The two declarations inside the block use a name supplied by the
block and a name supplied by its predecessor. The whole file can
be checked without an initial library. The suffix alone cannot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.ReplayExamples

open _root_.Lean (Declaration DefinitionVal)
open Check Revision Revision.Theory Revision.Evidence
open Controls (head tail policy)

def provider : DefinitionVal :=
  { tail with name := `provider, safety := .safe, all := [`provider] }

def dependent : Declaration :=
  .mutualDefnDecl [head, { tail with value := .const `provider [] }]

def source : List Declaration := [.defnDecl provider, dependent]

def first : Decl := .defnDecl `provider 0 (.sort (.succ .zero)) (.sort .zero) .safe

def rest : Decl := .mutualDecl 0 .partial
  [(`start, .sort (.succ .zero), .const `finish []),
   (`finish, .sort (.succ .zero), .const `provider [])]

theorem checked : checkValues policy [] 32 Theory.empty source = .ok [first, rest] := by rfl

theorem suffix_alone : checkValues policy [] 32 Theory.empty [dependent] =
    .error (.unresolved rest) := by rfl

theorem computed_again : History policy (installValues Theory.empty [first, rest]) :=
  (closed_file checked History.empty).2.2 rfl

theorem duplicate :
    ¬ Admissible policy (installValues Theory.empty [first, rest]) [first, rest] :=
  (closed_file checked computed_again).2.1.mp rfl

def restricted : AxiomPolicy := { allowUnsafe := true }

theorem revoked : ¬ Admissible restricted Theory.empty [first, rest] :=
  (closed_file checked History.empty).2.1.mp rfl

/-- Both outside reads remain, including the permission with the same
name as an internal constant. No lookup of the internal type remains. -/
theorem residual :
    external rest.infos
      [.signature `finish 0 (.sort (.succ .zero)), .project `finish,
       .signature `provider 0 (.sort (.succ .zero))] =
      [.project `finish, .signature `provider 0 (.sort (.succ .zero))] := by rfl

def loop : DefinitionVal :=
  { tail with value := .const `finish [], all := [`finish] }

def individual : Decl :=
  .defnDecl `finish 0 (.sort (.succ .zero)) (.const `finish []) .partial

def joint : Decl :=
  .mutualDecl 0 .partial [(`finish, .sort (.succ .zero), .const `finish [])]

theorem same_constants : individual.infos = joint.infos := by rfl

theorem self_reference : checkValues policy [] 32 Theory.empty [.mutualDefnDecl [loop]] =
    .ok [joint] := by rfl

theorem checked_joint : Admissible policy Theory.empty [joint] :=
  (closed_file self_reference History.empty).1.mp rfl

theorem separate_question : checkValues policy [] 32 Theory.empty [.defnDecl loop] =
    .error (.unresolved individual) := by rfl

/-- The non-admission follows from the missing declaration in the
typing judgment, independently of any failure of the search. -/
theorem separate_impossible : ¬ Admissible policy Theory.empty [individual] := by
  rintro ⟨bs, agree, checked⟩
  cases bs with
  | nil => cases agree
  | cons b bs =>
    have yes := ((Publication.across_iff ..).mp checked).1
    cases agree with
    | cons h _ =>
      cases b with
      | block => cases h.1
      | one ci =>
        have same : ci = .defnInfo `finish 0 (.sort (.succ .zero)) (.const `finish []) .partial :=
          List.cons.inj h.2 |>.1
        subst ci
        cases yes.2.2 with
        | definition _ _ _ _ _ value =>
          have typed := History.typed (History.empty (policy := policy)) value
          exact (typed.namesIn (P := fun _ => False)
            ⟨nofun, nofun, fun ⟨_, bad, _⟩ => False.elim bad⟩ trivial).1

theorem malformed : checkValues policy [] 32 Theory.empty [.mutualDefnDecl [head, head]] =
    .error .malformed := by rfl

theorem separate_family : checkValues policy [] 32 Theory.empty [.quotDecl] =
    .error .separate := by rfl

end Mettapedia.Languages.Lean.Spec.Source.ReplayExamples
