module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Qualification
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Batch

/-!
# The decoded input boundary of the PeTTa Lean kernel

The logical input is an ordered list of normalized export records, including
the format record, and a separate list of proposed witnesses. Both arguments
are quoted as data. The file reader, JSON parser and textual normalization
precede this boundary. No search code is loaded.

The program includes the kernel and both library tables. The driver
contributes its protocol equations. The data source supplies two identity
decoders, and each request for a witness takes the first item of the
second input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

/-- The order used by the decoded-record conformance test. The external
loader supplies only the protocol section of the driver, verbatim. -/
def dataProgram (laws library kernel protocol decoded : Program) : Program :=
  (((laws.append library).append kernel).append protocol).append decoded

def start : Atom := form "kernel:start" []

def hear (message : Atom) := form "kernel:hear" [Serial.quoteAtom message]

def verdict (records witnesses : List Atom) :=
  form "check:verdict" [Serial.quoteAtom (.expression records),
    Serial.quoteAtom (form "Says" [.expression witnesses])]

structure SerialProgram (p : Program) : Prop where
  ready : Serial.Ready p
  start : Serial.Safe p .collect PeTTa.start
  hear : ∀ message, Serial.Safe p .collect (PeTTa.hear message)
  verdict : ∀ records witnesses, Serial.Safe p .collect (PeTTa.verdict records witnesses)

def Completed (p : Program) (s : State) (e : Atom) (t : State) (xs : List Atom) : Prop :=
  ∃ depth, Serial.evaluate p depth s e = .ok (t, xs)

variable {p : Program} {s t : State} {e : Atom} {xs : List Atom}

theorem completed_iff_scalar (ready : Serial.Ready p) (inside : Serial.Safe p .collect e) :
    Completed p s e t xs ↔
      ∃ n, EagerDFS.run p n (EagerDFS.start s e) =
        .complete (EagerDFS.closed (Serial.world t) xs) := by
  constructor
  · rintro ⟨depth, done⟩
    exact ((Serial.evaluate_exact done).2 _).mpr rfl
  · rintro ⟨n, run⟩
    obtain ⟨u, ys, ok, same⟩ := ready.complete inside run
    have state : t = u := congrArg (fun x : EagerDFS.Configuration => x.world.state) same
    have answers : xs = ys := congrArg EagerDFS.answers same
    exact ⟨n, by rw [state, answers, ok]⟩

theorem completed_iff_batch (ready : Serial.Ready p) (inside : Serial.Safe p .collect e) :
    Completed p s e t xs ↔
      DeclarativeSpec.Runs p (Eval.start s e) (.complete t xs [] []) :=
  (completed_iff_scalar ready inside).trans (Serial.agreement_iff ready.stable (.expr inside)).symm

theorem SerialProgram.message (source : SerialProgram p) (message : Atom) :
    DeclarativeSpec.Runs p (Eval.start s (PeTTa.hear message)) (.complete t xs [] []) ↔
      ∃ n, EagerDFS.run p n (EagerDFS.start s (PeTTa.hear message)) =
        .complete (EagerDFS.closed (Serial.world t) xs) :=
  Serial.agreement_iff source.ready.stable (.expr (source.hear message))

theorem SerialProgram.document (source : SerialProgram p) (records witnesses : List Atom) :
    DeclarativeSpec.Runs p (Eval.start s (PeTTa.verdict records witnesses)) (.complete t xs [] []) ↔
      ∃ n, EagerDFS.run p n (EagerDFS.start s (PeTTa.verdict records witnesses)) =
        .complete (EagerDFS.closed (Serial.world t) xs) :=
  Serial.agreement_iff source.ready.stable (.expr (source.verdict records witnesses))

end Mettapedia.Validation.Lean.PeTTa
