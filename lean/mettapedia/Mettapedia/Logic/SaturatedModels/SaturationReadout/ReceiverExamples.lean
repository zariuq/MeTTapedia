module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Receiver
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

/-!
# The receiver on the parity template

Each `receive` below is evaluated by the kernel (`decide`), and `receive_sound` turns the verdict into a
statement about the program.

* `even(s(s(z)))` with a derivation: `holds` in the least model, `entailed` over all Herbrand models.
* `¬ fire` with the parity automaton: `holds` in the least model, but over all Herbrand models only
  `independent`. The same evidence with the scope changed gives a weaker verdict; reading `negEntailed`
  would be false (`not_negEntailed_fire`).
* The existence question `∃ y, even(y) ∧ odd(y)`: certified negative for the program by the automaton,
  positive for the revision with the witness `z`.
* The parity automaton offered for the revision is not closed under `odd(z)`: the receiver returns no
  claim, `invalid` (evidence for another problem).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.SaturationReadout

instance : Inhabited G := ⟨gz⟩

/-- The parity automaton as untrusted evidence. -/
def parityEvidence : Evidence sig :=
  .automaton ⟨Bool, parity, fun q => some (if q then gz else gs gz)⟩

/-- `even(z)` by the fact, `even(s(s(z)))` from it by the second clause. -/
def derivEven0 : Deriv sig := .node 0 (gr gz gz) []
def derivEven2 : Deriv sig := .node 1 (gr gz gz) [derivEven0]

def evenContract (s : Scope) : Contract sig := ⟨prog, s, .atom (evenG (gs (gs gz))), true⟩

theorem even_least : receive (evenContract .least) (.derivation derivEven2) = .holds := by decide
theorem even_herbrand : receive (evenContract .herbrand) (.derivation derivEven2) = .entailed := by decide

/-- A derivation of another atom proves nothing about this one. -/
theorem even_wrong_derivation :
    receive ⟨prog, .least, .atom (evenG (gs gz)), true⟩ (.derivation derivEven2) = .none .invalid := by decide

def notFire (s : Scope) : Contract sig := ⟨prog, s, .atom fireG, false⟩

theorem notFire_least : receive (notFire .least) parityEvidence = .holds := by decide
theorem notFire_herbrand : receive (notFire .herbrand) parityEvidence = .independent := by decide

/-- Reading the least-model verdict as entailment would be false. -/
theorem not_negEntailed_fire : ¬ (Verdict.entailed).Meaning (notFire .herbrand) := by
  rintro ⟨-, h⟩
  have := h Set.univ (fun _ _ => Set.mem_univ _)
  rw [Contract.holds_neg rfl] at this
  exact this (Set.mem_univ _)

/-- The receiver's verdicts as statements. -/
theorem notFire_herbrand_meaning : (Verdict.independent).Meaning (notFire .herbrand) :=
  notFire_herbrand ▸ receive_sound _ _

def joinContract (p : Program sig) : Contract sig := ⟨p, .least, .ex [evenA yt, oddA yt], true⟩

theorem join_refuted : receive (joinContract prog) parityEvidence = .fails := by decide

/-- After the revision: `y = z`, with `even(z)` and `odd(z)` derived by facts. -/
def joinWitness : Evidence sig := .witness (gr gz gz) [.node 1 (gr gz gz) [], .node 0 (gr gz gz) []]

theorem join_revised : receive (joinContract revised) joinWitness = .holds := by decide

/-- The automaton of the program is not evidence about the revision. -/
theorem stale_automaton : receive (joinContract revised) parityEvidence = .none .invalid := by decide

theorem join_refuted_meaning : (Verdict.fails).Meaning (joinContract prog) :=
  join_refuted ▸ receive_sound _ _

theorem join_revised_meaning : (Verdict.holds).Meaning (joinContract revised) :=
  join_revised ▸ receive_sound _ _

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
