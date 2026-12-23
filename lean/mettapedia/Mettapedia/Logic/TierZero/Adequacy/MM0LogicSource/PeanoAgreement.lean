module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Agreement
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoSpecification
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoTwelve

/-!
# The Peano page is Peano arithmetic in MM0

`peano_agreement`: the theory that Lean reads from the file derives the sequent of a theorem exactly when MM0 proves
the theorem from the axioms of `peano.mm0`. `peano_execution_agreement` says the same of the program that the general
translation gives for the theory.

Two things are shown for this, beyond the general agreement theorem:

* The page needs no inference for dummy variables. Only numbers can be dummies, and `0` can be put for a dummy variable
  that the theorem does not mention (`table_from_file`).
* The inference `ax_12` of the page is more general than the axiom, but it holds in MM0 (`valid_file`): it follows from
  the axioms by replacing equals by equals (`twelve_holds`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open GuardedPremises (Query Facts)
open FamilyFormation (Instances DerivesWith EqualityLaw Equality equation programWith executionWith_iff one two three
  writtenAt writtenAtVar writtenBelow writtenAt_eq writtenAtVar_eq writtenBelow_eq written_eq)

variable {V : Type} {B : Frame (Constructor.signature (Terms constructors) V)} {Ω : List (Ty H V)}
  {D : Query Judged B → Prop}

/-! ## The file has the inferences of the table -/

/-- `ax_12` for a variable is an instance of the page's `ax_12` for a number. -/
theorem twelve_from_file (written : (filePage.Written Λ B).Holds D) (hs : Facts Judged B Ω)
    (θ : Supply Λ ((axiomOf 12).get (axioms_found 12)).arguments B Ω)
    (κ : VarMap Λ.map.sortMap (sorts ((axiomOf 12).get (axioms_found 12)).arguments
      ((axiomOf 12).get (axioms_found 12)).parameters ++ []) Ω) :
    D ⟨Ω, hs, theoremOf (Λ.fill θ (fun _ v => v) κ ((axiomOf 12).get (axioms_found 12)).conclusion)⟩ := by
  have h := written _ _ (.axiom (c := pageTwelve) (mem_axioms.mpr ⟨12, rfl⟩) hs
    (three (kernel! (.var (κ nat (kernel! (Var.zero : Var [nat] nat))) : E B Ω nat)) (kernel! θ (0 : Fin 2)) (kernel! θ (1 : Fin 2)))
    noVariables ⟨fun v => (nomatch (show Var [] _ from v)), fun _ _ v => (nomatch (show Var [] _ from v))⟩) (fun _ h => by
      simp [pageTwelve] at h)
  exact kernel! h

theorem file_axioms_plain : ∀ c ∈ filePage.axioms, c.parameters = [] := by
  intro c mem
  obtain ⟨k, found⟩ := mem_axioms.mp mem
  obtain ⟨_, _, _, found', same⟩ := axioms_compared k
  obtain rfl := Option.some.inj (found'.symm.trans found)
  exact same.none

/-- **What has the inferences of the file has those of the table**, if a dummy number variable can be left out. -/
theorem table_from_file (written : (filePage.Written Λ B).Holds D)
    (dummy : ∀ {Ω : List (Ty H V)} (hs : Facts Judged B Ω) {a : Ty H V} (p : Tm B Ω a),
      D ⟨[Λ.srt nat] ++ Ω, weakened [Λ.srt nat] hs, theoremOf (rename (S := Sg B)
        (fun _ v => weakenVar (S := Sg B) [Λ.srt nat] v) p)⟩ → D ⟨Ω, hs, theoremOf p⟩) :
    (tablePage.Added Λ B).Holds D := by
  intro ps q rule all
  cases rule with
  | definition mem hs θ => exact written _ _ (.definition (show _ ∈ filePage.definitions from mem) hs θ) all
  | «axiom» mem hs θ κ disjoint =>
    obtain ⟨k, found⟩ := mem_table_axioms.mp mem
    by_cases twelfth : k = 12
    · subst twelfth
      obtain rfl := (Option.get_of_eq_some (axioms_found 12) found).symm
      exact twelve_from_file written hs θ κ
    · have same : pageAxiom k.val = axiomOf k.val := ite_eq_right fun h => twelfth (Fin.ext h)
      exact written _ _ (.axiom (mem_axioms.mpr ⟨k, same.trans found⟩) hs θ κ disjoint) all
  | dummy allowed hs p =>
    obtain rfl := dummy_sort allowed
    exact dummy hs p (all _ (List.mem_singleton.mpr rfl))

/-- What is supplied for the unknowns of the page's `ax_12`. -/
def twelveTerms (x a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) : Supply Λ twelve B Ω :=
  three (kernel! x) (kernel! a) (kernel! p)

/-- The page's `ax_12` at given terms. -/
theorem twelve_read {hs : Facts Judged B Ω} {x a : E B Ω nat} {p : E B (sortOf nat :: Ω) wff}
    (h : D ⟨Ω, hs, theoremOf (Im (Eq x a) (Im (instanceAt p x) (Al (Im (Eq new (up a)) p))))⟩) :
    D ⟨Ω, hs, theoremOf (Λ.fill (twelveTerms x a p) (fun _ v => v) noVariables pageTwelve.conclusion)⟩ := by
  have read : D ⟨Ω, hs, theoremOf (Im (Eq (FamilyFormation.written x) (FamilyFormation.written a))
      (Im (writtenAt (a := sortOf nat) (kernel! FamilyFormation.written x) p)
        (Al (Im (Eq new (writtenBelow (sortOf nat) a)) (writtenAtVar p)))))⟩ := by
    rw [written_eq, written_eq, writtenAt_eq, writtenBelow_eq, writtenAtVar_eq]
    exact h
  exact kernel! read

/-! ## The file is sound for MM0 -/

section
variable {ctx : Context} {hyps : List Preterm}

/-- Whether a theorem holds in MM0 depends on its value only. -/
theorem valid_same {hs : Facts Judged (contextNames Λ ctx) Ω} {a : Ty H V} {p q : Tm (contextNames Λ ctx) Ω a}
    (same : ∀ ν, meaning Λ ctx p ν = meaning Λ ctx q ν) (h : Valid Λ ctx hyps ⟨Ω, hs, theoremOf p⟩) :
    Valid Λ ctx hyps ⟨Ω, hs, theoremOf q⟩ :=
  (valid_core Λ ctx hyps).conversion hs p q h (valid_equation fun _ => same)

theorem written_of_added {P : Specification peano.termSignature} (added : (P.Added Λ B).Holds D) :
    (P.Written Λ B).Holds D := by
  intro ps q rule all
  cases rule with
  | definition mem hs θ => exact added _ _ (.definition mem hs θ) all
  | «axiom» mem hs θ κ disjoint => exact added _ _ (.axiom mem hs θ κ disjoint) all

/-- The theorems that hold in MM0 satisfy the axioms of Peano arithmetic. -/
theorem valid_arithmetic (inside : Inside ctx) (ground : GroundRegular ctx) :
    Arithmetic (Valid (V := V) Λ ctx hyps) where
  core := valid_core Λ ctx hyps
  equality := valid_equality Λ ctx hyps
  written := written_of_added (valid_added Λ tablePage peano_admitted table_states inside ground)

/-- The regular variables of a theorem without dependencies are names without arguments. -/
theorem names_plain (ground : GroundRegular ctx) (i : Fin (regularPositions ctx).length) : (unknowns ctx i).1 = [] := by
  obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp (List.getElem_mem i.isLt)
  obtain rfl := ground _ (List.mem_of_getElem? known) s deps rfl
  show (scopeOf ctx _).map (sortAt ctx) = []
  rw [scopeOf_regular known]
  simp [boundDeps]

/-- **The page's `ax_12` holds in MM0**, for every number and every formula of the page. -/
theorem valid_twelve (inside : Inside ctx) (ground : GroundRegular ctx) (hs : Facts Judged (contextNames Λ ctx) Ω)
    (θ : Supply Λ twelve (contextNames Λ ctx) Ω) :
    Valid Λ ctx hyps ⟨Ω, hs, theoremOf (Λ.fill θ (fun _ v => v) noVariables pageTwelve.conclusion)⟩ := by
  let x : E (contextNames Λ ctx) Ω nat := kernel! θ (0 : Fin 3)
  let a : E (contextNames Λ ctx) Ω nat := kernel! θ (1 : Fin 3)
  let p : E (contextNames Λ ctx) (sortOf nat :: Ω) wff := kernel! θ (2 : Fin 3)
  obtain ⟨Γ, μ, reach⟩ := Λ.reached Ω
  obtain ⟨t, ht⟩ := Λ.purified peano_admitted.sound.defined (a := Λ.srt wff) p wff rfl ([nat] ++ Γ)
    (liftVarMap Λ.map.sortMap μ [nat]) (reach.under [nat])
  let p' : E (contextNames Λ ctx) (sortOf nat :: Ω) wff := Λ.normal (liftVarMap Λ.map.sortMap μ [nat]) t
  have h := twelve_read (twelve_holds (valid_arithmetic (hyps := hyps) inside ground) (names_plain ground) (p := p')
    ⟨Γ, μ, t, rfl⟩ x a hs)
  refine valid_same (fun ν => ?_) h
  refine (Λ.value_fill _ _ _ _ _ _ ν).trans (Eq.trans ?_ (Λ.value_fill _ _ _ _ _ _ ν).symm)
  refine congrArg (fun names => value (withNames (tableAlgebra (symbolValue peano.termSignature peano.definitions)) names)
    pageTwelve.conclusion fun s v => ν (Λ.srt s) (noVariables s v)) (funext fun i => ?_)
  match i with
  | (0 : Fin 3) => rfl
  | (1 : Fin 3) => rfl
  | (2 : Fin 3) => exact funext fun vs => (Λ.value_normal _ _ t _).trans (ht _ _)
end

/-! ## The agreement -/

section
variable {ctx : Context} {hyps : List Preterm}

/-- **The definitions and axioms of the file hold in MM0.** -/
theorem valid_file (inside : Inside ctx) (ground : GroundRegular ctx) :
    (filePage.Written Λ (contextNames (V := V) Λ ctx)).Holds (Valid Λ ctx hyps) := by
  have table := (valid_arithmetic (V := V) (hyps := hyps) inside ground).written
  intro ps q rule all
  cases rule with
  | definition mem hs θ => exact table _ _ (.definition (show _ ∈ tablePage.definitions from mem) hs θ) all
  | «axiom» mem hs θ κ disjoint =>
    obtain ⟨k, found⟩ := mem_axioms.mp mem
    by_cases twelfth : k = 12
    · subst twelfth
      obtain rfl := Option.some.inj found
      obtain rfl : κ = noVariables := funext fun _ => funext fun v => nomatch (show Var [] _ from v)
      exact valid_twelve inside ground hs θ
    · have same : pageAxiom k.val = axiomOf k.val := ite_eq_right fun h => twelfth (Fin.ext h)
      exact table _ _ (.axiom (mem_table_axioms.mpr ⟨k, same.symm.trans found⟩) hs θ κ disjoint) all

variable [DecidableEq V] {C : GuardedPremises.Interpretation (contextNames (V := V) Λ ctx)}

/-- **The Peano page is Peano arithmetic in MM0.** The theory that Lean reads from the file, with equality, derives the
sequent of a theorem exactly when MM0 proves the theorem from the axioms of `peano.mm0`. The regular variables of the
theorem have no dependencies, and its hypotheses mention no bound variable outside a binder. -/
theorem peano_agreement (wellFormed : Context.WellFormed peano.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement peano.termSignature ctx} {e : Preterm} (said : t.States peano.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅) :
    DerivesWith (FamilyFormation.reconstructed signature) (contextNames Λ ctx) C EqualityLaw (t.sequent Λ) ↔
      Provable peano ctx hyps e := by
  have inside := inside_of_wellFormed wellFormed
  refine (file_theory _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · refine provable_of_valid Λ peano_admitted inside said ((derives_iff _ _).mp h _ (valid_core Λ ctx hyps) ?_)
    exact (Instances.holds_sup _ _ _).mpr ⟨(FamilyFormation.equality_iff _).mpr (valid_equality Λ ctx hyps),
      valid_file inside ground⟩
  · have table := derives_of_provable Λ (C := C) tablePage peano_admitted table_states inside said closed h
    obtain ⟨core, holds⟩ := derives_closed (B := contextNames (V := V) Λ ctx) (C := C) (cs := constructors)
      (I := EqualityLaw ⊔ filePage.Written Λ _)
    obtain ⟨equality, written⟩ := (Instances.holds_sup _ _ _).mp holds
    refine (derives_iff _ _).mp table _ core ((Instances.holds_sup _ _ _).mpr ⟨equality, table_from_file written ?_⟩)
    exact fun hs _ p derived => dummy_admissible Λ file_axioms_plain p Zero derived

/-- **The translated page is Peano arithmetic in MM0.** The program that the general translation gives for the theory of
the file answers the sequent of a theorem exactly when the theorem is provable. -/
theorem peano_execution_agreement (wellFormed : Context.WellFormed peano.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement peano.termSignature ctx} {e : Preterm} (said : t.States peano.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed signature) (contextNames Λ ctx) C
        EqualityLaw) (.call (t.sequent Λ)) () tree) ↔ Provable peano ctx hyps e :=
  (executionWith_iff _ _ _ _ _).trans (peano_agreement wellFormed ground said closed)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
