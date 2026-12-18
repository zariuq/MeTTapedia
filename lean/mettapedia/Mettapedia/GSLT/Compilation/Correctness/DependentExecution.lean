module

public import Mettapedia.GSLT.Compilation.Correctness.DependentModules
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionSearch

/-!
# Checked dependent declarations at the cumulative universes

The default source vocabulary names the first universe `Type`. Every
other name must resolve to a binder or a declaration selected by the
module. Types of declarations are checked in the newly assembled
signature. A successful request keeps a finite certificate, and a
missing proposal says nothing about nonderivability.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard

open Mettapedia.GSLT.LanguageDef
open ModuleSource.InductiveSyntax (Term)
open ModuleSource (ApplicationPolicy)
open DependentSignatures (Profile)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitiveRuleSignature (judgment)
open FormationSensitiveElaboration (Submission synth elaborate replay replay_sound)

def defaults : Environment Tower.Head where
  theory := Tower.rules
  globals name := if name = "Type" then some (.head (.sort Tower.zero)) else none
  projections _ _ := none

abbrev Entry := Selected defaults

abbrev program (e : Entry) := e.registration.program
abbrev rules (e : Entry) := (program e).rules

abbrev decoder : StructuralConversionCode.RootDecoder Tower.rules.computation :=
  .ofEmpty _ rfl

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y

local instance (e : Entry) : DecidableRel (rules e).headTyping :=
  fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance (e : Entry) : DecidablePred (rules e).isUniverse :=
  fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance (e : Entry) : ∀ a b c, Decidable ((rules e).join a b c) :=
  fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance (e : Entry) : DecidableRel (rules e).cumulative :=
  fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance (e : Entry) : DecidableRel (rules e).headEq :=
  fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))

def choices : FormationSensitiveElaboration.Choices Tower.Head decoder.Code where
  headType x := some (StructuralTypingReplay.TowerDecisions.headTarget x)
  join a b := match a,b with
    | .sort x,.sort y => some (.sort (.max x y))
    | _,_ => none
  cumulative a b := decide (Tower.rules.cumulative a b)
  normalize fuel t := (StructuralConversionSearch.produce decoder.decode (fun _ => none) fuel t).term
  conversion fuel a b :=
    StructuralConversionSearch.compare decoder (fun _ => none) (headEq := Tower.rules.headEq) fuel a b

abbrev Evidence (n : Nat) := Submission Tower.Head decoder.Code n

variable (e : Entry)

def verifies {n : Nat} (Γ : Tower.Ctx n) (x a : Tower.Tm n) (certificate : Evidence n) : Bool :=
  replay (rules e) decoder Γ x a certificate

theorem certificate_iff {n : Nat} (Γ : Tower.Ctx n) (x a : Tower.Tm n) :
    (∃ proof, verifies e Γ x a proof) ↔ Answers (program e) (.check (judgment Γ x a)) :=
  (replay_iff (program e) decoder Γ x a).symm

/-- Infer a universe for one whole declaration. Independently check
the proposed formation, retaining the universe and certificate. -/
def certify (fuel : Nat) (p : Profile Tower.Head) : Option (Tower.Head × Evidence 0) := do
  let result ← synth (rules e) choices fuel .nil p.type
  let .head u := result.type | none
  let cert : Evidence 0 := ⟨.nil,result.evidence⟩
  if (rules e).isUniverse u ∧ verifies e .nil p.type (.head u) cert then return (u,cert)
  none

theorem certified {fuel : Nat} {p : Profile Tower.Head} {u cert}
    (accepted : certify e fuel p = some (u,cert)) :
    (rules e).isUniverse u ∧ Answers (program e) (.check (judgment .nil p.type (.head u))) := by
  obtain ⟨inferred,_,h⟩ := Option.bind_eq_some_iff.mp accepted
  cases shape : inferred.type <;> simp only [shape] at h <;> try contradiction
  split at h
  · rename_i valid
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨valid.1,(certificate_iff e _ _ _).mp ⟨_,valid.2⟩⟩
  · contradiction

/-- A single pass over all positions, including any otherwise unused
declaration. -/
def qualifies (fuel : Nat) : Bool :=
  e.registration.profiles.all fun entry => (certify e fuel entry.2).isSome

theorem formed {fuel : Nat} (all : qualifies e fuel) (i : (program e).Index) :
    ∃ u, (rules e).isUniverse u ∧
      FormationSensitive.Typing (rules e) .nil ((program e).profile i).type (.head u) := by
  have one := List.all_eq_true.mp all _ (e.registration.profiles.get_mem i)
  obtain ⟨⟨u,cert⟩,accepted⟩ := Option.isSome_iff_exists.mp one
  obtain ⟨head,call⟩ := certified e accepted
  exact ⟨u,head,(formation _ _ |>.mp call).typing⟩

theorem call_at {fuel : Nat} (all : qualifies e fuel) (i : (program e).Index)
    {n : Nat} (Γ : Tower.Ctx n) (σ : Sub Tower.Head ((program e).profile i).arity n) :
    ∃ u, ∃ level : (rules e).isUniverse u,
      (∃ children, JudgmentCalls.returns (layout (program e)) (root (program e) i Γ σ)
        (.node (root (program e) i Γ σ)
          ⟨requirements (program e) i Γ σ u,.apply i Γ σ u level⟩ children)) ↔
      FormationSensitive.CtxMor (rules e) ((program e).profile i).arguments Γ σ := by
  obtain ⟨u,level,header⟩ := formed e all i
  exact ⟨u,level,(application i Γ σ level).trans (and_iff_right header)⟩

/-- Propose evidence for an open term in the actual declaration telescope. -/
def proposeAt {n : Nat} (fuel : Nat) (Γ : Tower.Ctx n) (x a : Tower.Tm n) : Option (Evidence n) :=
  elaborate (rules e) decoder choices fuel Γ x a

/-- Ask for a typed term in the default empty context. -/
def propose (fuel : Nat) (subject type : Term) : Option (Evidence 0) := do
  let x ← e.read subject
  let a ← e.read type
  proposeAt e fuel .nil x a

def check (subject type : Term) (cert : Evidence 0) : Bool :=
  match e.read subject,e.read type with
  | some x,some a => verifies e .nil x a cert
  | _,_ => false

def Holds (subject type : Term) : Prop :=
  ∃ x a, e.read subject = some x ∧ e.read type = some a ∧
    Answers (program e) (.check (judgment .nil x a))

theorem check_iff (subject type : Term) :
    (∃ cert, check e subject type cert) ↔ Holds e subject type := by
  unfold check Holds
  cases sx : e.read subject <;> cases sa : e.read type <;>
    simp [certificate_iff]

theorem proposed {fuel : Nat} {x a : Term} {proof}
    (ok : propose e fuel x a = some proof) : Holds e x a := by
  obtain ⟨t,xt,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,au,p⟩ := Option.bind_eq_some_iff.mp h
  have typed := FormationSensitiveElaboration.elaborate_sound (rules e) decoder choices fuel .nil t u proof p
  exact ⟨t,u,xt,au,(formation _ _).mpr typed⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.certificate_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.call_at
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.check_iff
