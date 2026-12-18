module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes
public import Mettapedia.Data.List.ExceptMapM

/-!
# Formation of the entire selected signature

Type denotes the base universe. A distinct declared sort used as an
inductive result universe receives its own level parameter. An ordinary
data sort is instead declared as an object of Type. The level parameters
do not impose numerical levels on the source.

The full operation telescope is checked even when an entry never uses
the operation in a rewrite. Ordinary constructors added by a client are
registered in the same scope as its indexed families.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeDecl GrammarRule)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource (Value flattenRaw)
open ContextualOperationDeclarations (Operation)
open DependentSignatures (Profile)
open DependentFormation (Environment Registration install)
open DependentFormation.Standard (choices decoder Evidence)
open FormationSensitiveElaboration (synth replay)
open FormationSensitiveRuleSignature (judgment)

structure Source where
  owner : String
  value : Value

namespace Source

variable (s : Source)

abbrev language := flattenRaw s.owner s.value

def sorts := s.language.types.map TypeDecl.name

def isHead (op : Operation) := s.sorts.contains op.name

/-- The declaration of a family sort and its operation are both present
at the selected application. Only its result can designate an additional
universe. A constructor result alone is insufficient. -/
def levels := s.sorts.filter fun u => u != "Type" &&
  s.value.operations.any (fun op => s.isHead op && op.result == .name u)

def environment : Environment Tower.Head where
  theory := Tower.rules
  globals u :=
    if u = "Type" then some (.head (.sort Tower.zero))
    else if u ∈ s.levels then some (.head (.sort (.param (s.levels.idxOf u))))
    else none
  projections _ _ := none

theorem additional {u : String} (seen : u ∈ s.levels) :
    s.environment.globals u = some (.head (.sort (.param (s.levels.idxOf u)))) ∧
      ¬ Tower.Cumulative (.sort (.param (s.levels.idxOf u))) (.sort Tower.zero) := by
  have different := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp seen).2).1
  refine ⟨by simp [environment, different, seen], ?_⟩
  intro below
  have impossible : (1 : Nat) ≤ 0 := below (fun _ => 1)
  exact Nat.not_succ_le_zero _ impossible

theorem distinct_levels {x y : String} (a : x ∈ s.levels) (b : y ∈ s.levels) (ne : x ≠ y) :
    ¬ Tower.HeadEq (.sort (.param (s.levels.idxOf x))) (.sort (.param (s.levels.idxOf y))) := by
  have distinct : s.levels.idxOf x ≠ s.levels.idxOf y := by
    intro same
    have left := List.getElem_idxOf (List.idxOf_lt_length_of_mem a)
    have right := List.getElem_idxOf (List.idxOf_lt_length_of_mem b)
    exact ne (left.symm.trans ((congrArg s.levels.get (Fin.ext same)).trans right))
  intro equal
  have value : (if s.levels.idxOf x = s.levels.idxOf x then 1 else 0 : Nat) =
      (if s.levels.idxOf y = s.levels.idxOf x then 1 else 0) :=
    equal (fun i => if i = s.levels.idxOf x then 1 else 0)
  simp [Ne.symm distinct] at value

def dataSorts : List Operation :=
  (s.sorts.filter fun u => u != "Type" && !s.levels.contains u &&
    !s.value.operations.any (·.name == u)).map fun u => ⟨u,[],.name "Type"⟩

def inventory (ordinary : List Operation) :=
  s.value.operations ++ s.dataSorts ++ ordinary

def declarations (ordinary : List Operation) := (s.inventory ordinary).map Operation.declaration

end Source

structure Entry extends Source where
  ordinary : List Operation
  fromGrammar : toSource.language.terms.mapM ModuleSource.JudgmentTelescopes.constructor = .ok ordinary
  scopes : (toSource.inventory ordinary).all operationScoped
  registration : Registration Tower.rules
  registered : install toSource.environment (toSource.declarations ordinary) = some registration

def resolve (s : Source) : Except String Entry := do
  if s.value.operations.isEmpty then throw "no selected indexed declarations"
  unless s.language.types.all (·.carrier == .ast) do
    throw "a non-syntax carrier needs a declared interpretation"
  match decls : s.language.terms.mapM ModuleSource.JudgmentTelescopes.constructor with
  | .error msg => throw msg
  | .ok ds =>
    if h : (s.inventory ds).all operationScoped then
      match found : install s.environment (s.declarations ds) with
      | none => throw "unresolved or conflicting indexed operation"
      | some reg => return ⟨s,ds,decls,h,reg,found⟩
    else throw "repeated operation parameter or local binder"

theorem resolved {s : Source} {e : Entry} (h : resolve s = .ok e) : e.toSource = s := by
  unfold resolve at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  rfl

namespace Entry

variable (e : Entry)

abbrev operations := e.toSource.inventory e.ordinary
abbrev table := e.toSource.declarations e.ordinary
abbrev program := e.registration.program
abbrev rules := e.program.rules

def read := DependentFormation.read e.toSource.environment e.table

theorem order : e.registration.profiles.map Prod.fst =
    e.operations.map fun d => Lean.Name.mkSimple d.name := by
  rw [DependentFormation.installed_names _ e.registered]
  simp [Source.declarations,operations,List.map_map,Function.comp_def,Operation.declaration,
    Source.environment]

theorem count : e.registration.profiles.length =
    e.value.operations.length + e.toSource.dataSorts.length + e.language.terms.length := by
  have sizes := (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ e.fromGrammar).length_eq
  have lengths := congrArg List.length e.order
  simpa only [List.length_map, operations, Source.inventory, List.length_append, sizes] using lengths

theorem origin (i : e.program.Index) :
    ∃ d, e.operations[i.val]? = some d ∧
      DependentFormation.Resolves e.toSource.environment e.table d.declaration
        (e.registration.profiles.get i) := by
  obtain ⟨len,reads⟩ := List.forall₂_iff_get.mp
    (DependentFormation.installed _ e.registered)
  have inside : i.val < e.table.length := i.isLt.trans_eq len.symm
  have bound : i.val < e.operations.length := by simpa [table,Source.declarations] using inside
  refine ⟨e.operations[i.val], List.getElem?_eq_getElem bound, ?_⟩
  simpa only [table,operations,Source.declarations,List.get_eq_getElem,List.getElem_map] using!
    reads i.val inside i.isLt

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y
local instance (e : Entry) : DecidableRel e.rules.headTyping :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.headTyping x y))
local instance (e : Entry) : DecidablePred e.rules.isUniverse :=
  fun x => inferInstanceAs (Decidable (Tower.rules.isUniverse x))
local instance (e : Entry) : ∀ a b c, Decidable (e.rules.join a b c) :=
  fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance (e : Entry) : DecidableRel e.rules.cumulative :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.cumulative x y))
local instance (e : Entry) : DecidableRel e.rules.headEq :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.headEq x y))

variable {n : Nat}

def verify (Γ : Tower.Ctx n) (x a : Tower.Tm n) (h : Evidence n) :=
  replay e.rules decoder Γ x a h

def prove (fuel : Nat) (Γ : Tower.Ctx n) (x a : Tower.Tm n) :=
  FormationSensitiveElaboration.elaborate e.rules decoder choices fuel Γ x a

theorem verify_iff (Γ : Tower.Ctx n) (x a : Tower.Tm n) :
    (∃ h, e.verify Γ x a h) ↔ FormationSensitive.Judgment e.rules Γ x a :=
  (DependentFormation.replay_iff e.program decoder Γ x a).symm.trans (DependentFormation.formation _ _)

theorem sound {Γ : Tower.Ctx n} {x a : Tower.Tm n} {h : Evidence n} (seen : e.verify Γ x a h) :
    FormationSensitive.Judgment e.rules Γ x a :=
  (e.verify_iff _ _ _).mp ⟨h,seen⟩

def allowance := 1 + 4 * (e.registration.profiles.map fun p => DependentFormation.depth p.2.type).sum

def infer (fuel : Nat) (Γ : Tower.Ctx n) (x : Tower.Tm n) :=
  synth e.rules choices fuel Γ x

def certify (fuel : Nat) (profile : Profile Tower.Head) : Bool :=
  match e.infer fuel .nil profile.type with
  | some ⟨.head u, proof⟩ => decide (Tower.IsUniverse u) &&
      e.verify .nil profile.type (.head u) ⟨.nil,proof⟩
  | _ => false

def accepted (fuel : Nat) := e.registration.profiles.all fun p => e.certify fuel p.2

def Formed := ∀ i : e.program.Index, ∃ u, e.rules.isUniverse u ∧
  FormationSensitive.Typing e.rules .nil (e.program.profile i).type (.head u)

theorem formed {fuel : Nat} (ok : e.accepted fuel) : e.Formed := by
  intro i
  have yes := List.all_eq_true.mp ok _ (List.get_mem _ i)
  unfold certify at yes
  split at yes
  · rename_i u proof _
    obtain ⟨level,seen⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨u,of_decide_eq_true level,(e.sound seen).typing⟩
  · contradiction

/-- Ordered Transform calls check precisely the substituted telescope
of this declaration, including the argument types after substitution. -/
theorem field_calls (good : e.Formed) (i : e.program.Index) (Γ : Tower.Ctx n)
    (σ : Sub Tower.Head (e.program.profile i).arity n) :
    ∃ u, ∃ level : e.rules.isUniverse u,
      (∃ children, JudgmentCalls.returns (DependentFormation.layout e.program)
        (DependentFormation.root e.program i Γ σ)
        (.node (DependentFormation.root e.program i Γ σ)
          ⟨DependentFormation.requirements e.program i Γ σ u,.apply i Γ σ u level⟩ children)) ↔
      FormationSensitive.CtxMor e.rules (e.program.profile i).arguments Γ σ := by
  obtain ⟨u,level,header⟩ := good i
  exact ⟨u,level,(DependentFormation.application i Γ σ level).trans (and_iff_right header)⟩

end Entry

#print axioms Source.distinct_levels
#print axioms Entry.origin
#print axioms Entry.formed
#print axioms Entry.field_calls

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
