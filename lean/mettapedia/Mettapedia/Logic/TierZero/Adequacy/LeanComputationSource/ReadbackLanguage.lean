module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReferenceConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeReflection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading expressions up to a choice of literal semantics

The binder rules need a functional reading of variables, sorts and
compound expressions. The printer itself gives one such reading.
A second reading can interpret numerals by value while retaining
the same binding structure and the same public vocabulary.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open scoped UnseenValues
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open OpenContributions (Extension)
open ScopeReflection (Separates Slots)
open _root_.Lean (Name)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)

namespace ReadbackScope

noncomputable section

variable {N : Type} {M : Places N} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)}
    {P : Name → Prop} {u v : VLevel} {x y A : Expr}
    {a b d : TermAt N Ω} {j : J (Names N) Ω}

/-- The public vocabulary need only be injective on the names
which can occur in the terms and statements under consideration. -/
structure Reads (U : Nat) (P : Name → Prop) (env : Scope (Names N) Ω)
    (a : TermAt N Ω) (x : Expr) : Prop where
  levels : x.LevelWF U
  names : x.NamesIn P
  word : env.write x = some a

theorem Reads.unique (left : Reads U P env a x) (right : Reads U P env a y)
    (separate : Separates U P P env env) : x = y :=
  ScopeReflection.reflect separate left.levels right.levels left.names right.names left.word right.word

theorem Reads.lift (ok : Reads U P env a x) :
    Reads U P env.push (under a) x.lift :=
  ⟨(Expr.levelWF_liftN _ _ _).mpr ok.levels,(Expr.namesIn_liftN _ _ _ _).mpr ok.names,
    ArithmeticContext.lift ok.word⟩

theorem Reads.plug {w : TermAt N (expr :: Ω)}
    (body : Reads U P env.push w x) (arg : Reads U P env a y) :
    Reads U P env (ContainerInstance.substitute w a) (x.inst y) :=
  ⟨body.levels.inst arg.levels 0,body.names.inst arg.names 0,ScopeSubstitution.plug body.word arg.word⟩

end
end ReadbackScope

open ReadbackScope (Reads)

namespace ReadbackTerms

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {P : Name → Prop} {x y A : Expr} {a b f : TermAt N Ω} {c : TermAt N (expr :: Ω)}
    {l : T (Names N) Ω level}

theorem product (left : Reads U P env a x) (right : Reads U P env.push c y) :
    Reads U P env (field a c) (.forallE x y) :=
  ⟨⟨left.levels,right.levels⟩,⟨left.names,right.names⟩,
    EveryProduct.written_field.mpr ⟨_,_,left.word,right.word,rfl⟩⟩

theorem abstraction (left : Reads U P env a x) (right : Reads U P env.push c y) :
    Reads U P env (Scope.lam a c) (.lam x y) :=
  ⟨⟨left.levels,right.levels⟩,⟨left.names,right.names⟩,by rw [Scope.write,left.word,right.word]; rfl⟩

theorem shared (left : Reads U P env a A) (value : Reads U P env b x)
    (right : Reads U P env.push c y) :
    Reads U P env (Scope.bind a b c) (.letE A x y) :=
  ⟨⟨left.levels,value.levels,right.levels⟩,⟨left.names,value.names,right.names⟩,
    by rw [Scope.write,left.word,value.word,right.word]; rfl⟩

theorem application (fn : Reads U P env f x) (arg : Reads U P env a y) :
    Reads U P env (appAt noSorts f a) (.app x y) :=
  ⟨⟨fn.levels,arg.levels⟩,⟨fn.names,arg.names⟩,ArithmeticContext.app fn.word arg.word⟩

theorem atSort (slots : Slots env) (ty : Reads U P env (sortAt noSorts l) A) :
    ∃ u : VLevel, A = .sort u ∧ u.WF U ∧ env.universeAt u = l := by
  cases ScopeReflection.render slots ty.levels ty.names ty.word with
  | sortLevel wf eq => exact ⟨_,rfl,wf,eq⟩

theorem atProduct (slots : Slots env) (ty : Reads U P env (field a c) A) :
    ∃ x y, A = .forallE x y ∧ Reads U P env a x ∧ Reads U P env.push c y := by
  cases ScopeReflection.render slots ty.levels ty.names ty.word with
  | product =>
    obtain ⟨_,_,d,b,eq⟩ := EveryProduct.written_field.mp ty.word
    cases eq
    exact ⟨_,_,rfl,⟨ty.levels.1,ty.names.1,d⟩,⟨ty.levels.2,ty.names.2,b⟩⟩

end
end ReadbackTerms

namespace ReadbackScope

noncomputable section

/-- A reading and its extension through the two kinds of local declaration.
The operations below concern syntax alone. They do not assume any typing
or conversion judgments. -/
structure Reader (N : Type) (U : Nat) (P : Name → Prop) where
  term : ∀ {Ω : List (Ty H Empty)}, Scope (Names N) Ω → TermAt N Ω → Expr → Prop
  path : ∀ {Ω : List (Ty H Empty)}, Scope (Names N) (params U) → Scope (Names N) Ω →
    Facts Judged (Names N) Ω → List LocalDecl → Prop
  accepts : ∀ {Ω} {root} {env : Scope (Names N) Ω} {hs Γ a x},
    path root env hs Γ → Slots env → Reads U P env a x → term env a x
  unique : ∀ {Ω} {env : Scope (Names N) Ω} {a x y}, term env a x → term env a y →
    Separates U P P env env → x = y
  index : ∀ {Ω} {env : Scope (Names N) Ω} {a i}, Slots env → term env a (.bvar i) → ∃ v, a = .var v
  fresh : ∀ {Ω} (env : Scope (Names N) Ω), term env.push (.var .zero) (.bvar 0)
  sort : ∀ {Ω} {env : Scope (Names N) Ω} {u : VLevel} {l}, u.WF U → env.universeAt u = l →
    term env (sortAt noSorts l) (.sort u)
  atSort : ∀ {Ω} {env : Scope (Names N) Ω} {l A}, Slots env → term env (sortAt noSorts l) A →
    ∃ u : VLevel, A = .sort u ∧ u.WF U ∧ env.universeAt u = l
  app : ∀ {Ω} {env : Scope (Names N) Ω} {f a x y}, term env f x → term env a y →
    term env (appAt noSorts f a) (.app x y)
  lam : ∀ {Ω} {env : Scope (Names N) Ω} {a c x y}, term env a x → term env.push c y →
    term env (Scope.lam a c) (.lam x y)
  product : ∀ {Ω} {env : Scope (Names N) Ω} {a c x y}, term env a x → term env.push c y →
    term env (field a c) (.forallE x y)
  atProduct : ∀ {Ω} {env : Scope (Names N) Ω} {a c A}, Slots env → term env (field a c) A →
    ∃ x y, A = .forallE x y ∧ term env a x ∧ term env.push c y
  shared : ∀ {Ω} {env : Scope (Names N) Ω} {a b c A x y}, term env a A → term env b x →
    term env.push c y → term env (Scope.bind a b c) (.letE A x y)
  lift : ∀ {Ω} {env : Scope (Names N) Ω} {a x}, term env a x → term env.push (under a) x.lift
  plug : ∀ {Ω} {env : Scope (Names N) Ω} {w a x y}, term env.push w x → term env a y →
    term env (substitute w a) (x.inst y)
  next : ∀ {Ω} {root} {env : Scope (Names N) Ω} {hs Γ a A}, path root env hs Γ → term env a A →
    path root env.push (inside hs a) (.cdecl A :: Γ)
  letE : ∀ {Ω} {root} {env : Scope (Names N) Ω} {hs Γ a b A x}, path root env hs Γ →
    term env a A → term env b x → path root env.push (letFacts hs a b) (.ldecl A x :: Γ)

def printed (N : Type) (U : Nat) (P : Name → Prop) : Reader N U P where
  term := Reads U P
  path := fun root env hs Γ => Extension root env hs Γ
  accepts := fun _ _ read => read
  unique := Reads.unique
  index := fun slots read => slots _ _ read.word
  fresh _ := ⟨trivial,trivial,rfl⟩
  sort wf eq := ⟨wf,trivial, by rw [Scope.write,eq]⟩
  atSort := ReadbackTerms.atSort
  app := ReadbackTerms.application
  lam := ReadbackTerms.abstraction
  product := ReadbackTerms.product
  atProduct := ReadbackTerms.atProduct
  shared := ReadbackTerms.shared
  lift := Reads.lift
  plug := Reads.plug
  next := fun prior ty => prior.next ty.word
  letE := fun prior ty val => prior.letE ty.word val.word

end
end ReadbackScope

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
