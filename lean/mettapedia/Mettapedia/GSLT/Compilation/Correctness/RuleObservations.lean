module

public import Mettapedia.GSLT.Compilation.Correctness.SymbolMapSupport
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredObservations
public import Mettapedia.GSLT.Compilation.Correctness.VisitComposition

/-!
# Declared observations of rule applications

A declaration can name a whole family of rules or select positions
individually. Absence of an observation is distinct from a written
zero. A structural map need not preserve every observable. For a
chosen table the finite check examines every declared position, even
one which has not fired in the current observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef (WeightedRuleDecl)
open PresentedRoutes (ArrowEquality)
open ScopedGrades (Missing)
open SymbolMap (Ticket Choice reader)
open ModuleReplay (record)

namespace RuleObservations

variable {V : Type} {A B C : Stage}

inductive Table (V : Type) where
  | named (rows : List (WeightedRuleDecl V)) (policy : Missing V)
  | positions (values : List (Option V))

def Table.lookup : Table V → Stage → Nat → Option V
  | .named rows policy,A,i => ScopedGrades.lookup ⟨A.definition,rows⟩ policy i
  | .positions values,A,i =>
      if i < A.definition.rewrites.length then values[i]?.join else none

def Table.wellPlaced (d : Table V) (A : Stage) : Bool :=
  match d with
  | .named rows _ => rows.all fun row => A.definition.rewrites.any (·.name == row.rule)
  | .positions values => decide (values.length ≤ A.definition.rewrites.length)

def Preserves (a b : Table V) (f : SymbolMap A B) :=
  ∀ i : Fin A.definition.rewrites.length,
    b.lookup B (f.presentation.rules.index i.val) = a.lookup A i.val

def agrees [DecidableEq V] (a b : Table V) (f : SymbolMap A B) :=
  (List.finRange A.definition.rewrites.length).all fun i =>
    decide (b.lookup B (f.presentation.rules.index i.val) = a.lookup A i.val)

theorem agrees_iff [DecidableEq V] (a b : Table V) (f : SymbolMap A B) :
    agrees a b f ↔ Preserves a b f := by
  simp only [agrees,Preserves,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]

variable {f : SymbolMap A B} {g : SymbolMap B C} {a b c : Table V}

theorem Preserves.comp (h : Preserves a b f) (k : Preserves b c g) : Preserves a c (f.comp g) := by
  intro i
  have pos := f.presentation.rules.lookup i.val (A.definition.rewrites.get i)
    (List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩)
  let j := (⟨_,(List.getElem?_eq_some_iff.mp pos).choose⟩ : Fin B.definition.rewrites.length)
  exact (k j).trans (h i)

/-- The input order is the replay order. The same position can be
visited more than once, including under nested quantified calls. -/
def readings (a : Table V) (A : Stage) (xs : List (Ticket A)) : List (Option V) :=
  xs.map fun x => a.lookup A x.position

theorem charges (h : Preserves a b f) {xs ys} (seen : f.sends xs ys) :
    readings b B ys = readings a A xs := by
  obtain ⟨u,v,rfl,rfl,kept,ordered⟩ := (f.sends_iff _ _).mp seen
  unfold readings
  simp only [List.map_map,Function.comp_def,record]
  clear seen kept
  induction ordered with
  | nil => rfl
  | @cons i j us vs eq rest ih =>
    rw [List.map_cons,List.map_cons]
    have atSite : j.position.val = f.presentation.rules.index i.position.val := eq.1
    rw [atSite,h i.position,ih]

structure Language (V : Type) where
  entry : Stage
  table : Table V
  checked : table.wellPlaced entry

abbrev Language.stage (X : Language V) := Structural.Table.unrestricted X.entry

abbrev Map (X Y : Language V) := {u : SymbolMap X.stage Y.stage // Preserves X.table Y.table u}

instance : Category.{0} (Language V) where
  Hom := Map
  id X := ⟨.identity X.stage,fun _ => rfl⟩
  comp f g := ⟨f.val.comp g.val,f.property.comp g.property⟩
  id_comp _ := Subtype.ext (SymbolMap.ext (LanguageDef.SchematicTransport.PresentationMap.ext rfl rfl))
  comp_id _ := Subtype.ext (SymbolMap.ext (LanguageDef.SchematicTransport.PresentationMap.ext rfl rfl))
  assoc _ _ _ := Subtype.ext (SymbolMap.ext (LanguageDef.SchematicTransport.PresentationMap.ext rfl rfl))

def underlying (V : Type) : Language V ⥤ Stage where
  obj := Language.stage
  map f := f.val

def equality (V : Type) : ArrowEquality (Language V) where
  Support f := SymbolMap.Support f.val
  ident X := .identity X.stage
  combine a b := a.thenDo b
  compare := SymbolMap.same
  exact a b := (SymbolMap.same_iff a b).trans Subtype.ext_iff.symm

#print axioms charges
#print axioms equality

end RuleObservations
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
