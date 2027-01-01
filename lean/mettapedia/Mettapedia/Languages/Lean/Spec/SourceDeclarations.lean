module

public import Mettapedia.Languages.Lean.Spec.SourceExpressions
public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Lean.Declaration

/-!
# Reading declarations submitted by the elaborator

The checker for a block has just one parameter count and one safety
mode. Before erasing names, require each member's parameters in exactly
the advertised order. A successful reading is still a question for the
typed checker. Inductive families and the quotient are separate forms
of admission and are outside this interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Name Declaration DefinitionVal)
open Lean4Lean
open Check

abbrev Member := Name × Expr × Expr

theorem distinct_iff {xs : List Name} : namesNodupB xs = true ↔ xs.Nodup := by
  refine ⟨nodup_of_namesNodupB,fun unique => ?_⟩
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    simp [namesNodupB,ih tail,List.any_eq_false,nameEqB_iff]
    intro m mem same
    exact fresh (same.symm ▸ mem)

def member (us : List Name) (d : DefinitionVal) : Option Member := do
  return (d.name, ← read us 0 d.type, ← read us 0 d.value)

def names (ds : List DefinitionVal) := ds.map fun d => d.name

def agrees (first : DefinitionVal) (ds : List DefinitionVal) : Bool :=
  namesNodupB first.levelParams && decide (first.safety ≠ .safe) &&
  namesNodupB (names (first :: ds)) &&
  ds.all fun d => decide (d.safety = first.safety) && namesEqB d.levelParams first.levelParams

def readDeclaration : Declaration → Option Decl
  | .axiomDecl a =>
    if namesNodupB a.levelParams then
      return .axiomDecl a.name a.levelParams.length (← read a.levelParams 0 a.type) a.isUnsafe
    else none
  | .defnDecl d =>
    if namesNodupB d.levelParams then
      return .defnDecl d.name d.levelParams.length (← read d.levelParams 0 d.type)
        (← read d.levelParams 0 d.value) d.safety
    else none
  | .thmDecl d =>
    if namesNodupB d.levelParams then
      return .thmDecl d.name d.levelParams.length (← read d.levelParams 0 d.type)
        (← read d.levelParams 0 d.value)
    else none
  | .opaqueDecl d =>
    if namesNodupB d.levelParams then
      return .opaqueDecl d.name d.levelParams.length (← read d.levelParams 0 d.type)
        (← read d.levelParams 0 d.value) d.isUnsafe
    else none
  | .mutualDefnDecl (first :: ds) =>
    if agrees first ds then
      return .mutualDecl first.levelParams.length first.safety
        (← (first :: ds).mapM (member first.levelParams))
    else none
  | .mutualDefnDecl [] | .inductDecl .. | .quotDecl => none

/-- Position by position, preserving the names of all declarations
and the scopes of both expressions. -/
def Aligned (us : List Name) (d : DefinitionVal) (entry : Member) : Prop :=
  d.name = entry.1 ∧ read us 0 d.type = some entry.2.1 ∧ read us 0 d.value = some entry.2.2

inductive Reading : Declaration → Decl → Prop where
  | assumption {d A} : d.levelParams.Nodup → read d.levelParams 0 d.type = some A →
      Reading (.axiomDecl d) (.axiomDecl d.name d.levelParams.length A d.isUnsafe)
  | definition {d A v} : d.levelParams.Nodup → read d.levelParams 0 d.type = some A →
      read d.levelParams 0 d.value = some v →
      Reading (.defnDecl d) (.defnDecl d.name d.levelParams.length A v d.safety)
  | proof {d A v} : d.levelParams.Nodup → read d.levelParams 0 d.type = some A →
      read d.levelParams 0 d.value = some v →
      Reading (.thmDecl d) (.thmDecl d.name d.levelParams.length A v)
  | opaqueValue {d A v} : d.levelParams.Nodup → read d.levelParams 0 d.type = some A →
      read d.levelParams 0 d.value = some v →
      Reading (.opaqueDecl d) (.opaqueDecl d.name d.levelParams.length A v d.isUnsafe)
  | simultaneous {d : DefinitionVal} {ds entries} :
      d.levelParams.Nodup → d.safety ≠ .safe → (names (d :: ds)).Nodup →
      (∀ r ∈ ds, r.safety = d.safety ∧ r.levelParams = d.levelParams) →
      List.Forall₂ (Aligned d.levelParams) (d :: ds) entries →
      Reading (.mutualDefnDecl (d :: ds)) (.mutualDecl d.levelParams.length d.safety entries)

theorem members_iff {us : List Name} {ds : List DefinitionVal} {entries : List Member} :
    ds.mapM (member us) = some entries ↔ List.Forall₂ (Aligned us) ds entries := by
  have eq (d : DefinitionVal) (x : Member) : member us d = some x ↔ Aligned us d x := by
    obtain ⟨n,t,v⟩ := x
    simp [member,Aligned,bind]
    constructor
    · rintro ⟨_,a,_,b,rfl,rfl,rfl⟩
      exact ⟨rfl,a,b⟩
    · rintro ⟨rfl,a,b⟩
      exact ⟨_,a,_,b,rfl,rfl,rfl⟩
  rw [List.mapM_eq_some]
  exact ⟨fun h => h.imp (fun d c => (eq d c).mp),fun h => h.imp (fun d c => (eq d c).mpr)⟩

theorem header_iff {d : DefinitionVal} {ds : List DefinitionVal} :
    agrees d ds = true ↔ d.levelParams.Nodup ∧ d.safety ≠ .safe ∧
      (names (d :: ds)).Nodup ∧ ∀ r ∈ ds, r.safety = d.safety ∧ r.levelParams = d.levelParams := by
  simp only [agrees,Bool.and_eq_true,distinct_iff,decide_eq_true_eq,List.all_eq_true,namesEqB_iff,and_assoc]

variable {raw : Declaration} {D : Decl}

theorem reads (h : readDeclaration raw = some D) : Reading raw D := by
  cases raw with
  | axiomDecl a =>
    simp [readDeclaration,bind,distinct_iff] at h
    obtain ⟨unique,_,dom,rfl⟩ := h
    exact .assumption unique dom
  | defnDecl d =>
    simp [readDeclaration,bind,distinct_iff] at h
    obtain ⟨unique,_,dom,_,body,rfl⟩ := h
    exact .definition unique dom body
  | thmDecl d =>
    simp [readDeclaration,bind,distinct_iff] at h
    obtain ⟨unique,_,dom,_,body,rfl⟩ := h
    exact .proof unique dom body
  | opaqueDecl d =>
    simp [readDeclaration,bind,distinct_iff] at h
    obtain ⟨unique,_,dom,_,body,rfl⟩ := h
    exact .opaqueValue unique dom body
  | mutualDefnDecl defs =>
    cases defs with
    | nil => cases h
    | cons d ds =>
      simp only [readDeclaration] at h
      split at h
      · rename_i yes
        obtain ⟨unique,safety,fresh,agreed⟩ := header_iff.mp yes
        simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
        obtain ⟨_,items,rfl⟩ := h
        exact .simultaneous unique safety fresh agreed (members_iff.mp items)
      · cases h
  | quotDecl | inductDecl => cases h

theorem Reading.reads_back (h : Reading raw D) : readDeclaration raw = some D := by
  cases h with
  | simultaneous a b c e m =>
    have yes := header_iff.mpr ⟨a,b,c,e⟩
    rw [readDeclaration,ite_eq_left yes]
    simp [members_iff.mpr m]
  | _ => simp [readDeclaration,distinct_iff, *]

theorem read_iff : readDeclaration raw = some D ↔ Reading raw D :=
  ⟨reads,Reading.reads_back⟩

end Mettapedia.Languages.Lean.Spec.Source
