module

public import Mettapedia.Languages.Lean.Spec.SourceDeclarations

/-!
# What follows from a submitted Lean declaration

Declaration syntax and proof search have separate outcomes. Failed
search is inconclusive. A structurally ill-formed value declaration
has no reading, independently of any search bound. Other declarations
go to their own admission rules.

Every well-scoped mutual block of the typed system can be presented
by named Lean definitions, with arbitrary distinct universe names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Name Declaration DefinitionVal DefinitionSafety)
open Lean4Lean
open Check

def valueForm : Declaration → Bool
  | .quotDecl | .inductDecl .. => false
  | _ => true

inductive Answer where
  | separate
  | malformed
  | unresolved (question : Decl)
  | admitted (entry : Decl)

def submit (ext : Bool) (pg : ProjGuardPolicy) (p : AxiomPolicy)
    (E : Env) (eqL : List Equation) (ops : List NatLitArith.NatOp) (fuel : Nat)
    (raw : Declaration) : Answer :=
  match readDeclaration raw with
  | none => if valueForm raw then .malformed else .separate
  | some d => if checkDecl ext pg p E eqL ops fuel d then .admitted d else .unresolved d

variable {raw : Declaration} {D : Decl} {E : Env} {pg : ProjGuardPolicy} {p : AxiomPolicy}
  {eqL : List Equation} {ops : List NatLitArith.NatOp} {ext : Bool} {fuel : Nat}
  {eqs : Equation → Prop}

theorem malformed_iff :
    submit ext pg p E eqL ops fuel raw = .malformed ↔
      valueForm raw = true ∧ ¬ ∃ d, Reading raw d := by
  simp only [← read_iff]
  unfold submit
  cases readDeclaration raw <;> simp <;> split <;> simp

theorem admitted_iff :
    submit ext pg p E eqL ops fuel raw = .admitted D ↔
      Reading raw D ∧ checkDecl ext pg p E eqL ops fuel D = true := by
  rw [← read_iff]
  unfold submit
  cases readDeclaration raw <;> simp <;> split <;> simp_all
  all_goals rintro rfl; assumption

theorem unresolved_iff :
    submit ext pg p E eqL ops fuel raw = .unresolved D ↔
      Reading raw D ∧ checkDecl ext pg p E eqL ops fuel D = false := by
  rw [← read_iff]
  unfold submit
  cases readDeclaration raw <;> simp <;> split <;> simp_all
  all_goals rintro rfl; assumption

theorem sound (rules : ∀ df ∈ eqL, eqs df)
    (arithmetic : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (yes : submit ext pg p E eqL ops fuel raw = .admitted D) :
    Reading raw D ∧ TypedDeclStep ext pg p (E, eqs) (D.env E, D.eqs eqs) := by
  obtain ⟨reading,test⟩ := admitted_iff.mp yes
  exact ⟨reading,checkDecl_sound rules arithmetic test (by cases reading <;> rfl)⟩

def MemberScope (U : Nat) (m : Member) : Prop :=
  (m.2.1.ClosedN 0 ∧ m.2.1.LevelWF U) ∧ (m.2.2.ClosedN 0 ∧ m.2.2.LevelWF U)

variable {us : List Name} {s : DefinitionSafety} {ms : List Member}

private theorem writeMembers (us_unique : us.Nodup) (s : DefinitionSafety) (all : List Name)
    (scope : ∀ m ∈ ms, MemberScope us.length m) :
    ∃ ds : List DefinitionVal, names ds = ms.map Prod.fst ∧
      (∀ d ∈ ds, d.levelParams = us ∧ d.safety = s ∧ d.all = all) ∧
      List.Forall₂ (Aligned us) ds ms := by
  induction ms with
  | nil => exact ⟨[],rfl,by simp,.nil⟩
  | cons m ms ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp scope
    obtain ⟨A,ty⟩ := (range us_unique).mpr here.1
    obtain ⟨v,val⟩ := (range us_unique).mpr here.2
    obtain ⟨later,keys,heads,rows⟩ := ih rest
    let d : DefinitionVal :=
      { name := m.1, type := A, value := v, hints := .opaque, levelParams := us, safety := s, all }
    have key : names (d :: later) = (m :: ms).map Prod.fst :=
      congrArg (m.1 :: ·) keys
    exact ⟨d :: later,key,List.forall_mem_cons.mpr ⟨⟨rfl,rfl,rfl⟩,heads⟩,.cons ⟨rfl,ty,val⟩ rows⟩

theorem block_source (us_unique : us.Nodup) (mode : s ≠ .safe) (nonempty : ms ≠ [])
    (unique : (ms.map Prod.fst).Nodup) (scope : ∀ m ∈ ms, MemberScope us.length m) :
    ∃ ds : List DefinitionVal, (∀ d ∈ ds, d.levelParams = us ∧ d.safety = s ∧ d.all = ms.map Prod.fst) ∧
      readDeclaration (.mutualDefnDecl ds) = some (.mutualDecl us.length s ms) := by
  obtain ⟨ds,keys,heads,rows⟩ := writeMembers us_unique s (ms.map Prod.fst) scope
  refine ⟨ds,heads,read_iff.mpr ?_⟩
  cases ds with
  | nil => cases rows; exact (nonempty rfl).elim
  | cons d ds =>
    obtain ⟨⟨rfl,rfl,_⟩,rest⟩ := List.forall_mem_cons.mp heads
    exact .simultaneous us_unique mode (keys.symm ▸ unique)
      (fun r mem => ⟨(rest r mem).2.1,(rest r mem).1⟩) rows

theorem block_scope {ds : List DefinitionVal} {U : Nat}
    (readable : Reading (.mutualDefnDecl ds) (.mutualDecl U s ms)) :
    ms ≠ [] ∧ s ≠ .safe ∧ (ms.map Prod.fst).Nodup ∧ ∀ m ∈ ms, MemberScope U m := by
  cases readable with
  | simultaneous distinct mode fresh agree members =>
    have keys : ∀ {us : List Name} {ds : List DefinitionVal} {ms : List Member},
        List.Forall₂ (Aligned us) ds ms → names ds = ms.map Prod.fst := by
      intro us ds ms aligned
      induction aligned with
      | nil => rfl
      | cons h _ ih => exact List.cons.injEq .. |>.mpr ⟨h.1,ih⟩
    refine ⟨fun h => ?_,mode,keys members ▸ fresh,?_⟩
    · subst ms
      cases members
    · intro m found
      obtain ⟨_,_,a⟩ := members.forall_exists_r m found
      exact ⟨in_scope a.2.1,in_scope a.2.2⟩

/-- In particular, changing the names of all parameters consistently
cannot prevent presentation of a checked block. -/
theorem presents_iff (us_unique : us.Nodup) :
    (∃ ds, (∀ d ∈ ds, d.levelParams = us ∧ d.safety = s ∧ d.all = ms.map Prod.fst) ∧
      submit ext pg p E eqL ops fuel (.mutualDefnDecl ds) =
        .admitted (.mutualDecl us.length s ms)) ↔
    ms ≠ [] ∧ s ≠ .safe ∧ (ms.map Prod.fst).Nodup ∧ (∀ m ∈ ms, MemberScope us.length m) ∧
      checkDecl ext pg p E eqL ops fuel (.mutualDecl us.length s ms) = true := by
  constructor
  · rintro ⟨ds,_,admitted⟩
    obtain ⟨parsed,checked⟩ := admitted_iff.mp admitted
    obtain ⟨members,mode,distinct,scope⟩ := block_scope parsed
    exact ⟨members,mode,distinct,scope,checked⟩
  · rintro ⟨members,mode,distinct,scope,checked⟩
    obtain ⟨ds,headers,parsed⟩ := block_source us_unique mode members distinct scope
    exact ⟨ds,headers,admitted_iff.mpr ⟨reads parsed,checked⟩⟩

end Mettapedia.Languages.Lean.Spec.Source
