module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositionImages

/-!
# Reading constructor fields from equation permissions

For an equation, a constructor declaration grants access to each of
its fields. A directed position is unnecessary. The address uses the
active permutation while the local binders come from the original field.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef
open DependentJudgments IndCompiler.Contextual
open ConstructorNames (collNilName collConsName unfoldCollLit)
open Motion (Theory Query)

variable {T : Theory} {n : Nat}

/-- A finite test for the case in which every written application
is either structural or a declared constructor without a collection
argument. Collection literals have separate field permissions. -/
def scalarFields (T : Theory) := [CollType.hashBag,.hashSet,.vec].all fun k =>
  ((rules T.entry).constantType (collNilName k)).isNone &&
  ((rules T.entry).constantType (collConsName k)).isNone

theorem scalar_heads (ok : scalarFields T) (k : CollType) :
    (rules T.entry).constantType (collNilName k) = none ∧
    (rules T.entry).constantType (collConsName k) = none := by
  have hit := List.all_eq_true.mp ok k (by cases k <;> simp)
  simpa using hit

private theorem literal_absent (ok : scalarFields T) {Γ : Context n} {x t : Term n}
    (typed : FormationSensitive.Typing (rules T.entry) Γ x t) : unfoldCollLit x = none := by
  cases h : unfoldCollLit x with
  | none => rfl
  | some p =>
    obtain ⟨k,a,xs⟩ := p
    have same := ConstructorNames.unfoldCollLit_eq h
    subst x
    cases xs with
    | nil =>
      exact False.elim (typed.constants_declared (collNilName k)
        (by simp [ConstructorNames.collLit,ConstructorNames.collNil,ConstantExpansion.constantNames])
        (scalar_heads ok k).1)
    | cons x xs =>
      exact False.elim (typed.constants_declared (collConsName k)
        (by simp [ConstructorNames.collLit,ConstructorNames.collCons,ConstantExpansion.constantNames])
        (scalar_heads ok k).2)

theorem no_collection (ok : scalarFields T) {Γ : Context n} {x y t : Term n}
    {hs : List (Call T.judgments n)} (formed : Motion.Typed T ⟨n,Γ,hs,.equation t x y⟩) :
    collectionFields T x = none := by
  have left := (Motion.equation_points T (x := ⟨n,Γ,hs,⟨t,x⟩⟩)
    (y := ⟨n,Γ,hs,⟨t,y⟩⟩) rfl formed).1
  have typed := (formed_iff.mp left).2.2.typing
  unfold collectionFields
  rw [literal_absent ok typed]
  cases x with
  | app f v =>
    obtain ⟨_,_,_,arg,_,_⟩ := typed.appGeneration
    simp [literal_absent ok arg]
  | _ => rfl

namespace Column

def columns (T : Theory) : List Column :=
  T.entry.view.flatMap fun i =>
    if i.source.available then
      (List.finRange i.before.arity).filterMap fun k => do
        let current ← T.entry.symbols.find? fun s => s.label == i.source.label &&
          s.kind == i.source.kind
        let field ← current.active.operation.arguments[k.rev.val]?
        return ⟨i,k,field.locals.length⟩
    else []

theorem listed (c : Column) : c ∈ columns T ↔
    c.head ∈ T.entry.view ∧ c.head.source.available ∧
    ∃ current field,
      (T.entry.symbols.find? fun s =>
        s.label == c.head.source.label && s.kind == c.head.source.kind) = some current ∧
      current.active.operation.arguments[c.slot.rev.val]? = some field ∧
      field.locals.length = c.width := by
  simp only [columns,List.mem_flatMap]
  constructor
  · rintro ⟨i,here,h⟩
    split at h
    · obtain ⟨j,_,mem⟩ := List.mem_filterMap.mp h
      obtain ⟨d,x,rest⟩ := Option.bind_eq_some_iff.mp mem
      obtain ⟨f,y,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact ⟨here,by assumption,d,f,x,y,rfl⟩
    · contradiction
  · rintro ⟨here,yes,d,f,found,field,same⟩
    refine ⟨c.head,here,?_⟩
    rw [ite_eq_left yes]
    exact List.mem_filterMap.mpr ⟨c.slot,List.mem_finRange _,
      Option.bind_eq_some_iff.mpr ⟨_,found,Option.bind_eq_some_iff.mpr
        ⟨_,field,by cases c; simp_all⟩⟩⟩

/-- The subequation is formed one scope deeper for each binder,
including all local hypotheses of the surrounding equation. -/
inductive Inside (T : Theory) : Query T → Query T → Prop where
  | binder {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
      (a : Term n) (b x y : Term (n+1)) :
      Inside T ⟨_,Γ,hs,.equation (.pi a b) (.lam x) (.lam y)⟩
        ⟨_,Γ.snoc a,hs.map Call.weaken,.equation b x y⟩
  | field {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n)) (t x y : Term n)
      (c : Column) (present : c ∈ columns T)
      (left right : Assignment c.head.before.arity n)
      (readLeft : unpack c.head x = some left) (readRight : unpack c.head y = some right)
      (off : (forward left).eraseIdx c.slot.rev.val = (forward right).eraseIdx c.slot.rev.val)
      {m : Nat} (Δ : Context m) (ks : List (Call T.judgments m)) (b u v : Term m)
      (inner : under c.width Γ hs ⟨subst left c.sort,left c.slot⟩ ⟨subst right c.sort,right c.slot⟩ =
        some ⟨_,Δ,ks,.step ⟨b,u⟩ ⟨b,v⟩⟩) :
      Inside T ⟨_,Γ,hs,.equation t x y⟩ ⟨_,Δ,ks,.equation b u v⟩

/-- The two lambdas have priority over constructor fields. -/
theorem priority {α : Type} (t x y : Term n)
    (openBody : Term n → Term (n+1) → Term (n+1) → Term (n+1) → Option α)
    (other : Option α) {v : α} (yes :
      (match (generalizing := false) t with
      | .pi a b => match (generalizing := false) x with
        | .lam u => match (generalizing := false) y with
          | .lam z => openBody a b u z
          | _ => other
        | _ => other
      | _ => other) = some v) :
    (∃ a b u z, t = .pi a b ∧ x = .lam u ∧ y = .lam z ∧ openBody a b u z = some v) ∨
    other = some v := by
  cases t <;> try exact .inr yes
  cases x <;> try exact .inr yes
  cases y <;> try exact .inr yes
  exact .inl ⟨_,_,_,_,rfl,rfl,rfl,yes⟩

def ordinary (T : Theory) (q : Query T) : Prop :=
  ∀ t x y, q.goal = .equation t x y → collectionFields T x = none

theorem scalar_ordinary {q : Query T} (simple : scalarFields T)
    (typed : Motion.Typed T q) : ordinary T q := by
  obtain ⟨n,Γ,hs,g⟩ := q
  change ∀ t x y : Term n, g = .equation t x y → collectionFields T x = none
  rintro t x y rfl
  exact no_collection simple typed

theorem inside_column {q r : Query T} {w k : Nat}
    (hit : equationColumn T k q = some (w,r)) : Inside T q r := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | equation t x y =>
    simp only [equationColumn] at hit
    let binders (a : Term n) (b u z : Term (n+1)) : Option (Nat × Query T) := do
      guard (k == 0)
      pure (0, (⟨n+1,Γ.snoc a,hs.map Call.weaken,.equation b u z⟩ : Query T))
    generalize eq : List.findSome? _ T.entry.view = rest at hit
    have result := priority (v := (w,r)) t x y binders rest
    have used := result (by
      cases t <;> try exact hit
      cases x <;> try exact hit
      cases y <;> exact hit)
    rcases used with ⟨a,b,u,z,rfl,rfl,rfl,selected⟩ | original
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp selected
      cases eq
      exact .binder ..
    · obtain ⟨op,here,field⟩ := List.exists_of_findSome?_eq_some (eq.trans original)
      simp only [bind,pure,Option.bind_eq_some_iff] at field
      obtain ⟨_,enabled,left,xs,right,ys,j,_,decl,active,port,pick,_,other,
        ⟨m,Δ,ks,g⟩,opened,result⟩ := field
      cases g <;> try contradiction
      rename_i a b
      obtain ⟨_,same,last⟩ := Option.bind_eq_some_iff.mp result
      cases last
      have types : a.type = b.type := by simpa [guard] using same
      refine .field Γ hs _ _ _ ⟨op,j,port.locals.length⟩ ((listed _).mpr
          ⟨here,by simpa [guard] using enabled,decl,port,active,pick,rfl⟩)
        left right xs ys (by simpa [guard] using other) Δ ks a.type a.value b.value ?_
      cases a; cases b
      dsimp only at types
      cases types
      exact opened
  | _ => simp [equationColumn] at hit

theorem inside_of_ordinary {q r : Query T} {w k : Nat}
    (other : ordinary T q) (hit : equationContext T k q = some (w,r)) : Inside T q r := by
  rcases equationContext_iff.mp ⟨k,hit⟩ with ⟨_,field⟩ | ⟨i,j,member,_⟩
  · exact inside_column field
  · obtain ⟨n,Γ,hs,g⟩ := q
    cases g with
    | equation t x y =>
      have plain := other t x y rfl
      simp [collectionArgument,plain] at member
    | _ => simp [collectionArgument] at member

theorem inside {q r : Query T} {w k : Nat} (simple : scalarFields T)
    (typed : Motion.Typed T q) (hit : equationContext T k q = some (w,r)) : Inside T q r :=
  inside_of_ordinary (scalar_ordinary simple typed) hit

end Column
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
