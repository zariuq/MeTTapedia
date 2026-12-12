module

public import Mettapedia.GSLT.Compilation.EvaluationScopedObjectStore
public import Mettapedia.OSLF.Syntax.ScopedPartTransfer

/-! # Capture positions survive instantiation of a typed input template

A metavariable consumes its whole subject subtree. Its formal arguments
describe how to recover a body there. The captured positions descend
only through rigid source constructors.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationCapturePaths
open Mettapedia.OSLF.Binding
open EvaluationScopedSchemaTerms (toFamily toFamilyArgs)
open ScopedEncoding (argumentsAt)
variable {S : Signature} {M : List (MetaArity S)}

mutual
def ports : {Γ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Γ s → List (List Nat)
  | _,_,.var _ => []
  | _,_,.op (.inr _) _ => [[]]
  | _,_,.op (.inl _) xs => (operands xs).map fun (i,p) => i :: p
def operands : {Γ : Ctx S} → {as : List (Ctx S × S.Srt)} → Args (withMetas S M) as Γ → List (Nat × List Nat)
  | _,_,.nil => []
  | _,_,.cons a as => (ports a).map (fun p => (0,p)) ++ (operands as).map (fun (i,p) => (i+1,p))
end

abbrev Body (S : Signature) (M : List (MetaArity S)) := (i : Fin M.length) → Term S (M.get i).1 (M.get i).2

abbrev obj {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :=
  toFamily (embed (M := []) t)

abbrev objs {Γ : Ctx S} {as : List (Ctx S × S.Srt)} (xs : Args S as Γ) :=
  toFamilyArgs (embedArgs (M := []) xs)

private theorem at_zero {T : Signature} {Γ : Ctx T} {bs : Ctx T} {s : T.Srt} {as : List (Ctx T × T.Srt)}
    (a : Term T (bs ++ Γ) s) (xs : Args T as Γ) :
    argumentsAt (.cons a xs) (⟨0,Nat.zero_lt_succ _⟩ : Fin ((bs,s)::as).length) = a := rfl

mutual
theorem accessible (body : Body S M) : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (withMetas S M) Γ s),
    ∀ p ∈ ports t, (PartTransfer.locate (obj (instantiate body t)) p).isSome
  | _,_,.var _,_,h => by cases h
  | _,_,.op (.inr _) _,p,h => by
    obtain rfl : p = [] := List.mem_singleton.mp h
    rfl
  | _,_,.op (.inl f) xs,_,h => by
    obtain ⟨⟨i,p⟩,at_,rfl⟩ := List.mem_map.mp h
    obtain ⟨inside,found⟩ := accessibleArgs body xs i p at_
    simp only [obj,instantiate,embed,toFamily,PartTransfer.locate,inside,dite_true]
    cases child : PartTransfer.locate (argumentsAt (objs (instantiateArgs body xs)) ⟨i,inside⟩) p with
    | none => rw [child] at found; contradiction
    | some c => rfl
theorem accessibleArgs (body : Body S M) : ∀ {Γ : Ctx S} {as : List (Ctx S × S.Srt)}
    (xs : Args (withMetas S M) as Γ) (i : Nat) (p : List Nat), (i,p) ∈ operands xs →
    ∃ h : i < as.length, (PartTransfer.locate (argumentsAt (objs (instantiateArgs body xs)) ⟨i,h⟩) p).isSome
  | _,_,.nil,_,_,h => by cases h
  | _,_,.cons a as,i,p,h => by
    rcases List.mem_append.mp h with head | tail
    · obtain ⟨q,member,equal⟩ := List.mem_map.mp head
      cases equal
      refine ⟨Nat.zero_lt_succ _,?_⟩
      simpa only [objs,obj,instantiateArgs,embedArgs,toFamilyArgs,at_zero] using accessible body a _ member
    · obtain ⟨⟨j,q⟩,member,equal⟩ := List.mem_map.mp tail
      cases equal
      obtain ⟨inside,found⟩ := accessibleArgs body as j p member
      refine ⟨Nat.succ_lt_succ inside,?_⟩
      exact found
end

end Mettapedia.GSLT.Compilation.EvaluationCapturePaths
