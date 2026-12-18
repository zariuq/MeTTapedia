module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionGuards

/-!
# Mapping typed calls and preserving their local hypotheses
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Assign Judgment readCall readArgs declIndex places
  slots leaves leavesList Leaf readFacts names weakening Instance signature actJ)

abbrev Context := List (String × TypeExpr)
abbrev Facts := List (Context × Call)

variable (s : LanguageDefSymbolMap)

def assumptions (hs : Facts) : Facts := hs.map (Prod.map (mapTypeContext s) (call s))

def leaf (l : Leaf) : Leaf := ⟨mapTypeContext s l.scope,assumptions s l.facts,call s l.call⟩

theorem same_names (Γ : Context) : names (mapTypeContext s Γ) = names Γ := by
  simp [names,mapTypeContext,Function.comp_def]

theorem same_length (Γ : Context) : (mapTypeContext s Γ).length = Γ.length := by
  simp [mapTypeContext]

mutual
theorem one (Γ : Context) (hs : Facts) (p : Judgments.Premise) :
    leaves (mapTypeContext s Γ) (assumptions s hs) (premise s p) =
      (leaves Γ hs p).map (leaf s) := by
  cases p with
  | call => rw [premise,leaves,leaves]; rfl
  | fresh x A ps => rw [premise,leaves,leaves]; exact all ((x,A) :: Γ) hs ps
  | assuming h ps => rw [premise,leaves,leaves]; exact all Γ ((Γ,h) :: hs) ps
  | proving => rw [premise,leaves,leaves]; rfl
termination_by sizeOf p

theorem all (Γ : Context) (hs : Facts) (ps : List Judgments.Premise) :
    leavesList (mapTypeContext s Γ) (assumptions s hs) (ps.map (premise s)) =
      (leavesList Γ hs ps).map (leaf s) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    rw [List.map_cons,leavesList,leavesList,one Γ hs p,all Γ hs ps,List.map_append]
termination_by sizeOf ps
end

theorem premises (r : Inference) :
    slots (inference s r) = (slots r).map (leaf s) :=
  all s [] [] r.premises

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q)

def value (u : P.value) : Q.value := (f.head u.1,u.2.map f.term)

def goal (q : P.goal) : Q.goal := ⟨q.vars,q.hyps.map f.value,f.value q.concl⟩

theorem value_ren (ρ : Nat → Nat) (u : P.value) :
    f.value (actJ P.model P.heads ρ u) = actJ Q.model Q.heads ρ (f.value u) := by
  unfold value actJ
  refine Prod.ext ?_ ?_
  · rfl
  change (u.2.map (Patterns.ren ρ)).map f.term =
    (u.2.map f.term).map (Patterns.ren ρ)
  erw [List.map_map,List.map_map]
  exact List.map_congr_left fun x _ => rename f.symbols ρ x

variable {a : Assign Pattern}

theorem arguments {scope : List String} {ps xs : List Pattern} {As : List TypeExpr}
    (seen : readArgs P.model scope a As ps = some xs) :
    readArgs Q.model scope (assignment f.symbols a) (As.map f.sort) (ps.map f.term) =
      some (xs.map f.term) := by
  induction As generalizing ps xs with
  | nil => cases ps <;> cases seen; rfl
  | cons A As ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      erw [readArgs] at seen
      obtain ⟨x,term,rest⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨ys,more,rfl⟩ := Option.map_eq_some_iff.mp rest
      have image : Q.model.read (f.sort A) scope (assignment f.symbols a) (f.term p) =
          some (f.term x) := (read _ f.operations A scope a p).trans
            (congrArg (Option.map f.term) term)
      erw [List.map_cons,List.map_cons,readArgs,image,ih more]
      rfl

theorem field (i : Fin P.heads.length) :
    places (Q.heads.get (f.head i)) = (places (P.heads.get i)).map f.sort := by
  rw [f.declared]
  exact (List.map_append ..).symm

theorem actual {scope : List String} {c : Call} {u : P.value}
    (seen : readCall P.model P.heads scope a c = some u) :
    readCall Q.model Q.heads scope (assignment f.symbols a) (call f.symbols c) =
      some (f.value u) := by
  erw [readCall] at seen
  obtain ⟨i,found,next⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨vals,values,rfl⟩ := Option.map_eq_some_iff.mp next
  have lookup := f.lookup _ _ found
  have shape := f.field i
  simp only [List.get_eq_getElem] at shape
  unfold call
  erw [readCall]
  dsimp only
  erw [lookup,Option.bind_some,shape,f.arguments values]
  rfl

theorem facts {d : Nat} {hs : Facts} {us : List P.value}
    (seen : readFacts P.model P.heads d a hs = some us) :
    readFacts Q.model Q.heads d (assignment f.symbols a) (assumptions f.symbols hs) =
      some (us.map f.value) := by
  induction hs generalizing us with
  | nil => cases seen; rfl
  | cons h hs ih =>
    obtain ⟨Γ,c⟩ := h
    erw [readFacts] at seen
    obtain ⟨u,first,more⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨vs,rest,rfl⟩ := Option.map_eq_some_iff.mp more
    have mapped : assumptions f.symbols ((Γ,c) :: hs) =
        (mapTypeContext f.symbols Γ,call f.symbols c) :: assumptions f.symbols hs := rfl
    erw [mapped,readFacts,same_names,same_length,f.actual first,ih rest,
      List.map_cons,f.value_ren]
    rfl

#print axioms premises
#print axioms actual
#print axioms facts

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
