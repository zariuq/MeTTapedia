module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagTemplates

/-!
# Transport of reaction witnesses under a renaming of ambient names

The values stored by a match are local to their capture sites.
A change of the surrounding restrictions acts below those sites.
At each use the additional weakening commutes with the change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match MatchSpec
open CanonicalBags (liftIndex)
open Substitution (liftBVars)

def move (r : RewriteRule) (ρ : ℕ → ℕ) (bs : Bindings) : Bindings :=
  bs.map fun pair => (pair.1,rename (liftIndex ((captures r pair.1).getD 0) ρ) pair.2)

variable {language : LanguageDef.Source} {b : Block} {r : RewriteRule}
    {n : ℕ} {ty : TypeExpr} {p t : Pattern} {ps ts : List Pattern} {params : List TermParam}
    {first second bs : Bindings}

theorem find_move (r : RewriteRule) (ρ : ℕ → ℕ) (bs : Bindings) (key : String) :
    (move r ρ bs).find? (·.1 == key) =
      (bs.find? (·.1 == key)).map (fun pair =>
        (pair.1,rename (liftIndex ((captures r pair.1).getD 0) ρ) pair.2)) := by
  simp only [move,List.find?_map]
  rfl

theorem merge_move (r : RewriteRule) (ρ : ℕ → ℕ) (ok : mergeBindings first second = some bs) :
    mergeBindings (move r ρ first) (move r ρ second) = some (move r ρ bs) := by
  have unfold (initial : Bindings) (item : String × Pattern) (rest : Bindings) :
      mergeBindings initial (item :: rest) =
        (match initial.find? (fun p : String × Pattern => p.1 == item.1) with
         | none => some (item :: initial)
         | some (_,x) => if x == item.2 then some initial else none).bind
          (fun next => mergeBindings next rest) := by
    cases item
    rfl
  induction second generalizing first with
  | nil =>
    simp [mergeBindings] at ok
    cases ok
    rfl
  | cons pair more ih =>
    obtain ⟨key,value⟩ := pair
    rw [unfold] at ok
    rw [show move r ρ ((key,value)::more) =
      (key,rename (liftIndex ((captures r key).getD 0) ρ) value) :: move r ρ more from rfl,unfold,find_move]
    cases found : first.find? (·.1 == key) with
    | none =>
      rw [found] at ok
      exact ih (first := (key,value)::first) ok
    | some pair =>
      obtain ⟨k,y⟩ := pair
      have keyHit := List.find?_some found
      have same : k = key := beq_iff_eq.mp keyHit
      subst k
      rw [found] at ok
      by_cases eq : y = value
      · subst y
        simp only [Option.map_some,beq_self_eq_true,↓reduceIte,Option.bind_some] at ok ⊢
        exact ih ok
      · simp [eq] at ok

theorem below_succ (n : ℕ) (ρ : ℕ → ℕ) :
    liftIndex 1 (liftIndex n ρ) = liftIndex (n+1) ρ := by
  funext i
  simp only [liftIndex]
  split_ifs <;> try omega
  rw [show i - 1 - n = i - (n+1) by omega]
  omega

private theorem moved_splice {k n : ℕ} (le : k ≤ n) (ρ : ℕ → ℕ) (v : Pattern) :
    rename (liftIndex n ρ) (liftBVars 0 (n-k) v) =
      liftBVars 0 (n-k) (rename (liftIndex k ρ) v) := by
  apply rename_liftBVars_zero
  intro i
  simp only [liftIndex]
  split_ifs <;> try omega
  rw [show i + (n-k) - n = i-k by omega]
  omega

mutual
  theorem Shape.match_move {n : ℕ} {ty : TypeExpr} {p t : Pattern} {bs : Bindings}
      (schema : Shape language b r true n ty p)
      (hit : MatchRel p t bs) (ρ : ℕ → ℕ) :
      MatchRel p (rename (liftIndex n ρ) t) (move r ρ bs) := by
    cases schema with
    | slot site =>
      obtain ⟨k,where_,_,eq⟩ := site.place
      obtain rfl := eq rfl
      cases hit
      simp only [move,List.map_cons,List.map_nil,where_,Option.getD_some]
      exact .fvar
    | bound small =>
      cases hit
      rw [rename_bvar,show liftIndex n ρ _ = _ from ite_eq_left small]
      exact .bvar
    | node _ _ args =>
      cases hit with
      | apply values len =>
        rw [rename_apply]
        exact .apply (args.match_move values ρ) (by simpa)
    | bind body =>
      cases hit with
      | lambda inner =>
        rw [rename_lambda,below_succ]
        exact .lambda (body.match_move inner ρ)
    | parallel no => contradiction
  termination_by sizeOf p

  theorem Fields.match_move {n : ℕ} {params : List TermParam} {ps ts : List Pattern} {bs : Bindings}
      (schema : Fields language b r true n params ps)
      (hit : MatchArgsRel ps ts bs) (ρ : ℕ → ℕ) :
      MatchArgsRel ps (ts.map (rename (liftIndex n ρ))) (move r ρ bs) := by
    cases schema with
    | nil => cases hit; exact .nil
    | cons _ _ field more =>
      cases hit with
      | cons head tail merge =>
        exact .cons (field.match_move head ρ) (more.match_move tail ρ) (merge_move r ρ merge)
  termination_by sizeOf ps
end

private theorem erase_map (f : Pattern → Pattern) : ∀ (xs : List Pattern) (i : ℕ),
    (xs.map f).eraseIdx i = (xs.eraseIdx i).map f
  | [],_ => by simp
  | _::_,0 => by simp
  | _::xs,i+1 => by simp [erase_map f xs i]

theorem Terms.match_move (schema : Terms language b r true 0 ps)
    {rest : String} (root : captures r rest = some 0)
    (hit : MatchBagRel ps (some rest) .hashBag ts bs) (ρ : ℕ → ℕ) :
    MatchBagRel ps (some rest) .hashBag (ts.map (rename ρ)) (move r ρ bs) := by
  induction ps generalizing ts bs with
  | nil =>
    cases hit
    simp only [move,List.map_cons,List.map_nil,root,Option.getD_some,liftIndex_zero,rename_collection]
    exact .nilRest
  | cons p ps ih =>
    cases schema with
    | cons first more =>
      cases hit with
      | cons i hi head tail merge =>
        have moved := first.match_move head ρ
        rw [liftIndex_zero] at moved
        refine .cons i (by simpa) (by simpa using moved) ?_ (merge_move r ρ merge)
        rw [erase_map]
        exact ih more tail

variable {input : Bool}

mutual
  theorem Shape.result_move {n : ℕ} {ty : TypeExpr} {p : Pattern}
      (schema : Shape language b r input n ty p) (bs : Bindings) (ρ : ℕ → ℕ) :
      applyBindingsScoped (ReferenceStep.captureSites r) (move r ρ bs) n p =
      rename (liftIndex n ρ) (applyBindingsScoped (ReferenceStep.captureSites r) bs n p) := by
    cases schema with
    | @slot _ _ key site =>
      obtain ⟨k,cap,le,_⟩ := site.place
      rw [applyBindingsScoped,applyBindingsScoped,find_move]
      cases found : bs.find? (·.1 == key) with
      | none => rfl
      | some pair =>
        obtain ⟨x,v⟩ := pair
        have keyHit := List.find?_some found
        have eq : x = key := beq_iff_eq.mp keyHit
        subst x
        change captureDepth key 0 (ReferenceStep.captureSites r) = some k at cap
        simp only [Option.map_some,captures,cap,Option.getD_some]
        exact (moved_splice le ρ v).symm
    | bound low =>
      simp only [applyBindingsScoped,rename_bvar,liftIndex,ite_eq_left low]
    | node _ _ args =>
      rw [applyBindingsScoped,applyBindingsScoped,rename_apply,applyBindingsScopedList_eq_map,
        applyBindingsScopedList_eq_map,args.result_move]
    | bind body =>
      rw [applyBindingsScoped,applyBindingsScoped,rename_lambda,below_succ,body.result_move]
    | parallel _ rows =>
      simp only [applyBindingsScoped,restSplice,List.append_nil,applyBindingsScopedList_eq_map,
        rename_collection,rows.result_move]
  termination_by sizeOf p

  theorem Fields.result_move {n : ℕ} {params : List TermParam} {ps : List Pattern}
      (schema : Fields language b r input n params ps) (bs : Bindings) (ρ : ℕ → ℕ) :
      ps.map (applyBindingsScoped (ReferenceStep.captureSites r) (move r ρ bs) n) =
      (ps.map (applyBindingsScoped (ReferenceStep.captureSites r) bs n)).map (rename (liftIndex n ρ)) := by
    cases schema with
    | nil => rfl
    | cons _ _ field more =>
      simp only [List.map_cons,field.result_move,more.result_move]
  termination_by sizeOf ps

  theorem Terms.result_move {n : ℕ} {ps : List Pattern}
      (schema : Terms language b r input n ps) (bs : Bindings) (ρ : ℕ → ℕ) :
      ps.map (applyBindingsScoped (ReferenceStep.captureSites r) (move r ρ bs) n) =
      (ps.map (applyBindingsScoped (ReferenceStep.captureSites r) bs n)).map (rename (liftIndex n ρ)) := by
    cases schema with
    | nil => rfl
    | cons field more =>
      simp only [List.map_cons,field.result_move,more.result_move]
  termination_by sizeOf ps
end

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
