module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedValueCodes

/-!
# Reading a native pattern under a varying assignment on codes

Recursive calls descend through the actual syntax. Binder depths
change at lambda, multiple abstraction and explicit substitution.
The collection rule requires the same resolved remainder as the
pattern model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax PatternCode PatternCode.CodeComputable'
open EngineCoded (allSome allSome_cons allSome_computable instantiateBVar_computable zip_zeros)
open EngineCoded.Schematic (mapOf bindOf)
open IncomingNames (abstractOver)
open FormationLaws.Patterns (term terms build use)
open Substitution (instantiateBVar)

abbrev Caller := Nat × Values
abbrev Replies := List (Option Pattern)

def read (ctx : Caller) (p : Pattern) := term ctx.1 (Family.assign ctx.2) p

def subterms (ctx : Caller) (p : Pattern) : List (Caller × Pattern) :=
  (underCalls (· + ·) ctx.1 p).map fun child => ((child.1,ctx.2),child.2)

theorem subterms_computable : CodeComputable₂ subterms :=
  list_map ((underCalls_codeComputable Primrec.nat_add.to_comp).comp (pair (fst.comp fst) snd))
    (pair (pair (fst.comp snd) (snd.comp (fst.comp fst))) (snd.comp snd))

theorem descend (ctx : Caller) (p : Pattern) :
    ∀ x ∈ subterms ctx p, patternCode x.2 < patternCode p := by
  intro x mem
  obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp mem
  exact underCalls_smaller _ _ _ entry hit

def combine (ctx : Caller) (p : Pattern) (rs : Replies) : Option Pattern :=
  match p with
  | .bvar i => if i < ctx.1 then some (.bvar i) else none
  | .fvar x => use ctx.1 (Family.assign ctx.2) x
  | .apply op _ => (allSome rs).bind (build op)
  | .lambda _ _ => (rs.getD 0 none).map (.lambda none)
  | .multiLambda k _ _ => (rs.getD 0 none).map (abstractOver k)
  | .subst _ _ =>
    (rs.getD 0 none).bind fun body =>
      (rs.getD 1 none).map fun arg => instantiateBVar arg body
  | .collection k _ rest =>
    if rest.isNone then ((allSome rs).map fun ys => .collection k ys none) else none

theorem many (ctx : Caller) (ps : List Pattern) :
    terms ctx.1 (Family.assign ctx.2) ps = allSome (ps.map (read ctx)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [terms, List.map_cons,allSome_cons,ih]
    rfl

theorem node (ctx : Caller) (p : Pattern) :
    read ctx p = combine ctx p ((subterms ctx p).map (fun c => read c.1 c.2)) := by
  have pieces (xs : List Pattern) :
      ((subterms ctx (.apply "" xs)).map fun c => read c.1 c.2) = xs.map (read ctx) := by
    simp [subterms,underCalls,partBinders,parts,zip_zeros,Function.comp_def]
  obtain ⟨d,a⟩ := ctx
  cases p with
  | bvar i | fvar i => rfl
  | apply op xs =>
    change (terms d (Family.assign a) xs).bind (build op) =
      (allSome ((subterms (d,a) (.apply "" xs)).map fun c => read c.1 c.2)).bind (build op)
    rw [pieces,many (d,a)]
  | lambda b t | multiLambda _ _ t | subst t _ =>
    simp [read,term,combine,subterms,underCalls,parts,partBinders,Nat.add_comm]
  | collection k xs rest =>
    cases rest with
    | some => rfl
    | none =>
      change (terms d (Family.assign a) xs).map _ =
        (allSome ((subterms (d,a) (.apply "" xs)).map fun c => read c.1 c.2)).map _
      rw [pieces,many (d,a)]

abbrev Inputs := Caller × Pattern × Replies

theorem combine_computable :
    CodeComputable fun z : Inputs => combine z.1 z.2.1 z.2.2 := by
  have success := allSome_computable.comp (snd.comp (snd : CodeComputable fun z : Inputs => z.2))
  have first : CodeComputable fun z : Inputs => z.2.2.getD 0 none :=
    list_getD none (snd.comp snd) (const 0)
  have last : CodeComputable fun z : Inputs => z.2.2.getD 1 none :=
    list_getD none (snd.comp snd) (const 1)
  have openBody := bindOf (fun z body =>
      (z.2.2.getD 1 none).map fun arg => instantiateBVar arg body) first
    (mapOf _ (last.comp fst) (instantiateBVar_computable.comp (pair snd (snd.comp fst))))
  refine (casesOn (pattern := fun z : Inputs => z.2.1)
    (onBVar := fun z i => if i < z.1.1 then some (.bvar i : Pattern) else none)
    (onFVar := fun z x => use z.1.1 (Family.assign z.1.2) x)
    (onApply := fun z op _ => (allSome z.2.2).bind (build op))
    (onLambda := fun z _ _ => (z.2.2.getD 0 none).map (.lambda none))
    (onMultiLambda := fun z n _ _ => (z.2.2.getD 0 none).map (abstractOver n))
    (onSubst := fun z _ _ => (z.2.2.getD 0 none).bind fun body =>
      (z.2.2.getD 1 none).map fun arg => instantiateBVar arg body)
    (onCollection := fun z k _ rest =>
      if rest.isNone then ((allSome z.2.2).map fun ys => .collection k ys none) else none)
    (fst.comp snd)
    ((CodeComputable.ite (nat_lt snd (fst.comp (fst.comp fst))) (option_some (bvar snd)) option_none).of_eq
      fun _ => by simp)
    (use_computable.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp (fst.comp fst)) snd)))
    (bindOf _ (success.comp fst) (build_computable.comp (pair (fst.comp (snd.comp fst)) snd)))
    (mapOf _ (first.comp fst) (lambda (const none) snd))
    (mapOf _ (first.comp fst) (abstraction.comp (pair (fst.comp (snd.comp fst)) snd)))
    (openBody.comp fst)
    (CodeComputable.ite (EngineCoded.Schematic.optionStringIsNone.comp (snd.comp (snd.comp snd)))
      (mapOf _ (success.comp fst) (collection (fst.comp (snd.comp fst)) snd (const none))) option_none)).of_eq ?_
  rintro ⟨ctx,p,rs⟩
  cases p <;> rfl

theorem read_computable : CodeComputable₂ read :=
  CodeComputable'.structural node descend subterms_computable combine_computable

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
