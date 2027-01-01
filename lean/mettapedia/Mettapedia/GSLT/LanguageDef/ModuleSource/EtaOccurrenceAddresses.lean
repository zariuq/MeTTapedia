module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mathlib.Data.List.Forall2

/-! # Tracking declared occurrences through binder-slot eta expansion

The same metavariables occur in the same order on each side before and
after eta expansion. Their child addresses can move and their local binder
depths can increase. Collection rekinding preserves each occurrence name.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction CaptureBindingSpec

def tracks (a b : SpineOccurrence) : Prop :=
  a.occurrence.name = b.occurrence.name ∧ a.depth ≤ b.depth

abbrev stream (site : RulePatternSite) := spineOccurrences (fun _ => 0) site
abbrev streams (site : RulePatternSite) := spineOccurrencesList (fun _ => 0) site

private theorem wrapped (site : RulePatternSite) (x : String) (slot : Nat) (path : List Nat) (depth : Nat) :
    stream site path depth (wrapBinders slot (.fvar x)) =
      [⟨⟨x,site,path ++ List.replicate slot 0,captureSpine 0 (depth + slot)⟩,depth + slot,none⟩] := by
  induction slot generalizing path depth with
  | zero => simp [stream,wrapBinders,spineOccurrences]
  | succ n ih =>
    change stream site (path ++ [0]) (depth+1) (wrapBinders n (.fvar x)) = _
    rw [ih]
    simp [List.replicate_succ,List.append_assoc,Nat.add_assoc,Nat.add_comm 1]

private theorem nested (site : RulePatternSite) (ns : List String) (x : Pattern) (path : List Nat) (depth : Nat) :
    stream site path depth (nestBinders ns x) =
      stream site (path ++ List.replicate ns.length 0) (depth+ns.length) x := by
  induction ns generalizing path depth with
  | nil => simp [nestBinders]
  | cons n ns ih =>
    change stream site (path ++ [0]) (depth+1) (nestBinders ns x) = _
    rw [ih]
    simp [List.replicate_succ,List.append_assoc,Nat.add_assoc,Nat.add_comm 1]

private theorem rest_aligned (site : RulePatternSite) (a b : List Nat) {d e : Nat} (le : d ≤ e)
    (first second : CollType) (rest : Option String) :
    List.Forall₂ tracks
      (rest.toList.map (fun x => (⟨⟨x,site,a,captureSpine 0 d⟩,d,some first⟩ : SpineOccurrence)))
      (rest.toList.map (fun x => (⟨⟨x,site,b,captureSpine 0 e⟩,e,some second⟩ : SpineOccurrence))) := by
  cases rest with
  | none => exact .nil
  | some x => exact .cons ⟨rfl,le⟩ .nil

variable (l : LanguageDef.Source) (expanded : List (String × Nat)) (site : RulePatternSite)

mutual
  /-- The complete ordered occurrence traversal is preserved, including
  explicit substitutions, multiple binders, application-head eta expansion
  and collection rests. Paths may start under distinct enclosing prefixes. -/
  theorem eta_tracks (p : Pattern) (slot : Nat) (a b : List Nat) (d e : Nat) (le : d ≤ e) :
      List.Forall₂ tracks (stream site a d p) (stream site b e (etaLong l expanded slot p)) := by
    cases p with
    | bvar => exact .nil
    | fvar x =>
      rw [etaLong,wrapped]
      exact .cons ⟨rfl,show d ≤ e + slot by omega⟩ .nil
    | apply head ps =>
      rw [etaLong]
      split
      · exact scope_tracks ps a b d e le
      · exact args_tracks ps (paramsOf l head) a b d e 0 le
    | lambda name body =>
      exact eta_tracks body (slot-1) (a ++ [0]) (b ++ [0]) (d+1) (e+1) (by omega)
    | multiLambda arity ns body =>
      rw [etaLong]
      split
      · rename_i h
        rw [nested]
        exact eta_tracks body (slot-arity) (a ++ [0]) _ (d+arity) (e+ns.length) (by omega)
      · exact eta_tracks body 0 (a ++ [0]) (b ++ [0]) (d+arity) (e+arity) (by omega)
    | subst x y =>
      exact List.rel_append (eta_tracks x 0 (a ++ [0]) (b ++ [0]) (d+1) (e+1) (by omega))
        (eta_tracks y 0 (a ++ [1]) (b ++ [1]) d e le)
    | collection k xs rest =>
      exact List.rel_append (list_tracks xs a b d e 0 le) (rest_aligned site _ _ le k k rest)
  termination_by structural p
  private theorem args_tracks (ps : List Pattern) (params : List TermParam) (a b : List Nat) (d e j : Nat) (le : d ≤ e) :
      List.Forall₂ tracks (streams site a d j ps) (streams site b e j (etaArguments l expanded params ps)) := by
    cases ps with
    | nil => exact .nil
    | cons x xs =>
      cases params with
      | nil => rw [etaArguments]; exact List.rel_append (eta_tracks x 0 (a ++ [j]) (b ++ [j]) d e le) (args_tracks xs [] a b d e (j+1) le)
      | cons p params =>
        have tail := args_tracks xs params a b d e (j+1) le
        cases p with
        | simple name ty =>
          cases ty with
          | collection actual elem =>
            cases x with
            | collection original ys rest =>
              exact List.rel_append (List.rel_append (list_tracks ys (a ++ [j]) (b ++ [j]) d e 0 le)
                (rest_aligned site _ _ le original actual rest)) tail
            | _ => exact List.rel_append (eta_tracks _ _ (a ++ [j]) (b ++ [j]) d e le) tail
          | _ => rw [etaArguments] <;> first | exact List.rel_append (eta_tracks x _ (a ++ [j]) (b ++ [j]) d e le) tail | simp
        | _ => rw [etaArguments] <;> first | exact List.rel_append (eta_tracks x _ (a ++ [j]) (b ++ [j]) d e le) tail | simp
  termination_by structural ps
  private theorem scope_tracks (ps : List Pattern) (a b : List Nat) (d e : Nat) (le : d ≤ e) :
      List.Forall₂ tracks (streams site a d 0 ps) (streams site b e 0 (etaScope l expanded ps)) := by
    cases ps with
    | nil => exact .nil
    | cons x xs =>
      have tail := list_tracks xs a b d e 1 le
      cases x with
      | fvar name => exact List.rel_append (eta_tracks (.fvar name) ((expanded.lookup name).getD 0) (a ++ [0]) (b ++ [0]) d e le) tail
      | _ => exact List.rel_append (eta_tracks _ 0 (a ++ [0]) (b ++ [0]) d e le) tail
  termination_by structural ps
  private theorem list_tracks (ps : List Pattern) (a b : List Nat) (d e j : Nat) (le : d ≤ e) :
      List.Forall₂ tracks (streams site a d j ps) (streams site b e j (etaList l expanded ps)) := by
    cases ps with
    | nil => exact .nil
    | cons x xs => exact List.rel_append (eta_tracks x 0 (a ++ [j]) (b ++ [j]) d e le) (list_tracks xs a b d e (j+1) le)
  termination_by structural ps
end

#print axioms eta_tracks
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
