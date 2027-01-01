module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingReader

/-! # When an explicit binding declaration is already stable

Stability is checked at each authored occurrence: the same variable is
found, its destination is the same address, and every supplied dependency
argument is fixed by the additional local weakening. Public acceptance of
an already canonical explicit row is precisely its declaration admission.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding Substitution

def stableAt (l : LanguageDef.Source) (r : RewriteRule) (side : End) (row : MetavariableOccurrence) : Prop :=
  ∃ a b, (a,b) ∈ table l r side ∧ a.occurrence.path = row.path ∧ a.occurrence.name = row.name ∧
    b.occurrence.path = row.path ∧ ∀ t ∈ row.arguments, liftBVars 0 (b.depth-a.depth) t = t

def stable (l : LanguageDef.Source) (r : RewriteRule) (row : MetavariableOccurrence) : Prop :=
  match row.site with | .left => stableAt l r .left row | .right => stableAt l r .right row | .premise .. => False

private theorem fixed_side (l : LanguageDef.Source) (r : RewriteRule) (side : End) (row : MetavariableOccurrence) :
    relocateAt? l r side row = some row ↔ stableAt l r side row := by
  constructor
  · intro retained
    rw [relocateAt?_eq] at retained
    cases read : forward? l r side row.path with
    | none => simp [read] at retained
    | some ab =>
      obtain ⟨a,b⟩ := ab
      have at_ : a.occurrence.path = row.path := eq_of_beq (List.find?_some (p := fun v : SpineOccurrence × SpineOccurrence => v.1.occurrence.path == row.path) read)
      refine ⟨a,b,List.mem_of_find?_eq_some read,at_,?_⟩
      simp only [read,bind,Option.bind] at retained
      split at retained
      · rename_i same
        have eq := Option.some.inj retained
        have path := congrArg MetavariableOccurrence.path eq
        have args := congrArg MetavariableOccurrence.arguments eq
        exact ⟨(eq_of_beq same).symm,path,List.map_eq_self_iff.mp args⟩
      · contradiction
  · rintro ⟨a,b,member,src,name,dst,args⟩
    have read := src ▸ (lookup_pair member).1
    rw [relocateAt?_eq,read]
    simp [name,dst,List.map_eq_self_iff.mpr args]

theorem fixed_iff (l : LanguageDef.Source) (r : RewriteRule) (row : MetavariableOccurrence) :
    relocate? l r row = some row ↔ stable l r row := by
  cases h : row.site with
  | left => simpa [h,relocate?,stable] using fixed_side l r .left row
  | right => simpa [h,relocate?,stable] using fixed_side l r .right row
  | premise => simp [h,relocate?,stable]

private theorem mapM_self_iff {α : Type} (f : α → Option α) (xs : List α) :
    xs.mapM f = some xs ↔ ∀ x ∈ xs, f x = some x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,List.cons.injEq]
    constructor
    · rintro ⟨a,atX,ys,atTail,eq,rfl⟩
      subst a
      intro q mem
      exact (List.mem_cons.mp mem).elim (fun h => h ▸ atX) ((ih.mp atTail) q)
    · intro all
      exact ⟨x,all x List.mem_cons_self,xs,ih.mpr (fun z hz => all z (List.mem_cons_of_mem _ hz)),rfl,rfl⟩

theorem stable_declaration_iff (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec) :
    relocateSpec? l r d = some d ↔ ∀ old ∈ d.occurrences, stable l r old := by
  rw [relocateSpec?_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨ys,each,eq⟩
    obtain rfl := congrArg RuleBindingSpec.occurrences eq
    exact fun e mem => (fixed_iff l r e).mp ((mapM_self_iff _ _).mp each e mem)
  · intro all
    exact ⟨d.occurrences,(mapM_self_iff _ _).mpr (fun e mem => (fixed_iff l r e).mpr (all e mem)),rfl⟩

theorem canonical_explicit_iff (grammar : LanguageDef.Source) (sigs : List LogicRelationDecl)
    {r : RewriteRule} {d : RuleBindingSpec} (given : r.bindings = some d) (canonical : r.eraseBinderMetadata = r) :
    CheckedBindingRead.rewrite sigs grammar r = .ok r ↔ admittedFor r d = true ∧ dependencySortsDeclared grammar d = true := by
  have fixed : CheckedBindingRead.alreadySpecified r = true := by simp [CheckedBindingRead.alreadySpecified,canonical,given]
  have restore : {r with bindings := some d} = r := by rw [←given]
  cases a : admittedFor r d <;> cases b : dependencySortsDeclared grammar d <;>
    simp [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,fixed,given,CheckedBindingRead.valid,a,b,restore,
      bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

#print axioms stable_declaration_iff
#print axioms canonical_explicit_iff
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
