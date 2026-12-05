module

public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment
public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalSubstitution
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementSubstitution

/-!
# Scope actions on the external fragment

The external syntax inclusion commutes with renaming, simultaneous
substitution, and telescope lookup. A dependent pair branch lifts a
substitution twice because the branch retains both component variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment

universe u

variable {S : Refinement.Symbols.{u}}

mutual

theorem includeType_rename : ∀ {n m : Nat} (mapping : External.Renaming n m)
    (type : External.TypeExpr (symbols S) n),
    includeType (type.rename mapping) = (includeType type).rename mapping
  | _, _, mapping, .family symbol arguments => by
      simp only [External.TypeExpr.rename, includeType, Refinement.TypeExpr.rename]
      congr 1
      funext i
      exact includeTerm_rename mapping (arguments i)
  | _, _, mapping, .pi domain body => by
      simp only [External.TypeExpr.rename, includeType, Refinement.TypeExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body]
      rfl
  | _, _, mapping, .sigma domain body => by
      simp only [External.TypeExpr.rename, includeType, Refinement.TypeExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body]
      rfl

theorem includeTerm_rename : ∀ {n m : Nat} (mapping : External.Renaming n m)
    (term : External.TermExpr (symbols S) n),
    includeTerm (term.rename mapping) = (includeTerm term).rename mapping
  | _, _, _, .var _ => rfl
  | _, _, mapping, .primitive symbol arguments => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename]
      congr 1
      funext i
      exact includeTerm_rename mapping (arguments i)
  | _, _, mapping, .lam domain body term => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body,
        includeTerm_rename (External.liftRenaming mapping) term]
      rfl
  | _, _, mapping, .app domain body function argument => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body,
        includeTerm_rename mapping function, includeTerm_rename mapping argument]
      rfl
  | _, _, mapping, .pair domain body first second => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body,
        includeTerm_rename mapping first, includeTerm_rename mapping second]
      rfl
  | _, _, mapping, .fst domain body pair => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body,
        includeTerm_rename mapping pair]
      rfl
  | _, _, mapping, .snd domain body pair => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body,
        includeTerm_rename mapping pair]
      rfl
  | _, _, mapping, .sigmaElim domain body motive branch pair => by
      simp only [External.TermExpr.rename, includeTerm, Refinement.TermExpr.rename,
        includeType_rename mapping domain, includeType_rename (External.liftRenaming mapping) body,
        includeType_rename (External.liftRenaming mapping) motive,
        includeTerm_rename (External.liftRenaming (External.liftRenaming mapping)) branch,
        includeTerm_rename mapping pair]
      rfl

end

def includeSubstitution {n m : Nat} (mapping : External.Substitution (symbols S) n m) :
    Refinement.Substitution S n m := fun index => includeTerm (mapping index)

theorem include_liftSubstitution {n m : Nat} (mapping : External.Substitution (symbols S) n m) :
    includeSubstitution (External.liftSubstitution mapping) =
      Refinement.liftSubstitution (includeSubstitution mapping) := by
  funext index
  cases index using Fin.cases with
  | zero => rfl
  | succ index => exact includeTerm_rename Fin.succ (mapping index)

mutual

theorem includeType_substitute : ∀ {n m : Nat} (mapping : External.Substitution (symbols S) n m)
    (type : External.TypeExpr (symbols S) n),
    includeType (type.substitute mapping) = (includeType type).substitute (includeSubstitution mapping)
  | _, _, mapping, .family symbol arguments => by
      simp only [External.TypeExpr.substitute, includeType, Refinement.TypeExpr.substitute]
      congr 1
      funext i
      exact includeTerm_substitute mapping (arguments i)
  | _, _, mapping, .pi domain body => by
      simp only [External.TypeExpr.substitute, includeType, Refinement.TypeExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        include_liftSubstitution]
  | _, _, mapping, .sigma domain body => by
      simp only [External.TypeExpr.substitute, includeType, Refinement.TypeExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        include_liftSubstitution]

theorem includeTerm_substitute : ∀ {n m : Nat} (mapping : External.Substitution (symbols S) n m)
    (term : External.TermExpr (symbols S) n),
    includeTerm (term.substitute mapping) = (includeTerm term).substitute (includeSubstitution mapping)
  | _, _, _, .var _ => rfl
  | _, _, mapping, .primitive symbol arguments => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute]
      congr 1
      funext i
      exact includeTerm_substitute mapping (arguments i)
  | _, _, mapping, .lam domain body term => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        includeTerm_substitute (External.liftSubstitution mapping) term, include_liftSubstitution]
  | _, _, mapping, .app domain body function argument => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        includeTerm_substitute mapping function, includeTerm_substitute mapping argument, include_liftSubstitution]
  | _, _, mapping, .pair domain body first second => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        includeTerm_substitute mapping first, includeTerm_substitute mapping second, include_liftSubstitution]
  | _, _, mapping, .fst domain body pair => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        includeTerm_substitute mapping pair, include_liftSubstitution]
  | _, _, mapping, .snd domain body pair => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        includeTerm_substitute mapping pair, include_liftSubstitution]
  | _, _, mapping, .sigmaElim domain body motive branch pair => by
      simp only [External.TermExpr.substitute, includeTerm, Refinement.TermExpr.substitute,
        includeType_substitute mapping domain, includeType_substitute (External.liftSubstitution mapping) body,
        includeType_substitute (External.liftSubstitution mapping) motive,
        includeTerm_substitute (External.liftSubstitution (External.liftSubstitution mapping)) branch,
        includeTerm_substitute mapping pair, include_liftSubstitution]

end

theorem includeContext_lookup : ∀ {n : Nat} (context : External.ContextExpr (symbols S) n) (index : Fin n),
    includeType (context.lookup index) = (includeContext context).lookup index
  | _, .nil, index => Fin.elim0 index
  | _, .snoc prior type, index => by
      cases index using Fin.cases with
      | zero => exact includeType_rename Fin.succ type
      | succ older =>
          change includeType ((prior.lookup older).rename Fin.succ) =
            ((includeContext prior).lookup older).rename Fin.succ
          rw [includeType_rename, includeContext_lookup prior older]

theorem project_substituteTerm {n m : Nat} (mapping : External.Substitution (symbols S) n m)
    (term : External.TermExpr (symbols S) n) :
    projectTerm ((includeTerm term).substitute (includeSubstitution mapping)) =
      some (term.substitute mapping) := by
  rw [← includeTerm_substitute, project_includeTerm]

end Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment
