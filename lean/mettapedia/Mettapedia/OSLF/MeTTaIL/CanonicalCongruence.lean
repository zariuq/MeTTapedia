module

public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-!
# Congruence on canonical subjects

Repetitions may compare open values. On canonical inputs, the
comparison in a fixed matching procedure is exact even for a nonlinear
head. A context selects a subterm, so the same reasoning applies
again at every depth of the derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence

open Syntax Match MatchedOccurrences

theorem canonical_match {s : Pattern} {r : RewriteRule} {bs : Bindings}
    (plain : leftByCapture r) (clean : s.hasCanonicalBinderMetadata)
    (hit : bs ∈ matchRule r s) : Canonical.Values bs := by
  apply (Canonical.matching Canonical.identity [] 0 r.left s clean).values
  have same := Fixed.at_capture plain s .literal
  rw [←Inputs.left_literal, same] at hit
  exact hit

theorem canonical_subterm {r : RewriteRule} {bs : Bindings} {s : Pattern} {x : String}
    (vals : Canonical.Values bs) (read : known r x bs = some s) : s.hasCanonicalBinderMetadata := by
  unfold known at read
  rw [applyBindingsMoved?] at read
  cases h : bs.find? (fun v => v.1 == x) with
  | none => simp [h] at read; subst s; rfl
  | some entry =>
    have clean := vals entry (List.mem_of_find?_eq_some h)
    rcases entry with ⟨y,v⟩
    simp only [h] at read
    split at read
    · exact Canonical.move clean read
    · cases read; exact clean

def Covered (l : LanguageDef.Source) : Prop :=
  ∀ r ∈ l.rewrites, (r.premises = [] ∧ leaf r) ∨ accepts r

theorem within {l : LanguageDef.Source} {env : Engine.RelationEnv} {input : Inputs} (output : Inputs)
    (profile : ReferenceProfile l) (ok : Covered l) {w : Witness} {a b : Pattern}
    (inside : a.hasCanonicalBinderMetadata) (valid : input.StepValid env l a w b) :
    output.StepValid env l a w b := by
  refine moveWithin (domain := fun s => s.hasCanonicalBinderMetadata) output profile ?_ inside valid
  intro r here
  have plain := ruleAligned_leftByCapture (profile r here)
  suffices (r.premises = [] ∧ leaf r) ∨
      ∃ x y, r.premises = [subterm x y] ∧ place r x y ∧ r.left.freeFvarNames.Nodup by
    rcases this with ⟨empty,decl⟩ | ⟨x,y,one,pos,linear⟩
    · refine .inl fun s canonical => leaf_agreement plain empty decl ?_ ?_ <;>
        rw [identical (s := s) (r := r) (.inr plain) (.inl canonical)]
    · exact .inr ⟨x,y,one,pos,linear,fun _ clean _ hit _ =>
        canonical_subterm (canonical_match plain clean hit)⟩
  rcases ok _ here with h | h
  · exact .inl h
  obtain ⟨linear,h | ⟨x,y,one,pos⟩⟩ := form h
  · exact .inl h
  · exact .inr ⟨x,y,one,pos,linear⟩

theorem canonical_iff (env : Engine.RelationEnv) {l : LanguageDef.Source} {s t : Pattern}
    (profile : ReferenceProfile l) (ok : Covered l) (clean : s.hasCanonicalBinderMetadata) :
    ContextualStep.Step (ContextualStep.engineBasePremises env) l s t ↔ Step env l s t :=
  (contextualStep_iff_step env l profile).trans
    (exists_congr fun _ => ⟨within .schematic profile ok clean, within .literal profile ok clean⟩)

#print axioms canonical_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence
