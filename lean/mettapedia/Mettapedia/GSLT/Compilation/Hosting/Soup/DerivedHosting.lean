module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.DerivedAdmissible

/-!
# The derived program hosts the presentation as read

`derive` puts each bare taken unknown at each former of a member (`memberHeads`). When every member is headed by
one of those formers, this changes no step of the soup semantics (`derive_soupSource`). Over the term signature of
every accepted language it is so:

* a member is headed when every closed list is empty or a member before a list (`BagFormer.headed_of_isMember`);
  with a third list former, the bag of a list it builds is a member headed by the bag
  (`ExtraList.bag_extra_isMember`, `ExtraList.bag_extra_not_headed`);
* over the term signature, every closed list is (`termLexicon_lists`), and every former of a member is a former of
  the presentation's constructors (`termLexicon_complete`);
* so the derived presentation has the soup semantics of the presentation as read (`termLexicon_soupSource`), and
  its compiled program hosts that semantics (`termHosting`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Reflection (ReflectionProfile)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting

variable {S : Signature}

/-! ## Argument lists of a known arity -/

section Arguments

variable {T : Signature} {Γ : Ctx T}

theorem args_eq_nil {as : List (List T.Srt × T.Srt)} (h : [] = as) (args : Args T as Γ) :
    args = castArgsArity h .nil := by
  subst h
  cases args
  rfl

theorem args_eq_one {s : T.Srt} {as : List (List T.Srt × T.Srt)} (h : [([], s)] = as) (args : Args T as Γ) :
    ∃ t : Term T Γ s, args = castArgsArity h (.cons t .nil) := by
  subst h
  cases args with
  | cons t rest =>
      cases rest
      exact ⟨t, rfl⟩

theorem args_eq_two {s₁ s₂ : T.Srt} {as : List (List T.Srt × T.Srt)} (h : [([], s₁), ([], s₂)] = as)
    (args : Args T as Γ) : ∃ (t₁ : Term T Γ s₁) (t₂ : Term T Γ s₂), args = castArgsArity h (.cons t₁ (.cons t₂ .nil)) := by
  subst h
  cases args with
  | cons t₁ rest =>
      cases rest with
      | cons t₂ rest =>
          cases rest
          exact ⟨t₁, t₂, rfl⟩

end Arguments

/-! ## Members are headed -/

/-- **A member is headed by a former other than the bag and the unit**, when every closed list is empty or a member
before a list. -/
theorem BagFormer.headed_of_isMember {B : BagFormer S}
    (lists : ∀ l : ClosedTerm S B.list, l = B.nilT ∨ ∃ p l', l = B.consT p l')
    {v : ClosedTerm S B.proc} (member : B.IsMember v) : B.Headed v := by
  match v, member with
  | .var var, _ => nomatch var
  | .op (.inr op) _, _ => exact nomatch op.key
  | .op (.inl o) args, member =>
      refine ⟨o, args, rfl, fun same => ?_, fun same => ?_⟩
      · subst same
        obtain ⟨l, rfl⟩ := args_eq_one (T := signature S (noUnknowns S)) B.bag_arity.symm args
        rcases lists l with rfl | ⟨p, l', rfl⟩
        · exact member.2.1 rfl
        · exact member.2.2 p l' rfl
      · subst same
        obtain rfl := args_eq_nil (T := signature S (noUnknowns S)) B.unit_arity.symm args
        exact member.1 rfl

/-! ### A list former other than the empty list and the cons -/

namespace ExtraList

/-- Soups and their member lists. -/
inductive Srt where
  | proc
  | list
  deriving DecidableEq

/-- The bag and its unit; the empty list, the cons, and one more list former. -/
inductive Op : Srt → Type where
  | bag : Op .proc
  | unit : Op .proc
  | nil : Op .list
  | cons : Op .list
  | extra : Op .list

/-- The signature with a third list former. -/
abbrev sig : Signature where
  Srt := Srt
  Op := Op
  arity := fun {s} o => match s, o with
    | _, .bag => [([], .list)]
    | _, .unit => []
    | _, .nil => []
    | _, .cons => [([], .proc), ([], .list)]
    | _, .extra => []

/-- Its bag former. -/
abbrev former : BagFormer sig := ⟨.proc, .list, .bag, .nil, .cons, .unit, rfl, rfl, rfl, rfl⟩

/-- The list built by the third former. -/
def extraT : ClosedTerm sig former.list := .op (.inl Op.extra) .nil

/-- **Negative**: the bag of that list is a member, -/
theorem bag_extra_isMember : former.IsMember (former.bagT extraT) := by
  refine ⟨fun same => former.unitT_ne_bagT _ same.symm, fun same => ?_, fun p l same => ?_⟩
  · have lists := former.bagT_injective same
    cases lists
  · have lists := former.bagT_injective same
    cases lists

/-- and it is headed by the bag. -/
theorem bag_extra_not_headed : ¬ former.Headed (former.bagT extraT) := by
  rintro ⟨o, args, same, notBag, -⟩
  exact notBag (Sum.inl.inj (Term.op.inj same).1).symm

end ExtraList

/-! ## The derived bag former and the formers of members -/

section Lexicon

variable [DecidableEq S.Srt] (X : Lexicon S)

/-- **The derived bag former**: the lexicon's lists, and the formers of the presentation's bag and unit at the soup
sort. -/
theorem formerFrom_spec {shape : Shape} {B : BagFormer S} (h : formerFrom X shape = some B) :
    ∃ (proc : S.Srt) (bag unit : S.Op proc) (h₁ : S.arity bag = [([], X.list)]) (h₂ : S.arity X.nil = [])
      (h₃ : S.arity X.cons = [([], proc), ([], X.list)]) (h₄ : S.arity unit = []),
      B = ⟨proc, X.list, bag, X.nil, X.cons, unit, h₁, h₂, h₃, h₄⟩ ∧ X.sort shape.soupSort = some proc ∧
        X.former shape.bag = some ⟨proc, bag⟩ ∧ X.former shape.unit = some ⟨proc, unit⟩ := by
  unfold formerFrom at h
  split at h
  · rename_i proc sb bag su unit sortEq bagEq unitEq
    split at h
    · rename_i hb
      split at h
      · rename_i hu
        dsimp only at h
        split at h
        · rename_i h₁
          split at h
          · rename_i h₂
            split at h
            · rename_i h₃
              split at h
              · rename_i h₄
                cases h
                subst hb hu
                exact ⟨_, _, _, h₁, h₂, h₃, h₄, rfl, sortEq, bagEq, unitEq⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **A former of a member**: the lexicon's former of a constructor other than the bag and the unit, at the soup
sort. -/
theorem mem_memberHeads {L : LanguageDef} {shape : Shape} {proc : S.Srt} {o : S.Op proc} {g : GrammarRule}
    (inside : g ∈ L.terms) (notBag : g.label ≠ shape.bag) (notUnit : g.label ≠ shape.unit)
    (former : X.former g.label = some ⟨proc, o⟩) : o ∈ memberHeads X L shape proc := by
  refine List.mem_filterMap.mpr ⟨g, inside, ?_⟩
  have labels : (g.label == shape.bag || g.label == shape.unit) = false := by
    simp [notBag, notUnit]
  simp only [labels, Bool.false_eq_true, ↓reduceIte, former, ↓reduceDIte]

/-- Whenever the presentation is derived, it is read. -/
theorem readPresentation_of_derive {L : LanguageDef} {profile : ReflectionProfile} {K : Similarity S}
    {P : Presentation S} (derived : derive X L profile K = some P) :
    ∃ Q, readPresentation X L profile K = some Q := by
  unfold derive at derived
  unfold readPresentation
  cases h : readAll X L profile with
  | none => rw [h] at derived; cases derived
  | some read => exact ⟨_, rfl⟩

end Lexicon

/-! ## Over the term signature -/

section TermSignature

variable (L : LanguageDef) (shape : Shape)

/-- The former of a label at its sort. -/
theorem termFormer_eq {s c : String} (hs : IsTermSort L (some s) = true) (hc : IsTermFormer L s c = true) :
    termFormer L shape c = some ⟨⟨some s, hs⟩, ⟨c, hc⟩⟩ := by
  have found := hc
  unfold IsTermFormer at found
  cases lookup : ctor? L c with
  | none =>
      rw [lookup] at found
      cases found
  | some g =>
      rw [lookup] at found
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at found
      obtain ⟨category, -⟩ := found
      subst category
      rw [termFormer, lookup]
      exact dite_eq_left hc

/-- **Every closed list of the term signature is empty or a member before a list.** -/
theorem termLexicon_lists {B : BagFormer (termSignature L shape)}
    (former : formerFrom (termLexicon L shape) shape = some B) :
    ∀ l : ClosedTerm (termSignature L shape) B.list, l = B.nilT ∨ ∃ p l', l = B.consT p l' := by
  obtain ⟨proc, bag, unit, h₁, h₂, h₃, h₄, rfl, -, -, -⟩ := formerFrom_spec _ former
  intro l
  match l with
  | .var var => nomatch var
  | .op (.inr op) _ => exact nomatch op.key
  | .op (.inl false) args =>
      left
      obtain rfl := args_eq_nil (T := signature _ (noUnknowns _)) h₂.symm args
      rfl
  | .op (.inl true) args =>
      right
      obtain ⟨p, l', rfl⟩ := args_eq_two (T := signature _ (noUnknowns _)) h₃.symm args
      exact ⟨p, l', rfl⟩

/-- **Over the term signature, every member is headed by a former of a member.** -/
theorem termLexicon_complete (B : BagFormer (termSignature L shape))
    (former : formerFrom (termLexicon L shape) shape = some B) :
    ∀ v : ClosedTerm (termSignature L shape) B.proc, B.IsMember v →
      ∃ o ∈ memberHeads (termLexicon L shape) L shape B.proc, ∃ args,
        v = Term.op (S := signature (termSignature L shape) (noUnknowns _)) (.inl o) args := by
  have lists := termLexicon_lists L shape former
  obtain ⟨proc, bag, unit, h₁, h₂, h₃, h₄, rfl, sortEq, bagEq, unitEq⟩ := formerFrom_spec _ former
  intro v member
  obtain ⟨o, args, rfl, notBag, notUnit⟩ := BagFormer.headed_of_isMember lists member
  refine ⟨o, ?_, args, rfl⟩
  change (if h : IsTermSort L (some shape.soupSort) = true then some ⟨some shape.soupSort, h⟩ else none) =
    some proc at sortEq
  split at sortEq
  · rename_i hs
    cases sortEq
    obtain ⟨c, hc⟩ := o
    have bagLabel := termLabel_termFormer L shape bagEq
    have unitLabel := termLabel_termFormer L shape unitEq
    have found := hc
    unfold IsTermFormer at found
    cases lookup : ctor? L c with
    | none =>
        rw [lookup] at found
        cases found
    | some g =>
        obtain ⟨inside, label⟩ := ctor?_mem L lookup
        refine mem_memberHeads _ inside (fun same => notBag ?_) (fun same => notUnit ?_) ?_
        · exact Subtype.ext ((label.symm.trans same).trans (Option.some.inj bagLabel).symm)
        · exact Subtype.ext ((label.symm.trans same).trans (Option.some.inj unitLabel).symm)
        · rw [label]
          exact termFormer_eq L shape hs hc
  · cases sortEq

variable {L shape}

/-- **Over its term signature, the derived presentation of every accepted language has the soup semantics of the
presentation as read.** -/
theorem termLexicon_soupSource {profile : ReflectionProfile} (accepted : verdict L = .accepted shape)
    {P Q : Presentation (termSignature L shape)}
    (derived : derive (termLexicon L shape) L profile (syntactic _) = some P)
    (read : readPresentation (termLexicon L shape) L profile (syntactic _) = some Q) :
    soupSource P = soupSource Q :=
  derive_soupSource (termLexicon L shape) accepted (termLexicon_complete L shape) derived read

/-- **The derived program hosts the presentation as read**, for every accepted language over its term signature. -/
noncomputable def termHosting {profile : ReflectionProfile} (accepted : verdict L = .accepted shape)
    {P Q : Presentation (termSignature L shape)}
    (derived : derive (termLexicon L shape) L profile (syntactic _) = some P)
    (read : readPresentation (termLexicon L shape) L profile (syntactic _) = some Q) :
    WeakCorrespondence (soupSource Q) (soupTarget P) :=
  termLexicon_soupSource accepted derived read ▸ soupHosting P (termLexicon_admissible L shape accepted derived)

end TermSignature

#print axioms args_eq_nil
#print axioms args_eq_one
#print axioms args_eq_two
#print axioms BagFormer.headed_of_isMember
#print axioms ExtraList.bag_extra_isMember
#print axioms ExtraList.bag_extra_not_headed
#print axioms formerFrom_spec
#print axioms mem_memberHeads
#print axioms readPresentation_of_derive
#print axioms termFormer_eq
#print axioms termLexicon_lists
#print axioms termLexicon_complete
#print axioms termLexicon_soupSource
#print axioms termHosting

end Mettapedia.GSLT.Compilation.Hosting.Soup
