module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Specialization
import all Mettapedia.GSLT.Compilation.Hosting.Soup.Specialization
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
import all Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
public import Mettapedia.GSLT.LanguageDef.ReflectionExtension
import all Mettapedia.GSLT.LanguageDef.ReflectionExtension
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.Defs
/-!
# Deriving the soup presentation from the language definition

`derive` reads a language definition with its reflection profile into a typed soup presentation over a term
signature, through a lexicon of that signature (`Lexicon`: its sorts and formers by the presentation's names, the
member lists of the soup, the former of a dropped quote). Nothing in it names a language.

* The **bag former** (`formerFrom`) is the presentation's bag, its unit and the lexicon's member lists, each arity
  checked.
* Each **reaction** (`readFrom`) gets a frame of its own unknowns, in the order they first stand in its taken
  members, each at the context and sort of its position (`frameOf`): under an abstraction of the signature that
  binds a name and its twin, the unknown gets both. Members are read (`toRaw`) and typed (`typed`) against the
  signature's arities; `drop (quote P)` is the dropped quote of `P`; `p[@q/x]` is the unknown
  `p` at `@q` and at the twin of `@q`, which is `q` when the profile reads the rule's substitution reflectively and
  the dropped quote of `q` otherwise.
* A taken member that is a bare unknown ranges over members: the derived presentation has one reaction for each
  former of a member at it (`ReadReaction.specializations` at `memberHeads`, by `specializeAll`). The presentation
  with each reaction as read is `readPresentation`.
* The **similarity** of the knowledge is the term model's, given with the signature.

**The reflective calculus comes out as the hand-written placement** (`rho_derived_text`): with the reflective
profile, the derived program prints as the compiled hand-written presentation `rhoTyped`, whose program is
`ByInstantiation.program`. With the empty profile the produced atom is `p⟨@q, *@q⟩` instead (`rho_ordinary_text`): the
ordinary substitution, which the separating program of `Mechanisms` tells apart.

**A first-order presentation needs no given signature** (`termSignature`, `termLexicon`): its sorts and constructors
are the signature. Prefix CCS compiles to one rule for each of its two reactions, heating and clearing
(`ccsPrefix_derived_text`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Reflection (ReflectionProfile)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open Interface.Frames (Frame)

/-! ## Lexicons -/

/-- **A lexicon of a term signature**: its sorts and formers by the presentation's names, the sort of member lists
with its two formers, and the former of a dropped quote. -/
structure Lexicon (S : Signature) where
  sort : String → Option S.Srt
  former : String → Option (Σ s : S.Srt, S.Op s)
  list : S.Srt
  nil : S.Op list
  cons : S.Op list
  dropQuote : Option (Σ s : S.Srt, S.Op s)

/-- **A member with its formers read**: an unknown with arguments, a former with arguments, or an abstraction.
An unknown with no arguments stands at its own context. -/
inductive Raw (S : Signature) where
  | unknown (name : String) (args : List (Raw S))
  | former (s : S.Srt) (o : S.Op s) (args : List (Raw S))
  | abstraction (body : Raw S)

/-! ## Reading members -/

section Reading

variable {S : Signature} (X : Lexicon S) (twins : List TwinPair) (reflective : Bool)

mutual
  /-- **Read a member.** -/
  def toRaw : Pattern → Option (Raw S)
    | .fvar x => some (.unknown x [])
    | .lambda _ body => (toRaw body).map .abstraction
    | .apply c args =>
        match twins.find? (·.drop == c) with
        | some pair => dropped pair args
        | none =>
            match X.former c with
            | some ⟨s, o⟩ => (toRawList args).map (.former s o)
            | none => none
    | .subst (.fvar p) arg => substituted p arg
    | _ => none
  termination_by structural p => p

  def toRawList : List Pattern → Option (List (Raw S))
    | [] => some []
    | p :: ps =>
        match toRaw p, toRawList ps with
        | some r, some rs => some (r :: rs)
        | _, _ => none
  termination_by structural ps => ps

  /-- `drop (quote P)` is the dropped quote of `P`; no other drop is a member. -/
  def dropped (pair : TwinPair) : List Pattern → Option (Raw S)
    | [.apply q [inner]] =>
        if q == pair.quote then
          match X.dropQuote, toRaw inner with
          | some ⟨s, o⟩, some r => some (.former s o [r])
          | _, _ => none
        else none
    | _ => none
  termination_by structural ps => ps

  /-- `p[@q/x]`: the unknown `p` at `@q` and at the twin of `@q`, which is `q` read reflectively and the dropped
  quote of `q` otherwise. -/
  def substituted (p : String) : Pattern → Option (Raw S)
    | .apply q [inner] =>
        match twins.find? (·.quote == q), X.former q, X.dropQuote, toRaw inner with
        | some _, some ⟨s, o⟩, some ⟨s', o'⟩, some r =>
            some (.unknown p [.former s o [r], if reflective then r else .former s' o' [r]])
        | _, _, _, _ => none
    | _ => none
  termination_by structural arg => arg
end

end Reading

/-! ## Frames -/

section Frames

variable {S : Signature}

mutual
  /-- **Where the unknowns of a read member stand**: each unknown with no arguments, at the context and the sort
  of its position. -/
  def sites : Ctx S → S.Srt → Raw S → List (String × MetaArity S)
    | Γ, s, .unknown x [] => [(x, (Γ, s))]
    | _, _, .unknown _ (_ :: _) => []
    | Γ, _, .former _ o args => argSites Γ (S.arity o) args
    | _, _, .abstraction _ => []
  termination_by structural _ _ r => r

  def argSites : Ctx S → List (List S.Srt × S.Srt) → List (Raw S) → List (String × MetaArity S)
    | Γ, ([], s) :: as, r :: rs => sites Γ s r ++ argSites Γ as rs
    | Γ, (b :: bs, s) :: as, .abstraction body :: rs => sites ((b :: bs) ++ Γ) s body ++ argSites Γ as rs
    | _, _, _ => []
  termination_by structural _ _ rs => rs
end

/-- **The frame of a reaction**: its unknowns, once each in the order they first stand in its taken members, at
the context and sort of that position. An abstraction of the signature that binds a name and its twin gives the
unknown under it both. -/
def frameOf (proc : S.Srt) (take : List (Raw S)) : List (String × MetaArity S) :=
  (take.flatMap (sites [] proc)).foldl (fun seen site => if seen.any (·.1 == site.1) then seen else seen ++ [site]) []

end Frames

/-! ## Typing members -/

section Typing

variable {S : Signature} [DecidableEq S.Srt] {V : Type} (D : V → MetaArity S) (index : String → Option V)

/-- A term moved to another context and sort, when they are the same. -/
def retype {Γ Δ : Ctx S} {s t : S.Srt} (e : Term (signature S D) Γ s) : Option (Term (signature S D) Δ t) :=
  if h : Γ = Δ then
    if h' : s = t then some (cast (by subst h; subst h'; rfl) e) else none
  else none

mutual
  /-- **Type a read member** at a context and a sort, against the signature's arities and the frame's. -/
  def typed : (Γ : Ctx S) → (s : S.Srt) → Raw S → Option (Term (signature S D) Γ s)
    | _, _, .unknown x [] =>
        match index x with
        | some i => retype D (generator D i)
        | none => none
    | Γ, _, .unknown x (a :: as) =>
        match index x with
        | some i =>
            match typedArgs Γ ((D i).1.map fun sort => ([], sort)) (a :: as) with
            | some args =>
                let t : Term (signature S D) Γ (D i).2 := .op (.inr (Operator.mk i)) args
                retype D t
            | none => none
        | none => none
    | Γ, _, .former s' o args =>
        match typedArgs Γ (S.arity o) args with
        | some args' =>
            let t : Term (signature S D) Γ s' := .op (.inl o) args'
            retype D t
        | none => none
    | _, _, .abstraction _ => none
  termination_by structural _ _ r => r

  /-- Type arguments against a list of arities; an argument that binds is an abstraction. -/
  def typedArgs : (Γ : Ctx S) → (as : List (List S.Srt × S.Srt)) → List (Raw S) →
      Option (Args (signature S D) as Γ)
    | _, [], [] => some .nil
    | Γ, ([], s) :: as, r :: rs =>
        match typed Γ s r, typedArgs Γ as rs with
        | some head, some tail => some (.cons head tail)
        | _, _ => none
    | Γ, (b :: bs, s) :: as, .abstraction body :: rs =>
        match typed ((b :: bs) ++ Γ) s body, typedArgs Γ as rs with
        | some head, some tail => some (.cons head tail)
        | _, _ => none
    | _, _, _ => none
  termination_by structural _ _ rs => rs
end

end Typing

/-! ## The derived presentation -/

section Derivation

variable {S : Signature} [DecidableEq S.Srt] (X : Lexicon S)

/-- **The bag former**: the presentation's bag and unit at its soup sort, and the lexicon's member lists, each arity
checked. -/
def formerFrom (shape : Shape) : Option (BagFormer S) :=
  match X.sort shape.soupSort, X.former shape.bag, X.former shape.unit with
  | some proc, some ⟨sb, bag⟩, some ⟨su, unit⟩ =>
      if hb : sb = proc then
        if hu : su = proc then
          let bag' : S.Op proc := hb ▸ bag
          let unit' : S.Op proc := hu ▸ unit
          if h₁ : S.arity bag' = [([], X.list)] then
            if h₂ : S.arity X.nil = [] then
              if h₃ : S.arity X.cons = [([], proc), ([], X.list)] then
                if h₄ : S.arity unit' = [] then
                  some ⟨proc, X.list, bag', X.nil, X.cons, unit', h₁, h₂, h₃, h₄⟩
                else none
              else none
            else none
          else none
        else none
      else none
  | _, _, _ => none

/-- The index of an unknown in a frame. -/
def indexIn (l : List (String × MetaArity S)) (x : String) : Option (Fin l.length) :=
  (List.finRange l.length).find? fun i => (l.get i).1 == x

/-- **A reaction at its frame**: its members read, its frame from where their unknowns stand (`frameOf`), its
members typed at the soup sort. -/
def readFrom (twins : List TwinPair) (reflective : Bool) (proc : S.Srt) (shape : ReactionShape) :
    Option (ReadReaction S proc) :=
  match shape.take.mapM (toRaw X twins reflective), shape.make.mapM (toRaw X twins reflective) with
  | some take, some make =>
      let l := frameOf proc take
      let D : Fin l.length → MetaArity S := fun i => (l.get i).2
      match take.mapM (typed D (indexIn l) [] proc), make.mapM (typed D (indexIn l) [] proc) with
      | some take', some make' => some ⟨l.length, D, take', make', fun i => (l.get i).1⟩
      | _, _ => none
  | _, _ => none

/-- Whether the profile reads a rule's substitution reflectively. -/
def reflectiveRule (profile : ReflectionProfile) (rule : String) : Bool :=
  profile.rules.any (·.rewriteRule == rule)

/-- **The formers of members**: the formers of the presentation's constructors at the soup sort, other than the bag
and its unit. -/
def memberHeads (L : LanguageDef) (shape : Shape) (proc : S.Srt) : List (S.Op proc) :=
  L.terms.filterMap fun g =>
    if g.label == shape.bag || g.label == shape.unit then none
    else
      match X.former g.label with
      | some ⟨s, o⟩ => if h : s = proc then some (h ▸ o) else none
      | none => none

/-- **The presentation read**: its shape, its bag former, and each reaction read at its frame; nothing when the
language is no soup presentation or a member is not a term of the signature. -/
def readAll (L : LanguageDef) (profile : ReflectionProfile) :
    Option (Shape × Σ B : BagFormer S, List (ReadReaction S B.proc)) :=
  match recognize L with
  | .error _ => none
  | .ok shape =>
      match formerFrom X shape with
      | none => none
      | some B =>
          (shape.reactions.mapM fun r => readFrom X shape.twins (reflectiveRule profile r.rule) B.proc r).map
            fun reads => (shape, ⟨B, reads⟩)

/-- **The presentation as read**: each reaction as read, with the similarity of the term model. -/
def readPresentation (L : LanguageDef) (profile : ReflectionProfile) (K : Similarity S) : Option (Presentation S) :=
  (readAll X L profile).map fun read => ⟨read.2.1, read.2.2.map ReadReaction.reaction, K⟩

/-- **The derived presentation** of a language definition with its reflection profile, over a term signature with
a lexicon and the similarity of its term model: each reaction read, with its bare taken unknowns at each former of
a member; nothing when the language is no soup presentation or a member is not a term of the signature. -/
def derive (L : LanguageDef) (profile : ReflectionProfile) (K : Similarity S) : Option (Presentation S) :=
  (readAll X L profile).map fun read =>
    ⟨read.2.1, read.2.2.flatMap (ReadReaction.specializations (memberHeads X L read.1 read.2.1.proc)), K⟩

/-- **A refused presentation derives nothing**, over every signature. -/
theorem derive_of_refused {L : LanguageDef} {reason : Refusal} (refused : verdict L = .refused reason)
    (profile : ReflectionProfile) (K : Similarity S) : derive X L profile K = none := by
  rw [derive, readAll, recognize_of_refused refused]
  rfl

end Derivation

/-! ## The reflective calculus -/

section Rho

open ByInstantiation (sig)
open Mettapedia.GSLT.LanguageDef.ReflectionExtension (rhoReflectionProfile)

/-- The twin-binder signature by the reflective calculus's names. -/
def rhoLexicon : Lexicon sig where
  sort
    | "Proc" => some .pr
    | "Name" => some .nm
    | _ => none
  former
    | "PZero" => some ⟨_, .zero⟩
    | "PPar" => some ⟨_, .bag⟩
    | "PInput" => some ⟨_, .input⟩
    | "POutput" => some ⟨_, .output⟩
    | "NQuote" => some ⟨_, .quote⟩
    | _ => none
  list := .ps
  nil := .pnil
  cons := .pcons
  dropQuote := some ⟨_, .dropq⟩

/-- **The reflective calculus comes out as the hand-written placement**: with the reflective profile, the program
derived from the paper's presentation prints as the compiled hand-written presentation, whose program is
`ByInstantiation.program` (`rho_program_eq`). -/
theorem rho_derived_text :
    (derive rhoLexicon Mettapedia.GSLT.Corpus.rho rhoReflectionProfile rhoSimilarity).map
        (programText · rhoSpelling) = some (programText rhoTyped rhoSpelling) := by
  decide +kernel

/-- **With the empty profile** the substitution is the ordinary one: the produced atom is `p⟨@q, *@q⟩`. -/
theorem rho_ordinary_text :
    (derive rhoLexicon Mettapedia.GSLT.Corpus.rho ReflectionProfile.empty rhoSimilarity).map
        (programText · rhoSpelling) = some
      ("(step contextual)\n" ++
      "(rule r0 (take (PInput ($n) (bind 2 ($p #0 #1))) (POutput ($n) ($q))) " ++
        "(make ($p (NQuote ($q)) (dropq ($q)))))\n" ++
      "(rule heat (take (bag (cons ($first) ($rest)))) (make ($first) (bag ($rest))))\n" ++
      "(rule clearBag (take (bag (nil))) (make))\n" ++
      "(rule clearUnit (take (PZero)) (make))\n") := by
  decide +kernel

/-- **Negative control**: a language with an equation of non-principal matching derives nothing. -/
theorem rhoSwap_not_derived : derive rhoLexicon rhoSwap rhoReflectionProfile rhoSimilarity = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

end Rho

/-! ## First-order presentations: the signature is the presentation's -/

section FirstOrder

variable (L : LanguageDef) (shape : Shape)

/-- **The sort of a first-order parameter**: a sort, or the member lists of the soup (`none`) for a collection;
nothing for a parameter that binds. -/
def paramSort : TermParam → Option (Option String)
  | .simple _ (.base t) => some (some t)
  | .simple _ (.collection _ _) => some none
  | _ => none

/-- A parameter stands at the member lists or at a sort of a list. -/
def paramIn (known : List String) (p : TermParam) : Bool :=
  match paramSort p with
  | some none => true
  | some (some t) => known.contains t
  | none => false

/-- **One round of productivity**: the sorts known, and the categories of the constructors whose parameters all
stand at the member lists or at a sort known. A label names the first constructor with it. -/
def productiveStep (known : List String) : List String :=
  known ++ L.terms.filterMap fun g =>
    (ctor? L g.label).bind fun g' => if g'.params.all (paramIn known) then some g'.category else none

/-- **The sorts found in `k` rounds**: each has a closed term built from the constructors. -/
def found (k : ℕ) : List String := (productiveStep L)^[k] []

/-- The rounds of the term signature: one per constructor. -/
def rounds : ℕ := L.terms.length

/-- **A sort of the term signature**: the member lists, or a sort found in one round more than there are
constructors. -/
def IsTermSort : Option String → Bool
  | none => true
  | some t => (found L (rounds L + 1)).contains t

/-- **A former of the term signature at a sort**: the constructor of a label, of that category, whose parameters
all stand at the member lists or at sorts found in as many rounds as there are constructors. -/
def IsTermFormer (s c : String) : Bool :=
  (ctor? L c).any fun g => g.category == s && g.params.all (paramIn (found L (rounds L)))

theorem found_succ (k : ℕ) : found L (k + 1) = productiveStep L (found L k) :=
  Function.iterate_succ_apply' _ _ _

/-- The constructor of a label is a constructor of the presentation, with that label. -/
theorem ctor?_mem {c : String} {g : GrammarRule} (lookup : ctor? L c = some g) : g ∈ L.terms ∧ g.label = c := by
  unfold ctor? at lookup
  exact ⟨List.mem_of_find?_eq_some lookup, by simpa using List.find?_some lookup⟩

/-- **The category of a former of the term signature is a sort of it.** -/
theorem isTermSort_of_isTermFormer {s c : String} (former : IsTermFormer L s c = true) :
    IsTermSort L (some s) = true := by
  unfold IsTermFormer at former
  cases h : ctor? L c with
  | none => rw [h] at former; cases former
  | some g =>
      rw [h] at former
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at former
      obtain ⟨category, params⟩ := former
      obtain ⟨member, label⟩ := ctor?_mem L h
      show (found L (rounds L + 1)).contains s = true
      rw [found_succ, productiveStep, List.contains_iff_mem]
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨g, member, ?_⟩)
      rw [label, h, Option.bind_some]
      simp only [params, ↓reduceIte, category]

/-- The sort of a parameter in the term signature; a parameter at no sort of it is put at the member lists (no
former of the signature has one). -/
def termSortOf (p : TermParam) : {s : Option String // IsTermSort L s = true} :=
  match paramSort p with
  | some (some t) => if h : IsTermSort L (some t) = true then ⟨some t, h⟩ else ⟨none, rfl⟩
  | _ => ⟨none, rfl⟩

/-- The soup sort in the term signature (at the member lists when it is no sort of it: then nothing is derived). -/
def termSoupSort : {s : Option String // IsTermSort L s = true} :=
  if h : IsTermSort L (some shape.soupSort) = true then ⟨some shape.soupSort, h⟩ else ⟨none, rfl⟩

/-- **The term signature of a first-order presentation**: the sorts that have closed terms, and the member lists of
the soup; the constructors whose parameters stand at those sorts, at their categories, the bag taking a member
list; the empty list, and a member before a list. -/
def termSignature : Signature where
  Srt := {s : Option String // IsTermSort L s = true}
  Op
    | ⟨some s, _⟩ => {c : String // IsTermFormer L s c = true}
    | ⟨none, _⟩ => Bool
  arity := fun {s} o => match s, o with
    | ⟨some _, _⟩, c => (((ctor? L c.1).map (·.params)).getD []).map fun p => ([], termSortOf L p)
    | ⟨none, _⟩, false => []
    | ⟨none, _⟩, true => [([], termSoupSort L shape), ([], ⟨none, rfl⟩)]

instance : DecidableEq (termSignature L shape).Srt :=
  inferInstanceAs (DecidableEq {s : Option String // IsTermSort L s = true})

/-- The constructor with a label, at its sort, when it is a former of the term signature. -/
def termFormer (c : String) : Option (Σ s : (termSignature L shape).Srt, (termSignature L shape).Op s) :=
  match ctor? L c with
  | some g =>
      if former : IsTermFormer L g.category c = true then
        some ⟨⟨some g.category, isTermSort_of_isTermFormer L former⟩, ⟨c, former⟩⟩
      else none
  | none => none

/-- **The lexicon of the term signature**: every name is itself. -/
def termLexicon : Lexicon (termSignature L shape) where
  sort s := if h : IsTermSort L (some s) = true then some ⟨some s, h⟩ else none
  former := termFormer L shape
  list := ⟨none, rfl⟩
  nil := false
  cons := true
  dropQuote := none

/-- Every former spelled by its own name. -/
def termSpelling : Spelling (termSignature L shape) where
  op := fun {s} o => match s, o with
    | ⟨some _, _⟩, c => c.1
    | ⟨none, _⟩, false => "nil"
    | ⟨none, _⟩, true => "cons"

/-- The similarity of a presentation with no equation but the bag laws: equality. -/
def syntactic (S : Signature) : Similarity S where
  similar := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩

/-- **Prefix CCS**: one rule for synchronization, one for the silent prefix, heating and clearing. -/
theorem ccsPrefix_derived_text :
    (derive (termLexicon ccsPrefix ccsPrefixShape) ccsPrefix ReflectionProfile.empty
        (syntactic _)).map (programText · (termSpelling ccsPrefix ccsPrefixShape)) = some
      ("(step contextual)\n" ++
      "(rule r0 (take (CAct ($a) ($p)) (CCoAct ($a) ($q))) (make ($p) ($q)))\n" ++
      "(rule r1 (take (CTau ($p))) (make ($p)))\n" ++
      "(rule heat (take (CPar (cons ($first) ($rest)))) (make ($first) (CPar ($rest))))\n" ++
      "(rule clearBag (take (CPar (nil))) (make))\n" ++
      "(rule clearUnit (take (CNil)) (make))\n") := by
  decide +kernel

end FirstOrder

#print axioms rho_derived_text
#print axioms rho_ordinary_text
#print axioms rhoSwap_not_derived
#print axioms derive_of_refused
#print axioms ccsPrefix_derived_text

end Mettapedia.GSLT.Compilation.Hosting.Soup
