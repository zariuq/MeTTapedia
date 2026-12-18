module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedComposition
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.IndTheoryMaps
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly

/-!
# Imported declaration positions and changes of signature

An imported theory occupies a contiguous block in each of the constructor,
judgment and rule lists of the receiving signature. Each sort family
keeps its arity. Weakening into this signature commutes with instantiating
the formal sort parameters through every nested binder and assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyImports

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding (mapArities MetaArity)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations Context Family Rule Hypothesis heads)
open ParametricImports
open ParametricSource (objects constructors relations arities)
open HypotheticalJudgments (Sequent HypotheticalInference)
open FamilyExtensions (Emits Reading)

variable {H K : Sorts} {U V W : Type}

/-- Hypothetical premises are covariant in their *sort syntax*.
Hypotheses remain to the left of the turnstile, in their own contexts. -/
theorem hypothesis_comp (f : U → V) (g : V → W) (p : Hypothesis U) :
    moveHypothesis g (moveHypothesis f p) = moveHypothesis (g ∘ f) p := by
  induction p using moveHypothesis.induct with
  | case1 => simp [moveHypothesis]
  | case2 x a body ih =>
    simp only [moveHypothesis,List.map_map,Function.comp_apply]
    exact congrArg (Hypothesis.fresh x (g (f a))) (List.map_congr_left ih)
  | case3 c body ih =>
    simp only [moveHypothesis,List.map_map]
    exact congrArg (Hypothesis.assuming c) (List.map_congr_left ih)
  | case4 c bs ends l r =>
    cases ends <;> simp [moveHypothesis, List.map_map, Function.comp_def,Prod.map]
  | case5 => simp [moveHypothesis]
  | case6 c x p ih => simp only [moveHypothesis,ih]

theorem rule_comp (f : U → V) (g : V → W) (r : Rule U) :
    moveRule g (moveRule f r) = moveRule (g ∘ f) r := by
  simp [moveRule,List.map_map,Function.comp_def,hypothesis_comp]

/-- Import and instantiation commute through all binders, index
arguments, premise scopes and written sort arguments of the rule. -/
theorem rule_subst (h : Extends H K) (σ : V → Ty H W) (r : Rule (Ty H V)) :
    moveRule (Ty.weaken h) (moveRule (Ty.subst σ) r) =
      moveRule (Ty.subst (Ty.weaken h ∘ σ)) (moveRule (Ty.weaken h) r) := by
  rw [rule_comp,rule_comp]
  exact congrArg (fun f => moveRule f r) (funext fun s => Ty.weaken_subst h σ s)

/-- In an ordered sum a declaration is carried at a particular
position, even if its body or label is repeated elsewhere. -/
structure Positions {A B : Type} (f : A → B) (xs : List A) (ys : List B) where
  map : Fin xs.length → Fin ys.length
  injective : Function.Injective map
  entry : ∀ i, ys.get (map i) = f (xs.get i)

def interval {A B : Type} (f : A → B) (xs : List A) (before after : List B) :
    Positions f xs (before ++ xs.map f ++ after) where
  map i := ⟨before.length + i.val,by simp; omega⟩
  injective := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  entry := by
    intro i
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_left (by simp),List.getElem_append_right (by omega)]
    simp

structure Embedding (h : Extends H K) (a : Declarations H) (b : Declarations K) where
  terms : Inclusion h (.ofList a.constructors) (.ofList b.constructors)
  heads : Positions (Scheme.weaken h moveJudgment) a.judgments b.judgments
  rules : Positions (Scheme.weaken h moveRule) a.rules b.rules

def between (h : Extends H K) (a : Declarations H) (before after : Declarations K) :
    Embedding h a (combine (combine before (weaken h a)) after) :=
  ⟨Inclusion.interval h _ _ _,interval _ _ _ _,interval _ _ _ _⟩

private def sum (parts : List (Declarations K)) : Declarations K :=
  ⟨parts.flatMap Declarations.constructors, parts.flatMap Declarations.judgments,
    parts.flatMap Declarations.rules⟩

/-- Each import picks its own block by ordinal. The left offset counts
all occurrences in earlier imports, including repeated positions. -/
theorem linked (imports : List Context) (extra : List Family)
    (ok : (labels (vocabulary imports extra)).Nodup)
    (own : Declarations (heads (vocabulary imports extra))) (i : Fin imports.length) :
    Nonempty (Embedding (inclusionOf ok (List.get_mem imports i))
      (imports.get i).signature (link imports extra ok own).signature) := by
  let parts := imports.attach.map fun c => weaken (inclusionOf ok c.property) c.val.signature
  have inside : i.val < parts.length := by simp [parts]
  have entry : parts[i.val] =
      weaken (inclusionOf ok (List.get_mem imports i)) (imports.get i).signature := by
    unfold parts
    rw [List.getElem_map,List.getElem_attach]
    rfl
  have split : parts = parts.take i.val ++ parts[i.val] :: parts.drop (i.val+1) :=
    (List.take_append_drop i.val parts).symm.trans (by rw [List.drop_eq_getElem_cons inside])
  have written : (link imports extra ok own).signature =
      combine (combine (sum (parts.take i.val)) (weaken (inclusionOf ok (List.get_mem imports i))
        (imports.get i).signature)) (combine (sum (parts.drop (i.val + 1))) own) := by
    change combine (sum parts) own = _
    conv_lhs => rw [split,entry]
    simp [sum,combine,List.flatMap_append,List.append_assoc]
  rw [written]
  exact ⟨between _ _ _ _⟩


/-- The receiving signature permits no constructor or judgment shadowing.
Two clients of a common named theory must share its origin. -/
theorem valid_names (s t : Context) :
    checkNames s = .ok t ↔ s = t ∧ (s.signature.constructors.map (·.body.label)).Nodup ∧
      (s.signature.judgments.map (·.body.form.label)).Nodup := by
  simp only [checkNames]
  split <;> simp [bind, Except.bind, pure, Except.pure, *]
  split <;> simp [*]

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

theorem assembly_iff (imports : List Context) (blocks : List Atom) (result : Context) :
    ParametricAssembly.merge imports blocks = .ok result ↔
    ∃ (extra : List Family) (ok : (labels (vocabulary imports extra)).Nodup)
      (own : Declarations (heads (vocabulary imports extra))),
      ParametricDecode.extend [] blocks = .ok extra ∧
      ParametricDecode.declarations (heads (vocabulary imports extra)) blocks (ParametricAssembly.slots imports) = .ok own ∧
      (link imports extra ok own) = result ∧
      (result.signature.constructors.map (·.body.label)).Nodup ∧
      (result.signature.judgments.map (·.body.form.label)).Nodup := by
  constructor
  · intro done
    unfold ParametricAssembly.merge at done
    cases ex : ParametricDecode.extend [] blocks with
    | error msg => rw [ex] at done; contradiction
    | ok fs =>
      rw [ex] at done
      simp only [bind,Except.bind] at done
      split at done
      · rename_i ok
        cases own : ParametricDecode.declarations (heads (vocabulary imports fs)) blocks (ParametricAssembly.slots imports) with
        | error msg => rw [own] at done; contradiction
        | ok d =>
          rw [own] at done
          obtain ⟨eq,h⟩ := (valid_names _ _).mp done
          exact ⟨fs,ok,d,rfl,own,eq,eq ▸ h⟩
      · contradiction
  · rintro ⟨fs,ok,d,ex,own,rfl,good⟩
    unfold ParametricAssembly.merge
    simp only [ex,bind,Except.bind,dite_eq_left ok,own]
    exact (valid_names _ _).mpr ⟨rfl,good⟩

/-- A successful reading supplies an arity-preserving change of base
and injections of all declaration positions for each selected import. -/
theorem of_assembly {imports : List Context} {blocks : List Atom} {result : Context}
    (read : ParametricAssembly.merge imports blocks = .ok result)
    (i : Fin imports.length) :
    ∃ h : Extends (heads (imports.get i).families) (heads result.families),
      Nonempty (Embedding h (imports.get i).signature result.signature) := by
  obtain ⟨extra,ok,own,_,_,rfl,_⟩ := (assembly_iff _ _ _).mp read
  exact ⟨_,linked _ _ ok own i⟩

namespace Embedding

variable {h : Extends H K} {a : Declarations H} {b : Declarations K} (f : Embedding h a b)

theorem rule_substitution (i : Fin a.rules.length)
    (σ : Parameter (a.rules.get i).names → Ty H V) :
    ∃ τ : Parameter (b.rules.get (f.rules.map i)).names → Ty K V,
      moveRule (Ty.weaken h) (moveRule (Ty.subst σ) (a.rules.get i).body) =
        moveRule (Ty.subst τ) (b.rules.get (f.rules.map i)).body := by
  rw [f.rules.entry]
  exact ⟨Ty.weaken h ∘ σ,rule_subst h σ _⟩

/-- Collection spreads belong to every signature, at every finite
arity. An import acts on their arguments and leaves their shapes intact. -/
def withSplices : Inclusion h (CollectionSplices.extend (.ofList a.constructors))
    (CollectionSplices.extend (.ofList b.constructors)) where
  site := Sum.map f.terms.site id
  injective := Sum.map_injective.mpr ⟨f.terms.injective,Function.injective_id⟩
  entry := by
    rintro (i | s)
    · exact f.terms.entry i
    · change CollectionSplices.scheme K s =
         (CollectionSplices.scheme H s).weaken h Constructor.map
      simp [Scheme.weaken,CollectionSplices.scheme,Constructor.map, Field.map]
      rfl


end Embedding

/-- An inclusion of judgment declarations, including their input and
output lists. A slot in a declaration cannot be inferred from its name. -/
structure RelationMap (h : Extends H K) (a : Schemes H Relation) (b : Schemes K Relation) where
  site : a.Site → b.Site
  injective : Function.Injective site
  equal : ∀ i, b.entry (site i) = (a.entry i).weaken h Relation.map

namespace RelationMap

variable {h : Extends H K} {a : Schemes H Relation} {b : Schemes K Relation} (f : RelationMap h a b)

def arguments {x : Scheme H Relation} {y : Scheme K Relation}
    (eq : y = x.weaken h Relation.map) (σ : Parameter x.names → Ty H V) :
    Parameter y.names → Ty K V := by
  subst y
  exact Ty.weaken h ∘ σ

def occurrence (o : Occurrence a V) : Occurrence b V :=
  ⟨f.site o.index,arguments (f.equal o.index) o.arguments⟩

private theorem fields {x : Scheme H Relation} {y : Scheme K Relation}
    (eq : y = x.weaken h Relation.map) (σ : Parameter x.names → Ty H V) :
    y.body.fields.map (Field.map (Ty.subst (arguments eq σ))) =
      (x.body.fields.map (Field.map (Ty.subst σ))).map (Field.map (Ty.weaken h)) := by
  subst y
  change ((x.body.inputs.map (Field.map (Ty.weaken h))) ++
    x.body.outputs.map (Field.map (Ty.weaken h))).map (Field.map (Ty.subst (Ty.weaken h ∘ σ))) = _
  rw [← List.map_append]
  simp [Relation.fields,List.map_map,Field.map_comp,Function.comp_def,Ty.weaken_subst]

theorem arity (o : Occurrence a V) :
    (f.occurrence o).arity Relation.fields = mapArities (Ty.weaken h) (o.arity Relation.fields) := by
  have eq : (f.occurrence o).fields Relation.fields =
      (o.fields Relation.fields).map (Field.map (Ty.weaken h)) :=
    fields (f.equal _) o.arguments
  simp [Occurrence.arity,eq,Field.arity_map,mapArities,Function.comp_def]

private theorem transport {x : Scheme H Relation} {y : Scheme K Relation}
    (eq : y = x.weaken h Relation.map) (σ : Parameter x.names → Ty H V)
    (τ : V → Ty H W) :
    arguments eq (Ty.subst τ ∘ σ) = Ty.subst (Ty.weaken h ∘ τ) ∘ arguments eq σ := by
  subst y
  exact funext fun _ => Ty.weaken_subst h τ _

theorem occurrence_subst (o : Occurrence a V) (τ : V → Ty H W) :
    f.occurrence (o.subst τ) = (f.occurrence o).subst (Ty.weaken h ∘ τ) :=
  congrArg (Occurrence.mk _) (transport (f.equal _) o.arguments τ)

end RelationMap


def relationNames (c : Context) := c.signature.judgments.map (·.body.form.label)

/-- Merging preserves the order of every imported judgment. A successful
reading cannot silently choose among two owners of the same name. -/
theorem imported_names (imports : List Context) (extra : List Family)
    (ok : (labels (vocabulary imports extra)).Nodup)
    (own : Declarations (heads (vocabulary imports extra))) :
    relationNames (link imports extra ok own) =
      imports.flatMap relationNames ++ own.judgments.map (·.body.form.label) := by
  simp only [relationNames,link,combine,inherited,List.map_append,List.map_flatMap,List.flatMap_map,
    weaken,List.map_map,Function.comp_def,Scheme.weaken,moveJudgment,Relation.map]
  exact congrArg (· ++ own.judgments.map (·.body.form.label))
    ((List.flatMap_map Subtype.val relationNames imports.attach).symm.trans
      (congrArg (List.flatMap relationNames) List.unattach_attach))

theorem shared_names {imports : List Context} {blocks : List Atom} {result : Context}
    (read : ParametricAssembly.merge imports blocks = .ok result) :
    (imports.flatMap relationNames).Nodup := by
  obtain ⟨extra,ok,own,_,_,rfl,_,distinct⟩ := (assembly_iff _ _ _).mp read
  change (relationNames (link imports extra ok own)).Nodup at distinct
  rw [imported_names] at distinct
  exact (List.nodup_append.mp distinct).1

theorem no_shadow {a b : Context} {name : String}
    (left : name ∈ relationNames a) (right : name ∈ relationNames b)
    (blocks : List Atom) (result : Context) :
    ParametricAssembly.merge [a,b] blocks ≠ .ok result := by
  intro read
  have clear := shared_names read
  simp only [List.flatMap_cons, List.flatMap_nil,List.append_nil] at clear
  exact (List.nodup_append.mp clear).2.2 _ left _ right rfl


namespace Embedding

variable {h : Extends H K} {a : Declarations H} {b : Declarations K} (f : Embedding h a b)

/-- Declared judgments map by position. The built-in observations of
equations, steps and paths retain their original modes. -/
def relationMap : RelationMap h (relations a) (relations b) where
  site := Sum.map f.heads.map id
  injective := Sum.map_injective.mpr ⟨f.heads.injective,Function.injective_id⟩
  equal := by
    rintro (i | c)
    · change (Scheme.mk (b.judgments.get (f.heads.map i)).names
        (b.judgments.get (f.heads.map i)).distinct
        (b.judgments.get (f.heads.map i)).body.form) = _
      rw [f.heads.entry]
      rfl
    · rfl

/-- The extension is a typed interpretation of the original judgment
forms and the syntax they refer to. -/
def judgments (V : Type) : TheoryMaps.JudgmentMap (arities a V) (arities b V) :=
  TheoryMaps.JudgmentMap.strict (f.withSplices.morphism V) f.relationMap.occurrence
    fun o => (f.relationMap.arity o).symm

theorem hypotheses (hs : List (Occurrence (relations a) V)) :
    mapArities (Ty.weaken h)
      (HypotheticalJudgments.hypothesesArity (arities a V) hs) =
    HypotheticalJudgments.hypothesesArity (arities b V) (hs.map f.relationMap.occurrence) := by
  induction hs with
  | nil => rfl
  | cons j rest ih =>
    rw [HypotheticalJudgments.hypothesesArity,List.map_cons,
      HypotheticalJudgments.hypothesesArity]
    exact (List.map_append).trans
      (congrArg₂ List.append (f.relationMap.arity j).symm ih)

/-- The same interpretation on sequents maps all assumptions and the
conclusion together. The order and multiplicity of the hypotheses matter. -/
def sequents (V : Type) :
    TheoryMaps.JudgmentMap
      (HypotheticalJudgments.sequentArity (arities a V))
      (HypotheticalJudgments.sequentArity (arities b V)) :=
  TheoryMaps.JudgmentMap.strict (f.withSplices.morphism V)
    (fun s => (s.1.map f.relationMap.occurrence, f.relationMap.occurrence s.2))
    fun s => (List.map_append).trans
      (congrArg₂ List.append (f.hypotheses s.1) (f.relationMap.arity s.2).symm)

/-- In the assembled signature the compiler checks exactly the weakened
rule at its imported site. The receiving signature may have new symbols,
so the reading is explicitly the reading in that signature. -/
theorem imported_iff (i : Fin a.rules.length) (u : HypotheticalInference (arities b V)) :
    Emits b b.rules (f.rules.map i) u ↔
      Reading b ((a.rules.get i).weaken h moveRule) u := by
  rw [FamilyExtensions.emits_iff, f.rules.entry]

open TheoryMaps (JudgmentMap)
open FamilyFormation.Sequents (program)

/-- Transfer through the actual sequent compiler. The target proof of
each mapped rule can itself be a derivation. -/
theorem transport {B : Frame (objects a V)} (s : Sequent (arities a V) B)
    (ok : ∀ i, IndCompilation.DerivedRule ((program b).instances V).sequents
        ((f.sequents V).inference (((program a).instances V).sequents.rule i)))
    (d : FamilyFormation.Sequents.Derives a B s) :
    FamilyExtensions.Answers ((program b).instances V)
      (Sequent.decode ((f.sequents V).judgment s.encode)) := by
  let G := ((program a).instances V)
  let T := ((program b).instances V)
  have old := (G.holds_iff_derives s).mpr ((FamilyFormation.Sequents.instances_iff B).mpr d)
  have answer := (IndCompilation.asTheoryMap (G := G.sequents) (H := T.sequents) (f.sequents V) ok).holds old
  apply (FamilyExtensions.answers_iff _ _).mpr
  rw [← T.holds_iff_derives,Sequent.encode_decode]
  exact answer

end Embedding


section Authored

open ModuleGrammar (Reader Files)
open ParametricDecode (Rule)
open FamilyExtensions (layer)
open FamilyExtensions.Guarded (fragment window_answers Internal Generates)
open FamilyFormation (program Derives)

variable (kind : ModuleGrammar.Declarations) (R : Reader) (input : Files String) (c : Context)
  {V : Type} [DecidableEq V] (B : Frame (objects c.signature V)) (C : GuardedPremises.Interpretation B)
  (s : Sequent (arities c.signature V) B)

/-- A sublibrary may be read at any chosen source positions. The
restriction applies to every admissible formation at those positions.
A successful parse of the actual imports and client is still required. -/
theorem sublibrary (xs : List (Scheme (heads c.families) Rule))
    (position : Fin xs.length → Fin c.signature.rules.length)
    (same : ∀ i, c.signature.rules.get (position i) = xs.get i) :
    (∃ n p, (p,c) ∈ R.enumerate input kind.read n ∧
        (fragment c.signature B C c.signature.rules (fun j => ∃ i, position i = j)).leastModel s ()) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧
        Derives (layer c.signature xs) B C s := by
  rw [exists_congr (fun _ => exists_and_right),exists_and_right,kind.from_source,
    ← exists_and_right]
  refine exists_congr fun docs => Iff.trans and_assoc ?_
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← window_answers c.signature B C position same]
  exact FamilyFormation.transform_iff _ _ _ _

/-- If no new rule can participate in a proof of an old query, then
the full reader and compiled program have exactly the answers of the
old declarations over the common signature. -/
theorem protected_fragment (xs ys : List (Scheme (heads c.families) Rule))
    (split : c.signature.rules = xs ++ ys)
    (old : FamilyFormation.Request c.signature B → Prop)
    (closed : ∀ r ∈ xs, ∀ q b, Generates c.signature B C r q b → old q →
      Internal c.signature B old b)
    (fresh : ∀ r ∈ ys, ∀ q b, Generates c.signature B C r q b → ¬ old q)
    (visible : old s) :
    (∃ n p, (p,c) ∈ R.enumerate input kind.read n ∧
        (program c.signature B C).leastModel s ()) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧
        Derives (layer c.signature xs) B C s := by
  have original := FamilyExtensions.Guarded.conservative c.signature B C xs ys old closed fresh s visible
  rw [← split] at original
  rw [exists_congr (fun _ => exists_and_right),exists_and_right,kind.from_source,
    ← exists_and_right]
  refine exists_congr fun docs => Iff.trans and_assoc ?_
  exact and_congr_right fun _ => and_congr_right fun _ => original

end Authored

end Mettapedia.GSLT.Compilation.Correctness.FamilyImports
