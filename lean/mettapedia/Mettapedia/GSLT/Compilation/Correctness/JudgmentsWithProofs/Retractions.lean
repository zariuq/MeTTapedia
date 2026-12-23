module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LargerVocabularies

/-!
# New sorts and operations change nothing for the old judgments

A page read in a larger vocabulary derives every judgment that it derived before (`carries_into`). It may seem that it
could derive more of the old judgments, because a caller can now supply terms with new operations. `Retraction` excludes
this. It is a way back for sorts: every sort becomes a sort of the small vocabulary, and the old sorts stay what they
are. If each new operation has, at the sort to which its result goes, some closed old term, then terms go back too: a new
operation becomes this term, and everything else stays (`backward`).

The result is `Page.derivesWith_along_iff`, in the file on conservativity: **an old judgment is derivable in the larger
vocabulary exactly when it was derivable before**, together with further inferences for the tests that are carried both
ways.
-/

@[expose] public section

set_option autoImplicit false

/-! ## A way back for sorts -/

namespace Mettapedia.GSLT.LanguageDef.Parametric

open Mettapedia.OSLF.Binding

variable {H K : Sorts} {U V : Type}

/-- **A way back from the sorts of a larger vocabulary.** What is written in the small vocabulary stays, whatever is
chosen for its parameters. -/
structure Retraction (h : Extends H K) (V : Type) where
  back : Ty K V → Ty H V
  natural : ∀ {U : Type} (s : Ty H U) (σ : U → Ty K V), back ((s.weaken h).subst σ) = s.subst (back ∘ σ)
  param : ∀ x, back (.param x) = .param x

namespace Retraction
variable {h : Extends H K} (r : Retraction h V)

theorem restored (s : Ty H V) : r.back (s.weaken h) = s := by
  have given := r.natural s Ty.param
  rw [Ty.subst_id] at given
  rw [given, show r.back ∘ Ty.param = Ty.param from funext r.param, Ty.subst_id]

theorem back_arrow (a b : Ty K V) : r.back (a.arrow b) = (r.back a).arrow (r.back b) :=
  r.natural ((Ty.param true).arrow (Ty.param false)) fun x => cond x a b

theorem back_multiBinder (a : Ty K V) : r.back a.multiBinder = (r.back a).multiBinder :=
  r.natural (Ty.param ()).multiBinder fun _ => a

theorem back_collection (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (a : Ty K V) :
    r.back (.collection k a) = .collection k (r.back a) :=
  r.natural (.collection k (Ty.param ())) fun _ => a

theorem fields_back (fs : List (Field (Ty H U))) (τ : U → Ty K V) :
    fs.map (Field.map (Ty.subst (r.back ∘ τ))) =
      ((fs.map (Field.map (Ty.weaken h))).map (Field.map (Ty.subst τ))).map (Field.map r.back) := by
  simp only [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, Field.map_comp]
  exact congrArg (fun m => Field.map m p) (funext fun s => (r.natural s τ).symm)

/-! ## A way back for operations -/

/-- The sorts chosen at a use, taken back. -/
def arguments {F : Type → Type} {a : Scheme H F} {b : Scheme K F} (names : b.names = a.names)
    (τ : Parameter b.names → Ty K V) : Parameter a.names → Ty H V :=
  fun x => r.back (τ ⟨x.val, (congrArg (x.val ∈ ·) names).mpr x.property⟩)

section Schemes
variable {a : Scheme H Constructor} {b : Scheme K Constructor} (eq : b = a.weaken h Constructor.map)

include eq in
theorem result_back (names : b.names = a.names) (τ : Parameter b.names → Ty K V) :
    a.body.result.subst (r.arguments names τ) = r.back (b.body.result.subst τ) := by
  subst eq
  exact (r.natural a.body.result τ).symm

include eq in
theorem arity_back (names : b.names = a.names) (τ : Parameter b.names → Ty K V) :
    (a.body.fields.map (Field.map (Ty.subst (r.arguments names τ)))).map Field.arity =
      mapArities r.back ((b.body.fields.map (Field.map (Ty.subst τ))).map Field.arity) := by
  subst eq
  have fields := congrArg (List.map Field.arity) (r.fields_back a.body.fields τ)
  refine fields.trans ?_
  refine List.map_map.trans (Eq.trans (List.map_congr_left fun p _ => ?_) List.map_map.symm)
  exact Field.arity_map r.back p

theorem arguments_moved (names : b.names = a.names) (υ : Parameter a.names → Ty H U) (σ : U → Ty K V) :
    r.arguments names (Ty.subst σ ∘ Inclusion.arguments eq υ) = Ty.subst (r.back ∘ σ) ∘ υ := by
  subst eq
  exact funext fun x => r.natural (υ x) σ
end Schemes

section Operations
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} (f : Inclusion h cs ds)

/-- The use of an old declaration, with its sorts taken back. -/
def occurrence (o : Occurrence ds V) (i : cs.Site) (found : f.site i = o.index) : Occurrence cs V :=
  ⟨i, r.arguments (found ▸ congrArg Scheme.names (f.entry i)) o.arguments⟩

theorem result_occurrence (o : Occurrence ds V) (i : cs.Site) (found : f.site i = o.index) :
    Constructor.resultAt (r.occurrence f o i found) = r.back (Constructor.resultAt o) := by
  obtain ⟨j, τ⟩ := o
  obtain rfl : f.site i = j := found
  exact r.result_back (f.entry i) (congrArg Scheme.names (f.entry i)) τ

theorem arity_occurrence (o : Occurrence ds V) (i : cs.Site) (found : f.site i = o.index) :
    (r.occurrence f o i found).arity Constructor.fields = mapArities r.back (o.arity Constructor.fields) := by
  obtain ⟨j, τ⟩ := o
  obtain rfl : f.site i = j := found
  exact r.arity_back (f.entry i) (congrArg Scheme.names (f.entry i)) τ

theorem occurrence_moved (o : Occurrence cs U) (σ : U → Ty K V) (i : cs.Site)
    (found : f.site i = ((f.occurrence o).subst σ).index) :
    r.occurrence f ((f.occurrence o).subst σ) i found = o.subst (r.back ∘ σ) := by
  obtain ⟨j, υ⟩ := o
  obtain rfl : i = j := f.injective found
  exact congrArg (Occurrence.mk i) (r.arguments_moved (f.entry i) (congrArg Scheme.names (f.entry i)) υ σ)

open Classical in
/-- The operation from which an operation of the larger vocabulary comes, if it is not new. -/
noncomputable def operator : Constructor.Operator ds V → Option (Constructor.Operator cs V)
  | .declared o =>
    if found : ∃ i, f.site i = o.index then some (.declared (r.occurrence f o found.choose found.choose_spec)) else none
  | .lambda a b => some (.lambda (r.back a) (r.back b))
  | .multiLambda a b n => some (.multiLambda (r.back a) (r.back b) n)
  | .substitute a b => some (.substitute (r.back a) (r.back b))
  | .collection k a n => some (.collection k (r.back a) n)

variable {f} in
theorem operator_declared {o : Occurrence ds V} {o' : Constructor.Operator cs V}
    (found : r.operator f (.declared o) = some o') :
    ∃ i same, o' = .declared (r.occurrence f o i same) := by
  simp only [operator] at found
  split at found
  · exact ⟨_, _, (Option.some.inj found).symm⟩
  · contradiction

variable {f} in
theorem operator_result {o : Constructor.Operator ds V} {o' : Constructor.Operator cs V}
    (found : r.operator f o = some o') : o'.result = r.back o.result := by
  cases o with
  | declared o =>
    obtain ⟨i, same, rfl⟩ := r.operator_declared found
    exact r.result_occurrence f o i same
  | lambda a b => exact Option.some.inj found ▸ (r.back_arrow a b).symm
  | multiLambda a b n =>
    exact Option.some.inj found ▸
      ((r.back_arrow _ _).trans (congrArg (fun s => Ty.arrow s (r.back b)) (r.back_multiBinder a))).symm
  | substitute a b => exact Option.some.inj found ▸ rfl
  | collection k a n => exact Option.some.inj found ▸ (r.back_collection k a).symm

variable {f} in
theorem operator_arity {o : Constructor.Operator ds V} {o' : Constructor.Operator cs V}
    (found : r.operator f o = some o') : o'.arity = mapArities r.back o.arity := by
  cases o with
  | declared o =>
    obtain ⟨i, same, rfl⟩ := r.operator_declared found
    exact r.arity_occurrence f o i same
  | _ => exact Option.some.inj found ▸ by simp [Constructor.Operator.arity, mapArities, mapArity]

/-- An old operation, at sorts that were chosen in the larger vocabulary, comes from itself. -/
theorem operator_moved (o : Constructor.Operator cs U) (σ : U → Ty K V) :
    r.operator f ((f.operator o).change σ) = some (o.change (r.back ∘ σ)) := by
  cases o with
  | declared o =>
    have found : ∃ i, f.site i = ((f.occurrence o).subst σ).index := ⟨o.index, rfl⟩
    refine (dite_eq_left found).trans (congrArg (fun o => some (Constructor.Operator.declared o)) ?_)
    exact r.occurrence_moved f o σ _ _
  | _ => simp only [Inclusion.operator, Constructor.Operator.change, operator, r.natural]

theorem operator_restored (o : Constructor.Operator cs V) : r.operator f (f.operator o) = some o := by
  have unchanged : ∀ {H : Sorts} {cs : Schemes H Constructor} (o : Constructor.Operator cs V), o.change Ty.param = o := by
    intro H cs o
    cases o <;> simp [Constructor.Operator.change]
  have given := r.operator_moved f o Ty.param
  rw [unchanged, show r.back ∘ Ty.param = Ty.param from funext r.param, unchanged] at given
  exact given
end Operations
end Retraction

end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields replace_mapHeads replaceFields_mapHeads replaceFields_eq
  mapFieldHeads_eq)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower changeHead Head Trees)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open RecordedProofs (Instance Tree tree treeAt value chosen)
open FamilyFormation (Instances DerivesWith)

variable {H K : Sorts} {h : Extends H K} {U V : Type}

/-! ## A way back for terms -/

section Terms
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} (f : Inclusion h cs ds) (r : Retraction h V)
  (B : Frame (Constructor.signature cs V))

/-- For every new operation, a closed old term of the sort to which its result goes. -/
abbrev Replacements := ∀ o : Constructor.Operator ds V, r.operator f o = none →
  Term (ParameterTerms cs B) [] (r.back o.result)

variable {B} (given : Replacements f r B)

/-- What an operation becomes, when `x` is the operation from which it comes. -/
def imageOf {s : Ty K V} (o : Constructor.Operator ds V) (sorted : o.result = s) :
    (x : Option (Constructor.Operator cs V)) → r.operator f o = x →
      Translation.Image (S := ParameterTerms ds (movedFrame f B)) (ParameterTerms cs B) r.back
        (.inl ⟨o, sorted⟩ : (ParameterTerms ds (movedFrame f B)).Op s)
  | some o', found => .inl
      ⟨.inl ⟨o', (r.operator_result found).trans (congrArg r.back sorted)⟩, r.operator_arity found⟩
  | none, found => .inr (sorted ▸ given o found)

theorem imageOf_old {s : Ty K V} {o : Constructor.Operator ds V} {sorted : o.result = s}
    {o' : Constructor.Operator cs V} (found : r.operator f o = some o') :
    ∀ x (e : r.operator f o = x), imageOf f r given o sorted x e = .inl
      ⟨.inl ⟨o', (r.operator_result found).trans (congrArg r.back sorted)⟩, r.operator_arity found⟩ := by
  intro x e
  obtain rfl : x = some o' := e.symm.trans found
  rfl

theorem arity_unknown {S : Signature} {N : Type} {d : N → MetaArity S} (n : N) {t : S.Srt} (e : (d n).2 = t) :
    (ContextualFamily.signature S d).arity (.inr (e ▸ .mk n) : (ContextualFamily.signature S d).Op t) =
      (d n).1.map fun s => ([], s) := by
  subst e
  rfl

theorem head_unknown {S : Signature} {N : Type} {d : N → MetaArity S} (n : N) {t : S.Srt} (e : (d n).2 = t) :
    (⟨t, .inr (e ▸ .mk n)⟩ : Head (ContextualFamily.signature S d)) = ⟨(d n).2, .inr (.mk n)⟩ := by
  subst e
  rfl

/-- What an operation or an unknown of the larger vocabulary becomes. -/
noncomputable def imageBack {s : Ty K V} : (o : (ParameterTerms ds (movedFrame f B)).Op s) →
    Translation.Image (S := ParameterTerms ds (movedFrame f B)) (ParameterTerms cs B) r.back o
  | .inl ⟨o, sorted⟩ => imageOf f r given o sorted _ rfl
  | .inr (.mk n) => .inl ⟨.inr ((r.restored (B.arity n).2).symm ▸ .mk n), by
      refine (arity_unknown n _).trans ?_
      refine Eq.trans ?_ (List.map_map.trans List.map_map).symm
      exact List.map_congr_left fun s _ => Prod.ext rfl (r.restored s).symm⟩

/-- **The way back for terms**: a new operation becomes the closed term that is given for it. -/
noncomputable def termsBack : Translation (ParameterTerms ds (movedFrame f B)) (ParameterTerms cs B) :=
  Translation.partial r.back (imageBack f r given)

theorem packed {cs : Schemes H Constructor} {B : Frame (Constructor.signature cs V)} (o : Constructor.Operator cs V)
    (t : Ty H V) (e : o.result = t) :
    (⟨t, .inl ⟨o, e⟩⟩ : Head (ParameterTerms cs B)) = ⟨o.result, .inl ⟨o, rfl⟩⟩ := by
  subst e
  rfl

theorem tree_old {s : Ty K V} {o : Constructor.Operator ds V} {sorted : o.result = s} {o' : Constructor.Operator cs V}
    (found : r.operator f o = some o') (fields : Fields (Head (ParameterTerms ds (movedFrame f B)))) :
    (termsBack f r given).tree (.node ⟨s, .inl ⟨o, sorted⟩⟩ fields) =
      .node ⟨o'.result, .inl ⟨o', rfl⟩⟩ (Fields.map (termsBack f r given).tree fields) :=
  (Translation.partial_node (imageOf_old f r given found _ rfl) fields).trans
    (congrArg (fun head => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node head _) (packed o' _ _))

/-- **Terms of the small vocabulary come back as they were.** -/
theorem tree_restored (t : Trees (ParameterTerms cs B)) :
    (termsBack f r given).tree ((Translation.strict ((f.morphism V).withFamily B.arity)).tree t) = t := by
  refine replace_mapHeads (fun head => ?_) t
  match head with
  | ⟨_, .inl ⟨o, rfl⟩⟩ =>
      refine (congrArg (Sum.map _ lower) (imageOf_old f r given (sorted := f.result_operator o)
        (r.operator_restored f o) _ rfl)).trans ?_
      exact congrArg Sum.inl (packed o _ _)
  | ⟨_, .inr (.mk n)⟩ =>
      exact congrArg Sum.inl (head_unknown (S := Constructor.signature cs V) (d := B.arity) n (r.restored _).symm)

theorem fields_restored (fields : Fields (Head (ParameterTerms cs B))) :
    Fields.map (termsBack f r given).tree
      (Fields.map (Translation.strict ((f.morphism V).withFamily B.arity)).tree fields) = fields := by
  induction fields using Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Fields.rec (motive_1 := fun _ => True) with
  | idx => trivial
  | node => trivial
  | nil => rfl
  | cons depth t rest _ ih => simp only [Fields.map, tree_restored, ih]
end Terms

/-! ## A way back for judgments -/

section Judgments
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) (r : Retraction h V)
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (given : Replacements f r B)
  (decl tests : Schemes H Relation)

/-- The form of a judgment, with its sorts taken back. -/
def formBack : Occurrence (table (weakened h decl) (weakened h tests)) V → Occurrence (table decl tests) V
  | ⟨.inl i, τ⟩ => ⟨.inl i, r.back ∘ τ⟩
  | ⟨.inr e, τ⟩ => ⟨.inr e, r.back ∘ τ⟩

theorem arity_relation {H K : Sorts} {h : Extends H K} (r : Retraction h V) (a : Scheme H Relation)
    (τ : Parameter a.names → Ty K V) :
    (a.body.fields.map (Field.map (Ty.subst (r.back ∘ τ)))).map Field.arity =
      mapArities r.back (((a.weaken h Relation.map).body.fields.map (Field.map (Ty.subst τ))).map Field.arity) := by
  have moved : (a.weaken h Relation.map).body.fields = a.body.fields.map (Field.map (Ty.weaken h)) :=
    List.map_append.symm
  rw [moved]
  refine (congrArg (List.map Field.arity) (r.fields_back a.body.fields τ)).trans ?_
  refine List.map_map.trans (Eq.trans (List.map_congr_left fun p _ => ?_) List.map_map.symm)
  exact Field.arity_map r.back p

theorem arity_formBack (o : Occurrence (table (weakened h decl) (weakened h tests)) V) :
    arities (CollectionSplices.extend cs) (table decl tests) V (formBack r decl tests o) =
      mapArities r.back (arities (CollectionSplices.extend ds) (table (weakened h decl) (weakened h tests)) V o) := by
  obtain ⟨i | e, τ⟩ := o
  · exact arity_relation r (decl.entry i) τ
  · exact arity_relation r (tests.entry e) τ

/-- **Every judgment of the larger vocabulary becomes a judgment of the small one.** -/
noncomputable def backward : Along (table (weakened h decl) (weakened h tests)) (table decl tests) (movedFrame f B) B where
  terms := termsBack f r given
  form := formBack r decl tests
  arity := arity_formBack r decl tests

variable {decl tests}

theorem form_moved (o : Occurrence (table decl tests) U) (σ : U → Ty K V) :
    formBack r decl tests (((both h decl tests).occurrence o).subst σ) = o.subst (r.back ∘ σ) := by
  obtain ⟨i | e, τ⟩ := o
  · refine congrArg (Occurrence.mk (decls := table decl tests) (Sum.inl i)) ?_
    funext x
    exact r.natural (τ x) σ
  · refine congrArg (Occurrence.mk (decls := table decl tests) (Sum.inr e)) ?_
    funext x
    exact r.natural (τ x) σ

theorem form_restored (o : Occurrence (table decl tests) V) :
    formBack r decl tests ((both h decl tests).occurrence o) = o := by
  obtain ⟨i | e, τ⟩ := o
  · refine congrArg (Occurrence.mk (decls := table decl tests) (Sum.inl i)) ?_
    funext x
    exact r.restored (τ x)
  · refine congrArg (Occurrence.mk (decls := table decl tests) (Sum.inr e)) ?_
    funext x
    exact r.restored (τ x)

/-- **Judgments of the small vocabulary come back as they were.** -/
theorem judgment_restored (t : Tree (table decl tests) B) :
    (backward f r given decl tests).judgment ((into f B decl tests).judgment t) = t :=
  Prod.ext (form_restored r t.1) (fields_restored f r given t.2)

theorem image_restored {q : Query (table decl tests) B}
    {q' : Query (table (weakened h decl) (weakened h tests)) (movedFrame f B)}
    (image : (into f B decl tests).Image q q') : (backward f r given decl tests).Image q' q where
  context := by
    rw [image.context]
    refine Eq.symm (List.map_map.trans ((List.map_congr_left fun s _ => r.restored s).trans (List.map_id _)))
  hypotheses := by
    have twice : (q'.hypotheses.map fun j => (backward f r given decl tests).judgment (tree j)) =
        (q'.hypotheses.map tree).map (backward f r given decl tests).judgment :=
      (List.map_map (g := (backward f r given decl tests).judgment) (f := tree)).symm
    rw [twice, image.hypotheses]
    refine Eq.symm (List.map_map.trans (List.map_congr_left fun j _ => ?_))
    exact judgment_restored f r given (tree j)
  conclusion := by
    rw [image.conclusion]
    exact (judgment_restored f r given (tree q.conclusion)).symm

/-- **Every inference of the larger page is an inference of the page.** -/
theorem carries_back (L : Page cs decl tests) : (backward f r given decl tests).Carries (L.along f) L := by
  intro s Ω σ θ
  have around (t : Ty H (L.Parameters s)) : t.subst (r.back ∘ σ) = r.back ((t.weaken h).subst σ) := (r.natural t σ).symm
  obtain ⟨θ', values⟩ := exists_values (termsBack f r given)
    (d := ((SortInstantiation.change (CollectionSplices.extend ds) (table (weakened h decl) (weakened h tests)) σ).frame
      (movedFrame f (L.frame s))).arity)
    (d' := ((SortInstantiation.change (CollectionSplices.extend cs) (table decl tests) (r.back ∘ σ)).frame
      (L.frame s)).arity)
    (fun n => Prod.ext (Eq.symm (List.map_map.trans (List.map_map.trans (List.map_congr_left fun t _ => (around t).symm))))
      (around _)) θ
  have trees := treeAt_back f (both h decl tests) (backward f r given decl tests) ⟨σ, θ⟩ ⟨r.back ∘ σ, θ'⟩
    (fun o => (form_moved r o σ).symm)
    (fun p fields => by
      obtain ⟨_, o, rfl⟩ := p
      refine (tree_old f r given (r.operator_moved f o σ) fields).trans ?_
      exact congrArg (fun head => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node head _)
        (packed (o.change (r.back ∘ σ)) _ _).symm)
    values
  have asks (bs hs) (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) (L.Parameters s))
      (L.frame s) (bs ++ [])) :
      (backward f r given decl tests).Asks (U := L.Parameters s) (U' := L.Parameters s)
        (A := movedFrame f (L.frame s)) (A' := L.frame s) ⟨σ, θ⟩ ⟨r.back ∘ σ, θ'⟩
        ⟨bs.map (Ty.weaken h), hs.map (carried f (both h decl tests) bs), carried f (both h decl tests) bs j⟩
        ⟨bs, hs, j⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · refine Eq.symm (List.map_map.trans (List.map_map.trans (List.map_congr_left fun t _ => (around t).symm)))
    · refine Eq.symm (List.map_map.trans (List.map_congr_left fun k _ => ?_))
      change (backward f r given decl tests).judgment (treeAt _ (bs.map (Ty.weaken h)).length _) = treeAt _ bs.length k
      rw [List.length_map]
      exact (trees _ _ _).symm
    · change treeAt _ bs.length j = (backward f r given decl tests).judgment (treeAt _ (bs.map (Ty.weaken h)).length _)
      rw [List.length_map]
      exact trees _ _ _
  refine ⟨s, r.back ∘ σ, θ', trees 0 [] _, fun a mem => ?_, fun c mem => ?_⟩
  · exact ⟨_, List.mem_map_of_mem mem, asks a.binders a.hypotheses (plain a.judgment)⟩
  · exact ⟨_, List.mem_map_of_mem mem, asks c.binders c.hypotheses (tested c.judgment)⟩
end Judgments

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
