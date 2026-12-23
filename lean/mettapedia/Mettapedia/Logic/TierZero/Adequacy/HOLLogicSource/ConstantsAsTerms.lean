module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Developments

/-!
# A constant that is read as its body

On the page a constant `c` has one name for each instance of its type. If `c` has a definition, each of these names can
be read as an instance of the body (`unfolded`). **This needs the condition on type variables** (`unfolded_body`): if
every type variable of the body occurs in the type of `c`, then the type of the instance determines the instance.

HOL Light's terms have page terms at a valuation, which gives a page term for every constant and every variable. If
the names in all of these are read as terms, the page terms are those at another valuation (`Valuation.read`,
`term_read`). At `atBody` the constant `c` is its body, at each of its types (`atBody_constant`), and a closed term
without `c` has the page term that it had (`term_atBody`).

`Matches.closed_with_library`: what HOL Light proves from a library lies in every closed set of sequents that contains
the theorems of the library, at every valuation.

The last section says which terms do not mention `c`. One of them is the body of its definition (`toDB_omits`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding hiding instantiate
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment instantiate instantiate_rename)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open GuardedPremises (Query)
open FamilyFormation (reconstructed DerivesWith)

variable {E : Extension}

/-! ## Libraries in closed sets of sequents -/

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))}

/-- What a theory derives with further instances is closed under the ten inferences. -/
theorem derivesWith_core (reads : E.Reads further) (B : Frame (Constructor.signature (Terms E) AtomicTy))
    (C : GuardedPremises.Interpretation B) (I : FamilyFormation.Instances (Judged E) B) :
    Closed (DerivesWith (reconstructed (signature E)) B C I) := by
  have parts := (FamilyFormation.closed_iff_readings reads B C _).mp (FamilyFormation.derivesWith_closed _ B C I).1
  exact closed_iff.mp ⟨parts.1, (List.forall_mem_append.mp parts.2).1⟩

variable [Names E] {policy : AxiomPolicy}

/-- **What a library proves lies in every closed set that contains its theorems.** At a valuation every constant has a
page term, also the constants of the library. -/
theorem Matches.closed_with_library (same : Matches E further policy)
    {B : Frame (Constructor.signature (Terms E) AtomicTy)} {C : GuardedPremises.Interpretation B}
    {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool) {α : AtomicTy → Srt E} (own : Own α)
    {Γ : List (Srt E)} (ν : Valuation B Γ) {D : Query (Judged E) B → Prop} (closed : Closed D)
    (contains : ∀ q, FamilyFormation.Derives (signature E) B C q → D q)
    (holds : ∀ t, TypeInstance (closures Θ) t → ∃ q : T B Γ bool, Stands C α ν t.term q ∧ ∀ hs, D ⟨Γ, hs, «theorem» q⟩)
    {concl : DBTerm} {p : T B Γ bool} (stands : Stands C α ν concl p)
    (proved : KernelProvable (policy ⊔ library Θ) ∅ concl) : D ⟨Γ, [], «theorem» p⟩ := by
  obtain ⟨used, instances, proved⟩ := (KernelProvable.library_iff boolean).mp proved
  obtain ⟨out, derived, sequent⟩ :=
    (kernelProvable_iff_derives_sequent ⟨concl, .bool, proved.inferType⟩).mp (proved.congr_hyp (Finset.empty_union _))
  have images : ∀ t ∈ used, ∃ v : T B Γ bool, term α ν t.term = ⟨bool, v⟩ ∧ ∀ hs, D ⟨Γ, hs, «theorem» v⟩ :=
    fun t mem => by
      obtain ⟨_, ⟨_, v, image, equal⟩, derived⟩ := holds t (instances t mem)
      exact ⟨v, image, fun hs => closed.eqMp hs _ _ (closed.symm (contains _ (equal hs))) (derived hs)⟩
  choose image terms theorems using images
  let vs : List (T B Γ bool) := used.attach.toList.map fun t => image t.1 t.2
  have given : ∀ v ∈ vs, ∀ hs, D ⟨Γ, hs, «theorem» v⟩ := fun v mem => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    exact theorems t.1 t.2
  obtain ⟨v, found, derived⟩ := image_of_proved α same.reads (same.axioms C) derived own ν
    (fun x named => by
      rw [Named, sequent] at named
      rcases named with inside | ⟨t, mem, inside⟩
      · exact stands.1 x inside
      · obtain ⟨_, stands, _⟩ := holds t (instances t mem)
        exact stands.1 x inside)
    (vs.map «theorem») fun t mem => by
      rw [sequent] at mem
      exact ⟨image t mem, terms t mem, List.mem_map_of_mem
        (List.mem_map.mpr ⟨⟨t, mem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)⟩
  rw [sequent] at found
  obtain ⟨_, v', found', equal⟩ := stands
  obtain rfl := same_proposition (found'.symm.trans found)
  exact closed.eqMp [] _ _ (contains _ (equal [])) (closed.without_theorems _ vs given (contains _ derived))
end

/-! ## Reading the names of a frame in valuations -/

section
variable {F G : Frame (Constructor.signature (Terms E) AtomicTy)} (a : Assignment F.arity G.arity) {Γ : List (Srt E)}

namespace Any

/-- A page term, with the names of the frame read as terms. -/
def read (t : Any F Γ) : Any G Γ := ⟨t.1, instantiate a t.2⟩

theorem read_weaken (s : Srt E) (t : Any F Γ) : (t.weaken s).read a = (t.read a).weaken s :=
  congrArg (Sigma.mk t.1) (instantiate_rename a _ t.2)

theorem read_app (f x : Any F Γ) : (app f x).read a = app (f.read a) (x.read a) := by
  obtain ⟨s, f⟩ := f
  obtain ⟨r, x⟩ := x
  by_cases h : ∃ c, s = fn r c
  · obtain ⟨c, rfl⟩ := h
    rw [app_mk]
    exact (app_mk (instantiate a f) (instantiate a x)).symm
  · rw [app_unfit h]
    exact (app_unfit (f := read a ⟨s, f⟩) (x := read a ⟨r, x⟩) h).symm

end Any

variable [Names E]

/-- The theory writes HOL Light's constants without names of the frame. -/
def Nameless (E : Extension) [Names E] : Prop :=
  ∀ (c : Names.Known E) {F G : Frame (Constructor.signature (Terms E) AtomicTy)} (a : Assignment F.arity G.arity)
    {Γ : List (Srt E)}, instantiate a (Names.value c : T F Γ (Names.sort c)) = Names.value c

variable (nameless : Nameless E)

/-- The valuation whose terms are read. -/
def Valuation.read (ν : Valuation F Γ) : Valuation G Γ where
  const c s := (ν.const c s).read a
  free v := (ν.free v).read a
  bound n := (ν.bound n).read a
  equality s := by rw [ν.equality]; rfl
  known c := by rw [ν.known]; exact congrArg (Sigma.mk _) (nameless c a)

theorem Valuation.read_under (ν : Valuation F Γ) (s : Srt E) :
    (ν.read a nameless).under s = (ν.under s).read a nameless := by
  refine Valuation.ext (funext fun c => funext fun b => ?_) (funext fun v => ?_) (funext fun n => ?_)
  · exact (Any.read_weaken a s _).symm
  · exact (Any.read_weaken a s _).symm
  · cases n with
    | zero => rfl
    | succ n => exact (Any.read_weaken a s _).symm

/-- **The page term of a kernel term, with its names read**, is its page term at the valuation that is read. -/
theorem term_read (α : AtomicTy → Srt E) (ν : Valuation F Γ) (t : DBTerm) :
    term α (ν.read a nameless) t = (term α ν t).read a := by
  induction t generalizing Γ with
  | const | free | bound => rfl
  | app f x hf hx => rw [term, term, hf, hx, Any.read_app]
  | abs ty t ih => rw [term, term, Valuation.read_under, ih]; rfl
end

theorem primitive_nameless : Nameless primitive := fun c => nomatch c

theorem standard_nameless : Nameless standard := by
  rintro (c | s) F G a Γ
  · cases c <;> kernel_rfl
  · kernel_rfl

/-! ## A constant that is read as its body -/

section Unfolding
variable [Names E] (c : Const) (body : CanonicalTerm)

/-- `u` is the page term of the body of `c`, at the instance of its type that the name `x` of `c` has. -/
def BodyAt (x : (allConstants (E := E)).frame.Names) (u : T (allConstants (E := E)).frame [] x.1.2) : Prop :=
  x.1.1 = c ∧ ∃ types : TypeSubst, x.1.2 = srt atom (types.apply body.ty) ∧
    term atom (valuation allConstants noVariables) ((TypeCorrectTermSubstitution.ofTypes types).apply body).term =
      ⟨x.1.2, u⟩

open Classical in
/-- **The names of `c` are read as instances of its body.** On the page a constant has one name at each sort, and the
sort decides which instance of the body this is. Every other name is read as itself. -/
noncomputable def unfolded : Assignment (allConstants (E := E)).frame.arity (allConstants (E := E)).frame.arity :=
  fun x => if h : ∃ u, BodyAt c body x u then h.choose else allConstants.constant x

variable {c body}

theorem unfolded_other {x : (allConstants (E := E)).frame.Names} (other : x.1.1 ≠ c) :
    unfolded c body x = allConstants.constant x := dite_eq_right fun ⟨_, same, _⟩ => other same

/-- If the type variables of the body occur in the type of the constant, the sort determines the instance of the body.
-/
theorem unfolded_body (bounded : body.term.typeVariables ⊆ body.ty.typeVariables)
    {x : (allConstants (E := E)).frame.Names} {u} (h : BodyAt c body x u) : unfolded c body x = u := by
  have found : ∃ u, BodyAt c body x u := ⟨u, h⟩
  refine (dite_eq_left found).trans ?_
  obtain ⟨_, first, sort, image⟩ := h
  obtain ⟨_, second, sort', image'⟩ := found.choose_spec
  have types : second.apply body.ty = first.apply body.ty := by
    rw [← kind_srt (E := E) (second.apply body.ty), ← sort', sort, kind_srt]
  have bodies : ((TypeCorrectTermSubstitution.ofTypes second).apply body).term =
      ((TypeCorrectTermSubstitution.ofTypes first).apply body).term :=
    SignatureFormation.definition_instance_independent second first body.ty body.term bounded types
  rw [bodies, image] at image'
  exact (eq_of_heq (Sigma.mk.inj image').2).symm

/-- A name without arguments is read as its term. -/
theorem instantiate_constant {G : Frame (Constructor.signature (Terms E) AtomicTy)} (S : Constants E)
    (a : Assignment S.frame.arity G.arity) (x : S.frame.Names) :
    instantiate a (S.constant x : T S.frame [] x.1.2) = a x :=
  (congrArg (fun δ => bind δ (a x)) (funext fun _ => funext fun v => nomatch v)).trans (bind_id (a x))

/-! ### Page terms of closed kernel terms -/

/-- At the sort of a type every constant has a page term of this sort. -/
theorem valuation_sort {Γ : List (Srt E)} (names : Naming Γ) (d : Const) {s : Srt E} (plain : PlainSort s) :
    ((valuation allConstants names).const d s).1 = s := by
  classical
  simp only [valuation]
  split
  · rename_i known
    exact known.choose_spec.2.symm
  split
  · rfl
  rename_i absent
  split
  · rename_i equality
    exact equality.choose_spec.2.symm
  · rename_i other
    exact absurd ⟨plain, fun a same => other ⟨a, congrArg Prod.fst same, congrArg Prod.snd same⟩⟩ absent

theorem valuation_fits {Γ : List (Srt E)} (names : Naming Γ) {t : DBTerm} (closed : t.HasNoFreeVariables) :
    ∀ y ∈ atoms t, (valuation (allConstants (E := E)) names).Fits atom y
  | .inl (d, ty), _ => valuation_sort names d (plain_srt ty)
  | .inr v, mem => absurd (free_mem_atoms mem) (closed.not_occurs v)

theorem omits_atoms : ∀ {t : DBTerm}, t.OmitsConstant c → ∀ {d : Const} {ty : Kind}, .inl (d, ty) ∈ atoms t → d ≠ c
  | .const _ _, omits, _, _, mem => by
      obtain ⟨rfl, _⟩ : _ ∧ _ := by simpa [atoms] using mem
      exact omits
  | .free _, _, _, _, mem => by simp [atoms] at mem
  | .bound _, _, _, _, mem => by simp [atoms] at mem
  | .app _ _, omits, _, _, mem => (List.mem_append.mp mem).elim (omits_atoms omits.1) (omits_atoms omits.2)
  | .abs _ t, omits, _, _, mem => omits_atoms (t := t) omits mem

variable (c body) (nameless : Nameless E)

/-- The valuation at which `c` is its body. -/
noncomputable abbrev atBody : Valuation (allConstants (E := E)).frame [] :=
  (valuation allConstants noVariables).read (unfolded c body) nameless

variable {c body}

theorem atBody_other {d : Const} (other : d ≠ c) (s : Srt E) :
    (atBody c body nameless).const d s = (valuation allConstants noVariables).const d s := by
  classical
  change Any.read _ ((valuation allConstants noVariables).const d s) = _
  simp only [valuation]
  split
  · exact congrArg (Sigma.mk _) (nameless _ _)
  split
  · exact congrArg (Sigma.mk s) ((instantiate_constant allConstants _ _).trans (unfolded_other other))
  split <;> rfl

/-- A closed term without `c` has the page term that it had. -/
theorem term_atBody {t : DBTerm} {ty : Kind} (typed : t.inferType [] = some ty) (closed : t.HasNoFreeVariables)
    (omits : t.OmitsConstant c) :
    term atom (atBody c body nameless) t = term atom (valuation allConstants noVariables) t :=
  term_congr atom (DBTerm.looseBelow_of_inferType typed)
    (fun y mem => match y, mem with
      | .inl (_, _), mem => atBody_other nameless (omits_atoms omits mem) _
      | .inr v, mem => absurd (free_mem_atoms mem) (closed.not_occurs v))
    fun n lt => absurd lt (Nat.not_lt_zero n)

theorem atBody_fits {y : Atom} : (atBody c body nameless).Fits atom y ↔
    (valuation (allConstants (E := E)) noVariables).Fits atom y := by
  cases y <;> rfl

/-- **At each instance of its type `c` is the instance of its body.** -/
theorem atBody_constant (new : ∀ k : Names.Known E, Names.constant k ≠ c) (apart : c ≠ .equality)
    (closed : body.term.HasNoFreeVariables) (bounded : body.term.typeVariables ⊆ body.ty.typeVariables)
    (types : TypeSubst) : (atBody c body nameless).const c (srt atom (types.apply body.ty)) =
      term atom (valuation allConstants noVariables) ((TypeCorrectTermSubstitution.ofTypes types).apply body).term := by
  have sort := term_sort (ν := valuation (allConstants (E := E)) noVariables) atom
    ((TypeCorrectTermSubstitution.ofTypes types).apply body).checked (valuation_fits noVariables (closed.applied _))
      fun _ _ look => by simp at look
  generalize image : term atom (valuation (allConstants (E := E)) noVariables)
    ((TypeCorrectTermSubstitution.ofTypes types).apply body).term = value at sort ⊢
  obtain ⟨s, u⟩ := value
  obtain rfl : s = srt atom (types.apply body.ty) := sort
  let x : (allConstants (E := E)).frame.Names :=
    ⟨(c, srt atom (types.apply body.ty)), plain_srt _, fun _ same => apart (congrArg Prod.fst same)⟩
  have here := valuation_const allConstants noVariables x fun k same => new k same.1.symm
  exact (congrArg (Any.read (unfolded c body)) here).trans (congrArg (Sigma.mk _)
    ((instantiate_constant allConstants _ x).trans (unfolded_body bounded ⟨rfl, types, rfl, image⟩)))
end Unfolding

/-! ### Without the constant -/

section Omits
variable {c : Const}

theorem omits_closeFreeAt {v : SourceVar} : ∀ {t : DBTerm} {k : Nat}, t.OmitsConstant c →
    (DBTerm.closeFreeAt v k t).OmitsConstant c
  | .const _ _, _, omits => by simpa only [DBTerm.closeFreeAt] using omits
  | .free w, k, _ => by
      by_cases same : v = w
      · subst same
        rw [DBTerm.closeFreeAt_exact]
        trivial
      · rw [DBTerm.closeFreeAt_other v w k same]
        trivial
  | .bound _, _, _ => by
      simp only [DBTerm.closeFreeAt]
      trivial
  | .app _ _, _, omits => by
      simp only [DBTerm.closeFreeAt]
      exact ⟨omits_closeFreeAt omits.1, omits_closeFreeAt omits.2⟩
  | .abs _ t, _, omits => by
      simp only [DBTerm.closeFreeAt]
      exact omits_closeFreeAt (t := t) omits

theorem omits_closure (apart : c ≠ .equality) {t : DBTerm} (omits : t.OmitsConstant c) :
    t.closure.OmitsConstant c := by
  have equality : Const.equality ≠ c := fun same => apart same.symm
  unfold DBTerm.closure
  induction t.freeVariables with
  | nil => exact omits
  | cons v vs ih =>
      exact ⟨⟨equality, omits_closeFreeAt ih⟩, ⟨equality, trivial⟩, trivial⟩

/-- Implication, written out, mentions only equality. -/
theorem omits_imp (apart : c ≠ .equality) : ExcludedMiddle.impDB.OmitsConstant c := by
  have equality : Const.equality ≠ c := fun same => apart same.symm
  simp [ExcludedMiddle.impDB, ExcludedMiddle.andDB, equalityDB, PrimitiveSentences.truthDB,
    PrimitiveSentences.identityBool, DBTerm.OmitsConstant, equality]

/-- A constant carries the text of its definition, so it does not occur in the text. -/
theorem toDB_omits {name : Name} {source : SourceTerm} : ∀ (t : SourceTerm) (binders : List SourceVar),
    sizeOf t ≤ sizeOf source → (t.toDB binders).OmitsConstant (.mk name (.defined source))
  | .const d ty, binders, small => by
      simp only [SourceTerm.toDB, DBTerm.OmitsConstant]
      rintro rfl
      simp only [SourceTerm.const.sizeOf_spec, Const.mk.sizeOf_spec, ConstProvenance.defined.sizeOf_spec] at small
      omega
  | .var _ _, binders, _ => by
      simp only [SourceTerm.toDB]
      split <;> trivial
  | .app f x, binders, small => by
      simp only [SourceTerm.app.sizeOf_spec] at small
      simp only [SourceTerm.toDB]
      exact ⟨toDB_omits f binders (by omega), toDB_omits x binders (by omega)⟩
  | .abs v ty t, binders, small => by
      simp only [SourceTerm.abs.sizeOf_spec] at small
      simp only [SourceTerm.toDB]
      exact toDB_omits t _ (by omega)
termination_by t => sizeOf t
end Omits

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
