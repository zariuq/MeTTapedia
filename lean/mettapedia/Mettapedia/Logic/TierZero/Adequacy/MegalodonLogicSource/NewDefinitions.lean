module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LibraryDefinitions
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Developments

/-!
# Megalodon's check for definitions

Megalodon admits a definition of `c`, with the type `A` and the body `t`, if `c` is new, `A` is a closed type, `t` is
in normal form, and `t` has the type `A` in the environment as it was before (`Admits.definition`). This file proves
that the check is enough, and that such a definition can be unfolded.

* `definition_adds_nothing`: with the definition the kernel accepts the same sequents about the old constants as
  without.
* `pageDerives_definition_iff`: the page derives the same sequents about them.
* `pageDerives_unfolded_iff`: the page derives a sequent of propositions that mentions `c` exactly when it derives the
  sequent in which `c` has been replaced by `t`, over the environment without the definition. The constant can be
  polymorphic. Then each of its instances is replaced by the instance of the body at the same types.

The reason is the hypothesis of the general theorem on libraries. When `c` is read as `t`, every line of the
environment with the definition becomes derivable without it (`line_unfolded`). Only two of the kernel's four
conditions are used: `c` is new, and `t` has the type `A`. The second one gives the reading of `t` at every instance
of `A` (`exists_body`), and says that `t` mentions only old names.

The theorems are about one definition. A library with several is built one step after the other, and each step adds
nothing. What happens without the condition on names is shown by `curry_derives`: a definition that mentions its own
constant proves everything.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding (bind bind_id)
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment generator)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm weakenCtx weakenCtx_const substConst)
open NativeAdmission (Authority Item Admits addTerm)
open JudgmentsWithProofs (ClosedJudgment Lines RespectsEquality declared derivesWith_line derivesWith_read_iff
  derivesWith_unfolded_iff sequent_back)
open GuardedPremises (Query Facts)
open FamilyFormation (equation EqualityLaw DerivesWith)

variable {d : Nat} {E E' : Environment}

/-! ## Constants that are read as terms -/

/-- For each constant of the environment `E` a closed term over the environment `E'`. -/
abbrev Images (E E' : Environment) (d : Nat) := ∀ {a : Simple d}, Constant E a → ClosedTerm (Constant E') a

/-- **The constants on the page, read as closed terms.** -/
def reading (image : Images E E' d) : Assignment (frame E d).arity (frame E' d).arity :=
  fun c => onPage constants (image c.2)

/-- The reading of a term on the page is the term with its constants replaced. -/
theorem instantiate_onPage (image : Images E E' d) {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (s : STerm E Δ a) :
    Mettapedia.OSLF.Binding.ContextualFamily.instantiate (reading image) (onPage constants s) =
      onPage constants (substConst image s) := by
  induction s with
  | var v => rfl
  | @const a Δ c =>
    refine Eq.trans ?_ (onPage_weakenCtx constants Δ (image c)).symm
    exact congrArg (fun σ => bind (S := Ops (frame E' d)) σ (onPage constants (image c)))
      (funext fun _ => funext fun v => nomatch v)
  | app _ _ one two => exact congrArg₂ Ap one two
  | lam _ ih => exact congrArg Lam ih
  | imp _ _ one two => exact congrArg₂ Imp one two
  | all _ ih => exact congrArg All ih
  | top | bot | and | or | not | eq | ex => rfl

/-- The same for a sequent of simply typed propositions. -/
theorem instantiate_sequent (image : Images E E' d) {Γ : List (Simple d)} (ms : List (STerm E Γ .prop))
    (m : STerm E Γ .prop) :
    (⟨Γ.map sort, (ms.map (onPage constants)).map «theorem», «theorem» (onPage constants m)⟩ :
      Query Judged (frame E d)).instantiate (reading image) =
        ⟨Γ.map sort, ((ms.map fun r => substConst image r).map (onPage constants)).map «theorem»,
          «theorem» (onPage constants (substConst image m))⟩ := by
  refine congrArg₂ (HypotheticalJudgments.Sequent.mk (Γ.map sort)) ?_ (congrArg «theorem» (instantiate_onPage image m))
  induction ms with
  | nil => rfl
  | cons r _ ih => exact congrArg₂ List.cons (congrArg «theorem» (instantiate_onPage image r)) ih

/-- **A term of the kernel has the reading with the constants replaced**, over the other environment, if this holds for
the names in the term. -/
theorem Reads.through (image : Images E E' d) {P : Name → Prop}
    (names : ∀ {a : Simple d} (c : Constant E a), Names P c.head.term →
      Reads E' [] (c.types.map some) c.head.term (image c))
    {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d} {s : STerm E Γ a}
    (h : Reads E σ S t s) : Names P t → Reads E' σ S t (substConst image s) := by
  induction h with
  | var v => exact fun _ => .var v
  | named c h | prim c h =>
    intro known
    have there := (names c (by rw [h]; exact known)).closed
    rw [h] at there
    exact there _ _
  | app _ _ one two => exact fun known => .app (one known.1) (two known.2)
  | lam type _ ih => exact fun known => .lam type (ih known)
  | imp _ _ one two => exact fun known => .imp (one known.1) (two known.2)
  | all type _ ih => exact fun known => .all type (ih known)
  | typeApp type _ ih => exact fun known => .typeApp type (ih known)
  | typeLam _ ih => exact fun known => .typeLam (ih known)

/-! ## The environment with one more definition -/

section Definition
variable {name : Name} {type : Tp} {body : Tm}

theorem lookup_definition (n : Name) : (addTerm E ⟨name, type, some body⟩).lookupTerm? n =
    if name = n then some ⟨name, type, some body⟩ else E.lookupTerm? n := by
  simp only [Environment.lookupTerm?, addTerm, lookupTermList?, beq_iff_eq]

theorem type_new : (Head.named name).type? (addTerm E ⟨name, type, some body⟩) = some type := by
  rw [Head.type?, lookup_definition, ite_eq_left rfl]
  rfl

theorem body_new : (Head.named name).body? (addTerm E ⟨name, type, some body⟩) = some body := by
  rw [Head.body?, lookup_definition, ite_eq_left rfl]
  rfl

/-- Every other name has the type and the definition that it had. -/
theorem type_other {h : Head} (other : h ≠ .named name) :
    h.type? (addTerm E ⟨name, type, some body⟩) = h.type? E := by
  cases h with
  | named n => rw [Head.type?, Head.type?, lookup_definition, ite_eq_right fun same : name = n => other (same ▸ rfl)]
  | prim i => rfl

theorem body_other {h : Head} (other : h ≠ .named name) :
    h.body? (addTerm E ⟨name, type, some body⟩) = h.body? E := by
  cases h with
  | named n => rw [Head.body?, Head.body?, lookup_definition, ite_eq_right fun same : name = n => other (same ▸ rfl)]
  | prim i => rfl

variable {a : Simple d}

/-- A constant of the environment is not the new one. -/
theorem Constant.head_old (fresh : E.lookupTerm? name = none) (c : Constant E a) : c.head ≠ .named name := by
  intro same
  have declared := c.declared
  rw [same, Head.type?, fresh] at declared
  cases declared

/-- It is a constant of the larger environment. -/
def Constant.larger (fresh : E.lookupTerm? name = none) (c : Constant E a) :
    Constant (addTerm E ⟨name, type, some body⟩) a :=
  ⟨c.head, c.type, (type_other (c.head_old fresh)).trans c.declared, c.types, c.typed⟩

/-- A constant of the larger environment that is not the new one. -/
def Constant.smaller (c : Constant (addTerm E ⟨name, type, some body⟩) a) (other : c.head ≠ .named name) :
    Constant E a :=
  ⟨c.head, c.type, (type_other other).symm.trans c.declared, c.types, c.typed⟩

variable (checked : Checked E) (typed : inferTerm E 0 [] body = some type)

include checked typed in
/-- **The definition has a reading at the types of the new constant**, because it has the declared type. -/
theorem exists_body (c : Constant (addTerm E ⟨name, type, some body⟩) a) (new : c.head = .named name) :
    ∃ r : ClosedTerm (Constant E) a, Reads E [] (c.types.map some) body r := by
  have same : c.type = type := Option.some.inj (c.declared.symm.trans (new ▸ type_new))
  exact (exists_reading checked.types (typed.trans (congrArg some same.symm)) rfl .nil).2 c.typed

open Classical in
/-- **The new constant is read as its definition**, at the types of the constant, and every other constant as itself. -/
noncomputable def unfolded : Images (addTerm E ⟨name, type, some body⟩) E d := fun c =>
  if new : c.head = .named name then (exists_body checked typed c new).choose else .const (c.smaller new)

theorem unfolded_new (c : Constant (addTerm E ⟨name, type, some body⟩) a) (new : c.head = .named name) :
    Reads E [] (c.types.map some) body (unfolded checked typed c) := by
  rw [unfolded, dite_eq_left new]
  exact (exists_body checked typed c new).choose_spec

theorem unfolded_other (c : Constant (addTerm E ⟨name, type, some body⟩) a) (other : c.head ≠ .named name) :
    unfolded checked typed c = .const (c.smaller other) := by
  rw [unfolded, dite_eq_right other]

/-- A term that mentions only what `E` declares keeps its reading. -/
theorem Reads.unfolded (fresh : E.lookupTerm? name = none) {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d}
    {t : Tm} {s : STerm (addTerm E ⟨name, type, some body⟩) Γ a} (h : Reads (addTerm E ⟨name, type, some body⟩) σ S t s)
    (names : Names (Known E) t) : Reads E σ S t (substConst (unfolded checked typed) s) := by
  refine h.through (MegalodonLogicSource.unfolded checked typed) (fun c known => ?_) names
  have other : c.head ≠ .named name := by
    intro new
    rw [new] at known
    obtain ⟨_, found⟩ := known
    rw [fresh] at found
    cases found
  rw [unfolded_other checked typed c other]
  exact reads_head (c.smaller other)

/-! ## The lines of the larger environment -/

/-- The names in a proposition with type quantifiers in front. -/
theorem names_typeAlls {P : Name → Prop} : ∀ (n : Nat) {p : Tm}, Names P (typeAlls n p) → Names P p
  | 0, _, h => h
  | n + 1, _, h => names_typeAlls n (show Names P (typeAlls n _) from h)

/-- What an environment adds are its lines. -/
theorem pageDerives_eq (C : GuardedPremises.Interpretation (frame E d)) : PageDerives E C =
    DerivesWith (FamilyFormation.reconstructed signature) (frame E d) C (EqualityLaw ⊔ Lines (Line E d)) :=
  congrArg (fun I => DerivesWith (FamilyFormation.reconstructed signature) (frame E d) C (EqualityLaw ⊔ I)) stored_eq

/-- A line of an environment is derivable over it. -/
theorem pageDerives_line (C : GuardedPremises.Interpretation (frame E d)) {j : ClosedJudgment Judged (frame E d)}
    (line : Line E d j) : PageDerives E C ⟨[], [], j⟩ := by
  rw [pageDerives_eq]
  exact derivesWith_line _ C line

variable (fresh : E.lookupTerm? name = none)

include fresh in
/-- **Every line of the larger environment becomes derivable** when the new constant is read as its definition. Its own
line is read as `t == t`, because the definition has one reading at given types. A definition and a known theorem of `E`
mention only constants of `E`, and are read as themselves. -/
theorem line_unfolded (C : GuardedPremises.Interpretation (frame E d))
    {j : ClosedJudgment Judged (frame (addTerm E ⟨name, type, some body⟩) d)}
    (line : Line (addTerm E ⟨name, type, some body⟩) d j) :
    PageDerives E C ⟨[], [], j.instantiate (reading (unfolded checked typed))⟩ := by
  rcases line with ⟨c, found, reads⟩ | ⟨found, reads⟩
  · rename_i a b r
    refine (congrArg (fun j => PageDerives E C ⟨[], [], j⟩) (congrArg₂ (equation (js := judgments))
      (instantiate_onPage (Δ := []) (unfolded checked typed) (.const c))
      (instantiate_onPage (unfolded checked typed) r))).mpr ?_
    by_cases new : c.head = .named name
    · obtain rfl : body = b := Option.some.inj (body_new.symm.trans (new ▸ found))
      rw [(reads.unfolded checked typed fresh (names_of_infer typed)).unique_at (unfolded_new checked typed c new)]
      exact (pageTheory C).equality.refl [] _
    · rw [body_other new] at found
      have there := reads.unfolded checked typed fresh
        (names_of_infer (checked.bodies c.head c.type b ((type_other new).symm.trans c.declared) found))
      have same := unfolded_other checked typed c new
      exact (congrArg (fun t => PageDerives E C ⟨[], [], equation (js := judgments) (onPage constants t)
        (onPage constants (substConst (unfolded checked typed) r))⟩) same).mpr
          (pageDerives_line C (.definition (c.smaller new) found there))
  · rename_i h q σ s
    have there := reads.unfolded checked typed fresh (names_typeAlls _ (names_of_check (checked.known h _ found)))
    exact (congrArg (fun p => PageDerives E C ⟨[], [], «theorem» p⟩) (instantiate_onPage _ s)).mpr
      (pageDerives_line C (.known found there))

/-- The constants of `E`, in the larger environment. -/
def kept : Images E (addTerm E ⟨name, type, some body⟩) d := fun c => .const (c.larger fresh)

theorem Reads.kept {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {s : STerm E Γ a}
    (h : Reads E σ S t s) : Reads (addTerm E ⟨name, type, some body⟩) σ S t
      (substConst (MegalodonLogicSource.kept fresh) s) :=
  h.through (P := fun _ => True) _ (fun c _ => reads_head (c.larger fresh)) (.of_forall (fun _ => trivial) t)

/-- Every line of `E` is a line of the larger environment. -/
theorem line_kept {j : ClosedJudgment Judged (frame E d)} (line : Line E d j) :
    Line (addTerm E ⟨name, type, some body⟩) d (j.instantiate (reading (kept fresh))) := by
  rcases line with ⟨c, found, reads⟩ | ⟨found, reads⟩
  · rename_i a b r
    refine (congrArg (Line _ d) (congrArg₂ (equation (js := judgments))
      (instantiate_onPage (Δ := []) (kept fresh) (.const c)) (instantiate_onPage (kept fresh) r))).mpr ?_
    exact .definition (c.larger fresh) ((body_other (c.head_old fresh)).trans found) (reads.kept fresh)
  · exact (congrArg (fun p => Line _ d («theorem» p)) (instantiate_onPage _ _)).mpr (.known found (reads.kept fresh))

/-- A constant of `E` comes back unchanged. -/
theorem unfolded_kept (n : (frame E d).Names) :
    Mettapedia.OSLF.Binding.ContextualFamily.instantiate (reading (unfolded checked typed))
      (reading (kept fresh) n) = generator (frame E d).arity n := by
  obtain ⟨a, c⟩ := n
  refine (instantiate_onPage (Δ := []) (unfolded checked typed) (.const (c.larger fresh))).trans ?_
  exact congrArg (onPage constants) (unfolded_other checked typed (c.larger fresh) (c.head_old fresh))

/-! ## The page -/

include checked typed in
/-- **A definition adds nothing.** A sequent over `E` is derivable over the environment with the definition exactly
when it is derivable over `E`. -/
theorem pageDerives_definition_iff (C : GuardedPremises.Interpretation (frame (addTerm E ⟨name, type, some body⟩) d))
    (C' : GuardedPremises.Interpretation (frame E d)) (q : Query Judged (frame E d)) :
    PageDerives (addTerm E ⟨name, type, some body⟩) C (q.instantiate (reading (kept fresh))) ↔ PageDerives E C' q := by
  have lines (j) (line : Line (addTerm E ⟨name, type, some body⟩) d j) := line_unfolded checked typed fresh C' line
  have back := sequent_back _ _ (unfolded_kept checked typed fresh) q
  rw [pageDerives_eq] at lines ⊢
  rw [pageDerives_eq]
  exact derivesWith_read_iff core_fits C C' _ _ lines
    (fun _ line => derivesWith_line _ C (line_kept fresh line)) back

set_option smartUnfolding false in
/-- The form of `theorem(p)` respects equality, by the page's inference `conversion`. -/
theorem theorem_respects (C : GuardedPremises.Interpretation (frame E d)) {Γ : List (Srt d)}
    (p : T (frame E d) Γ prop) :
    RespectsEquality (cs := .ofList signature.constructors) (decl := declared signature.judgments) (F := frame E d)
      (PageDerives E C) («theorem» p) := by
  rintro Δ hs (_ | ⟨x, _ | _⟩) (_ | ⟨y, _ | _⟩) same derived
  refine (pageTheory C).closed.conversion hs x y derived ?_
  exact cast (congrArg (fun hs => PageDerives E C ⟨Δ, hs, equation (js := judgments) x y⟩)
    (HypotheticalJudgments.JudgmentAt.map_weaken_nil hs)) (same _ List.mem_cons_self)

/-- Every constant of the larger environment equals what it is read as. -/
theorem constant_unfolded (C : GuardedPremises.Interpretation (frame (addTerm E ⟨name, type, some body⟩) d))
    (n : (frame (addTerm E ⟨name, type, some body⟩) d).Names) :
    PageDerives (addTerm E ⟨name, type, some body⟩) C ⟨[], [], equation (js := judgments)
      (generator (frame (addTerm E ⟨name, type, some body⟩) d).arity n)
      (Mettapedia.OSLF.Binding.ContextualFamily.instantiate (reading (kept fresh))
        (reading (unfolded checked typed) n))⟩ := by
  obtain ⟨a, c⟩ := n
  refine (congrArg (fun t => PageDerives _ C ⟨[], [], equation (js := judgments) (constant c) t⟩)
    (instantiate_onPage (kept fresh) (unfolded checked typed c))).mpr ?_
  by_cases new : c.head = .named name
  · have found : c.head.body? (addTerm E ⟨name, type, some body⟩) = some body := new ▸ body_new
    exact pageDerives_line C (.definition c found ((unfolded_new checked typed c new).kept fresh))
  · have same := unfolded_other checked typed c new
    exact (congrArg (fun t => PageDerives _ C ⟨[], [], equation (js := judgments) (constant c)
      (onPage constants (substConst (kept fresh) t))⟩) same).mpr ((pageTheory C).equality.refl [] (constant c))

set_option smartUnfolding false in
include fresh in
/-- **A definition can be unfolded.** The page derives a sequent that mentions the new constant exactly when it
derives over `E` the sequent in which the constant has been replaced, at all of its types, by its definition at these
types. -/
theorem pageDerives_unfolded_iff (C : GuardedPremises.Interpretation (frame (addTerm E ⟨name, type, some body⟩) d))
    (C' : GuardedPremises.Interpretation (frame E d)) {Γ : List (Srt d)}
    (hs : List (T (frame (addTerm E ⟨name, type, some body⟩) d) Γ prop))
    (p : T (frame (addTerm E ⟨name, type, some body⟩) d) Γ prop) :
    PageDerives (addTerm E ⟨name, type, some body⟩) C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      PageDerives E C' ((⟨Γ, hs.map «theorem», «theorem» p⟩ : Query Judged _).instantiate
        (reading (unfolded checked typed))) := by
  have lines (j) (line : Line (addTerm E ⟨name, type, some body⟩) d j) := line_unfolded checked typed fresh C' line
  have defined := constant_unfolded checked typed fresh C
  have respects (j) (mem : j ∈ «theorem» p :: hs.map «theorem») :
      RespectsEquality (cs := .ofList signature.constructors) (decl := declared signature.judgments)
        (PageDerives (addTerm E ⟨name, type, some body⟩) C) j := by
    obtain ⟨p', rfl⟩ : ∃ p', j = «theorem» p' := (List.mem_cons.mp mem).elim (fun same => ⟨p, same⟩) fun there =>
      (List.mem_map.mp there).elim fun p' both => ⟨p', both.2.symm⟩
    exact theorem_respects C p'
  rw [pageDerives_eq] at lines defined respects ⊢
  rw [pageDerives_eq]
  exact derivesWith_unfolded_iff core_fits C C' _ (reading (kept fresh)) lines
    (fun _ line => derivesWith_line _ C (line_kept fresh line)) defined respects

/-! ## The kernel -/

/-- **The page and the kernel, for the readings of its propositions.** -/
theorem accepts_iff_reads (checked : Checked E) (C : GuardedPremises.Interpretation (frame E d)) {Γ : List (Simple d)}
    {H : List Tm} {q : Tm} {ms : List (STerm E Γ .prop)} {m : STerm E Γ .prop} (reads : Reads E (generic d) [] q m)
    (all : List.Forall₂ (fun m t => Reads E (generic d) [] t m) ms H) :
    PageDerives E C ⟨Γ.map sort, (ms.map (onPage constants)).map «theorem», «theorem» (onPage constants m)⟩ ↔
      Accepts E ⟨d, Γ.map reify, H⟩ q := by
  have pures : ∀ r ∈ ms, Pure r := by
    induction all with
    | nil => simp
    | cons one _ ih => exact List.forall_mem_cons.mpr ⟨one.pure, ih⟩
  refine ((presents checked C).agreement _ _ (List.forall_mem_cons.mpr ⟨plain_onPage returns_constants m reads.pure,
    List.forall_mem_map.mpr fun r mem => plain_onPage returns_constants r (pures r mem)⟩)).trans
      (accepts_congr (sameNormal_onPage returns_constants checked reads) ?_)
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_left_iff.mpr
    (all.imp fun _ _ one => sameNormal_onPage returns_constants checked one))

end Definition

/-- **A definition that the kernel admits adds nothing.** Let `H` and `q` be propositions over `E`, in a context of
plain types. The kernel accepts `q` from `H` in the environment with the definition exactly when it accepts it in `E`.
-/
theorem definition_adds_nothing {authority : Authority} {fuel : Nat} {name : Name} {type : Tp} {body : Tm}
    (checked : Checked E) (step : Admits authority fuel E (.definition name type body) E') {Θ : List Tp} {H : List Tm}
    {q : Tm} (types : ∀ a ∈ Θ, a.plainWellFormed d = true)
    (typed : ∀ t ∈ q :: H, inferTerm E d Θ t = some .prop) :
    Accepts E' ⟨d, Θ, H⟩ q ↔ Accepts E ⟨d, Θ, H⟩ q := by
  have after := checked.admits step
  cases step with | definition fresh _ _ bodyTyped => ?_
  obtain ⟨Γ, rfl⟩ := exists_types types
  obtain ⟨one, others⟩ := List.forall_mem_cons.mp typed
  obtain ⟨m, reads⟩ := exists_reading_generic (Δ := Γ) (a := .prop) checked.types one
  obtain ⟨ms, all⟩ : ∃ ms : List (STerm E Γ .prop), List.Forall₂ (fun m t => Reads E (generic d) [] t m) ms H := by
    clear typed one reads
    induction H with
    | nil => exact ⟨[], .nil⟩
    | cons t H ih =>
      obtain ⟨here, rest⟩ := List.forall_mem_cons.mp others
      obtain ⟨m', reads⟩ := exists_reading_generic (Δ := Γ) (a := .prop) checked.types here
      obtain ⟨ms, all⟩ := ih rest
      exact ⟨m' :: ms, .cons reads all⟩
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (frame (addTerm E ⟨name, type, some body⟩) d)
  obtain ⟨C'⟩ := JudgmentsWithProofs.exists_interpretation (frame E d)
  have there : List.Forall₂ (fun m t => Reads (addTerm E ⟨name, type, some body⟩) (generic d) [] t m)
      (ms.map fun r => substConst (kept fresh) r) H :=
    List.forall₂_map_left_iff.mpr (all.imp fun _ _ one => one.kept fresh)
  refine (accepts_iff_reads after C (reads.kept fresh) there).symm.trans (Iff.trans (Iff.of_eq ?_)
    ((pageDerives_definition_iff checked bodyTyped fresh C C' _).trans (accepts_iff_reads checked C' reads all)))
  exact congrArg (PageDerives _ C) (instantiate_sequent (kept fresh) ms m).symm

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
