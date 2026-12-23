module

public import Mathlib.Data.List.Sigma
public import Mettapedia.OSLF.Syntax.BindingSignatureABTReadback
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComparableJudgments
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Legible

/-!
# The values that a checker finds

A checker uses an inference before it knows the values of all its unknowns. `Found` is what it has found: values for
some unknowns, each at its sorts. With them it computes the judgments that mention no other unknown (`instance?`), and
the hypotheses under which it asks a premise (`premiseFacts?`). The answer to a premise proposes further values
(`proposed`).

Each of these functions is compared with `read`, which supplies all unknowns at once. If the values `θ` agree with what
is found, then the function gives exactly the judgments that belong to `θ`.

A proof can also be a variable. Then it proves the hypothesis that has this variable (`cited`).

The last part is about the values that stand in a proof. `record` lists them. It goes through the premises in the order
in which a checker does: whatever a premise needs is known there (`mem_require`), and nothing is listed twice
(`nodup_record`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields fillFields_congr headsFields rigidFields
  proposalsFields proposalsFields_fill)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Head lower lowerArgs index readArgs readArgs_lower read_lower)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (skeletonArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Known Stage Values tree treeAt tree_asked chosen value mentioned determined inputs record close
  sortsOfTerms)

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {rs decl tests : Schemes H Relation}

attribute [local instance] sortEquality

/-- A judgment of a premise, once sorts and values are supplied, as a tree. -/
theorem tree_read {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}
    (σ : U → Ty H V) (θ : Values rs A B Ω σ) (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    tree (read σ θ bs j) = treeAt ⟨σ, θ⟩ bs.length j := by
  have asked := tree_asked ⟨σ, θ⟩ [] ⟨bs, [], j⟩
  rwa [RecordedProofs.asked, request_read] at asked

/-- Some values for the unknowns of an inference, each at its sorts. An earlier value counts more than a later one. -/
abbrev Found (A : Frame (Constructor.signature cs U)) (B : Frame (Constructor.signature cs V)) (Ω : List (Ty H V))
    (σ : U → Ty H V) :=
  List (Σ n : A.Names, Term (ParameterTerms cs B) ((A.arity n).1.map (Ty.subst σ) ++ Ω) ((A.arity n).2.subst σ))

namespace Found
variable {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}
  {σ : U → Ty H V} [DecidableEq A.Names]

/-- There is a value for each of the given unknowns. -/
def covers (found : Found A B Ω σ) (ns : List A.Names) : Bool := ns.all fun n => (found.dlookup n).isSome

/-- The values `θ` are those that are found. -/
def Agrees (found : Found A B Ω σ) (θ : Values rs A B Ω σ) : Prop := ∀ n v, found.dlookup n = some v → θ n = v

/-- The value of an unknown as a tree. If there is none, the tree means nothing. -/
def valueTree (found : Found A B Ω σ) (n : A.Names) : SignatureIndexedABT.Term (Head (ParameterTerms cs B)) :=
  ((found.dlookup n).map (lower (S := ParameterTerms cs B))).getD (.idx 0)

section Order
variable {found more : Found A B Ω σ} {θ : Values rs A B Ω σ}

theorem covers_iff {ns : List A.Names} : found.covers ns = true ↔ ∀ n ∈ ns, ∃ v, found.dlookup n = some v := by
  simp only [covers, List.all_eq_true, Option.isSome_iff_exists]

theorem covers_mono {ns ms : List A.Names} (within : ∀ n ∈ ns, n ∈ ms) (covered : found.covers ms = true) :
    found.covers ns = true :=
  covers_iff.mpr fun n mem => covers_iff.mp covered n (within n mem)

theorem covers_append {ns : List A.Names} (covered : found.covers ns = true) : (found ++ more).covers ns = true := by
  refine covers_iff.mpr fun n mem => ?_
  obtain ⟨v, known⟩ := covers_iff.mp covered n mem
  exact ⟨v, by rw [List.dlookup_append, known, Option.some_or]⟩

theorem Agrees.first (agrees : Agrees (found ++ more) θ) : Agrees found θ :=
  fun n v known => agrees n v (by rw [List.dlookup_append, known, Option.some_or])

/-- Right values can be added. -/
theorem Agrees.append (agrees : Agrees found θ) (right : ∀ p ∈ more, θ p.1 = p.2) : Agrees (found ++ more) θ := by
  intro n v known
  rw [List.dlookup_append, Option.or_eq_some_iff] at known
  rcases known with known | ⟨_, known⟩
  · exact agrees n v known
  · exact right _ (List.of_mem_dlookup known)
end Order

/-! ## Judgments -/

variable [DecidableEq V]

/-- **A judgment of the inference with the values that are found**, unless it mentions another unknown. -/
def instance? (found : Found A B Ω σ) (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    Option (JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω)) :=
  if found.covers (mentioned j).terms then
    (readArgs (S := ParameterTerms cs B) (fillFields (chosen B σ) found.valueTree bs.length (skeletonArgs j.arguments))
      _ _).map (JudgmentAt.mk (j.head.subst σ))
  else none

theorem instance?_eq {found : Found A B Ω σ} {θ : Values rs A B Ω σ} (agrees : Agrees found θ) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    found.instance? bs j = if found.covers (mentioned j).terms then some (read σ θ bs j) else none := by
  unfold instance?
  split
  case isFalse => rfl
  case isTrue covered =>
    have same : fillFields (chosen B σ) found.valueTree bs.length (skeletonArgs j.arguments) =
        lowerArgs (S := ParameterTerms cs B) (read σ θ bs j).arguments := by
      refine Eq.trans (fillFields_congr _ _ ⟨fun _ _ => rfl, fun n mem => ?_⟩)
        (congrArg Prod.snd (tree_read σ θ bs j)).symm
      obtain ⟨v, known⟩ := covers_iff.mp covered n
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))
      obtain rfl := agrees n v known
      exact congrArg (fun v => (Option.map (lower (S := ParameterTerms cs B)) v).getD (.idx 0)) known
    rw [same]
    exact congrArg _ (readArgs_lower (S := ParameterTerms cs B) (read σ θ bs j).arguments)

/-! ## What an answer proposes -/

/-- **The values that an answer proposes** for the unknowns that its judgment determines. -/
def proposed (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ []))
    (answer : JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω)) : Found A B Ω σ :=
  (proposalsFields bs.length (skeletonArgs j.arguments)
    (lowerArgs (S := ParameterTerms cs B) answer.arguments)).filterMap
      fun (n, tree) => (CommonABT.read (S := ParameterTerms cs B) tree _ _).map (Sigma.mk n)

omit [DecidableEq A.Names] in
theorem proposed_read (θ : Values rs A B Ω σ) (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    proposed bs j (read σ θ bs j) = (determined bs.length j).terms.map fun n => ⟨n, θ n⟩ := by
  have trees : lowerArgs (S := ParameterTerms cs B) (read σ θ bs j).arguments = _ :=
    congrArg Prod.snd (tree_read σ θ bs j)
  unfold proposed
  rw [trees]
  simp only [treeAt, proposalsFields_fill, List.filterMap_map]
  exact (List.filterMap_congr fun n _ => congrArg (Option.map (Sigma.mk n))
    (read_lower (S := ParameterTerms cs B) (θ n))).trans (congrFun List.filterMap_eq_map _)

/-! ## All values -/

section All
variable {ns : List A.Names} (every : ∀ n, n ∈ ns) {found : Found A B Ω σ} {θ : Values rs A B Ω σ}

/-- The values of all unknowns, if there is one for each. The list `ns` contains every unknown. -/
def all? (found : Found A B Ω σ) : Option (Values rs A B Ω σ) :=
  if covered : found.covers ns then some fun n => (found.dlookup n).get (List.all_eq_true.mp covered n (every n))
  else none

omit [DecidableEq V] in
theorem agrees_of_all (all : found.all? (rs := rs) every = some θ) : Agrees found θ := by
  unfold all? at all
  split at all
  · obtain rfl := Option.some.inj all
    exact fun n v known => Option.get_of_eq_some _ known
  · cases all

omit [DecidableEq V] in
theorem all_of_agrees (agrees : Agrees found θ) (covered : found.covers ns = true) : found.all? every = some θ := by
  unfold all?
  rw [dite_eq_left covered]
  refine congrArg some (funext fun n => ?_)
  obtain ⟨v, known⟩ := covers_iff.mp covered n (every n)
  simp only [known, Option.get_some, agrees n v known]
end All

/-! ## The hypotheses of a premise -/

theorem mapM_ite {X Y : Type} {f : X → Option Y} {c : X → Bool} {g : X → Y}
    (same : ∀ x, f x = if c x then some (g x) else none) :
    ∀ xs : List X, xs.mapM f = if xs.all c then some (xs.map g) else none
  | [] => rfl
  | x :: xs => by
      rw [List.mapM_cons, same x, mapM_ite same xs, List.all_cons]
      cases c x <;> cases xs.all c <;> rfl

section Hypotheses
variable {P : ProofSort H} {bs : List (Ty H U)}

/-- **The hypotheses under which a premise is asked**: its own, each with its variable, and those of the inference.
There are none if one of them mentions an unknown without a value. -/
def premiseFacts? (found : Found A B Ω σ) (hyps : List (JudgmentAt (arities cs (table decl tests) U) A (bs ++ [])))
    (hs : Facts (table (withProofs P decl) tests) B Ω) :
    Option (Facts (table (withProofs P decl) tests) B ((guarded P hyps.length bs).map (Ty.subst σ) ++ Ω)) :=
  ((List.finRange hyps.length).mapM fun i => (found.instance? bs (hyps.get i)).map fun j =>
    decorate (.var (image σ (guarded P hyps.length bs) _ (proofVar P hyps.length bs i)))
      (renamed (across P σ hyps.length bs) j)).map
        (· ++ hs.map (·.weaken ((guarded P hyps.length bs).map (Ty.subst σ))))

theorem premiseFacts?_eq {found : Found A B Ω σ} {θ : Values (table decl tests) A B Ω σ} (agrees : Agrees found θ)
    (hyps : List (JudgmentAt (arities cs (table decl tests) U) A (bs ++ [])))
    (hs : Facts (table (withProofs P decl) tests) B Ω) :
    found.premiseFacts? hyps hs =
      if hyps.all fun h => found.covers (mentioned h).terms then some (provedFacts σ hyps θ hs) else none := by
  unfold premiseFacts?
  rw [mapM_ite (c := fun i => found.covers (mentioned (hyps.get i)).terms)
    (g := fun i => decorate (.var (image σ (guarded P hyps.length bs) _ (proofVar P hyps.length bs i)))
      (renamed (across P σ hyps.length bs) (read σ θ bs (hyps.get i))))
    fun i => by rw [instance?_eq agrees]; split <;> rfl]
  have each : (List.finRange hyps.length).all (fun i => found.covers (mentioned (hyps.get i)).terms) =
      hyps.all fun h => found.covers (mentioned h).terms := by
    conv_rhs => rw [← List.map_get_finRange hyps, List.all_map]
    rfl
  rw [each]
  split
  · exact congrArg (fun fs => some (fs ++ _)) List.ofFn_eq_map.symm
  · rfl
end Hypotheses

end Found

/-! ## Back from behind the variables for proofs -/

section Behind
variable {P : ProofSort H} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)} {σ : U → Ty H V}

/-- A variable of a premise can be told from the variables for proofs. -/
def fromAcross (P : ProofSort H) (σ : U → Ty H V) (B : Frame (Constructor.signature cs V)) :
    (m : Nat) → (bs : List (Ty H U)) → Strengthener (S := ParameterTerms cs B) (across P σ (Δ := Ω) m bs)
  | 0, _ =>
    { un := fun _ v => some v
      un_rho := fun _ _ => rfl
      rho_un := fun _ _ _ found => (Option.some.inj found).symm }
  | m + 1, bs =>
    { un := weakenUnStep (S := ParameterTerms cs B) (fromAcross P σ B m bs).un
      un_rho := fun s w => (fromAcross P σ B m bs).un_rho s w
      rho_un := by
        intro s v w found
        cases v with
        | zero => cases found
        | succ v => exact congrArg Var.succ ((fromAcross P σ B m bs).rho_un s v w found) }

/-- **A judgment without the variables for proofs**, if it uses none of them. -/
def withoutProofs? (m : Nat) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs V) B ((guarded P m bs).map (Ty.subst σ) ++ Ω)) :
    Option (JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω)) :=
  (strengthenA (fromAcross P σ B m bs) j.arguments).map (JudgmentAt.mk j.head)

theorem withoutProofs?_iff {m : Nat} {bs : List (Ty H U)}
    {j : JudgmentAt (arities cs rs V) B ((guarded P m bs).map (Ty.subst σ) ++ Ω)}
    {i : JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω)} :
    withoutProofs? m bs j = some i ↔ renamed (across P σ m bs) i = j := by
  unfold withoutProofs?
  constructor
  · intro found
    obtain ⟨xs, back, rfl⟩ := Option.map_eq_some_iff.mp found
    exact congrArg (JudgmentAt.mk j.head) (renameArgs_strengthenA (fromAcross P σ B m bs) j.arguments xs back)
  · rintro rfl
    exact congrArg (Option.map _) (strengthenA_renameArgs (fromAcross P σ B m bs) i.arguments)
end Behind

/-! ## The hypothesis that a variable proves -/

section Cited
variable {P : ProofSort H} {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- The declared judgment, unless there is a test. -/
def declared? : JudgmentAt (arities cs (table decl tests) V) B Γ → Option (JudgmentAt (arities cs decl V) B Γ)
  | ⟨⟨.inl i, τ⟩, xs⟩ => some ⟨⟨i, τ⟩, xs⟩
  | ⟨⟨.inr _, _⟩, _⟩ => none

theorem declared?_iff {j : JudgmentAt (arities cs (table decl tests) V) B Γ} {i : JudgmentAt (arities cs decl V) B Γ} :
    declared? j = some i ↔ j = plain i := by
  constructor
  · intro found
    obtain ⟨⟨k | e, τ⟩, xs⟩ := j
    · obtain rfl := Option.some.inj found
      rfl
    · cases found
  · rintro rfl
    rfl

/-- The statement of the hypothesis whose proof is the variable at the place `i`. -/
def cited (i : Nat) (hs : Facts (table (withProofs P decl) tests) B Γ) : Option (JudgmentAt (arities cs decl V) B Γ) :=
  hs.findSome? fun h => match proofOf h with
    | some (.var v) => if index (S := ParameterTerms cs B) v = i then declared? (forget h) else none
    | _ => none

theorem cited_sound {i : Nat} {hs : Facts (table (withProofs P decl) tests) B Γ}
    {j : JudgmentAt (arities cs decl V) B Γ} (found : cited i hs = some j) :
    ∃ v, index (S := ParameterTerms cs B) v = i ∧ asked (.var v) j ∈ hs := by
  obtain ⟨h, mem, same⟩ := List.exists_of_findSome?_eq_some found
  split at same
  · rename_i v carried
    split at same
    · rename_i place
      obtain ⟨j', rfl⟩ := exists_asked carried
      obtain rfl := Option.some.inj same
      exact ⟨v, place, mem⟩
    · cases same
  · cases same

theorem cited_complete {hs : Facts (table (withProofs P decl) tests) B Γ} (named : Named hs) {v}
    {j : JudgmentAt (arities cs decl V) B Γ} (mem : asked (.var v) j ∈ hs) :
    cited (index (S := ParameterTerms cs B) v) hs = some j := by
  have some' : (cited (index (S := ParameterTerms cs B) v) hs).isSome := by
    refine List.findSome?_isSome_iff.mpr ⟨_, mem, ?_⟩
    change (if index (S := ParameterTerms cs B) v = index (S := ParameterTerms cs B) v then some j
      else none).isSome = true
    rw [ite_eq_left rfl]
    rfl
  obtain ⟨j', found⟩ := Option.isSome_iff_exists.mp some'
  obtain ⟨v', place, mem'⟩ := cited_sound found
  obtain rfl := CommonABT.index_injective (S := ParameterTerms cs B) place
  rw [found, named.distinct mem mem']

end Cited

/-! ## What is known along the premises -/

section Stages
variable {A : Frame (Constructor.signature cs U)}

/-- A premise needs whatever its hypotheses mention. -/
theorem mem_inputs {p : HypotheticalPremise (arities cs rs U) A []} {h} (mem : h ∈ p.hypotheses) {n : A.Names}
    (inside : n ∈ (mentioned h).terms) : n ∈ (inputs p).terms := by
  have each : ∀ ps : List (JudgmentAt (arities cs rs U) A (p.binders ++ [])), h ∈ ps →
      n ∈ (ps.foldr (fun h K => (mentioned h).add K) ⟨p.binders.flatMap Ty.parameters, []⟩).terms := by
    intro ps mem
    induction ps with
    | nil => cases mem
    | cons k ps ih =>
        rcases List.mem_cons.mp mem with rfl | mem
        · exact List.mem_append_left _ inside
        · exact List.mem_append_right _ (ih mem)
  exact each p.hypotheses mem

variable [DecidableEq U] [DecidableEq A.Names]

omit [DecidableEq A.Names] in
theorem terms_close (K : Known U A.Names) : (close K).terms = K.terms := by
  have steps : ∀ n (K : Known U A.Names), (sortsOfTerms^[n] K).terms = K.terms := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun K => (ih _).trans (List.append_nil _)
  exact steps _ K

theorem known_require (need : Known U A.Names) (stage : Stage U A.Names) : (stage.require need).known.terms =
    stage.known.terms ++ (need.terms.filter (· ∉ stage.known.terms)).dedup := by
  refine (terms_close _).trans ((List.append_nil _).trans ?_)
  exact terms_close _

/-- Whatever is needed is known afterwards. -/
theorem mem_require {need : Known U A.Names} {stage : Stage U A.Names} {n : A.Names} (mem : n ∈ need.terms) :
    n ∈ (stage.require need).known.terms := by
  rw [known_require, List.mem_append]
  by_cases known : n ∈ stage.known.terms
  · exact .inl known
  · exact .inr (List.mem_dedup.mpr (List.mem_filter.mpr ⟨mem, by simpa using known⟩))

/-- If there is a value for everything that is known and for everything that is recorded, then there is one for
everything that is known afterwards. -/
theorem Found.covers_require {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)} {σ : U → Ty H V}
    {found : Found A B Ω σ} {stage : Stage U A.Names} {need : Known U A.Names}
    (known : found.covers stage.known.terms = true)
    (recorded : found.covers (stage.require need).recorded.terms = true) :
    found.covers (stage.require need).known.terms = true := by
  refine covers_iff.mpr fun n mem => ?_
  rw [known_require] at mem
  exact (List.mem_append.mp mem).elim (covers_iff.mp known n)
    fun mem => covers_iff.mp recorded n (List.mem_append_right _ mem)

/-- Nothing is recorded twice, and everything that is recorded is known. -/
structure Once (stage : Stage U A.Names) : Prop where
  nodup : stage.recorded.terms.Nodup
  known : ∀ n ∈ stage.recorded.terms, n ∈ stage.known.terms

theorem Once.require {stage : Stage U A.Names} (once : Once stage) (need : Known U A.Names) :
    Once (stage.require need) where
  nodup := List.nodup_append.mpr ⟨once.nodup, List.nodup_dedup _, fun n mem m mem' same => by
    subst same
    have := (List.mem_filter.mp (List.mem_dedup.mp mem')).2
    exact absurd (once.known n mem) (by simpa using this)⟩
  known n mem := by
    rw [known_require]
    exact (List.mem_append.mp mem).elim (fun h => List.mem_append_left _ (once.known n h)) (List.mem_append_right _)

theorem Once.visits {stage : Stage U A.Names} (once : Once stage) :
    ∀ ps : List (HypotheticalPremise (arities cs rs U) A []), Once (ps.foldl Stage.visit stage)
  | [] => once
  | p :: ps => by
      have asked := once.require (inputs p)
      refine Once.visits (stage := stage.visit p) ⟨asked.nodup, fun n mem => ?_⟩ ps
      change n ∈ (close _).terms
      rw [terms_close]
      exact List.mem_append_left _ (asked.known n mem)

/-- **No unknown is recorded twice.** -/
theorem nodup_record (ps : List (HypotheticalPremise (arities cs rs U) A [])) (c : JudgmentAt (arities cs rs U) A [])
    (rest : Known U A.Names) : (record ps c rest).terms.Nodup :=
  (((Once.visits ⟨List.nodup_nil, fun _ mem => (List.not_mem_nil mem).elim⟩ ps).require _).require _).nodup

end Stages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
