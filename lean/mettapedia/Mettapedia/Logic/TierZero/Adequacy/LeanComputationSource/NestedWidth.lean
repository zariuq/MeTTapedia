module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RestoredGroups
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MutualReadings
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicHeader
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Width of a nested group

Fresh and expanded views consume the same number of binders across
all copying steps. Every public member of a container needs its own
place. Auxiliary members of the container add none. The induction is
over the two judgments together, including returns to nested.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace NestedWidth
open Elimination (block whereAt formerAt under)
open MutualFeatures (nested)
open ContainerInstance (substitute)
open NestedExpansion (ask copy)
open ParametricSource (ParameterTerms)
open RestoredGroups (Clear)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ : List (Ty H V)} {i b v : T B Γ block} {m n p : Nat}

/-- Count only the public type formers of the old declaration.
A container with its own auxiliary types needs no copies of those. -/
inductive Public (B : Frame (Constructor.signature Terms V)) :
    {Γ : List (Ty H V)} → T B Γ block → Nat → Prop
  | table {Γ : List (Ty H V)} (s : T B Γ seqTy) : Public B (whereAt noSorts s) 0
  | member {Γ : List (Ty H V)} (t : T B Γ expr) {next n} :
      Public B next n → Public B (formerAt noSorts t next) (n+1)
  | auxiliary {Γ : List (Ty H V)} (f t : T B Γ expr) {next n} :
      Public B next n → Public B (nested f t next) n

/-- Count the remaining nested binders of the new declaration. -/
inductive Layers (B : Frame (Constructor.signature Terms V)) :
    {Γ : List (Ty H V)} → T B Γ block → Nat → Prop
  | table {Γ : List (Ty H V)} (s : T B Γ seqTy) : Layers B (whereAt noSorts s) 0
  | step {Γ : List (Ty H V)} (f t : T B Γ expr) {next n} :
      Layers B next n → Layers B (nested f t next) (n+1)

theorem Public.supply (h : Public B i p) (σ : Sub (ParameterTerms Terms B) Γ Δ) :
    Public B (Mettapedia.OSLF.Binding.bind σ i) p := by
  induction h generalizing Δ with
  | table s => exact .table _
  | member t _ ih => exact .member _ (ih _)
  | auxiliary f t _ ih => exact .auxiliary _ _ (ih _)

theorem Layers.supply (h : Layers B b m) (σ : Sub (ParameterTerms Terms B) Γ Δ) :
    Layers B (Mettapedia.OSLF.Binding.bind σ b) m := by
  induction h generalizing Δ with
  | table s => exact .table _
  | step f t _ ih => exact .step _ _ (ih _)

theorem Public.opened {i : T B (expr :: Γ) block} (h : Public B i p) (value : T B Γ expr) :
    Public B (under (substitute i value)) p := by
  have filled := h.supply (extend value)
  have shifted := filled.supply (Δ := expr :: Γ) (fun _ z => .var (.succ z))
  rw [bind_var_eq_rename] at shifted
  exact shifted

theorem Layers.opened {b : T B (expr :: Γ) block} (h : Layers B b m) (value : T B Γ expr) :
    Layers B (under (substitute b value)) m := by
  have filled := h.supply (extend value)
  have shifted := filled.supply (Δ := expr :: Γ) (fun _ z => .var (.succ z))
  rw [bind_var_eq_rename] at shifted
  exact shifted

def EqualLayers (b v : T B Γ block) :=
  ∀ ⦃m n⦄, Layers B b m → Layers B v n → m = n

def Enough (i b : T B Γ block) :=
  ∀ ⦃p n⦄, Public B i p → Layers B b n → p ≤ n

def Condition (u : Query Judged B) : Prop :=
  (∀ a ∈ u.hypotheses, Clear a) →
    (∀ ⦃l e b v x⦄, u.conclusion = ask l e b v x → EqualLayers b v) ∧
    (∀ ⦃l e g k q i b v x⦄, u.conclusion = copy l e g k q i b v x →
      EqualLayers b v ∧ Enough i b)

theorem other {u : Query Judged B} (n : NestedExpansion.Clear u.conclusion)
    (c : CopyGroup.Clear u.conclusion) : Condition u := by
  intro _
  constructor
  · intro _ _ _ _ _ eq
    exact (n (congrArg (fun a => a.head.index) eq)).elim
  · intro _ _ _ _ _ _ _ _ _ eq
    exact (c (congrArg (fun a => a.head.index) eq)).elim


variable {D : Introductions.Predicate B} {u : Query Judged B}

theorem nest (step : NestedExpansion.Needed (fun z => D z ∧ Condition z) u) : Condition u := by
  intro valid
  cases step with
  | start _ _ _ again =>
    refine ⟨?_,by intro _ _ _ _ _ _ _ _ _ eq; cases eq⟩
    intro _ _ _ _ _ eq
    cases eq
    exact ((again.2 valid).2 rfl).1
  | endBlock _ _ _ =>
    refine ⟨?_,by intro _ _ _ _ _ _ _ _ _ eq; cases eq⟩
    intro _ _ _ _ _ eq
    cases eq
    intro _ _ fresh expanded
    cases fresh
    cases expanded
    rfl

theorem copying (step : CopyGroup.Needed (fun z => D z ∧ Condition z) u) : Condition u := by
  intro valid
  cases step with
  | @former Ω hs l e g k q u i f t b v x _ _ again =>
    refine ⟨(by intro _ _ _ _ _ eq; cases eq),?_⟩
    intro _ _ _ _ _ _ _ _ _ eq
    cases eq
    let arg := substitute q (InductiveAdmission.memberAt noSorts g k)
    have descend := (again.2 (RestoredGroups.former valid t)).2
    obtain ⟨same,enough⟩ := descend
      (l := under l) (e := under e) (g := under g) (k := ConstructorLookup.following (under k))
      (q := reopenUnder expr q) (i := under (substitute i arg)) (b := b)
      (v := under (substitute v arg)) (x := reopenUnder expr x) rfl
    constructor
    · intro _ _ fresh actual
      cases fresh with
      | step _ _ left =>
        cases actual with
        | step _ _ right => exact congrArg Nat.succ (same left (right.opened arg))
    · intro _ _ template fresh
      cases template with
      | member _ count =>
        cases fresh with
        | step _ _ rest => exact Nat.succ_le_succ (enough (count.opened arg) rest)
  | auxiliary f _ i again =>
    refine ⟨(by intro _ _ _ _ _ eq; cases eq),?_⟩
    intro _ _ _ _ _ _ _ _ _ eq
    cases eq
    obtain ⟨same,enough⟩ := (again.2 valid).2 rfl
    refine ⟨same,?_⟩
    intro _ _ template fresh
    cases template with
    | auxiliary _ _ count => exact enough (count.supply (extend f)) fresh
  | boundary _ _ _ again =>
    refine ⟨(by intro _ _ _ _ _ eq; cases eq),?_⟩
    intro _ _ _ _ _ _ _ _ _ eq
    cases eq
    refine ⟨(again.2 valid).1 rfl,?_⟩
    intro _ _ template _
    cases template
    exact Nat.zero_le _

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean in
theorem holds (shown : From A u) : Condition u := by
  refine MutualReadings.invariant ?_ ?_ ?_ shown
  · intro Ω ls a m h
    exact other (u := ⟨Ω,ls,a⟩) (h a m).expansion (h a m).group h
  · intro ps q rule
    rcases rule with law | line
    · cases law
      exact other (by nofun) (by nofun)
    · cases line with
      | line _ hit => exact other (clean _ hit).expansion (clean _ hit).group
  · intro q
    by_cases nestedCase : NestedExpansion.Clear q.conclusion
    · by_cases copyCase : CopyGroup.Clear q.conclusion
      · exact .inl (other nestedCase copyCase)
      · exact .inr ⟨_,_,_,not_not.mp copyCase,CopyGroup.introductions,fun _ h => copying h⟩
    · exact .inr ⟨_,_,_,not_not.mp nestedCase,NestedExpansion.introductions,fun _ h => nest h⟩

include clean quiet

theorem expansion {l e x} (ok : From A ⟨Γ,hs,ask l e b v x⟩)
    (fresh : Layers B b m) (actual : Layers B v n) : m = n :=
  ((holds clean ok) quiet).1 rfl fresh actual

theorem group {l e g k q x} (ok : From A ⟨Γ,hs,copy l e g k q i b v x⟩)
    (old : Public B i p) (fresh : Layers B b m) (actual : Layers B v n) :
    p ≤ m ∧ m = n := by
  obtain ⟨same,enough⟩ := ((holds clean ok) quiet).2 rfl
  exact ⟨enough old fresh,same fresh actual⟩


section Boundaries
omit clean quiet

open Elimination (paramAt)

inductive Telescope (B : Frame (Constructor.signature Terms V)) :
    {Γ : List (Ty H V)} → T B Γ block → Nat → Nat → Prop
  | start {Γ : List (Ty H V)} {i : T B Γ block} {p} : Public B i p → Telescope B i 0 p
  | parameter {Γ : List (Ty H V)} (a : T B Γ expr) {next n p} :
      Telescope B next n p → Telescope B (paramAt noSorts a next) (n+1) p

omit [DecidableEq V] in
theorem Telescope.supply (h : Telescope B i n p) (σ : Sub (ParameterTerms Terms B) Γ Δ) :
    Telescope B (Mettapedia.OSLF.Binding.bind σ i) n p := by
  induction h generalizing Δ with
  | start old => exact .start (old.supply _)
  | parameter a _ ih => exact .parameter _ (ih _)

omit [DecidableEq V] in
theorem Layers.no_public (h : Layers B b m) : Public B b 0 := by
  induction h with
  | table s => exact .table s
  | step f t _ ih => exact .auxiliary f t ih

omit [DecidableEq V] in
theorem Layers.unique (a : Layers B b n) (c : Layers B b m) : n = m := by
  induction a generalizing m with
  | table => cases c; rfl
  | step _ _ _ ih =>
    cases c with
    | step _ _ rest => exact congrArg Nat.succ (ih rest)

omit [DecidableEq V] in
theorem Public.unique (a : Public B b n) (c : Public B b m) : n = m := by
  induction a generalizing m with
  | table => cases c; rfl
  | member _ _ ih =>
    cases c with
    | member _ rest => exact congrArg Nat.succ (ih rest)
  | auxiliary _ _ _ ih =>
    cases c with
    | auxiliary _ _ rest => exact ih rest

open ContainerInstance (Consumes)

omit [DecidableEq V] in
theorem Telescope.at_parameters (h : Telescope B i n p) (args : List (T B Γ expr))
    (all : args.length = n) : ∃ result, Consumes i args result ∧ Public B result p := by
  induction args generalizing n i with
  | nil =>
    subst n
    cases h with
    | start publicHead => exact ⟨_,rfl,publicHead⟩
  | cons a xs ih =>
    subst n
    cases h with
    | parameter t rest =>
      obtain ⟨b,consumed,shape⟩ := ih (rest.supply (extend a)) rfl
      exact ⟨b,⟨t,_,rfl,consumed⟩,shape⟩

include clean quiet in
/-- Having consumed only some parameters would leave a parameter at
the head. Supplying even one index requires treating a former as
a parameter. Neither shape can initiate a copy. -/
theorem exact_arguments {input : T B Γ block} {args : List (T B Γ expr)}
    (introductory : Telescope B input n p)
    (read : Consumes input args i)
    {l e g k q x} (ok : From A ⟨Γ,hs,copy l e g k q i b v x⟩) :
    args.length = n ∧ Public B i p := by
  induction args generalizing n input with
  | nil =>
    change input = i at read
    subst input
    cases introductory with
    | start h => exact ⟨rfl,h⟩
    | parameter a more =>
      have wrong := (CopyGroup.recovers_iff (fun z h => (clean z h).group)
        (fun z h => (quiet z h).group) _ _ _ _ _ _ _ _ _).mp ok
      cases wrong
  | cons a args ih =>
    obtain ⟨t,next,rfl,more⟩ := read
    cases introductory with
    | start h => cases h
    | parameter _ rest =>
      obtain ⟨count,shape⟩ := ih (rest.supply (extend a)) more
      exact ⟨congrArg Nat.succ count,shape⟩

end Boundaries


section Declarations
omit clean quiet

open Mettapedia.Languages.Lean
open FormationSpine (Header wrap)
open FieldIndices (Scope)
open ContainerInstance (Consumes)

variable {K : Frame (Constructor.signature Terms Empty)}
  {Γ Δ : List (Ty H Empty)} {env : Scope K Γ}
  {header : Header K Γ Δ} {tail : T K Δ block}
  {ts : List InductiveType} {ps : List Spec.Expr} {d : InductDecl}

theorem family_count (ok : PublicHeader.formers env ts = some ⟨_,header⟩) (pending : Layers K tail m) :
    Public K (wrap header tail) ts.length := by
  induction ts generalizing Γ with
  | nil =>
    rw [PublicHeader.formers] at ok
    cases ok
    exact pending.no_public
  | cons ty ts ih =>
    rw [PublicHeader.formers] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,_,⟨Ξ,q⟩,remaining,eq⟩ := ok
    cases eq
    exact .member t (ih remaining)

theorem slots (ok : PublicHeader.write env ps ts = some ⟨_,header⟩) (pending : Layers K tail m) :
    Telescope K (wrap header tail) ps.length ts.length := by
  induction ps generalizing Γ with
  | nil => exact .start (family_count ok pending)
  | cons a ps ih =>
    rw [PublicHeader.write] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,_,⟨Ξ,q⟩,remaining,eq⟩ := ok
    cases eq
    exact .parameter t (ih remaining)

/-- The arity comes from the declaration, including when a container
has nested auxiliaries of its own. -/
theorem source (ok : PublicHeader.render env d = some ⟨_,header⟩) (pending : Layers K tail m) :
    Telescope K (wrap header tail) d.nparams d.norig := by
  have within : d.norig ≤ d.types.length := d.norig_le_ntypes
  simpa only [InductDecl.nparams,List.length_take,Nat.min_eq_left within] using
    slots (env := env) (ps := d.params) (ts := d.types.take d.norig) ok pending

theorem copied_arity
    {A : ClosedJudgment Judged K → Prop} {hs : Facts Judged K Γ}
    (lines : ∀ a, A a → Clear a) (locals : ∀ a ∈ hs, Clear a)
    (ok : PublicHeader.render env d = some ⟨_,header⟩) (pending : Layers K tail p)
    {args : List (T K Γ expr)} {initial fresh actual : T K Γ block}
    (instantiated : Consumes (wrap header tail) args initial)
    {l e g k q x} (copying : From A ⟨Γ,hs,copy l e g k q initial fresh actual x⟩)
    (left : Layers K fresh m) (right : Layers K actual n) :
    args.length = d.nparams ∧ d.norig ≤ m ∧ m = n := by
  obtain ⟨arity,heads⟩ := exact_arguments lines locals (source ok pending) instantiated copying
  exact ⟨arity,group lines locals copying heads left right⟩

end Declarations

end NestedWidth
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
