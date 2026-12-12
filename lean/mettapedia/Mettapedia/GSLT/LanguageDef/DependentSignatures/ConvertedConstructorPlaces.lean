module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.AuthoredConstructorPlaces

/-! # Rewriting a dependent constructor argument by conversion

A selected argument may occur in a sibling's type or in the result index.
A replacement typed at the original argument type can be passed through
the constructor when the old and new arguments convert. Induction on the
declaration telescope transports the unchanged siblings in their original
order. A checked occurrence installs an entry rule and a structural return
rule around the child machine. The return checks the conversion of the
actual child answer and preserves the caller's displayed type.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorPlaces
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open FormationSensitive (Judgment Typing ContextFormation)
open AuthoredConstructorPlaces (Header body fill_body)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open FramedTransform
open StructuralConvertedPrograms (wire)

variable {H : Type} {n k : Nat} {R : Rules H} {Γ : Ctx H n}

/-- The old telescope gives a typing for each replacement at its former
display. Formation of the telescope transports these typings to the new
dependent displays one argument at a time. -/
theorem convertArguments {Δ : Ctx H k} (formed : ContextFormation R Δ)
    (σ τ : Sub H k n) (oldTypes : ∀ i, Typing R Γ (τ i) (subst σ (Ctx.lookup Δ i)))
    (convert : ∀ i, Conv R.headEq (σ i) (τ i) R.computation) : FormationSensitive.CtxMor R Δ Γ τ := by
  induction formed with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k Δ A u prior domain univ ih =>
    let first : Sub H k n := fun i => σ i.succ
    let last : Sub H k n := fun i => τ i.succ
    have earlier := ih first last (fun i => by simpa only [Ctx.lookup_snoc_succ,subst_rename,wk] using oldTypes i.succ)
      (fun i => convert i.succ)
    have newest := oldTypes 0
    rw [Ctx.lookup_snoc_zero,subst_rename] at newest
    have converted := Conv.substitutePointwise (fun i : Fin k => convert i.succ) A
    have typed := Typing.conv newest (domain.substitute earlier) univ converted
    have extended := earlier.extend typed
    simpa only [last,consSub_eta] using extended

structure Site (H : Type) (n : Nat) where
  constructor : Header H
  arguments : Sub H constructor.profile.arity n
  field : Fin constructor.profile.arity

namespace Site

/-- Resolve an occurrence from the source-order argument list and a unique
field label in the same constructor headers as the independence policy. -/
def ofRequest (declared : String → Option (Header H)) (q : AuthoredConstructorPlaces.Request H n) : Option (Site H n) :=
  q.withField declared fun h args i => some ⟨h,args,i⟩

variable (s : Site H n)
abbrev old := s.arguments s.field
abbrev domain := subst s.arguments (Ctx.lookup s.constructor.profile.arguments s.field)
abbrev result := subst s.arguments s.constructor.profile.result
abbrev term := s.constructor.profile.apply (.const s.constructor.head) s.arguments
def replace (r : Tm H n) := s.constructor.profile.apply (.const s.constructor.head) (Function.update s.arguments s.field r)

private theorem same_arguments (Δ : Ctx H k) (f : Tm H n) (σ τ : Sub H k n)
    (same : TelescopeAbstraction.applyClosed Δ σ f = TelescopeAbstraction.applyClosed Δ τ f) : σ = τ := by
  induction Δ with
  | nil => exact funext (fun i => Fin.elim0 i)
  | snoc prior A ih =>
    obtain ⟨older,newest⟩ := Tm.app.inj same
    have rest := ih (fun i => σ i.succ) (fun i => τ i.succ) older
    exact funext (Fin.cases newest (congrFun rest))

theorem replace_injective : Function.Injective s.replace := by
  intro r t same
  have args := same_arguments s.constructor.profile.arguments (.const s.constructor.head)
    (Function.update s.arguments s.field r) (Function.update s.arguments s.field t) same
  simpa using congrFun args s.field

structure Qualified (R : Rules H) (Γ : Ctx H n) (s : Site H n) : Prop where
  telescope : ContextFormation R s.constructor.profile.arguments
  declaration : FormationSensitive.DeclarationSpine R Γ (.const s.constructor.head) (liftClosed s.constructor.profile.type)
  assignment : FormationSensitive.CtxMor R s.constructor.profile.arguments Γ s.arguments
  formed : Formed R Γ s.result

theorem update_converts {r : Tm H n} (cv : Conv R.headEq s.old r R.computation)
    (i : Fin s.constructor.profile.arity) :
    Conv R.headEq (s.arguments i) (Function.update s.arguments s.field r i) R.computation := by
  by_cases eq : i = s.field
  · subst i; simpa using cv
  · rw [Function.update_of_ne eq]; exact .refl _

theorem preserves (ok : Qualified R Γ s) {r : Tm H n} (right : Typing R Γ r s.domain)
    (cv : Conv R.headEq s.old r R.computation) : Judgment R Γ s.term s.result ∧ Judgment R Γ (s.replace r) s.result := by
  let τ := Function.update s.arguments s.field r
  have oldTypes (i : Fin s.constructor.profile.arity) : Typing R Γ (τ i) (subst s.arguments (Ctx.lookup s.constructor.profile.arguments i)) := by
    by_cases same : i = s.field
    · subst i; simpa [τ] using right
    · simpa [τ,Function.update_of_ne same] using ok.assignment i
  have fields := convertArguments ok.telescope s.arguments τ oldTypes (s.update_converts cv)
  have target := (s.constructor.profile.application τ ok.declaration fields).typing
  obtain ⟨_,univ,fm⟩ := ok.formed
  exact ⟨⟨fm.context,(s.constructor.profile.application s.arguments ok.declaration ok.assignment).typing⟩,
    ⟨fm.context,.conv target fm.typing univ (Conv.substitutePointwise (s.update_converts cv) _).symm⟩⟩

end Site

variable (D : StructuralConversionCode.RootDecoder R.computation) [DecidableEq H]
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)

def checks (Γ : Ctx H n) (x A : Tm H n) := (FormationSensitiveElaboration.elaborate R D choices fuel Γ x A).isSome

theorem checks_sound {Γ : Ctx H n} {x A : Tm H n} (ok : checks D choices fuel Γ x A = true) : Judgment R Γ x A := by
  obtain ⟨e,accepted⟩ := Option.isSome_iff_exists.mp ok
  exact FormationSensitiveElaboration.elaborate_sound R D choices fuel Γ x A e accepted

variable (Γ : Ctx H n) (s : Site H n)

/-- Read the declared head and validate the source argument values once at
installation. The universe used to form the caller display is explicit. -/
def qualify (universeHead : H) : Bool :=
  let p := s.constructor.profile
  ((FormationSensitiveElaboration.context R choices fuel p.arguments).any
    (fun c => FormationSensitiveChecking.ContextCode.check D (Γ := p.arguments) c)) &&
  decide (R.constantType s.constructor.head = some p.type) &&
  checks D choices fuel Γ (.const s.constructor.head) (liftClosed p.type) &&
  ((List.finRange p.arity).all fun i => checks D choices fuel Γ (s.arguments i)
    (subst s.arguments (Ctx.lookup p.arguments i))) &&
  (decide (R.isUniverse universeHead) && checks D choices fuel Γ s.result (.head universeHead))

theorem qualify_sound {u : H} (ok : qualify D choices fuel Γ s u = true) : s.Qualified R Γ := by
  simp only [qualify,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨tel,declared⟩,source⟩,fields⟩,univ,display⟩ := ok
  cases proposed : FormationSensitiveElaboration.context R choices fuel s.constructor.profile.arguments with
  | none => simp [proposed] at tel
  | some c =>
    obtain ⟨type,level,lookup,ft,hu⟩ := (checks_sound D choices fuel source).typing.constFormation
    have same := Option.some.inj (lookup.symm.trans declared)
    subst type
    exact ⟨FormationSensitiveChecking.ContextCode.check_sound D c (by simpa [proposed] using tel),
      .constant declared ft hu,
      fun i => (checks_sound D choices fuel (fields i)).typing,⟨u,univ,checks_sound D choices fuel display⟩⟩

abbrev ConversionChoices := Tm H n → Tm H n → Option (StructuralConversionCode.Code H D.Code n)

def accept (cv : ConversionChoices (n := n) D) (r : Tm H n) : Bool :=
  ((cv s.old r).any (fun c => c.check R.headEq D.decode s.old r)) && checks D choices fuel Γ r s.domain

theorem conversion_of_accept (cv : ConversionChoices (n := n) D) {r : Tm H n}
    (ok : accept D choices fuel Γ s cv r = true) : Conv R.headEq s.old r R.computation := by
  have c := (Bool.and_eq_true_iff.mp ok).1
  cases selected : cv s.old r with
  | none => simp [selected] at c
  | some receipt =>
    have yes : receipt.check R.headEq D.decode s.old r = true := by simpa [selected] using c
    exact StructuralConversionCode.Code.check_sound D yes

theorem accepted_preserves {u : H} (site : qualify D choices fuel Γ s u = true)
    (cv : ConversionChoices (n := n) D) {r : Tm H n} (ok : accept D choices fuel Γ s cv r = true) :
    Judgment R Γ s.term s.result ∧ Judgment R Γ (s.replace r) s.result := by
  exact s.preserves (qualify_sound D choices fuel Γ s site) (checks_sound D choices fuel (Bool.and_eq_true_iff.mp ok).2).typing
    (conversion_of_accept D choices fuel Γ s cv ok)

variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)

def project (saved : Expr) := if saved = (wire codec scalars).store (s.result,s.term) then some ((wire codec scalars).store (s.domain,s.old)) else none

/-- A saved caller fixes the siblings. The reply supplies the new argument.
Only registers for that substitution are returned to the structural template. -/
def fields (cv : ConversionChoices (n := n) D) (saved reply : Expr) : Option (Nat → Expr) := do
  guard (saved = (wire codec scalars).store (s.result,s.term))
  let (_,r) ← (wire (n := n) codec scalars).read reply
  guard ((wire codec scalars).store (s.domain,r) = reply ∧ accept D choices fuel Γ s cv r = true)
  return StructuralOpenPrograms.transport codec scalars (subst0 r)

private theorem fields_iff (cv : ConversionChoices (n := n) D) (reply : Expr) (θ : Nat → Expr) :
    fields D choices fuel Γ s codec scalars cv ((wire codec scalars).store (s.result,s.term)) reply = some θ ↔
      ∃ r, (wire codec scalars).store (s.domain,r) = reply ∧ accept D choices fuel Γ s cv r = true ∧
        StructuralOpenPrograms.transport codec scalars (subst0 r) = θ := by
  constructor
  · intro ok
    cases read : (wire (n := n) codec scalars).read reply with
    | none => simp [fields,read] at ok
    | some pair =>
      obtain ⟨d,r⟩ := pair
      by_cases yes : (wire codec scalars).store (s.domain,r) = reply ∧ accept D choices fuel Γ s cv r = true
      · exact ⟨r,yes.1,yes.2,by simpa [fields,read,yes] using ok⟩
      · simp [fields,read,yes] at ok
  · rintro ⟨r,rfl,good,rfl⟩
    simp [fields,(wire codec scalars).read_store,good]

abbrev template := StructuralOpenPrograms.lowerAt codec scalars 0 (body s.constructor s.arguments s.field)

omit [DecidableEq H] in
private theorem rebuilt (r : Tm H n) :
    RuleSyntax.Presentation.Schematic.inst (StructuralOpenPrograms.transport codec scalars (subst0 r))
      (template s codec scalars) = (Hosting.termEncoding codec n scalars).store (s.replace r) := by
  rw [template,StructuralOpenPrograms.inst_lower]
  exact congrArg _ (fill_body s.constructor s.arguments s.field r)

def wrap (u : H) (cv : ConversionChoices (n := n) D) (child : Machine) : Machine :=
  if qualify D choices fuel Γ s u then wrapped (entry (project s codec scalars))
    (PlacedTransformTemplates.leave (template s codec scalars) (fields D choices fuel Γ s codec scalars cv)) child
  else PlacedTransform.emptyMachine

theorem wrap_iff (u : H) (cv : ConversionChoices (n := n) D) (child : Machine) (t : Tm H n) :
    Cross (wrap D choices fuel Γ s codec scalars u cv child) ((wire codec scalars).store (s.result,s.term)) ((wire codec scalars).store (s.result,t)) ↔
      qualify D choices fuel Γ s u = true ∧ ∃ r, Cross child ((wire codec scalars).store (s.domain,s.old)) ((wire codec scalars).store (s.domain,r)) ∧
        accept D choices fuel Γ s cv r = true ∧ s.replace r = t := by
  by_cases yes : qualify D choices fuel Γ s u = true
  · simp only [wrap,yes,if_true,true_and]
    let proj := project s codec scalars
    let f := fields D choices fuel Γ s codec scalars cv
    let tmp := template s codec scalars
    rw [crossing (entry proj) (PlacedTransformTemplates.leave tmp f) child (fun x y => proj x = some y)
      (PlacedTransformTemplates.Returned tmp f) (enter_iff _) (PlacedTransformTemplates.leave_iff _ _)]
    constructor
    · rintro ⟨a,b,call,path,level,start,θ,read,done,made⟩
      obtain rfl : (wire codec scalars).store (s.domain,s.old) = a := by simpa [proj,project] using call
      obtain ⟨r,rfl,accepted,rfl⟩ := (fields_iff D choices fuel Γ s codec scalars cv b θ).mp done
      obtain ⟨rl,_⟩ := Expr.app.inj read
      change Expr.app level (RuleSyntax.Presentation.Schematic.inst _ (template s codec scalars)) = _ at made
      rw [rebuilt,rl] at made
      change (wire codec scalars).store (s.result,s.replace r) = _ at made
      exact ⟨r,path,accepted,congrArg Prod.snd ((wire codec scalars).injective made)⟩
    · rintro ⟨r,path,ok,rfl⟩
      refine ⟨_,_,by simp [proj,project],path,_,_,StructuralOpenPrograms.transport codec scalars (subst0 r),rfl,?_,?_⟩
      · exact (fields_iff D choices fuel Γ s codec scalars cv _ _).mpr ⟨r,rfl,ok,rfl⟩
      · rw [show tmp = template s codec scalars from rfl,rebuilt]; rfl
  · simp [wrap,yes,PlacedTransform.empty_cross]

theorem crossing_preserves (u : H) (cv : ConversionChoices (n := n) D) (child : Machine) {t : Tm H n}
    (path : Cross (wrap D choices fuel Γ s codec scalars u cv child) ((wire codec scalars).store (s.result,s.term)) ((wire codec scalars).store (s.result,t))) :
    Judgment R Γ s.term s.result ∧ Judgment R Γ t s.result := by
  obtain ⟨site,r,_,ok,rfl⟩ := (wrap_iff D choices fuel Γ s codec scalars u cv child t).mp path
  exact accepted_preserves D choices fuel Γ s site cv ok
/-- A child can return many possible answers. None can fill the field
with a specified value that is not convertible to its source. -/
theorem forbidden_return (u : H) (cv : ConversionChoices (n := n) D) (child : Machine)
    (r : Tm H n) (separate : ¬ Conv R.headEq s.old r R.computation) :
    ¬ Cross (wrap D choices fuel Γ s codec scalars u cv child)
      ((wire codec scalars).store (s.result,s.term)) ((wire codec scalars).store (s.result,s.replace r)) := by
  intro path
  obtain ⟨_,v,_,yes,same⟩ := (wrap_iff D choices fuel Γ s codec scalars u cv child _).mp path
  obtain rfl := s.replace_injective same
  exact separate (conversion_of_accept D choices fuel Γ s cv yes)

end Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorPlaces
