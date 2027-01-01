module

public import Mettapedia.OSLF.MeTTaIL.ContextualArguments
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaReconstruction
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck

/-!
# Sorted reconstruction at a source address

The use of a formal is determined by a dependency telescope and an
argument list at each occurrence. Each formal can declare its own arguments
or use its binder scope. A quantified premise shadows a formal with
the element it binds. The object part and its reconstruction are the
same in all three cases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceAt? arguments? dependencies? implicitCapture)
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope)
open SortedRewriting
open DeclaredSchemaTyping
open DeclaredSchemaTypingCheck (checkLeftOccurrences checkLeftOccurrences_iff
  checkDeclaredHasType checkDeclaredHasType_sound)

abbrev Declarations := List (String × TypeExpr)

structure Convention where
  dependencies : BinderScope
  actual : Spine
  members : Option (List String)

def Convention.locals (c : Convention) := c.members.getD []

def implicitUses (D : BinderScope) : Convention := ⟨D,captured D,none⟩

def statedUses (r : RewriteRule) (b : RuleBindingSpec) : Convention :=
  ⟨telescope b,declared r b,some []⟩

/-- Omitting a dependency assignment lets the lexical binder supply
its arguments. Writing an empty dependency list declares a constant. -/
def implicitNames (r : RewriteRule) (b : RuleBindingSpec) : List String :=
  (r.typeContext.map Prod.fst).filter (implicitCapture r b)

theorem mem_implicitNames {r : RewriteRule} {b : RuleBindingSpec} {x : String} :
    x ∈ implicitNames r b ↔ implicitCapture r b x := by
  rw [implicitNames,List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simp only [implicitCapture,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨v,hv,eq⟩ := h.1.1
  exact List.mem_map.mpr ⟨v,hv,beq_iff_eq.mp eq⟩

theorem implicit_missing {r : RewriteRule} {b : RuleBindingSpec} {x : String}
    (h : implicitCapture r b x) : dependencies? b x = none := by
  simp only [implicitCapture,Bool.and_eq_true,Bool.not_eq_true'] at h
  have empty : b.dependencies.filter (fun v => v.1 == x) = [] := by
    exact List.filter_eq_nil_iff.mpr (List.any_eq_false.mp h.1.2)
  rw [dependencies?,empty]

def mixedUses (r : RewriteRule) (b : RuleBindingSpec) (D : BinderScope) : Convention :=
  ⟨fun x => if implicitCapture r b x then D x else telescope b x,
    fun node => if implicitCapture r b node.occurrence.name then captured D node else declared r b node,
    some (implicitNames r b)⟩

theorem mixed_agrees (r : RewriteRule) (b : RuleBindingSpec) (D : BinderScope) :
    Extends r b (mixedUses r b D).dependencies (mixedUses r b D).actual := by
  have stated : ∀ {x ds}, dependencies? b x = some ds → ¬ implicitCapture r b x := by
    intro x ds h missing
    rw [implicit_missing missing] at h
    contradiction
  constructor
  · intro x ds h
    simp [mixedUses,stated h,telescope,h]
  · intro node ds h
    simp [mixedUses,stated h]

def convention (r : RewriteRule) (D : BinderScope) : Convention :=
  match r.bindings with
  | none => implicitUses D
  | some b => mixedUses r b D

def shadow (D : BinderScope) (x : String) (Δ : List TypeExpr) : BinderScope :=
  fun y => if y = x then Δ else D y

def Convention.under (c : Convention) (x : String) (Δ : List TypeExpr) : Convention :=
  ⟨shadow c.dependencies x Δ,fun node =>
    if node.occurrence.name = x then captured (fun _ => Δ) node else c.actual node,c.members.map (x :: ·)⟩

theorem under_implicit (D : BinderScope) (x : String) (Δ : List TypeExpr) :
    (implicitUses D).under x Δ = implicitUses (shadow D x Δ) := by
  simp only [Convention.under,implicitUses]
  congr 1
  funext node
  simp only [captured,shadow]
  split <;> rfl

variable {l : LanguageDef.Source} {r : RewriteRule} {b : RuleBindingSpec} {D : BinderScope}
  {δ : Declarations} {Γ : List TypeExpr} {p : Pattern} {s : TypeExpr}
  {site : RulePatternSite} {c : Convention}

def Convention.nodes (c : Convention) (site : RulePatternSite) (Γ : List TypeExpr) (p : Pattern) :=
  spineOccurrences (fun x => (c.dependencies x).length) site [] Γ.length p

/-- A source typing can use any local type assignment compatible with
the actual scoped variables. On a declared produced side the existing
typing already checks the spines at each address by construction. -/
inductive Typed (l : LanguageDef.Source) :
    Convention → Declarations → List TypeExpr → RulePatternSite → Pattern → TypeExpr → Prop where
  | inScope {M : MetaContext} {c : Convention} {δ : Declarations} {Γ : List TypeExpr}
      {site : RulePatternSite} {p : Pattern} {s : TypeExpr}
      (formed : ScopedHasType l M Γ p s)
      (uses : SuppliesAt M (FreeTypeContext.ofList δ) c.dependencies c.actual
        (SpineTyping l (FreeTypeContext.ofList δ) c.dependencies c.locals) (c.nodes site Γ p)) :
      Typed l c δ Γ site p s
  | produced {r : RewriteRule} {b : RuleBindingSpec} {c : Convention} {s : TypeExpr}
      (extension : Extends r b c.dependencies c.actual)
      (formed : DeclaredHasType l r b [] [] r.right s) :
      Typed l c (instanceContext r) [] .right r.right s

/-- The selected intrinsic term retains the occurrence information of
its own source site. Distinct choices of operator can inhabit one site. -/
structure Reading (l : LanguageDef.Source) (c : Convention) (δ : Declarations) (Γ : List TypeExpr)
    (site : RulePatternSite) (p : Pattern) (s : TypeExpr) where
  body : Object l (FreeTypeContext.ofList δ) c.dependencies Γ s
  source : project body = some p
  arguments : visits c.locals body = applications c.actual (c.nodes site Γ p)

theorem Typed.reads (typed : Typed l c δ Γ site p s) : Nonempty (Reading l c δ Γ site p s) := by
  cases typed with
  | inScope formed supplied =>
    obtain ⟨t,h,a⟩ := (build_with_terms formed [] supplied).realized
    exact ⟨⟨t,h,a⟩⟩
  | @produced r b c _ extension h =>
    obtain ⟨t,h,a⟩ := (declared_build (locals := c.locals) extension h
      (fun x => (c.dependencies x).length) 0).realized
    exact ⟨⟨t,h,a⟩⟩

theorem Typed.capture {M : MetaContext} (ok : Supplies M (FreeTypeContext.ofList δ) D)
    (typed : ScopedHasType l M Γ p s) :
    Typed l (implicitUses D) δ Γ site p s :=
  .inScope typed ((ok.available _).lift (fun h => .bound h))

theorem Reading.names (u : Reading l c δ Γ site p s) : uses u.body = p.freeFvarNames :=
  project_names _ u.source

theorem Reading.support (u : Reading l c δ Γ site p s) (x : String) :
    x ∈ (visits c.locals u.body).map Prod.fst ↔ x ∈ p.freeFvarNames := by
  rw [visit_names,u.names]

theorem Reading.leftReads (u : Reading l c δ Γ .left p s) (x : String) :
    (uses u.body).contains x = p.freeFvarNames.contains x := by rw [u.names]

/-- The result sort can differ from the input sort for a directional
transition. A context-preserving rewrite chooses the same sort twice. -/
structure Sides (l : LanguageDef.Source) (r : RewriteRule) (D : BinderScope) (a t : TypeExpr) : Prop where
  left : Typed l (convention r D) (instanceContext r) [] .left r.left a
  right : Typed l (convention r D) (instanceContext r) [] .right r.right t

theorem byCapture {a t : TypeExpr} (implicit' : r.bindings = none)
    (left : ScopedHasType l (captureContext D (instanceContext r)) [] r.left a)
    (right : ScopedHasType l (ruleUseContext r.left D (instanceContext r)) [] r.right t) :
    Sides l r D a t := by
  constructor <;> rw [convention,implicit']
  · exact .capture supplies_capture left
  · exact .capture (supplies_ruleUse _) right

theorem byDeclaration {a t : TypeExpr} (explicit' : r.bindings = some b)
    (left : ScopedHasType l (captureContext D (instanceContext r)) [] r.left a)
    (occurs : ∀ x addr, occurrenceAt? r.left addr = some x → ∃ deps args,
      dependencies? b x = some deps ∧ arguments? r b x .left addr = some args ∧
        ArgumentsTyped (D x) args deps)
    (right : DeclaredHasType l r b [] [] r.right t) :
    Sides l r D a t := by
  constructor <;> rw [convention,explicit']
  · exact .inScope left ((left_available (mixed_agrees r b D) D occurs _).lift (fun h => .bound h))
  · exact .produced (mixed_agrees r b D) right

theorem typed_sides (implicit' : r.bindings = none) (typed : RuleTyping l r D s) : Sides l r D s s :=
  byCapture implicit' typed.left typed.right

theorem declared_sides (explicit' : r.bindings = some b) (typed : DeclaredTyping l r b D s) :
    Sides l r D s s :=
  byDeclaration explicit' typed.left typed.occurrences typed.right

/-- These are checks of source typing alone. In particular a formal
first introduced by a premise need not occur in the matched term. -/
theorem checked_sides {a t : TypeExpr} (explicit' : r.bindings = some b)
    (left : checkScopedHasType l (captureContext D (instanceContext r)) [] r.left a)
    (occurs : checkLeftOccurrences r b D)
    (right : checkDeclaredHasType l r b [] [] r.right t) :
    Sides l r D a t :=
  byDeclaration explicit' (checkScopedHasType_sound left)
    (checkLeftOccurrences_iff.mp occurs) (checkDeclaredHasType_sound right)

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.Typed.reads
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.checked_sides
