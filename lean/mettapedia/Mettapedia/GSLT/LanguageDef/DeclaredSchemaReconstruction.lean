module

public import Mettapedia.GSLT.LanguageDef.SchemaReconstruction

/-!
# Reconstruction of typed rules and equations

An occurrence over an explicit dependency telescope keeps the actual
ordered arguments at its own source address on either side of the rule.
A declaration's order can differ from the capture order. The intrinsic
matched and produced terms are in the same open binding signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
  (captureSpine SpineOccurrence spineOccurrences spineOccurrencesList spineOccurrences_address)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceAt? arguments? dependencies?)
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope EquationTyping)
open SortedRewriting
open DeclaredSchemaTyping

variable {l : LanguageDef.Source} {D : BinderScope} {r : RewriteRule} {spec : RuleBindingSpec}
  {Γ : List TypeExpr} {p : Pattern} {s : TypeExpr} {path : List Nat}

abbrev context (r : RewriteRule) := FreeTypeContext.ofList (instanceContext r)

/-- Values for undeclared names are never used. Both the matched and
produced sides establish a successful dependency lookup at every use. -/
def telescope (spec : RuleBindingSpec) : BinderScope :=
  fun x => (dependencies? spec x).getD []

def declared (r : RewriteRule) (spec : RuleBindingSpec) (node : SpineOccurrence) :
    Option (List Pattern) :=
  arguments? r spec node.occurrence.name node.occurrence.site node.occurrence.path

def declaredAt (r : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite)
    (path : List Nat) (depth : Nat) (p : Pattern) : Ports :=
  applications (declared r spec)
    (spineOccurrences (fun x => (telescope spec x).length) site path depth p)

/-- A partial declaration fixes the arguments of the variables it
mentions. Its other positions may take their lexical capture. -/
structure Extends (r : RewriteRule) (spec : RuleBindingSpec) (E : BinderScope)
    (read : Spine) : Prop where
  domain : ∀ {x ds}, dependencies? spec x = some ds → E x = ds
  use : ∀ (node : SpineOccurrence) {ds},
    dependencies? spec node.occurrence.name = some ds → read node = declared r spec node

theorem stated (r : RewriteRule) (spec : RuleBindingSpec) :
    Extends r spec (telescope spec) (declared r spec) :=
  ⟨fun h => by simp [telescope,h],fun _ {_} _ => rfl⟩

variable {E : BinderScope} {read : Spine} {locals : List String}

theorem left_available (ext : Extends r spec E read) (scope : BinderScope)
    (occurs : ∀ x addr, occurrenceAt? r.left addr = some x → ∃ deps args,
      dependencies? spec x = some deps ∧ arguments? r spec x .left addr = some args ∧
        ArgumentsTyped (scope x) args deps)
    (capture : String → Nat) :
    Available (captureContext scope (instanceContext r)) (context r) E read (spineOccurrences capture .left [] 0 r.left) := by
  intro node inside Δ t _ h
  obtain ⟨eq,slot⟩ := captureContext_eq_some h
  obtain ⟨site,addr,hp,atAddr⟩ := spineOccurrences_address capture .left [] 0 r.left node inside
  obtain ⟨ds,args,deps,got,typed⟩ := occurs _ _ atAddr
  refine ⟨slot,args,?_,?_⟩
  · rw [ext.use node deps]
    simpa only [declared,site,hp,List.nil_append] using got
  · simpa only [eq,ext.domain deps] using typed

theorem declared_left (typed : DeclaredTyping l r spec D s) :
    Realized l (context r) (telescope spec) (.source []) [] r.left s (declaredAt r spec .left [] 0 r.left) :=
  (build typed.left [] (left_available (stated r spec) D typed.occurrences (fun x => (telescope spec x).length))).realized

theorem declared_use (ext : Extends r spec E read) {x : String} {ds : List TypeExpr} {args : List Pattern}
    (slot : context r x = some s)
    (deps : dependencies? spec x = some ds)
    (found : arguments? r spec x .right path = some args)
    (typed : ArgumentsTyped Γ args ds)
    (capture : String → Nat) (depth : Nat) (k : Option CollType) :
    Built l (context r) E (.source locals) Γ (.fvar x) s
      [(x,read ⟨⟨x,.right,path,captureSpine (capture x) depth⟩,depth,k⟩)] := by
  apply applySpine slot
  refine ⟨args,?_,arguments (by rw [ext.domain deps]; exact typed)⟩
  rw [ext.use _ deps]
  exact found

theorem declared_rest (ext : Extends r spec E read) {k : CollType} {tail : Option String}
    (h : DeclaredRestHasType r spec path Γ k s tail) (capture : String → Nat) (depth : Nat) :
    BuiltRest l (context r) E (.source locals) Γ k s tail
      (applications read (restAt capture .right path depth k tail)) := by
  cases h with
  | none => exact rfl
  | some slot deps found typed => exact (declared_use ext slot deps found typed capture depth (some k)).realized

/-- Reconstruction at an arbitrary subterm of a declared produced side. -/
theorem declared_build (ext : Extends r spec E read) (typed : DeclaredHasType l r spec path Γ p s) (capture : String → Nat) :
    ∀ d, Built l (context r) E (.source locals) Γ p s
      (applications read (spineOccurrences capture .right path d p)) := by
  refine DeclaredHasType.rec
    (motive_1 := fun addr Δ q a _ => ∀ d, Built l (context r) E (.source locals) Δ q a
      (applications read (spineOccurrences capture .right addr d q)))
    (motive_2 := fun addr Δ i ps params _ => ∀ d, BuiltFields l (context r) E (.source locals) Δ ps params
      (applications read (spineOccurrencesList capture .right addr d i ps)))
    (motive_3 := fun addr Δ i ps a _ => ∀ d, BuiltElements l (context r) E (.source locals) Δ ps a
      (applications read (spineOccurrencesList capture .right addr d i ps)))
    (fun h _ => bvar h)
    (fun slot deps found h d => declared_use ext slot deps found h capture d none)
    ?_ (fun _ ih d => lambda (ih (d+1))) ?_ ?_ ?_
    (fun _ => noFields) ?_ (fun _ => noElements) ?_ typed
  · intro _ _ _ _ member ordinary _ fields d
    obtain ⟨index⟩ := (alias_iff _).mpr member
    exact construct index ordinary (fields d)
  · intro _ _ n _ _ _ _ _ body d
    exact multi (body (d+n))
  · intro _ _ _ _ _ _ _ rest ih d
    rw [spineOccurrences,applications_append]
    exact collection (ih d) (declared_rest ext rest capture d)
  · intro _ _ _ _ _ _ _ _ member shape _ rest ih d
    obtain ⟨index⟩ := (alias_iff _).mpr member
    rw [spineOccurrences,applications_append]
    exact bare index shape (ih d) (declared_rest ext rest capture d)
  · intro _ _ _ _ _ _ _ _ repr expected _ _ head tail d
    rw [spineOccurrencesList,applications_append]
    exact nextField repr expected (head d) (tail d)
  · intro _ _ _ _ _ _ _ _ head tail d
    rw [spineOccurrencesList,applications_append]
    exact nextElement (head d) (tail d)

theorem declared_right (typed : DeclaredHasType l r spec path Γ p s) :
    Realized l (context r) (telescope spec) (.source []) Γ p s (declaredAt r spec .right path Γ.length p) :=
  (declared_build (stated r spec) typed (fun x => (telescope spec x).length) Γ.length).realized

/-- Every typing against a declaration realizes both terms in the same
signature, including the actual spines of repeated occurrences. -/
theorem declared_rule (typed : DeclaredTyping l r spec D s) :
    ∃ a b : Object l (context r) (telescope spec) [] s,
      project a = some r.left ∧ project b = some r.right ∧
      ports a = declaredAt r spec .left [] 0 r.left ∧
      ports b = declaredAt r spec .right [] 0 r.right ∧
      uses a = r.left.freeFvarNames ∧ uses b = r.right.freeFvarNames := by
  obtain ⟨a,ha,pa⟩ := declared_left typed
  obtain ⟨b,hb,pb⟩ := declared_right typed.right
  exact ⟨a,b,ha,hb,pa,pb,project_names _ ha,project_names _ hb⟩

/-- The two sides of an ordinary typed rewrite, with the capture spine
at every address, including under substitutions and in collection rests. -/
theorem captured_rule (typed : RuleTyping l r D s) :
    ∃ a b : Object l (context r) D [] s,
      project a = some r.left ∧ project b = some r.right ∧
      ports a = captures D .left [] 0 r.left ∧ ports b = captures D .right [] 0 r.right ∧
      uses a = r.left.freeFvarNames ∧ uses b = r.right.freeFvarNames := by
  obtain ⟨a,ha,pa,ua⟩ := reconstruction supplies_capture typed.left .left []
  obtain ⟨b,hb,pb,ub⟩ := reconstruction (supplies_ruleUse _) typed.right .right []
  exact ⟨a,b,ha,hb,pa,pb,ua,ub⟩

/-- An equation's two orientations share one contextual signature. -/
theorem equation {e : Equation} (typed : EquationTyping l e D s) :
    ∃ a b : Object l (FreeTypeContext.ofList e.typeContext) D [] s,
      project a = some e.left ∧ project b = some e.right ∧
      ports a = captures D .left [] 0 e.left ∧ ports b = captures D .right [] 0 e.right ∧
      uses a = e.left.freeFvarNames ∧ uses b = e.right.freeFvarNames := by
  obtain ⟨a,ha,pa,ua⟩ := reconstruction supplies_weakening typed.left .left []
  obtain ⟨b,hb,pb,ub⟩ := reconstruction supplies_weakening typed.right .right []
  exact ⟨a,b,ha,hb,pa,pb,ua,ub⟩

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.declared_rule
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.captured_rule
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.equation
