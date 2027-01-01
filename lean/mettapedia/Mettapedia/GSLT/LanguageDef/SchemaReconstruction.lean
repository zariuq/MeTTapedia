module

public import Mettapedia.GSLT.LanguageDef.SchemaOperands

/-!
# Reconstructing intrinsic terms from scoped typing

The typing judgment supplies the declaration at each use, including
the collection carrier and the number of variables of a simultaneous
binder. The argument list of each formal is read at the address given
by the source occurrence traversal. It may permute or repeat variables.
The usual capture and weakening readings are specializations. There
are no restrictions on combinations of constructors or on the number
of operators of a sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
  (captureSpine SpineOccurrence spineOccurrences spineOccurrencesList)
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope)
open SortedRewriting
open DeclaredSchemaTyping (ArgumentsTyped)

variable {l : LanguageDef.Source} {M : MetaContext} {f : FreeTypeContext}
  {D : BinderScope} {δ : List (String × TypeExpr)} {Γ : List TypeExpr}
  {p : Pattern} {s : TypeExpr}

abbrev Spine := SpineOccurrence → Option (List Pattern)

/-- The calls to the contextual formals, in source order. -/
def applications (read : Spine) (nodes : List SpineOccurrence) : Ports :=
  nodes.map fun node => (node.occurrence.name, read node)

theorem applications_append (read : Spine) (a b : List SpineOccurrence) :
    applications read (a ++ b) = applications read a ++ applications read b :=
  List.map_append

/-- Only variable occurrences are checked here. Each actual spine must
have the sorts of its dependencies under the corresponding binders. -/
def SuppliesAt (M : MetaContext) (f : FreeTypeContext) (D : BinderScope) (read : Spine)
    (admit : List TypeExpr → List Pattern → List TypeExpr → Prop)
    (nodes : List SpineOccurrence) : Prop :=
  ∀ node ∈ nodes, ∀ Δ t, Δ.length = node.depth → M Δ node.occurrence.name = some t →
    f node.occurrence.name = some t ∧
      ∃ args, read node = some args ∧ admit Δ args (D node.occurrence.name)

abbrev Available (M : MetaContext) (f : FreeTypeContext) (D : BinderScope) (read : Spine) :=
  SuppliesAt M f D read ArgumentsTyped

variable {read : Spine}

theorem SuppliesAt.split {a b : List SpineOccurrence} {admit}
    (h : SuppliesAt M f D read admit (a ++ b)) :
    SuppliesAt M f D read admit a ∧ SuppliesAt M f D read admit b :=
  ⟨fun n i => h n (List.mem_append.mpr (.inl i)),
   fun n i => h n (List.mem_append.mpr (.inr i))⟩

theorem SuppliesAt.lift {nodes : List SpineOccurrence} {A B}
    (h : SuppliesAt M f D read A nodes)
    (go : ∀ {Δ xs ds}, A Δ xs ds → B Δ xs ds) : SuppliesAt M f D read B nodes := by
  intro node i Δ t height slot
  obtain ⟨typed,args,used,ok⟩ := h node i Δ t height slot
  exact ⟨typed,args,used,go ok⟩

variable {locals : List String}

theorem applySpine {x : String} {actual : Option (List Pattern)}
    (slot : f x = some s)
    (h : ∃ args, actual = some args ∧ SpineTerms l f D locals Γ args (D x)) :
    Built l f D (.source locals) Γ (.fvar x) s [(x,actual)] := by
  obtain ⟨_,rfl,args,r⟩ := h
  rw [← r]
  exact fvar slot args

theorem application {x : String} {actual : Option (List Pattern)}
    (slot : f x = some s)
    (h : ∃ args, actual = some args ∧ ArgumentsTyped Γ args (D x)) :
    Built l f D (.source []) Γ (.fvar x) s [(x,actual)] := by
  obtain ⟨xs,rfl,typed⟩ := h
  obtain ⟨args,r⟩ := arguments (l := l) (f := f) (D := D) (locals := []) typed
  rw [← r]
  exact fvar slot args

variable {site : RulePatternSite} {path : List Nat} {capture : String → Nat}

/-- The rest occupies the address immediately following the elements. -/
def restAt (capture : String → Nat) (site : RulePatternSite) (path : List Nat)
    (height : Nat) (k : CollType) (tail : Option String) : List SpineOccurrence :=
  tail.toList.map fun name =>
    ⟨⟨name,site,path,captureSpine (capture name) height⟩,height,some k⟩

theorem rest_typed {k : CollType} {tail : Option String}
    (h : ScopedRestHasType M Γ k s tail)
    (given : SuppliesAt M f D read (SpineTerms l f D locals) (restAt capture site path Γ.length k tail)) :
    BuiltRest l f D (.source locals) Γ k s tail (applications read (restAt capture site path Γ.length k tail)) := by
  cases tail with
  | none => exact rfl
  | some x =>
    obtain ⟨slot,args⟩ := given _ (List.mem_singleton_self _) Γ (.collection k s) rfl h
    exact (applySpine slot args).realized

/-- Intrinsic reconstruction for an arbitrary assignment of typed
spines, checked at all and only the occurrences of the source. -/
theorem assemble (h : ScopedHasType l M Γ p s) :
    ∀ base, SuppliesAt M f D read (SpineTerms l f D locals) (spineOccurrences capture site base Γ.length p) →
      Built l f D (.source locals) Γ p s (applications read (spineOccurrences capture site base Γ.length p)) := by
  refine ScopedHasType.rec
    (motive_1 := fun Δ q a _ => ∀ base,
      SuppliesAt M f D read (SpineTerms l f D locals) (spineOccurrences capture site base Δ.length q) →
        Built l f D (.source locals) Δ q a (applications read (spineOccurrences capture site base Δ.length q)))
    (motive_2 := fun Δ ps params _ => ∀ base i,
      SuppliesAt M f D read (SpineTerms l f D locals) (spineOccurrencesList capture site base Δ.length i ps) →
        BuiltFields l f D (.source locals) Δ ps params (applications read (spineOccurrencesList capture site base Δ.length i ps)))
    (motive_3 := fun Δ ps a _ => ∀ base i,
      SuppliesAt M f D read (SpineTerms l f D locals) (spineOccurrencesList capture site base Δ.length i ps) →
        BuiltElements l f D (.source locals) Δ ps a (applications read (spineOccurrencesList capture site base Δ.length i ps)))
    (fun v _ _ => bvar v)
    ?_ ?_ (fun _ ih base ok => lambda (ih (base ++ [0]) ok))
    ?_ ?_ ?_ ?_
    (fun _ _ _ => noFields) ?_ (fun _ _ _ _ _ => noElements) ?_ h
  · intro Δ x t v base ok
    obtain ⟨slot,args⟩ := ok _ (List.mem_singleton_self _) Δ t rfl v
    exact applySpine slot args
  · intro _ _ _ member ordinary _ fields base ok
    obtain ⟨index⟩ := (alias_iff _).mpr member
    exact construct index ordinary (fields base 0 ok)
  · intro Δ n xs q a b _ ih base ok
    rw [spineOccurrences] at ok ⊢
    have length : (List.replicate n a ++ Δ).length = Δ.length + n := by simp [Nat.add_comm]
    rw [← length] at ok ⊢
    exact multi (ih (base ++ [0]) ok)
  · intro Δ b v _ _ _ _ ib iv base ok
    rw [spineOccurrences] at ok ⊢
    rw [applications_append]
    exact substitution (ib (base ++ [0]) ok.split.1) (iv (base ++ [1]) ok.split.2)
  · intro Δ k xs tail t _ rest ih base ok
    rw [spineOccurrences] at ok ⊢
    rw [applications_append]
    exact collection (ih base 0 ok.split.1)
      (rest_typed (capture := capture) (site := site) (path := base ++ [xs.length]) rest ok.split.2)
  · intro Δ r x k xs tail t member shape _ rest ih base ok
    obtain ⟨index⟩ := (alias_iff _).mpr member
    rw [spineOccurrences] at ok ⊢
    rw [applications_append]
    exact bare index shape (ih base 0 ok.split.1)
      (rest_typed (capture := capture) (site := site) (path := base ++ [xs.length]) rest ok.split.2)
  · intro _ _ _ _ _ _ repr expected _ _ head tail base i ok
    rw [spineOccurrencesList] at ok ⊢
    rw [applications_append]
    exact nextField repr expected (head (base ++ [i]) ok.split.1) (tail base (i+1) ok.split.2)
  · intro _ _ _ _ _ _ head tail base i ok
    rw [spineOccurrencesList] at ok ⊢
    rw [applications_append]
    exact nextElement (head (base ++ [i]) ok.split.1) (tail base (i+1) ok.split.2)

theorem build (h : ScopedHasType l M Γ p s) (base : List Nat)
    (given : Available M f D read (spineOccurrences capture site base Γ.length p)) :
    Built l f D (.source []) Γ p s (applications read (spineOccurrences capture site base Γ.length p)) :=
  assemble h base (given.lift (fun typed => arguments typed))

/-- The scope at each capture is a suffix of the local context. -/
def Supplies (M : MetaContext) (f : FreeTypeContext) (D : BinderScope) : Prop :=
  ∀ Γ x s, M Γ x = some s → f x = some s ∧ D x <:+ Γ

theorem supplies_capture : Supplies (captureContext D δ) (FreeTypeContext.ofList δ) D := by
  intro Γ x s h
  obtain ⟨eq,declared⟩ := captureContext_eq_some h
  subst Γ
  exact ⟨declared,⟨[],rfl⟩⟩

theorem supplies_weakening : Supplies (weakeningContext D δ) (FreeTypeContext.ofList δ) D :=
  fun _ _ _ h => (weakeningContext_eq_some h).symm

theorem supplies_ruleUse (left : Pattern) :
    Supplies (ruleUseContext left D δ) (FreeTypeContext.ofList δ) D :=
  fun Γ x s h => supplies_weakening Γ x s (weakeningContext_of_ruleUseContext Γ x s h)

theorem supplies_closed (f : FreeTypeContext) : Supplies (fun _ => f) f BinderScope.empty :=
  fun Δ _ _ h => ⟨h,⟨Δ,List.append_nil _⟩⟩

def captured (D : BinderScope) (node : SpineOccurrence) : Option (List Pattern) :=
  some (captureSpine (D node.occurrence.name).length node.depth)

theorem Supplies.available (scope : Supplies M f D) (nodes : List SpineOccurrence) :
    Available M f D (captured D) nodes := by
  intro node _ Δ t height h
  obtain ⟨slot,suffix⟩ := scope _ _ _ h
  refine ⟨slot,_,?_,CaptureDeclaredAgreement.argumentsTyped_captureSpine suffix⟩
  rw [height]; rfl

def captures (D : BinderScope) (site : RulePatternSite) (base : List Nat) (height : Nat)
    (pattern : Pattern) : Ports :=
  applications (captured D) (spineOccurrences (fun x => (D x).length) site base height pattern)

/-- Exact source readback at every ambient context, with the original
order, arguments and multiplicity of the variables read. -/
theorem reconstruction (scope : Supplies M f D) (typed : ScopedHasType l M Γ p s)
    (site : RulePatternSite) (base : List Nat) :
    ∃ t : Object l f D Γ s, project t = some p ∧ ports t = captures D site base Γ.length p ∧
      uses t = p.freeFvarNames := by
  obtain ⟨t,h,hp⟩ := (build (capture := fun x => (D x).length) (site := site)
    typed base (scope.available _)).realized
  exact ⟨t,h,hp,project_names _ h⟩

/-- Compound arguments may use the already captured formals. A vector
of bound variables is the special case used by variable-spine matching. -/
inductive SpineTyping (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope)
    (locals : List String) (Γ : List TypeExpr) (xs : List Pattern) (ds : List TypeExpr) : Prop where
  | bound (typed : ArgumentsTyped Γ xs ds)
  | terms (typed : Operands l f D locals Γ xs ds)

theorem SpineTyping.reconstruct {xs ds} (h : SpineTyping l f D locals Γ xs ds) :
    SpineTerms l f D locals Γ xs ds := by
  cases h with
  | bound h => exact arguments h
  | terms h => exact h.reconstruct

theorem build_with_terms (h : ScopedHasType l M Γ p s) (base : List Nat)
    (given : SuppliesAt M f D read (SpineTyping l f D locals) (spineOccurrences capture site base Γ.length p)) :
    Built l f D (.source locals) Γ p s (applications read (spineOccurrences capture site base Γ.length p)) :=
  assemble h base (given.lift SpineTyping.reconstruct)

theorem read_iff (t : Object l f D Γ s) (h : project t = some p) (x : String) :
    x ∈ uses t ↔ x ∈ p.freeFvarNames := by rw [project_names _ h]

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.reconstruction
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.read_iff

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.build_with_terms
