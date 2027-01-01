module

public import Mettapedia.GSLT.LanguageDef.SchemaFormation

/-!
# Controls for intrinsic reconstruction

A simultaneous binder encloses a collection with two bare carriers.
An explicit substitution adds a binder at one of two uses. A separate
rule applies a formal to two earlier values in a freshness premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SchemaReconstruction

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open SchemaReadback
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope)
open SortedRewriting
open DeclaredSchemaTypingCheck (checkLeftOccurrences checkDeclaredHasType)

def elem : TypeExpr := .base "Elem"
def group : TypeExpr := .base "Group"
def bag : TypeExpr := .collection .hashBag elem

def bundle (tag : String) : GrammarRule :=
  {label := tag,category := "Group", params := [.simple "items" bag],
    syntaxPattern := [.terminal "{",.nonTerminal "items",.terminal "}"],
    collectionRepresentation := .bare}

def pairUnder : GrammarRule :=
  {label := "PairUnder",category := "Elem",params := [.simple "n" elem,.simple "m" elem,
    .multiAbstractionNamed ["u","v"] "body" (.arrow (.multiBinder elem) elem)],
   syntaxPattern := [.terminal "pair",.nonTerminal "n",.nonTerminal "m",.nonTerminal "body"]}

def language : LanguageDef.Source :=
  ⟨"Sharing",[.plain "Elem",.plain "Group"],[bundle "Bundle",bundle "Stack",pairUnder],[],[]⟩

def scope : BinderScope := fun _ => [elem,elem]
def δ : Declarations := [("u",elem),("tail",bag)]
def fields : List Pattern := [.fvar "u",.subst (.fvar "u") (.bvar 0)]
def mixed : Pattern :=
  .multiLambda 2 ["outer","inner"] (.collection .hashBag fields (some "tail"))

def ordered : List Pattern := [.bvar 0,.bvar 1]
def exchanged : List Pattern := [.bvar 1,.bvar 0]

theorem mixed_terms :
    ∃ t : Object language (FreeTypeContext.ofList δ) scope [] (.arrow (.multiBinder elem) group),
      project t = some mixed ∧
      ports t = [("u",some ordered),("u",some [.bvar 1,.bvar 2]),("tail",some ordered)] ∧
      uses t = ["u","u","tail"] := by
  have typed : ScopedHasType language (weakeningContext scope δ) [] mixed
      (.arrow (.multiBinder elem) group) := checkScopedHasType_sound (by decide +kernel)
  obtain ⟨t,h,a,n⟩ := reconstruction supplies_weakening typed .right []
  exact ⟨t,h,a.trans (by decide +kernel),n.trans (by decide +kernel)⟩

theorem wrong_rest :
    checkScopedHasType language (weakeningContext scope [("u",elem),("tail",elem)]) [] mixed
      (.arrow (.multiBinder elem) group) = false := by decide +kernel

/-- The selected carrier can be recovered independently of the
surface representation shared by the two declarations. -/
def origin {l : LanguageDef.Source} {f D Γ} : {s : TypeExpr} → Object l f D Γ s → Option (Fin l.terms.length)
  | _,.op (.inl ⟨.collectionConstructor _ _ _ _ _ _ _,d⟩) _ => some d.1.val
  | _,_ => none

abbrev Closed := Object language FreeTypeContext.empty BinderScope.empty [] group

def empty : Pattern := .collection .hashBag [] none

theorem selected (name : String) (idx : Alias language (bundle name)) :
    ∃ t : Closed, project t = some empty ∧ origin t = some idx.1 := by
  have items : BuiltElements language FreeTypeContext.empty BinderScope.empty (.source []) [] [] elem [] := noElements
  have rest : BuiltRest language FreeTypeContext.empty BinderScope.empty (.source []) [] .hashBag elem none [] := rfl
  obtain ⟨args,h,_⟩ := bareAt (name := "items") idx rfl items rest
  exact ⟨_,h,rfl⟩

theorem different_origins :
    ∃ a b : Closed, project a = some empty ∧ project b = some empty ∧ a ≠ b := by
  obtain ⟨a,pa,ha⟩ := selected "Bundle" ⟨⟨0,by decide⟩,rfl⟩
  obtain ⟨b,pb,hb⟩ := selected "Stack" ⟨⟨1,by decide⟩,rfl⟩
  refine ⟨a,b,pa,pb,?_⟩
  intro eq
  subst b
  exact absurd (congrArg Fin.val (Option.some.inj (ha.symm.trans hb))) (by decide)

def moveSpec (actual : List Pattern) : RuleBindingSpec :=
  ⟨[("F",[elem,group]),("G",[elem,group])],
   [⟨"F",.left,[0,0],actual⟩, ⟨"G",.right,[0,0],exchanged⟩,
    ⟨"F",.premise 0 0 0,[],ordered⟩,⟨"G",.premise 0 0 1,[],ordered⟩]⟩

def move (actual : List Pattern) : RewriteRule :=
  let under := fun x => Pattern.lambda (some "a") (.lambda (some "b") (.fvar x))
  ⟨"Move",[("F",elem),("G",elem)],[.scopedStep ⟨[elem,group],elem,.fvar "F",.fvar "G"⟩],
    under "F",under "G",some (moveSpec actual)⟩

def moveScope : BinderScope := fun x => if x = "F" then [group,elem] else [elem,group]
def moveSort := TypeExpr.arrow elem (.arrow group elem)

/-- The premise first assigns G. It is absent from the matched side. -/
theorem move_typed : Sides language (move exchanged) moveScope moveSort moveSort :=
  checked_sides (b := moveSpec exchanged) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exchange_order :
    ∃ u : Reading language (convention (move exchanged) moveScope)
        (instanceContext (move exchanged)) [] .left (move exchanged).left moveSort,
      ports u.body = [("F",some exchanged)] ∧ ports u.body ≠ [("F",some ordered)] := by
  obtain ⟨u⟩ := move_typed.left.reads
  have hu : ports u.body = _ := u.arguments
  refine ⟨u,?_,?_⟩ <;> rw [hu] <;> decide +kernel

theorem crossing_sorts :
    checkLeftOccurrences (move ordered) (moveSpec ordered) moveScope = false := by decide +kernel

def earlier : Declarations := [("F",elem),("n",elem),("m",elem)]
def supplied : List Pattern := [.fvar "n", .fvar "m"]
def applicationSpec : RuleBindingSpec :=
  ⟨[("F",[elem,elem]),("n",[]),("m",[])],[⟨"F",.left,[2,0],ordered⟩,⟨"F",.premise 0 0 0,[],supplied⟩]⟩
def test : RewriteRule :=
  ⟨"Fresh",earlier,[.freshness ⟨"n",.fvar "F"⟩],
    .apply "PairUnder" [.fvar "n",.fvar "m",.multiLambda 2 ["u","v"] (.fvar "F")],
    .fvar "m",some applicationSpec⟩

theorem captures_prior_values : Sides language test (telescope applicationSpec) elem elem :=
  checked_sides (b := applicationSpec) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compound :
    Typed language (statedUses test applicationSpec) earlier [] (.premise 0 0 0) (.fvar "F") elem := by
  let M := fun _ : List TypeExpr => FreeTypeContext.ofList earlier
  refine .inScope (M := M) (.fvar (by decide +kernel)) ?_
  intro n member Δ t height slot
  change n ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  change Δ.length = 0 at height
  obtain rfl := List.length_eq_zero_iff.mp height
  refine ⟨slot,supplied,by decide +kernel,?_⟩
  change SpineTyping language (FreeTypeContext.ofList earlier) (telescope applicationSpec)
    [] [] supplied [elem,elem]
  exact .terms
    (.cons (.fvar ⟨rfl,.inr rfl,List.suffix_rfl⟩) (.cons (.fvar ⟨rfl,.inr rfl,List.suffix_rfl⟩) .nil))

theorem compound_read :
    ∃ u : Reading language (statedUses test applicationSpec) earlier [] (.premise 0 0 0) (.fvar "F") elem,
      ports u.body = [("F",some supplied)] ∧ ports u.body ≠ [("F",some supplied.reverse)] := by
  obtain ⟨u⟩ := compound.reads
  have hu : ports u.body = _ := u.arguments
  refine ⟨u,?_,?_⟩ <;> rw [hu] <;> decide +kernel

end Mettapedia.Validation.GSLT.SchemaReconstruction

#print axioms Mettapedia.Validation.GSLT.SchemaReconstruction.mixed_terms
#print axioms Mettapedia.Validation.GSLT.SchemaReconstruction.different_origins
#print axioms Mettapedia.Validation.GSLT.SchemaReconstruction.exchange_order
#print axioms Mettapedia.Validation.GSLT.SchemaReconstruction.compound_read
