module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Names
public import Mettapedia.Logic.TierZero.Adequacy.HOLWorlds
public import Mettapedia.Languages.OpenTheory.EtaNotDerivable
public import Mettapedia.Languages.OpenTheory.Definitions

/-! Names and authority at the boundary with an indexed OpenTheory signature.
A Boolean assumption and an underivable source sequent have the same encoded
goal if two namespace-qualified variables share their last component. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleIdentity

open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic (Derives)
open TaggedFunctions

def variableIn (space : String) : SourceVar := ⟨⟨[space],"p"⟩,Ty.bool⟩
def propIn (space : String) : CanonicalTerm := CanonicalTerm.free (variableIn space)
def namespacedGoal : Sequent := ⟨{propIn "left"},propIn "right"⟩

theorem different_variables : variableIn "left" ≠ variableIn "right" := by
  intro eq
  exact (by decide : (["left"] : List String) ≠ ["right"]) (congrArg (fun (v : SourceVar) => v.name.namespaceComponents) eq)
theorem identical_atoms : encCT (propIn "left") = encCT (propIn "right") := rfl

/-- An empty-premise claim with ordinary data citations, checked by the actual walk. -/
theorem accepts_namespaced_encoding :
    Controls.cAssume.verdictT (articleEnv 4) = true ∧
    Controls.cAssume.goal = some (jd "hol.thm" [setT [encCT (propIn "left")], encCT namespacedGoal.concl]) :=
  ⟨by decide, rfl⟩

private def symbolIn (ns : String) : Symbol .prop := .variable (variableIn ns) Ty.toHOL_bool

private def separate : Interpretation (fun _ : AtomicTy => Unit) Symbol :=
  fun {τ} s => match τ, s with
    | .prop, .variable v _ => v.name.namespaceComponents = ["left"]
    | t, _ => taggedDefault t

private theorem translates (ns : String) :
    TranslatesCompositionally [] (propIn ns).term .prop (.const (symbolIn ns)) :=
  .free Ty.toHOL_bool

theorem namespacedGoal_invalid : ¬ TaggedValid namespacedGoal := by
  rintro ⟨φ,hφ,holds⟩
  have he := hφ.unique_eq (translates "right")
  subst φ
  have hx := holds (fun _ => Unit) separate (by
    rintro ψ ⟨x,hx,hψ⟩
    have same : x = propIn "left" := Finset.mem_singleton.mp hx
    subst x
    have he := hψ.unique_eq (translates "left")
    subst ψ
    exact rfl)
  change ["right"] = ["left"] at hx
  exact (by decide : (["right"] : List String) ≠ ["left"]) hx

/-- The disagreement is with the entire least primitive closure at the empty
axiom policy, even when the observation forgets the axiom tags. -/
theorem no_source_derivation {out : Theorem}
    (derived : Derives (PolicyPrimitiveRule emptyAxiomPolicy) out) : out.sequent ≠ namespacedGoal := by
  intro eq
  exact namespacedGoal_invalid (eq ▸ derives_taggedValid_of_emptyAxiomPolicy derived)

/-- The pinned raw theorem carrier accepts a checked term of any type as
its conclusion. The checked Boolean profile excludes this input. -/
def idTerm : CanonicalTerm :=
  ⟨.abs Ty.bool (.bound 0), Ty.function Ty.bool Ty.bool, by simp [DBTerm.inferType]⟩

abbrev emptySetTerm := setT []
def nonBooleanInput : Sequent := ⟨∅, idTerm⟩
def malformedEquality := eqT boolT (encCT idTerm) (encCT idTerm)

theorem raw_input_walk :
    runT (articleEnv 4) ⟨0,[]⟩
      [jd "hol.thm" [emptySetTerm,encCT nonBooleanInput.concl],givenTm emptySetTerm] []
      [("hol:DEDUCT_ANTISYM_RULE",[.hyp 0,.hyp 0,.hyp 1,.hyp 1,.hyp 1])] =
      some [jd "hol.thm" [emptySetTerm,malformedEquality]] := by decide +kernel

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

private theorem combination {t : DBTerm} {f x : Tm} (h : encDB t = combT f x) :
    ∃ a b, t = .app a b ∧ encDB a = f ∧ encDB b = x := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl,h⟩

private theorem constant {t : DBTerm} {n : String} {a : Tm} (h : encDB t = constT n a) :
    ∃ c A, t = .const c A ∧ encTy A = a := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl,h.2⟩

private theorem abstraction {t : DBTerm} {a b : Tm} (h : encDB t = bnd a b) :
    ∃ A B, t = .abs A B := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl⟩

/-- This conclusion has no OpenTheory encoding at all, even if the source
names are chosen afresh. Encoding typed inputs is therefore insufficient:
sequent hypotheses supplied to the HOL rules must also be Boolean. -/
theorem raw_output_has_no_preimage (t : CanonicalTerm) : encCT t ≠ malformedEquality := by
  intro e
  have typ := t.checked
  obtain ⟨f,x,root,funShape,_⟩ := combination e
  rw [root] at typ
  obtain ⟨dom,tf,_⟩ := DBTerm.inferType_app_eq_some_iff.mp typ
  obtain ⟨k,y,fIs,headShape,argShape⟩ := combination funShape
  rw [fIs] at tf
  obtain ⟨dom',tk,ty⟩ := DBTerm.inferType_app_eq_some_iff.mp tf
  obtain ⟨c,A,rfl,ann⟩ := constant headShape
  simp at tk
  subst A
  obtain ⟨V,b,rfl⟩ := abstraction argShape
  obtain ⟨range,_,rfl⟩ := DBTerm.inferType_abs_eq_some_iff.mp ty
  simp [encTy_function,funT,boolT,tyappT,ex,flds,sym,str] at ann

open Mettapedia.Logic.TierZero

def pvar (n : Name) : SourceVar := ⟨n,Ty.bool⟩
def propFor (n : Name) : CanonicalTerm := CanonicalTerm.free (pvar n)
private def propSymbol (n : Name) : Symbol .prop := .variable (pvar n) Ty.toHOL_bool

private def onlyName (n : Name) : Interpretation (fun _ : AtomicTy => Unit) Symbol :=
  fun {τ} s => match τ, s with
    | .prop, .variable v _ => v.name = n
    | t, _ => taggedDefault t

private theorem translates_name (n : Name) :
    TranslatesCompositionally [] (propFor n).term .prop (.const (propSymbol n)) :=
  .free Ty.toHOL_bool

/-- Under the empty axiom policy, a free Boolean variable follows from a
single free Boolean variable exactly when the two complete source names agree. -/
theorem source_names_iff (a b : Name) :
    (∃ t, Mettapedia.Logic.Derives (PolicyPrimitiveRule emptyAxiomPolicy) t ∧
      t.sequent = ⟨{propFor a},propFor b⟩) ↔ a=b := by
  constructor
  · rintro ⟨t,proof,concl⟩
    have valid := derives_taggedValid_of_emptyAxiomPolicy proof
    rw [concl] at valid
    obtain ⟨φ,hφ,holds⟩ := valid
    obtain rfl := hφ.unique_eq (translates_name b)
    have h := holds (fun _ => Unit) (onlyName a) (by
      rintro ψ ⟨x,hx,hψ⟩
      obtain rfl := Finset.mem_singleton.mp hx
      obtain rfl := hψ.unique_eq (translates_name a)
      exact rfl)
    exact Eq.symm (show b=a from h)
  · rintro rfl
    refine ⟨Theorem.emptyResult {propFor a} (propFor a),?_,rfl⟩
    apply derives_of_nullary_check (request := .core (.assume (propFor a)))
    · rfl
    · trivial
    · apply (checkAssume_eq_some_iff _ _).mpr
      exact ⟨rfl,(theorem_emptyResult_eq_iff_hasParts _ _ _).mp rfl⟩

abbrev fr : Frame := ⟨0,[]⟩
def varAtom (key : String) := varT key boolT
def singletonSet (key : String) := setT [varAtom key]
def encodedAssume (x y : String) := jd "hol.thm" [singletonSet x,varAtom y]

private theorem fromInstance {r : Rule} {args ps : List Tm} {c : Tm}
    (det : r.determinedB = true) (ok : r.instance fr args = some (ps,c)) :
    ruleStep fr r ps = some c :=
  (ruleStep_of_solve (solve_instance fr det ok)).trans (instance_concl ok)

private theorem checked_assumption (k : String) :
    ruleStep fr assumeRule [jd "hol.tm" [varAtom k,boolT],givenTm (singletonSet k)] =
      some (encodedAssume k k) := by
  apply fromInstance (by decide : assumeRule.determinedB = true) (args := [varAtom k,singletonSet k])
  have single : singletonOfOk (singletonSet k) (varAtom k) = true := by
    simp [singletonOfOk,singletonSet]
  change (match (match some (jd "hol.tm" [varAtom k,boolT]),
    (match some (givenTm (singletonSet k)),
      (if singletonOfOk (singletonSet k) (varAtom k) then some ([] : List Tm) else none) with
      | some x, some xs => some (x::xs) | _,_ => none) with
     | some x, some xs => some (x::xs) | _,_ => none), some (encodedAssume k k) with
     | some xs,some y => some (xs,y) | _,_ => none) = _
  rw [single]; rfl

/-- The reader builds the type, variable and assumption using two ordinary
data citations, so this test has no imported typing or theorem. -/
def assumptionWalk (k : String) : Option (List Tm) :=
  runT (articleEnv 4) fr [givenTm (str k),givenTm (singletonSet k)] []
    [("hol:ty.bool",[]),("hol:tm.var",[.hyp 0,.node 0]),("hol:ASSUME",[.node 1,.hyp 1])]

theorem assumption_result (k : String) :
    assumptionWalk k = some [jd "hol.ty" [boolT],jd "hol.tm" [varAtom k,boolT],encodedAssume k k] := by
  have ht : ruleStep fr (newTypeRule "bool" 0) [] = some (jd "hol.ty" [boolT]) := rfl
  have hv : ruleStep fr tmVarRule [givenTm (str k),jd "hol.ty" [boolT]] = some (jd "hol.tm" [varAtom k,boolT]) :=
    fromInstance (by decide : tmVarRule.determinedB = true) (args := [str k,boolT]) rfl
  have emit {r : String} {ru : Rule} {ks : List Kid} {js hs done : List Tm} {c : Tm}
      (reg : articleEnv 4 r = some ru) (reads : ks.mapM (lookupT hs done) = some js)
      (step : ruleStep fr ru js = some c) :
      nodeStep (articleEnv 4) fr (lookupT hs done) r ks = some c := by simp [nodeStep,reg,reads,step]
  let hs := [givenTm (str k),givenTm (singletonSet k)]
  let j0 := jd "hol.ty" [boolT]
  let j1 := jd "hol.tm" [varAtom k,boolT]
  have first := emit (hs:=hs) (done:=[]) (r:="hol:ty.bool") (ks:=[]) rfl rfl ht
  have second := emit (hs:=hs) (done:=[j0]) (r:="hol:tm.var") (ks:=[.hyp 0,.node 0]) rfl rfl hv
  have third := emit (hs:=hs) (done:=[j0,j1]) (r:="hol:ASSUME") (ks:=[.node 1,.hyp 1]) rfl rfl (checked_assumption k)
  change runT (articleEnv 4) fr hs [] _ = _
  simp only [runT,first,List.nil_append]
  change (match nodeStep (articleEnv 4) fr (lookupT hs [j0]) "hol:tm.var" [.hyp 0,.node 0] with
    | some c => runT (articleEnv 4) fr hs ([j0] ++ [c]) [("hol:ASSUME",[.node 1,.hyp 1])] | none => none) = _
  rw [second]
  change (match nodeStep (articleEnv 4) fr (lookupT hs [j0,j1]) "hol:ASSUME" [.node 1,.hyp 1] with
    | some c => some [j0,j1,c] | none => none) = _
  rw [third]

/-- Complete names repair the namespace counterexample, for all pairs of
names and against the entire least primitive closure. -/
theorem qualified_assumption_iff (a b : Name) :
    ((assumptionWalk (ArticleNames.key a)).bind (fun xs => xs[2]?) =
      some (encodedAssume (ArticleNames.key a) (ArticleNames.key b))) ↔
      ∃ t, Mettapedia.Logic.Derives (PolicyPrimitiveRule emptyAxiomPolicy) t ∧ t.sequent = ⟨{propFor a},propFor b⟩ := by
  rw [source_names_iff,assumption_result]
  change some (encodedAssume _ _) = some (encodedAssume _ _) ↔ _
  simp [encodedAssume,jd,varAtom,varT,ex,flds,sym,str,ArticleNames.key_injective.eq_iff]

/-- Admission of arbitrary string data can still construct an atom which is
outside the image of the article name codec. A reader must validate literals
if it promises *every* accepted atom has a source preimage. -/
theorem noncanonical_data_has_no_preimage :
    (∃ xs, assumptionWalk "\\q" = some xs ∧ xs[2]? = some (encodedAssume "\\q" "\\q")) ∧
    ∀ t : DBTerm, ArticleNames.term t ≠ varAtom "\\q" := by
  constructor
  · exact ⟨_,assumption_result _,rfl⟩
  · intro t h
    cases t <;> simp [varAtom,ArticleNames.term,varT,constT,combT,bnd,ex,flds,sym,str] at h
    rename_i v
    have name := (ArticleNames.readKey_iff "\\q" v.name).mpr h.1
    rw [ArticleNames.malformed_key] at name
    cases name

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleIdentity
