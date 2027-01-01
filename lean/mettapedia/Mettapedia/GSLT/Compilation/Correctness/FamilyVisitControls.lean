module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyHistories
meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites
meta import Mettapedia.GSLT.Compilation.Correctness.FamilyVisits

/-!
# Two readings of one source rule in a single proof

The same bag notation is available at two declared result sorts.
A parent requests both operations in order. The children cite the
same source ordinal and use their respective resolved constructors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Controls

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar (Entry)
open ResolvedCollections (Visit)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType UsesBareCollection)
open TypedOccurrences (Formation Sites Assigned)
open TypedFirings (visits)

def item := TypeExpr.base "Item"
def atom (s : String) := Pattern.apply s []
def bag := Pattern.collection .hashBag [atom "Seed"] none
def group (s : String) := Pattern.apply s [bag]

def carrier (label sort : String) : GrammarRule where
  label := label
  category := sort
  params := [.simple "xs" (.collection .hashBag item)]
  syntaxPattern := []

def constant (label : String) : GrammarRule where
  label := label
  category := "Item"
  params := []
  syntaxPattern := []

def select : RewriteRule :=
  ⟨"Select",[],[],bag,atom "Chosen",none⟩

def both : RewriteRule :=
  ⟨"UseBoth",[],[.congruence (group "Group") (atom "Chosen"),
    .congruence (group "More") (atom "Chosen")],atom "Both",atom "Chosen",none⟩

def document : Document :=
  let blocks : List Block :=
    [.types [.plain "Item",.plain "G",.plain "M"],
     .terms [constant "Seed", constant "Chosen", constant "Both", carrier "Group" "G",
       carrier "More" "M"] ["Group","More"],
     .rewrites [select,both]]
  Document.mk ⟨[],"TwoReadings",[⟨"Choices",[],.extend none blocks⟩],some (["Choices"],[])⟩ []

def read : Except String Family := do
  let some e := Entry.choose ⟨[],document⟩ .nominal | throw "no entry"
  Family.read e []

def ask : ContextualReduction.Judgment := ⟨.empty,[],item,item⟩

def proof : Witness :=
  let child := Witness.premiseStep (.rule 0 [] []) (atom "Chosen") [] []
  .rule 1 [] [child,child]

inductive Slot where
  | parent
  | first
  | second

def wrapped (r : GrammarRule) := {r with collectionRepresentation := .wrapped}

def operation (c : String) : RewriteRule :=
  {select with left := group c}

def declaration : Slot → RewriteRule
  | .parent => both
  | .first => operation "Group"
  | .second => operation "More"

def formationAt : Slot → Formation
  | .parent => ⟨item,item,[],[.call [] (.base "G") item,.call [] (.base "M") item]⟩
  | .first => ⟨.base "G",item,[],[]⟩
  | .second => ⟨.base "M",item,[],[]⟩

def ordinal : Slot → Nat
  | .parent => 1
  | _ => 0

def program (l : LanguageDef.Source) (room : 1 < l.rewrites.length) : Sites l where
  Site := Slot
  index i := ⟨ordinal i,by cases i <;> simp only [ordinal] <;> omega⟩
  formation := formationAt
  rule := declaration

def signature :=
  [constant "Seed", constant "Chosen", constant "Both", carrier "Group" "G", carrier "More" "M"].map wrapped

variable {l : LanguageDef.Source} (room : 1 < l.rewrites.length)
    (available : ∀ op ∈ signature, op ∈ l.terms)

include available in
private theorem value (s : String) (decl : wrapped (constant s) ∈ signature) :
    HasType l .empty [] (atom s) item :=
  .constructor (available _ decl) (by simp [UsesBareCollection,GrammarRule.bareParams,wrapped]) .nil

include available in
private theorem operand (c τ : String) (decl : wrapped (carrier c τ) ∈ signature) :
    HasType l .empty [] (group c) (.base τ) := by
  refine .constructor (available _ decl) (by simp [UsesBareCollection,GrammarRule.bareParams,wrapped])
    (.cons ?_ (expected := .collection .hashBag item) rfl
      (.collection (.cons (value available "Seed" (by decide)) (.nil _ _))) .nil)
  simp [LanguageDef.WellSorted.MatchesParameterRepresentation]

private theorem empty : Assigned l .empty [] [] [] := by
  intro x Γ t h
  cases h

include available in
theorem two_calls (env : Engine.RelationEnv) :
    ∃ tr : TypedOccurrences.Trace env l (program l room) .empty [] item item (atom "Both") proof (atom "Chosen"),
      visits tr = [Slot.parent,Slot.first,Slot.second] := by
  have out := value available "Chosen" (by decide)
  have x := operand available "Group" "G" (by decide)
  have y := operand available "More" "M" (by decide)
  let d := Witness.premiseStep (.rule 0 [] []) (atom "Chosen") [] []
  refine ⟨.rule (env := env) (sites := program l room) Slot.parent (initial := [])
    (final := []) (proofs := [d,d]) (value available "Both" (by decide))
    ?_ empty (.cons [] ?_ empty (.cons [] ?_ empty (.nil .nil))) ?_ out,?_⟩
  · exact List.mem_cons_self
  · refine .call (s := group "Group") (t := atom "Chosen") (request := group "Group")
      rfl (.ordinary _ _ _ _ _ List.suffix_rfl) rfl rfl
      (.rule (sites := program l room) Slot.first (initial := []) (final := []) (proofs := [])
        x ?_ empty (.nil .nil) ?_ out) ?_ rfl
    · exact List.mem_cons_self
    · rfl
    · exact List.mem_cons_self
  · refine .call (s := group "More") (t := atom "Chosen") (request := group "More")
      rfl (.ordinary _ _ _ _ _ List.suffix_rfl) rfl rfl
      (.rule (sites := program l room) Slot.second (initial := []) (final := []) (proofs := [])
        y ?_ empty (.nil .nil) ?_ out) ?_ rfl
    · exact List.mem_cons_self
    · rfl
    · exact List.mem_cons_self
  · rfl
  · rfl

def syntaxTable := LanguageDef.Source.ofRows "Choices" [.plain "Item",.plain "G",.plain "M"]
  signature [] [select,both]

/-- The ordinary checker runs the two distinct instructions. Projecting
both child indices to zero recovers the original witness. -/
theorem schematic :
    let chosen := [Slot.parent,Slot.first,Slot.second]
    let rows := {syntaxTable with rewrites := chosen.map declaration}
    ∃ v, ReferenceStep.checkStep .empty rows (atom "Both") v = some (atom "Chosen") ∧
      v.mapRules (TypedFirings.origin (program syntaxTable (by decide)) chosen) = proof ∧
      (AuthoredStages.RuleObservations.positions v).mapM (fun i => chosen[i]?) = some chosen := by
  have tr := two_calls (l := syntaxTable) (by decide) (fun _ h => h) .empty
  exact (TypedFirings.exact_trace.mpr tr).replays

#print axioms schematic

def expected (i : Slot) : Instruction := ⟨ordinal i,formationAt i,declaration i⟩

abbrev script := [expected .parent,expected .first,expected .second]

def inspect : Except String Bool := do
  let a ← read
  let [⟨_,_,offers⟩] := a.search .empty ask (atom "Both") 2 | throw "no single answer"
  let some [r,x,y] := offers.mapM (ResolvedCollections.accept a.source.literals a.reading)
    | throw "no three visits"
  let heads (v : a.Use) := v.offer.annotations.collections.map fun selected =>
    selected.map fun i => (a.source.literals.terms.get i).label
  let replay (vs : List a.Use) :=
    (a.replay .empty ask (atom "Both") proof (atom "Chosen") (vs.map Visit.offer)).run 2
  return decide (a.signature.terms = signature) && decide (a.word [r,x,y] = script) &&
    heads x == [some "Group"] && heads y == [some "More"] &&
    replay [r,x,y] && !replay [r,y,x] && !replay [r,x,x] && !replay [r,y,y] && !replay [r,x]

#guard inspect.toOption == some true

variable {a : Family} {r x y : a.Use}

private theorem compatible (h : 1 < a.signature.rewrites.length) (i : Slot) (u : a.Use)
    (eq : a.instruction u = expected i) : (program a.signature h).agrees a.sites i u := by
  have header := Instruction.mk.inj eq
  exact ⟨Fin.ext header.1.symm,header.2.1.symm,header.2.2.symm⟩

theorem executes (env : Engine.RelationEnv) (declared : ∀ op ∈ signature, op ∈ a.signature.terms)
    (roles : a.word [r,x,y] = script) :
    a.Issued env ask (atom "Both") proof (atom "Chosen") [r,x,y] := by
  obtain ⟨parent,rest⟩ := List.cons.inj roles
  obtain ⟨first,last⟩ := List.cons.inj rest
  have second := (List.cons.inj last).1
  have firstAt : r.offer.position.val = 1 := congrArg Instruction.ordinal parent
  have h : 1 < a.signature.rewrites.length := firstAt ▸ r.offer.position.isLt
  have checked := TypedFirings.exact_trace.mpr (two_calls h declared env)
  exact (a.firing_iff ..).mpr (checked.reindex (.cons (compatible h .parent r parent)
    (.cons (compatible h .first x first) (.cons (compatible h .second y second) .nil))))

open TypedFirings (childVisits portVisits)

private theorem starts {S : Sites l} {env free Γ Ω f bs p Δ s t w out}
    (d : TypedOccurrences.Port env l S free Γ Ω f bs p (.call Δ s t) w out) :
    ∃ i tail, childVisits d = i :: tail ∧ (S.formation i).input = s := by
  cases d with
  | call _ _ _ _ child _ _ =>
    cases child with
    | rule i _ _ _ _ _ _ => exact ⟨i,_,rfl,rfl⟩

private theorem required {S : Sites l} {env free Γ f ctx bs ps ds ws out}
    (cs : TypedOccurrences.Ports env l S free Γ f ctx bs ps ds ws out)
    (demands : ds = (formationAt .parent).premises) {u v : S.Site}
    (order : portVisits cs = [u,v]) :
    (S.formation u).input = .base "G" ∧ (S.formation v).input = .base "M" := by
  subst ds
  cases cs with
  | cons _ left _ rest =>
    cases rest with
    | cons _ right _ tail =>
      cases tail
      obtain ⟨i,xs,xword,xt⟩ := starts left
      obtain ⟨j,ys,yword,yt⟩ := starts right
      change childVisits left ++ (childVisits right ++ []) = [u,v] at order
      rw [xword,yword,List.append_nil,List.cons_append] at order
      obtain ⟨rfl,parts⟩ := List.cons.inj order
      have len := congrArg List.length parts
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      have short : xs = [] := List.length_eq_zero_iff.mp (by omega)
      rw [short,List.nil_append] at parts
      obtain ⟨rfl,_⟩ := List.cons.inj parts
      exact ⟨xt,yt⟩

private theorem inputs {env free Γ u v s w t} (root : a.instruction r = expected .parent)
    (tr : TypedOccurrences.Trace env a.signature a.sites free Γ u v s w t)
    (h : visits tr = [r,x,y]) :
    (a.instruction x).sorts.input = .base "G" ∧ (a.instruction y).sorts.input = .base "M" := by
  cases tr with
  | rule i _ _ _ cs _ _ =>
    change i :: portVisits cs = [r,x,y] at h
    obtain ⟨eq,order⟩ := List.cons.inj h
    have demands : (a.sites.formation i).premises = (formationAt .parent).premises :=
      congrArg (fun q : Instruction => q.sorts.premises) ((congrArg a.instruction eq).trans root)
    exact required cs demands order

theorem refuses (env : Engine.RelationEnv) (roles : a.word [r,x,y] = script) :
    let runs := a.Issued env ask (atom "Both") proof (atom "Chosen")
    ¬ runs [r,y,x] ∧ ¬ runs [r,x,x] ∧ ¬ runs [r,y,y] ∧ ¬ runs [r,x] := by
  obtain ⟨parent,rest⟩ := List.cons.inj roles
  obtain ⟨first,last⟩ := List.cons.inj rest
  have left : (a.instruction x).sorts.input = .base "G" :=
    congrArg (fun q : Instruction => q.sorts.input) first
  have right : (a.instruction y).sorts.input = .base "M" :=
    congrArg (fun q : Instruction => q.sorts.input) (List.cons.inj last).1
  have different : TypeExpr.base "M" ≠ .base "G" := by decide
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨tr,w⟩ := (a.issued_iff ..).mp h
    exact different (right.symm.trans (inputs parent tr w).1)
  · obtain ⟨tr,w⟩ := (a.issued_iff ..).mp h
    exact different ((inputs parent tr w).2.symm.trans left)
  · obtain ⟨tr,w⟩ := (a.issued_iff ..).mp h
    exact different (right.symm.trans (inputs parent tr w).1)
  · have no : 2 = 3 := congrArg List.length (a.published _ _ _ _ _ _ h).1
    contradiction

#print axioms executes
#print axioms refuses

abbrev borrowed := [expected .parent,expected .first,expected .first]

variable {A B : Stage}

/-- Keeping only ordinals confuses the two scripts already at the
source. The resolved observation confuses them exactly when both the
result sorts and the actual constructor heads merge. -/
theorem collapse_iff (f : A ⟶ B) :
    (instructions.map f) script = (instructions.map f) borrowed ↔
      f.syntaxMap.symbols.sort "M" = f.syntaxMap.symbols.sort "G" ∧
      f.syntaxMap.symbols.constructor "More" = f.syntaxMap.symbols.constructor "Group" := by
  change script.map (image f.syntaxMap) = borrowed.map (image f.syntaxMap) ↔ _
  simp only [script,borrowed,List.map_cons,List.map_nil,List.cons.injEq,true_and,and_true]
  constructor
  · intro eq
    exact ⟨TypeExpr.base.inj (congrArg (fun q : Instruction => q.sorts.input) eq),
      (Pattern.apply.inj (congrArg (fun q : Instruction => q.body.left) eq)).1⟩
  · rintro ⟨sort,op⟩
    simp only [image,expected,ordinal,formationAt,FormationImages.formation,LanguageDef.mapTypeExpr,
      declaration,operation,LanguageDef.mapRewriteRule,group,LanguageDef.mapPattern,sort,op]

/-- Both calls can be discovered again in the receiving program, with
the transported proof and its own ordered list of offers. -/
theorem received (f : A ⟶ B) {r x y : A.family.Use}
    (declared : ∀ op ∈ signature, op ∈ A.family.signature.terms)
    (roles : A.family.word [r,x,y] = script) :
    let uses := f.select [r,x,y]
    let data := uses.map Visit.offer
    let j := question f.syntaxMap.symbols ask
    let input := f.syntaxMap.term (atom "Both")
    let output := f.syntaxMap.term (atom "Chosen")
    let proof' := f.syntaxMap.rules.carry proof
    B.family.word uses = script.map (image f.syntaxMap) ∧
      ∃ k, ∀ n ≥ k, (proof',output,data) ∈ B.family.search B.provider j input n ∧
        (B.family.replay B.provider j input proof' output data).run n := by
  let e := atRoot (A := A) ask (atom "Both") proof (atom "Chosen") [r,x,y]
    (executes A.provider declared roles)
  have ok := active ((events .program).map f e)
  exact ⟨(mapped f e).trans (congrArg (List.map (image f.syntaxMap)) roles),
    (B.family.cofinal ..).mp ((B.family.issued_iff ..).mp ok)⟩

open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents canonical ι_descend)
open _root_.CategoryTheory.Limits

noncomputable section

variable {X Y : IndDiagram Stage} {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
  {leg : X.F.obj i ⟶ Y.F.obj j}

theorem later_iff (rep : Represents f i j leg) (e : Checked (X.F.obj i)) (data : atEvent e = script) :
    observe (resolved .program) Y ((span .program).carry f ((span .program).atStage X i e)) =
      carry instructions f (colimit.ι (X.F ⋙ instructions) i borrowed) ↔
    ∃ k, ∃ u : j ⟶ k,
      let s := (leg ≫ Y.F.map u).syntaxMap.symbols
      s.sort "M" = s.sort "G" ∧ s.constructor "More" = s.constructor "Group" := by
  have along (xs : List Instruction) :
      carry instructions f (colimit.ι (X.F ⋙ instructions) i xs) =
        colimit.ι (Y.F ⋙ instructions) j (instructions.map leg xs) :=
    ConcreteCategory.congr_hom (ι_descend instructions (canonical _ X) (canonical _ Y) rep) xs
  erw [natural,observe_at]
  change carry instructions f (colimit.ι (X.F ⋙ instructions) i (atEvent e)) = _ ↔ _
  erw [data,along,along,Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit (Y.F ⋙ instructions))]
  refine exists_congr fun k => exists_congr fun u => ?_
  have test := collapse_iff (leg ≫ Y.F.map u)
  rw [instructions.map_comp] at test
  exact test

#print axioms collapse_iff
#print axioms received
#print axioms later_iff

end

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Controls
