module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FamilyEquality
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveAdmission
public import Mettapedia.GSLT.Compilation.Correctness.Families.IndexedReadings

/-!
# Recognizing the generator of a growing table

A generator is recognized by its expansion. Its names, the places where
its parts are defined and the other definitions of the family do not
matter. The first stage fixes the grammar, the source and the initial
theory for every index.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable
open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open FamilySyntax (Value)
open LbnfDecode (Decode)

/-! ### The expansion of the generator -/

section Source

variable (ν : Names)

/-- The numeral of the row that is appended. -/
def numeralAt : Value := .node "iter" [.ref (mark 1),.term ν.zero [],
  .abs (mark 3) (.abs (mark 4) (.term ν.succ [.ref (mark 4)]))]

/-- The table at an index has one row for each smaller number. -/
def tableAt (index : Value) : Value :=
  .node "iter" [index,.node "relation-table" [.text ν.relation,.node "sorts" [.text ν.sort]],
    .abs (mark 1) (.abs (mark 2) (.node "append" [.ref (mark 2),.node "tuple" [numeralAt ν]]))]

def stageAt (index : Value) : Value :=
  .node "index" [index,.node "stage" [.text ν.theory,.node "relations" [tableAt ν index]]]

/-- At every index there is one arrow, to the next stage. -/
def source : Value :=
  .each (mark 0) (.node "arrow" [stageAt ν (.ref (mark 0)),
    .node "to" [stageAt ν (.node "next" [.ref (mark 0)]),
      .node "interpret" [.node "sorts" [],.node "operators" [],.node "judgments" []]]])

variable (file : String) (rank : Nat) (env : Scope)

theorem named {x : String} {a : Atom} (found : env.lookup x = some a) :
    evaluate file rank env (.ref x) = .ok a := by
  rw [evaluate,Values.read_list,found]

theorem numeral_read (k : Nat) (known : env.lookup (mark 1) = some (number k)) :
    evaluate file rank env (numeralAt ν) = .ok (numeral ν k) := by
  let step := fun (i : Nat) (x : Atom) => evaluate file rank
    ((mark 4,x) :: (mark 3,number i) :: env) (.term ν.succ [.ref (mark 4)])
  have ok : ∀ i, step i (numeral ν i) = .ok (numeral ν (i+1)) := by
    intro i
    have x := named file rank ((mark 4,numeral ν i) :: (mark 3,number i) :: env)
      (x := mark 4) (a := numeral ν i) (by simp)
    unfold step
    rw [evaluate,List.mapM_cons,x]
    rfl
  have output := iterate_eq step (numeral ν 0) (numeral ν) rfl ok k
  have zero : evaluate file rank env (.term ν.zero []) = .ok (numeral ν 0) := by
    rw [evaluate]
    rfl
  unfold numeralAt
  rw [evaluate,named file rank env known,zero]
  simp only [natural_number,bind,Except.bind]
  exact output

theorem row_read (n : Nat) :
    evaluate file rank ((mark 2,table ν n) :: (mark 1,number n) :: env)
      (.node "append" [.ref (mark 2),.node "tuple" [numeralAt ν]]) = .ok (table ν (n+1)) := by
  let scope := (mark 2,table ν n) :: (mark 1,number n) :: env
  have term := numeral_read ν file rank scope n (by simp [scope])
  have component : evaluate file rank scope (.node "tuple" [numeralAt ν]) = .ok (row ν n) := by
    rw [evaluate] <;> simp
    rw [term]
    rfl
  have previous := named file rank scope (x := mark 2) (a := table ν n) (by simp [scope])
  change evaluate file rank scope _ = _
  rw [evaluate] <;> simp
  rw [previous,component]
  exact append ν n

theorem table_read {k : Value} {n : Nat} (index : evaluate file rank env k = .ok (number n)) :
    evaluate file rank env (tableAt ν k) = .ok (table ν n) := by
  let step := fun (i : Nat) (acc : Atom) =>
    evaluate file rank ((mark 2,acc) :: (mark 1,number i) :: env)
      (.node "append" [.ref (mark 2),.node "tuple" [numeralAt ν]])
  have empty : evaluate file rank env (.node "relation-table"
      [.text ν.relation,.node "sorts" [.text ν.sort]]) = .ok (table ν 0) := by
    simp [evaluate,build,constructors,bind,pure,Except.bind,Except.pure,table,rows]
  unfold tableAt
  rw [evaluate,index,empty]
  simp only [natural_number,bind,Except.bind]
  exact iterate_eq step (table ν 0) (table ν) rfl (row_read ν file rank env) n

theorem stage_read {k : Value} {n : Nat} (index : evaluate file rank env k = .ok (number n)) :
    evaluate file rank env (stageAt ν k) = .ok (point ν file n) := by
  have facts : evaluate file rank env (.node "relations" [tableAt ν k]) =
      .ok (.expression [.symbol "relations",table ν n]) := by
    rw [evaluate] <;> simp
    rw [table_read ν file rank env index]
    rfl
  have version : evaluate file rank env (.node "stage" [.text ν.theory,.node "relations" [tableAt ν k]]) =
      .ok (.expression [.symbol "stage",text file,text ν.theory,
        .expression [.symbol "relations",table ν n]]) := by
    rw [evaluate] <;> simp
    rw [evaluate,facts]
    rfl
  unfold stageAt
  rw [evaluate] <;> simp
  rw [index,version]
  rfl

/-- The generator reads as one arrow at each index. -/
theorem source_read : evaluate file rank ([] : Scope) (source ν) =
    .ok (.expression [.symbol "offered",number rank,arrowRow ν file rank]) := by
  let scope : Scope := [(mark 0,number rank)]
  have here := named file rank scope (x := mark 0) (a := number rank) (by simp [scope])
  have succ : evaluate file rank scope (.node "next" [.ref (mark 0)]) = .ok (number (rank+1)) := by
    rw [evaluate] <;> simp
    rw [here]
    change build file "next" [number rank] = _
    simp only [build,natural_number,bind,Except.bind,pure,Except.pure]
  have names : evaluate file rank scope
      (.node "interpret" [.node "sorts" [],.node "operators" [],.node "judgments" []]) =
        .ok (label rank) := by
    simp [evaluate,build,constructors,bind,pure,Except.bind,Except.pure,label]
  have target : evaluate file rank scope (.node "to" [stageAt ν (.node "next" [.ref (mark 0)]),
      .node "interpret" [.node "sorts" [],.node "operators" [],.node "judgments" []]]) =
      .ok (.expression [.symbol "to",point ν file (rank+1),label rank]) := by
    rw [evaluate] <;> simp
    rw [stage_read ν file rank scope succ,names]
    rfl
  unfold source
  rw [evaluate]
  simp only [Values.checking_list]
  change (do
    let sample ← evaluate file rank scope (.node "arrow" [stageAt ν (.ref (mark 0)),
      .node "to" [stageAt ν (.node "next" [.ref (mark 0)]),
        .node "interpret" [.node "sorts" [],.node "operators" [],.node "judgments" []]]])
    pure (Atom.expression [.symbol "offered",number rank,sample])) = _
  rw [evaluate] <;> simp
  rw [stage_read ν file rank scope here,target]
  rfl

end Source

/-! ### The names in a generator -/

/-- The names at the places where a growing table has them. -/
def namesOf : Value → Option Names
  | .each _ (.node _ [.node _ [_,.node _ [.text theory,.node _ [.node _ [_,
      .node _ [.text relation,.node _ [.text sort]],
      .abs _ (.abs _ (.node _ [_,.node _ [.node _ [_,.term zero [],
        .abs _ (.abs _ (.term succ _))]]]))]]]],_]) => some ⟨theory,relation,sort,zero,succ⟩
  | _ => none

theorem namesOf_source (ν : Names) : namesOf (source ν) = some ν := rfl

/-- The definitions before the generator must keep their values from one
index to the next, so that each of them has a value at every index. -/
def recognize (c : Closure) : Option Names :=
  c.expansion.bind fun w => (namesOf w).bind fun ν =>
    if w = source ν ∧ settled c.before then some ν else none

theorem recognize_iff {c : Closure} {ν : Names} :
    recognize c = some ν ↔ c.expansion = some (source ν) ∧ settled c.before := by
  constructor
  · intro found
    obtain ⟨w,expanded,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨μ,_,found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · rename_i ok
      cases found
      exact ⟨expanded.trans (congrArg some ok.1),ok.2⟩
    · contradiction
  · rintro ⟨expanded,rest⟩
    simp [recognize,expanded,namesOf_source,rest]

/-- What a recognized generator lists at each index. -/
theorem recognize_read {c : Closure} {ν : Names} (found : recognize c = some ν) {file : String}
    {defined : Scope} (ok : scope file 0 c.before = .ok defined) (i : Nat) :
    c.read file i = .ok (.expression [.symbol "offered",number i,arrowRow ν file i]) := by
  obtain ⟨expanded,rest⟩ := recognize_iff.mp found
  rw [Closure.read_expansion expanded ((scope_settled c.before rest).trans ok),source_read]

/-! ### The stages of a recognized generator -/

variable {ν : Names} {r : ModuleGrammar.Reader} {lookup : String → Option Document} {file : String}

structure Chain (ν : Names) (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file : String) where
  start : First ν r lookup file
  vocabulary : Vocabulary ν start.submission.program.root

def chain (ν : Names) (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file : String) : Decode (Chain ν r lookup file) := do
  let a ← installSite r lookup (entry ν file 0).site
  let some v := inspect ν a.submission.program.root | throw "expected a sort with numerals"
  return ⟨a,v⟩

namespace Chain

variable (c : Chain ν r lookup file)

def stages := c.start.actions c.vocabulary

theorem installed (n : Nat) :
    (c.stages.input ((Successors.graph label).point n)).source =
      ⟨r,c.start.document.input,c.start.document.selection (entry ν file n).site⟩ :=
  c.start.same_source c.vocabulary n

/-- Each discovered batch has one receiving index. The vocabulary and
grammar input at that index are precisely those written by the generator. -/
theorem compile
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    (sites : List (Successors.graph label).Index) (ne : sites ≠ []) (links : List Nat)
    (inside : (Successors.index label).Inside sites.toFinset links)
    {V : Type} {m : Nat} (src : V → sites.toFinset)
    (claim : V → c.start.submission.Claim) (hs : Fin m → List V) (goals : Fin m → V) :
    let P := Successors.index label
    let F := c.stages.diagram (Successors.graph label).free
    let D := (P.diagram (Successors.graph label).free (Successors.supported label) F
      (c.stages.respects (Successors.graph label).free)).F ⋙ systems
    let atLimit := fun i => InferenceTheory.inject D (P.project.obj (src i).val) (claim i)
    let holds := ∀ i, (InferenceTheory.ambient D).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))
    ((∃ n answer, issue P F sites ne links src claim hs goals n = some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
      (c.stages.input k).Witnessed ∧
      (c.stages.input k).source =
        ⟨r,c.start.document.input,c.start.document.selection (entry ν file ((Successors.graph label).name k)).site⟩ ∧
      Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites src claim hs goals k legs)) := by
  obtain ⟨first,last⟩ := correspondence ν c.start.submission (c.start.offer c.vocabulary)
    (c.start.accepted c.vocabulary) X a prior sites ne links inside src claim hs goals
  refine ⟨first,last.trans ⟨?_,?_⟩⟩
  · rintro ⟨k,word,legs,ok,w,run⟩
    exact ⟨k,word,legs,ok,w,c.installed ((Successors.graph label).name k),run⟩
  · rintro ⟨k,word,legs,ok,w,_,run⟩
    exact ⟨k,word,legs,ok,w,run⟩

#print axioms source_read
#print axioms recognize_read
#print axioms compile

#print axioms installed

end Chain
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable
