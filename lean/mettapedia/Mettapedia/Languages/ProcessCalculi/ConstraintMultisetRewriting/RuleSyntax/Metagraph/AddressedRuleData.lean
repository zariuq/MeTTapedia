module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePatternData
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # Exact atom representation of an addressed Transform clause
All ten fields are explicit children of the rule atom, including the
declared frame. Literal terms remain the existing trees. The symbol codec
and evaluation policy belong to the hosting language, not to the stored
rule. Ordinary atoms that fail to decode do not become executable rules. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleData
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains
open Mettapedia.Computability.RegularLanguages (Regex)

def input : Codec Input := (either natural natural).via
  ⟨fun | .taken i => .inl i | .read i => .inr i,
   fun | .inl i => .taken i | .inr i => .read i,by rintro (_|_) <;> rfl,by rintro (_|_) <;> rfl⟩

def placement : Codec Placement := (either unit natural).via
  ⟨fun | .fresh => .inl () | .atTake i => .inr i,
   fun | .inl _ => .fresh | .inr i => .atTake i,by rintro (_|_) <;> rfl,by rintro (⟨⟩|_) <;> rfl⟩

def quantifier : Codec Quantifier := (either unit unit).via
  ⟨fun | .any => .inl () | .none => .inr (),
   fun | .inl _ => .any | .inr _ => .none,by rintro (_|_) <;> rfl,by rintro (⟨⟩|⟨⟩) <;> rfl⟩

def check : Codec (Check Tree) :=
  (either (pair raw raw) (either (pair quantifier raw) (pair raw natural))).via
    ⟨fun | .equal l r => .inl (l,r) | .predicate q p => .inr (.inl (q,p)) | .count p n => .inr (.inr (p,n)),
     fun | .inl (l,r) => .equal l r | .inr (.inl (q,p)) => .predicate q p | .inr (.inr (p,n)) => .count p n,
     by rintro (_|_|_) <;> rfl,by rintro (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩) <;> rfl⟩

def capture : Codec Capture := (record [] (field input (field group (field raw done_)))).via
  ⟨fun c => (c.input,c.group,c.formal,()),fun (i,g,f,_) => ⟨i,g,f⟩,by rintro ⟨_,_,_⟩; rfl,
    by rintro ⟨_,_,_,⟨⟩⟩; rfl⟩

def tag : List Bool := "Transform/Clause/1".toList.flatMap fun c => (List.range 8).map (fun i => c.toNat.testBit i)

abbrev Layout (Obj : Type) := Obj × List Tree × List Tree × EquationStore Tree ×
  List (Check Tree) × List Tree × List Tree × List Placement × List (Input × Regex RegularParts.Letter) × List Capture × Unit

def layout : Clause Obj ≃ Layout Obj where
  toFun c := (c.core.locals,c.core.body.take,c.core.body.read,c.core.body.tell,c.core.body.checks,
    c.core.body.produce,c.core.collect,c.outputs,c.routes,c.captures,())
  invFun | (a,t,r,k,q,p,v,out,routes,cs,_) => ⟨⟨a,⟨t,r,k,q,p⟩,v⟩,out,routes,cs⟩
  left_inv := by rintro ⟨⟨_,⟨_,_,_,_,_⟩,_⟩,_,_,_⟩; rfl
  right_inv := by rintro ⟨_,_,_,_,_,_,_,_,_,_,⟨⟩⟩; rfl

def clause (frames : Codec Obj) : Codec (Clause Obj) :=
  let seq := vector raw
  let fields := field frames <| field seq <| field seq <| field (vector (pair raw raw)) <|
    field (vector check) <| field seq <| field seq <| field (vector placement) <|
    field (vector (pair input (regex letter))) <| field (vector capture) done_
  (record tag fields).via layout

theorem clause_exact (frames : Codec Obj) (p : Tree) (c : Clause Obj) :
    (clause frames).read p = some c ↔ p = (clause frames).write c := (clause frames).exact ..

/-- The selected output template is an ordinary editable field. The
other nine fields, in particular the guards and the placements, survive. -/
theorem edit_production (frames : Codec Obj) (c : Clause Obj) (out : List Tree) :
    replace? ((clause frames).write c) [5] ((vector raw).write out) =
      some ((clause frames).write {c with core := {c.core with body := {c.core.body with produce := out}}}) := rfl

theorem not_a_clause (frames : Codec Obj) (bs : List Bool) : (clause frames).read (.leaf bs) = none := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleData
