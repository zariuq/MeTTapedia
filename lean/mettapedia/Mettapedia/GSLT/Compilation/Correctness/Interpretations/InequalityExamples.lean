module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ProvedInequalities
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Equal and unequal values

One language has two constants with an equation between them, an operator
on bags that splices nested bags and has a unit, one without a law, an
operator on sets, one on lists, an operator with one argument and one that
takes a function. The constants are unequal in spite of the equation. A redex is
equal to its value and unequal to the other constant. The order in a bag
does not matter and the number of occurrences does. In a set neither
matters. The same holds below a binder. An operator that stands alone is
not a written term, so it is told apart from nothing. A function that is a
variable is told apart from the abstraction that applies it.

A variable for a whole collection is told apart from the collections with
listed members. Behind listed members it is an unknown rest, and an inequality
has to hold for every rest. `{A,...r}` and `{B,...r}` differ for every bag and
for every list `r`, and the inequality is provable. As sets they are equal for
`r = {A,B}`, and it is not provable. `{A,B,...r}` and `{B,A,...r}` are equal for
every bag `r`.

The last language has two judgments, each with one rule. The premise of the
first rule is the inequality of `{A,B,...r}` and `{B,A,...r}` for a fresh `r`,
so the judgment is not provable. The premise of the second one compares the
variable itself, and the judgment is provable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.InequalityExamples

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open ConstructorNames (collLit collCons collTy)
open Motion (Typed separated)
open Motion.Display (Related same same_related same_of_related hasValues complete written laws settled)
open Motion.Display (typedLaws Unknown.rests)

def constant (name : String) : GrammarRule :=
  { label := name, category := "Proc", params := [], syntaxPattern := [] }

def operator (name : String) (kind : CollType) (splices : Bool) : GrammarRule :=
  { label := name, category := "Proc",
    params := [.simple "ps" (.collection kind (.base "Proc"))], syntaxPattern := [],
    algebra? := if splices then some { flatten := true, unit := some "Zero" } else none }

def unary (name : String) : GrammarRule :=
  { label := name, category := "Proc", params := [.simple "p" (.base "Proc")], syntaxPattern := [] }

def binder (name : String) : GrammarRule :=
  { label := name, category := "Proc",
    params := [.abstraction "p" (.arrow (.base "Proc") (.base "Proc"))], syntaxPattern := [] }

def equation : MovementTelescopes.Site :=
  ⟨⟨[],0,"InequalityExamples",0,0,0⟩,
    .movement ⟨"Same",[],[],true,.apply "A" [],.apply "B" [],[]⟩,2⟩

def selection : MovementTelescopes.Selection where
  target := ["InequalityExamples"]
  parts := [.objects (.types [.plain "Proc"]),
    .objects (.terms [constant "A",constant "B",constant "Zero",operator "Par" .hashBag true,
      operator "Box" .hashBag false,operator "Any" .hashSet false,operator "Seq" .vec false,
      unary "Tag",binder "New"] [])]
  sites := [equation]
  distinct := by simp

set_option maxRecDepth 100000

theorem decoded :
    (assemble selection.parts (Motion.collections selection)).toOption.isSome := by
  kernel_reflexivity

variable {n : Nat}

def proc : Term n := .const `Proc
def a : Term n := .const `A
def b : Term n := .const `B
def zero : Term n := .const `Zero
def par (xs : List (Term n)) : Term n := .app (.const `Par) (collLit .hashBag proc xs)
def box (xs : List (Term n)) : Term n := .app (.const `Box) (collLit .hashBag proc xs)
def any (xs : List (Term n)) : Term n := .app (.const `Any) (collLit .hashSet proc xs)
/-- A function that ignores its argument, applied. -/
def redex : Term n := .app (.lam a) a

def theory : Motion.Theory where
  source := selection
  entry := (assemble selection.parts (Motion.collections selection)).toOption.get decoded
  judgments := []
  sites := [⟨0,.nil,Motion.together [],.equation proc a b⟩]
  advice := fun _ _ {_} _ _ => some proc
  objects := by kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by kernel_reflexivity

def program : Program := ⟨selection,theory,by kernel_reflexivity,[]⟩

/-- The inequality is a well-typed question. -/
abbrev Asked (t x y : Term 0) : Prop := Typed theory ⟨0,.nil,[],.apart t x y⟩

def Unequal (t x y : Term 0) : Prop :=
  ∃ typed : Asked t x y, program.closed ⟨_,typed⟩

theorem asked {t x y : Term 0}
    (found : (propose theory.entry 30 (Motion.Sequent.requirements
      (⟨0,.nil,[],.apart t x y⟩ : Motion.Query theory))).isSome) : Asked t x y :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

theorem unequal {t x y : Term 0} (typed : Asked t x y)
    (test : Motion.Display.differ theory x y = true) : Unequal t x y :=
  ⟨typed,Program.closed_of_separated test⟩

theorem not_unequal {t x y : Term 0} (shown : Related theory x y) : ¬ Unequal t x y :=
  fun ⟨_,proof⟩ => Program.inequality_sound proof shown

theorem shown {m : Nat} {x y : Term m} (fuel : Nat)
    (found : (Motion.Display.compare theory fuel x y).isSome) : Related theory x y :=
  ((Motion.Display.compare theory fuel x y).get found).down

/-- In this language the provable inequalities of written terms are exactly
those of typed terms that do not display one another. -/
theorem unequal_iff {t x y : Term 0} (hx : complete theory x) (hy : complete theory y) :
    Unequal t x y ↔ Asked t x y ∧ ¬ Related theory x y := by
  have meaning (typed : Asked t x y) := Program.inequality_iff (P := program)
    (by kernel_reflexivity) (by kernel_reflexivity) typed hx hy
  exact ⟨fun ⟨typed,proof⟩ => ⟨typed,(meaning typed).mp proof⟩,
    fun ⟨typed,other⟩ => ⟨typed,(meaning typed).mpr other⟩⟩

/-! ### Constants and computation -/

theorem equal_by_declaration :
    program.closed ⟨⟨0,.nil,[],.equation proc a b⟩,by
      obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp
        (show (propose theory.entry 30 (Motion.Sequent.requirements
          (⟨0,.nil,[],.equation proc a b⟩ : Motion.Query theory))).isSome by kernel_reflexivity)
      exact proposed _ _ _ proof⟩ :=
  Program.closed_by_instance ⟨⟨0,by decide⟩,0,.nil,[],Fin.elim0,rfl,rfl,by
    obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp
      (show (propose theory.entry 30 (Motion.applyAt (theory.atIndex ⟨0,by decide⟩) .nil []
        Fin.elim0).obligations.checks).isSome by kernel_reflexivity)
    exact proposed _ _ _ proof,fun _ mem => by cases mem⟩

theorem constants : Unequal proc a b :=
  unequal (asked (by kernel_reflexivity)) (by kernel_reflexivity)

theorem redex_and_value : Asked proc redex a ∧ ¬ Unequal proc redex a :=
  ⟨asked (by kernel_reflexivity),not_unequal (.computation (.rel _ _ (.betaPi a a)))⟩

/-- The written redex fails the test. The proof goes through its value. -/
theorem redex_and_other :
    separated (T := theory) ⟨0,.nil,[],.apart proc redex b⟩ = false ∧ Unequal proc redex b :=
  ⟨by kernel_reflexivity,asked (by kernel_reflexivity),
    (Program.inequality_test _).mpr ⟨proc,a,b,asked (by kernel_reflexivity),.same _,
      .symm (.computation (.rel _ _ (.betaPi a a))),.same _,by kernel_reflexivity⟩⟩

/-! ### Collections -/

theorem order_in_a_bag :
    Asked proc (par [a,b]) (par [b,a]) ∧ ¬ Unequal proc (par [a,b]) (par [b,a]) :=
  ⟨asked (by kernel_reflexivity),not_unequal (same_related (T := theory) (by kernel_reflexivity))⟩

theorem occurrences_in_a_bag : Unequal proc (box [a,a]) (box [a]) :=
  unequal (asked (by kernel_reflexivity)) (by kernel_reflexivity)

theorem occurrences_in_a_set :
    Asked proc (any [a,a]) (any [a]) ∧ ¬ Unequal proc (any [a,a]) (any [a]) :=
  ⟨asked (by kernel_reflexivity),not_unequal (same_related (T := theory) (by kernel_reflexivity))⟩

theorem nested_and_spliced :
    Asked proc (par [a,par [b]]) (par [a,b]) ∧ ¬ Unequal proc (par [a,par [b]]) (par [a,b]) :=
  ⟨asked (by kernel_reflexivity),not_unequal (shown 8 (by kernel_reflexivity))⟩

/-- The laws are applied before the values are compared. -/
theorem nested_and_other : Unequal proc (par [a,par [b]]) (par [a,a]) :=
  unequal (asked (by kernel_reflexivity)) (by kernel_reflexivity)

theorem nested_and_not_spliced : Unequal proc (box [a,box [b]]) (box [a,b]) :=
  unequal (asked (by kernel_reflexivity)) (by kernel_reflexivity)

theorem unit_as_a_member :
    Asked proc (par [a,zero]) (par [a]) ∧ ¬ Unequal proc (par [a,zero]) (par [a]) :=
  ⟨asked (by kernel_reflexivity),not_unequal (shown 8 (by kernel_reflexivity))⟩

/-- One member spliced by itself is that member, also twice as a bag. -/
theorem one_and_two : ¬ Unequal proc (par [a]) a ∧ Unequal proc (par [a,a]) a :=
  ⟨not_unequal (shown 8 (by kernel_reflexivity)),
    unequal (asked (by kernel_reflexivity)) (by kernel_reflexivity)⟩

/-! ### Below a binder -/

theorem order_below_a_binder :
    Asked (.pi proc proc) (.lam (par [.var 0,b])) (.lam (par [b,.var 0])) ∧
      ¬ Unequal (.pi proc proc) (.lam (par [.var 0,b])) (.lam (par [b,.var 0])) :=
  ⟨asked (by kernel_reflexivity),not_unequal (same_related (T := theory) (by kernel_reflexivity))⟩

theorem occurrences_below_a_binder :
    Unequal (.pi proc proc) (.lam (box [.var 0,.var 0])) (.lam (box [.var 0])) :=
  unequal (asked (by kernel_reflexivity)) (by kernel_reflexivity)

theorem redex_below_a_binder :
    Asked (.pi proc proc) (.lam redex) (.lam a) ∧ ¬ Unequal (.pi proc proc) (.lam redex) (.lam a) :=
  ⟨asked (by kernel_reflexivity),
    not_unequal (.lam (.computation (.rel _ _ (.betaPi a a))))⟩

/-! ### An operator without its argument -/

/-- The operator alone, and the function that applies it. -/
def tag : Term n := .const `Tag
def tagging : Term n := .lam (.app (.const `Tag) (.var 0))
def new (f : Term n) : Term n := .app (.const `New) f

/-- No inequality of a settled term is provable if the term cannot be written. -/
theorem incomplete {P : Program} (types : typedLaws P.root) {Γ : Context n}
    {hs : List (Call P.root.judgments n)} {t x y : Term n} (still : settled (laws P.root) x)
    (part : written P.root x = false) (typed : Typed P.root ⟨n,Γ,hs,.apart t x y⟩) :
    ¬ P.closed ⟨_,typed⟩ := fun proof =>
  Bool.false_ne_true (part.symm.trans ((Program.inequality_written types proof).1 still))

theorem alone_is_not_written {t x y : Term 0} (still : settled (laws theory) x)
    (alone : written theory x = false) : ¬ Unequal t x y := fun ⟨typed,proof⟩ =>
  incomplete (P := program) (by kernel_reflexivity) still alone typed proof

/-- The two functions do not display one another. The operator alone cannot
be written, and no inequality of it is provable. -/
theorem operator_alone :
    Asked (.pi proc proc) tag tagging ∧ ¬ Related theory (tag : Term 0) tagging ∧
      ¬ Unequal (.pi proc proc) tag tagging := by
  refine ⟨asked (by kernel_reflexivity),fun shown => ?_,
    alone_is_not_written (by kernel_reflexivity) (by kernel_reflexivity)⟩
  obtain ⟨read,coherent⟩ := hasValues.parts (T := theory) (by kernel_reflexivity)
  have alike := same_of_related read coherent (by kernel_reflexivity) (by kernel_reflexivity) shown
  have other : same (tag : Term 0) tagging = false := by kernel_reflexivity
  exact Bool.false_ne_true (other.symm.trans alike)

/-- The same for an operand. A map that sends `Tag x` to a term with two
operators would make these two terms equal. -/
theorem operator_as_an_operand :
    Asked proc (new tag) (new tagging) ∧ ¬ Unequal proc (new tag) (new tagging) :=
  ⟨asked (by kernel_reflexivity),
    alone_is_not_written (by kernel_reflexivity) (by kernel_reflexivity)⟩

/-- A variable for a function is a written term. It is told apart from the
abstraction that applies it, and not from itself. -/
theorem function_variable :
    ∃ typed : Typed theory ⟨1,.snoc .nil (.pi proc proc),[],
        .apart (.pi proc proc) (.var 0) (.lam (.app (.var 1) (.var 0)))⟩,
      program.closed ⟨_,typed⟩ := by
  obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp
    (show (propose theory.entry 30 (Motion.Sequent.requirements
      (⟨1,.snoc .nil (.pi proc proc),[],.apart (.pi proc proc) (.var 0)
        (.lam (.app (.var 1) (.var 0)))⟩ : Motion.Query theory))).isSome by kernel_reflexivity)
  have test : separated (T := theory) ⟨1,.snoc .nil (.pi proc proc),[],
      .apart (.pi proc proc) (.var 0) (.lam (.app (.var 1) (.var 0)))⟩ = true := by
    kernel_reflexivity
  exact ⟨proposed _ _ _ proof,Program.closed_of_separated test⟩

/-! ### A collection with an unknown rest -/

/-- A member in front of a rest. -/
def bag (x r : Term n) : Term n := collCons .hashBag proc x r
def set (x r : Term n) : Term n := collCons .hashSet proc x r
def sequence (x r : Term n) : Term n := collCons .vec proc x r
def gather (r : Term n) : Term n := .app (.const `Par) r

/-- The inequality is a well-typed question about an unknown collection of
this kind. -/
abbrev AskedFor (k : CollType) (t x y : Term 1) : Prop :=
  Typed theory ⟨1,.snoc .nil (collTy k proc),[],.apart t x y⟩

def UnequalFor (k : CollType) (t x y : Term 1) : Prop :=
  ∃ typed : AskedFor k t x y, program.closed ⟨_,typed⟩

theorem askedFor {k : CollType} {t x y : Term 1}
    (found : (propose theory.entry 40 (Motion.Sequent.requirements
      (⟨1,.snoc .nil (collTy k proc),[],.apart t x y⟩ : Motion.Query theory))).isSome) :
    AskedFor k t x y :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

theorem unequalFor {k : CollType} {t x y : Term 1} (typed : AskedFor k t x y)
    (test : Motion.Display.differ theory x y = true) : UnequalFor k t x y :=
  ⟨typed,Program.closed_of_separated test⟩

/-- This collection in the place of the rest. -/
abbrev filling (k : CollType) (xs : List (Term 1)) : Assignment 1 1 := fun _ => collLit k proc xs

/-- No inequality of settled terms is provable if the two terms are equal for
one listed collection in the place of the rest. -/
theorem equal_for {P : Program} (types : typedLaws P.root) {Γ Δ : Context 1}
    {hs ks : List (Call P.root.judgments 1)} {t x y : Term 1} (k : CollType) (xs : List (Term 1))
    (hx : settled (laws P.root) x) (hy : settled (laws P.root) y) (rest : Unknown.rests x y 0)
    (checked : Typed P.root ⟨1,Δ,ks,.apart t (subst (filling k xs) x) (subst (filling k xs) y)⟩)
    (equal : Related P.root (subst (filling k xs) x) (subst (filling k xs) y))
    (typed : Typed P.root ⟨1,Γ,hs,.apart t x y⟩) : ¬ P.closed ⟨_,typed⟩ := fun proof => by
  obtain ⟨left,right⟩ := Program.inequality_sides checked
  refine Program.inequality_instances types proof hx hy (fun i => .inr ⟨?_,_,_,_,rfl⟩) left right
    equal
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact rest

theorem not_unequalFor {k : CollType} {t x y : Term 1} (xs : List (Term 1))
    (hx : settled (laws theory) x) (hy : settled (laws theory) y) (rest : Unknown.rests x y 0)
    (checked : AskedFor k t (subst (filling k xs) x) (subst (filling k xs) y))
    (equal : Related theory (subst (filling k xs) x) (subst (filling k xs) y)) :
    ¬ UnequalFor k t x y := fun ⟨typed,proof⟩ =>
  equal_for (P := program) (by kernel_reflexivity) k xs hx hy rest checked equal typed proof

/-- The two bags are equal for every rest, and no inequality is provable. -/
theorem order_before_a_rest :
    AskedFor .hashBag (collTy .hashBag proc) (bag a (bag b (.var 0))) (bag b (bag a (.var 0))) ∧
      ¬ UnequalFor .hashBag (collTy .hashBag proc)
        (bag a (bag b (.var 0))) (bag b (bag a (.var 0))) ∧
      ∀ xs : List (Term 0), Related theory
        (inst0 (collLit .hashBag proc xs) (bag a (bag b (.var 0))))
        (inst0 (collLit .hashBag proc xs) (bag b (bag a (.var 0)))) :=
  ⟨askedFor (by kernel_reflexivity),not_unequalFor [] (by kernel_reflexivity)
      (by kernel_reflexivity) (by kernel_reflexivity) (askedFor (by kernel_reflexivity))
      (shown 8 (by kernel_reflexivity)),
    fun xs => .bag proc (.swap b a xs)⟩

theorem repetition_before_a_rest :
    AskedFor .hashSet (collTy .hashSet proc) (set a (set a (.var 0))) (set a (.var 0)) ∧
      ¬ UnequalFor .hashSet (collTy .hashSet proc) (set a (set a (.var 0))) (set a (.var 0)) ∧
      ∀ xs : List (Term 0), Related theory
        (inst0 (collLit .hashSet proc xs) (set a (set a (.var 0))))
        (inst0 (collLit .hashSet proc xs) (set a (.var 0))) :=
  ⟨askedFor (by kernel_reflexivity),not_unequalFor [] (by kernel_reflexivity)
      (by kernel_reflexivity) (by kernel_reflexivity) (askedFor (by kernel_reflexivity))
      (shown 8 (by kernel_reflexivity)),
    fun xs => .set (xs := a :: a :: xs) (ys := a :: xs) proc (by simp)⟩

theorem unit_before_a_rest :
    AskedFor .hashBag proc (gather (bag a (bag zero (.var 0)))) (gather (bag a (.var 0))) ∧
      ¬ UnequalFor .hashBag proc
        (gather (bag a (bag zero (.var 0)))) (gather (bag a (.var 0))) :=
  ⟨askedFor (by kernel_reflexivity),not_unequalFor [] (by kernel_reflexivity)
    (by kernel_reflexivity) (by kernel_reflexivity) (askedFor (by kernel_reflexivity))
    (shown 8 (by kernel_reflexivity))⟩

theorem nested_before_a_rest :
    AskedFor .hashBag proc (gather (bag (par [a,b]) (.var 0)))
        (gather (bag a (bag b (.var 0)))) ∧
      ¬ UnequalFor .hashBag proc (gather (bag (par [a,b]) (.var 0)))
        (gather (bag a (bag b (.var 0)))) :=
  ⟨askedFor (by kernel_reflexivity),not_unequalFor [] (by kernel_reflexivity)
    (by kernel_reflexivity) (by kernel_reflexivity) (askedFor (by kernel_reflexivity))
    (shown 8 (by kernel_reflexivity))⟩

/-- The rest can stand below a binder. -/
theorem rest_below_a_binder :
    AskedFor .hashBag proc (new (.lam (gather (bag a (bag b (.var 1))))))
        (new (.lam (gather (bag b (bag a (.var 1)))))) ∧
      ¬ UnequalFor .hashBag proc (new (.lam (gather (bag a (bag b (.var 1))))))
        (new (.lam (gather (bag b (bag a (.var 1)))))) :=
  ⟨askedFor (by kernel_reflexivity),not_unequalFor [] (by kernel_reflexivity)
    (by kernel_reflexivity) (by kernel_reflexivity) (askedFor (by kernel_reflexivity))
    (shown 8 (by kernel_reflexivity))⟩

/-- Equal rests of two bags cancel, and so do those of two lists. What remains
differs, so the two terms differ for every rest. -/
theorem rest_in_a_member :
    UnequalFor .hashBag proc (box [gather (bag a (.var 0))]) (box [gather (bag b (.var 0))]) ∧
      UnequalFor .vec (collTy .vec proc) (sequence a (.var 0)) (sequence b (.var 0)) :=
  ⟨unequalFor (askedFor (by kernel_reflexivity)) (by kernel_reflexivity),
    unequalFor (askedFor (by kernel_reflexivity)) (by kernel_reflexivity)⟩

/-- Sets do not cancel. The two sets are equal for the rest `{A,B}`, and no
inequality is provable. -/
theorem members_before_a_rest_of_a_set :
    AskedFor .hashSet (collTy .hashSet proc) (set a (.var 0)) (set b (.var 0)) ∧
      ¬ UnequalFor .hashSet (collTy .hashSet proc) (set a (.var 0)) (set b (.var 0)) :=
  ⟨askedFor (by kernel_reflexivity),not_unequalFor [a,b] (by kernel_reflexivity)
    (by kernel_reflexivity) (by kernel_reflexivity) (askedFor (by kernel_reflexivity))
    (shown 8 (by kernel_reflexivity))⟩

/-- No rest removes a member. If the other set lists all its members and this
one is not among them, the two sets differ for every rest. -/
theorem member_outside_a_listed_set :
    UnequalFor .hashSet (collTy .hashSet proc) (set a (.var 0)) (collLit .hashSet proc [b]) :=
  unequalFor (askedFor (by kernel_reflexivity)) (by kernel_reflexivity)

/-- A variable for the whole collection is a value like any other variable,
with and without the operator. -/
theorem whole_collection :
    UnequalFor .hashBag (collTy .hashBag proc) (.var 0) (collLit .hashBag proc [a]) ∧
      UnequalFor .hashBag proc (gather (.var 0)) a :=
  ⟨⟨askedFor (by kernel_reflexivity),Program.closed_of_separated (by kernel_reflexivity)⟩,
    ⟨askedFor (by kernel_reflexivity),Program.closed_of_separated (by kernel_reflexivity)⟩⟩

/-! ### An unknown rest in a premise -/

namespace Rests

open JudgmentTelescopes (Header)

def header (name : String) : Header := ⟨name,[],[],.ordinary,none,false⟩

/-- The judgment holds if the two terms differ for a fresh collection `r`. -/
def premise (place : Nat) (name : String) (x y : Pattern) : MovementTelescopes.Site :=
  ⟨⟨[],0,"Rests",0,0,place⟩,
    .inference ⟨name,[],[.fresh "r" (.collection .hashBag (.base "Proc"))
      [.proving .apart (.base "Proc") (.base "Proc") x y]],⟨name,[]⟩,none,[]⟩,2⟩

def before (first second : String) : Pattern :=
  .apply "Par" [.collection .hashBag [.apply first [],.apply second []] (some "r")]

/-- `Mixed` asks for `Par({A,B,...r}) /= Par({B,A,...r})`,
`Whole` for `Par(r) /= A`. -/
def site : Bool → MovementTelescopes.Site
  | false => premise 0 "Mixed" (before "A" "B") (before "B" "A")
  | true => premise 1 "Whole" (.apply "Par" [.fvar "r"]) (.apply "A" [])

def selection : MovementTelescopes.Selection where
  target := ["Rests"]
  parts := [.objects (.types [.plain "Proc"]),
    .objects (.terms [constant "A",constant "B",constant "Zero",operator "Par" .hashBag true] []),
    .judgments [header "Mixed",header "Whole"]]
  sites := [site false,site true]
  distinct := by decide

theorem decoded : (assemble selection.parts (Motion.collections selection)).toOption.isSome := by
  kernel_reflexivity

def entry : Entry := (assemble selection.parts (Motion.collections selection)).toOption.get decoded

def judgments : Signature := [⟨header "Mixed",0,.nil⟩,⟨header "Whole",0,.nil⟩]

def claim {n : Nat} : Bool → Call judgments n
  | false => ⟨⟨0,by decide⟩,(vector 0 []).get (by simp [vector])⟩
  | true => ⟨⟨1,by decide⟩,(vector 0 []).get (by simp [vector])⟩

theorem claim_only {n : Nat} {c : Call judgments n} (first : c.index.val = 0) :
    c = claim false := by
  obtain ⟨⟨i,below⟩,values⟩ := c
  cases first
  exact congrArg (Call.mk _) (funext fun i => i.elim0)

def compared : Bool → Term 1 × Term 1
  | false => (gather (bag a (bag b (.var 0))),gather (bag b (bag a (.var 0))))
  | true => (gather (.var 0),a)

def scheme (whole : Bool) : Motion.Scheme judgments :=
  ⟨0,.nil,Motion.together [Motion.fresh (collTy .hashBag proc)
      (Motion.together [Motion.Guard.ask (.apart proc (compared whole).1 (compared whole).2),
        Motion.together []]),
    Motion.together []],.judgment (claim whole)⟩

theorem read (whole : Bool) :
    Motion.lower entry judgments (fun _ _ => some proc) (site whole) = some (scheme whole) := by
  cases whole <;>
  · simp only [Motion.lower,Motion.openClause,Motion.clause,Motion.Clause.ofInference,site,premise,
      List.map_cons,List.map_nil,JudgmentFormation.premise,bind]
    rfl

def theory : Motion.Theory where
  source := selection
  entry := entry
  judgments := judgments
  sites := [scheme false,scheme true]
  advice := fun _ _ {_} _ _ => some proc
  objects := by kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by
    change List.mapM _ [site false,site true] = _
    simp [read]

def program : Program := ⟨selection,theory,by kernel_reflexivity,[]⟩

theorem checked {qs : List Check} (found : (propose theory.entry 40 qs).isSome) :
    Valid theory.entry qs :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

def judgment (whole : Bool) : Motion.Query theory := ⟨0,.nil,[],.judgment (claim whole)⟩

/-- A variable for the whole collection is a value, so the second judgment holds. -/
theorem whole_holds : ∃ ok, program.closed ⟨judgment true,ok⟩ := by
  refine ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨1,by decide⟩,0,.nil,[],
    Fin.elim0,?_,rfl,checked (by kernel_reflexivity),fun q mem => ?_⟩⟩
  · exact congrArg (fun c => (⟨0,.nil,[],.judgment c⟩ : Motion.Query theory))
      (congrArg (Call.mk _) (funext fun i => i.elim0))
  · cases mem with
    | head => exact ⟨checked (by kernel_reflexivity),
        Program.closed_of_separated (by kernel_reflexivity)⟩
    | tail _ more => cases more

/-- Which judgment is asked. -/
def place (q : Motion.Query theory) : Option Nat :=
  match q.goal with
  | .judgment c => some c.index.val
  | _ => none

theorem mixed_typed : Typed theory ⟨1,.snoc .nil (collTy .hashBag proc),[],.apart proc
    (subst (filling .hashBag []) (compared false).1)
    (subst (filling .hashBag []) (compared false).2)⟩ := checked (by kernel_reflexivity)

theorem mixed_equal : Related theory (subst (filling .hashBag []) (compared false).1)
    (subst (filling .hashBag []) (compared false).2) :=
  ((Motion.Display.compare theory 8 (subst (filling .hashBag []) (compared false).1)
    (subst (filling .hashBag []) (compared false).2)).get (by kernel_reflexivity)).down

/-- The premise of the first judgment is not provable: the two terms are equal
for every rest, also for the empty one. -/
theorem mixed_fails (ok : Typed theory (judgment false)) :
    ¬ program.closed ⟨judgment false,ok⟩ := by
  refine fun proof => Program.closed_induction (M := fun q => q.val ≠ judgment false) ?_ ?_ proof rfl
  · intro q go here
    rw [here] at go
    change Motion.Direct theory _ (judgment false) at go
    generalize same : judgment false = z at go
    cases go with
    | source used =>
      obtain ⟨⟨i,below⟩,n,Γ,hs,σ,made,_,_,children⟩ := used
      have now := same.trans made
      obtain rfl : 0 = n := congrArg Motion.Sequent.depth now
      match i,below with
      | 0,_ =>
        obtain ⟨typed,premise,_⟩ := children _ List.mem_cons_self
        exact equal_for (P := program) (x := (compared false).1) (y := (compared false).2)
          (by kernel_reflexivity) .hashBag [] (by kernel_reflexivity) (by kernel_reflexivity)
          (by kernel_reflexivity) mixed_typed mixed_equal typed premise
      | 1,_ => exact Nat.zero_ne_one (Option.some.inj (congrArg place now))
    | assumption Γ hs x member =>
      have none : 0 = hs.length := congrArg (fun q => q.assumptions.length) same
      rw [List.length_eq_zero_iff.mp none.symm] at member
      cases member
    | structural q different =>
      subst same
      cases different
    | conversion => exact nomatch (congrArg place same)
  · intro q use granted ready here
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · have part := program.central granted
      rcases k with j | j
      · obtain ⟨s,p,found,seen,_⟩ := program.at_position part
        have listed : s ∈ [site false,site true] := List.mem_of_getElem? found
        rcases List.mem_cons.mp listed with rfl | listed
        · cases seen
        · obtain rfl := List.mem_singleton.mp listed
          cases seen
      · simp [Program.child,program] at part
    · obtain ⟨_,_,_,seen,_⟩ := (program.conversion_iff .modulo q law).mp granted
      rw [here] at seen
      cases seen
    · obtain ⟨_,found,_⟩ := (program.provider_iff .modulo q i j ps).mp granted
      simp [program] at found
    · refine (ready r List.mem_cons_self).2 ?_
      obtain ⟨g,hs,ps,made,facts,written,_⟩ :=
        Motion.Display.agrees_sound _ (Program.display_iff.mp granted)
      obtain ⟨⟨n,Γ,ks,k⟩,typed⟩ := r
      have now := made.trans here
      cases now
      obtain rfl : ks = [] := List.eq_nil_iff_forall_not_mem.mpr fun p mem => nomatch (facts p).mp mem
      cases k with
      | judgment c =>
        simp only [Motion.fields] at written
        split at written
        · rename_i index
          exact congrArg (fun c => (⟨0,.nil,[],.judgment c⟩ : Motion.Query theory))
            (claim_only (congrArg Fin.val index))
        · cases written
      | _ => cases written
    · obtain ⟨_,_,inside⟩ := (program.congruence_iff .modulo q r i).mp granted
      rw [here] at inside
      simp [judgment,equationContext] at inside

end Rests

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.InequalityExamples
