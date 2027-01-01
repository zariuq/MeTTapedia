module

public import Mettapedia.GSLT.Compilation.Correctness.LawTableTransport
public import Mettapedia.CategoryTheory.IndExtensionColimits
public import Mettapedia.CategoryTheory.FilteredDetection

/-!
# Conditional proof occurrences over filtered diagrams of reading tables

A table is a finite selection of typed equation and rewrite readings of
one object program. Its arrows preserve the selected readings but may
identify physical positions. The induced map on proofs acts on both the
equation occurrence and every nested visit. It keeps caller evidence,
formation receipts and the supplied judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open ScopedEquationExecution (Orientation)
open ResolvedEquations (Tables)

namespace ResolvedEquations.Tables

variable {l notationLanguage : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}

scoped instance : SmallCategory (Tables notationLanguage R) where
  Hom := Reindex
  id := Reindex.identity
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end ResolvedEquations.Tables

namespace SharedJudgments.Reading.ObjectProgram.Law

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open DependentJudgments
open ResolvedEquations.Use (Receipt)
open scoped ResolvedEquations.Tables

variable {files : Files Atom} {r : Reading files} {γ : r.Caller}
  {a : Term γ.depth} (p : r.ObjectProgram) (q : r.Boundary γ a a)
  (side : Orientation) (env : RelationEnv) (domain : Objects.Domain)
  (s t : Pattern) (d : Receipt)

abbrev Evidence (B : p.LawTable) :=
  Σ i : Fin B.language.equations.length, Σ gs : List (TypedConversion.Tree B.rules.Site),
    PortEvent p q B i side env domain s t d gs

namespace Evidence

section Events

variable {p q side env domain s t d} {B D F : p.LawTable}

def move (f : B ⟶ D) (x : Evidence p q side env domain s t d B) :
    Evidence p q side env domain s t d D :=
  ⟨f.law x.1,_,carry f x.2.2⟩

theorem ext {x y : Evidence p q side env domain s t d B}
    (law : x.1 = y.1) (calls : x.2.1 = y.2.1)
    (supply : x.2.2.val.supply = y.2.2.val.supply)
    (left : x.2.2.val.left = y.2.2.val.left) (right : x.2.2.val.right = y.2.2.val.right) :
    x = y := by
  obtain ⟨i,ws,⟨⟨e,l,h,_,_⟩,_⟩⟩ := x
  obtain ⟨j,vs,⟨⟨e',l',h',_,_⟩,_⟩⟩ := y
  dsimp only at law calls supply left right
  subst j vs e' l' h'
  rfl

theorem identity (x : Evidence p q side env domain s t d B) : move (𝟙 B) x = x :=
  ext rfl (TypedConversion.Tree.relabelList_id _) rfl rfl rfl

theorem composition (f : B ⟶ D) (g : D ⟶ F) (x : Evidence p q side env domain s t d B) :
    move (f ≫ g) x = move g (move f x) :=
  ext rfl (TypedConversion.Tree.relabelList_comp f.rule g.rule _).symm rfl rfl rfl

end Events

def events : p.LawTable ⥤ Type where
  obj := Evidence p q side env domain s t d
  map f := TypeCat.ofHom (move f)
  map_id _ := ConcreteCategory.hom_ext _ _ identity
  map_comp f g := ConcreteCategory.hom_ext _ _ (composition f g)

noncomputable section

local notation "E" => Evidence p q side env domain s t d
local notation "P" => events p q side env domain s t d

abbrev extension : Ind p.LawTable ⥤ Type := IndDiagram.extend P (canonical P)

def original : P ≅ Ind.yoneda ⋙ extension p q side env domain s t d :=
  yonedaExtend P (canonical P)

variable (X : IndDiagram p.LawTable)

abbrev carrier := colimit (X.F ⋙ P)

local notation "C" => carrier p q side env domain s t d

def identify : (extension p q side env domain s t d).obj X.value ≅ C X :=
  extendIso P (canonical P) X

def present (i : X.I) (x : E (X.F.obj i)) : C X :=
  colimit.ι (X.F ⋙ P) i x

local notation "put" => present p q side env domain s t d

theorem finite (x : C X) : ∃ i e, put X i e = x :=
  Types.jointly_surjective _ (colimit.isColimit (X.F ⋙ P)) x

/-- Each observed proof has a finite execution from the actual source
grammar, including the exact values returned by all its child calls. -/
theorem executable (reader : Reader) (input : Files String) (parsed : reader.Parses input files)
    (h : Objects.Advice) (x : C X) :
    ∃ n tree, (tree,⟨files,r⟩) ∈ reader.enumerate input choose n ∧
      r.objects = .ok p ∧ r.boundary γ a a = some q ∧
      ∃ (i : X.I) (e : E (X.F.obj i)), put X i e = x ∧
        ∃ j k, replayPorts p q (X.F.obj i) e.1 side env domain s t d e.2.1 h j k =
          some e.2.2 := by
  obtain ⟨i,e,rfl⟩ := finite p q side env domain s t d X x
  obtain ⟨n,tree,read⟩ := (r.issued reader input).mpr parsed
  exact ⟨n,tree,read,r.objects_issued p,r.boundary_read γ a a q,i,e,rfl,
    ports_discovered _ _ _ _ _ _ _ _ _ _ _ h e.2.2⟩

theorem equal_iff {i j : X.I} (x : E (X.F.obj i)) (y : E (X.F.obj j)) :
    put X i x = put X j y ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k),
        move (X.F.map a) x = move (X.F.map b) y :=
  Types.FilteredColimit.colimit_eq_iff (X.F ⋙ P)

variable {X} {Y Z : IndDiagram p.LawTable}

def send (f : X.value ⟶ Y.value) : C X ⟶ C Y :=
  descend P (canonical P X) (canonical P Y) f

local notation "act" => send p q side env domain s t d

theorem natural (f : X.value ⟶ Y.value) :
    (extension p q side env domain s t d).map f ≫ (identify p q side env domain s t d Y).hom =
      (identify p q side env domain s t d X).hom ≫ act f :=
  extendIso_naturality P (canonical P) f

theorem maps {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (rep : Represents f i j a) (x : E (X.F.obj i)) :
    act f (put X i x) = put Y j (move a x) :=
  ConcreteCategory.congr_hom (ι_descend P (canonical P X) (canonical P Y) rep) x

theorem cofinal {J : Type} [SmallCategory J] [IsFiltered J]
    (f : J ⥤ X.I) [f.Final] (j : J) (e : E (X.F.obj (f.obj j))) :
    act (X.reindexIso f).hom (put (X.reindex f) j e) = put X (f.obj j) e := by
  erw [maps p q side env domain s t d (X.reindex_rep f j) e]
  exact congrArg (put X (f.obj j)) (identity e)

theorem send_id (X : IndDiagram p.LawTable) :
    act (𝟙 X.value) = 𝟙 (C X) :=
  descend_id P (canonical P X)

theorem send_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) :
    act (f ≫ g) = act f ≫ act g :=
  descend_comp P (canonical P X) (canonical P Y) (canonical P Z) f g

section Finite

variable (h : Objects.Advice) {V : Type} [Fintype V]

/-- Every proof in a finite family is returned within a common rectangle
of search ranks. No monotonicity of the enumeration order is needed. -/
theorem bounded {B : p.LawTable} (xs : V → E B) :
    ∃ n, ∀ i, ∃ j ≤ n, ∃ k ≤ n,
      replayPorts p q B (xs i).1 side env domain s t d (xs i).2.1 h j k =
        some (xs i).2.2 := by
  have one (i : V) := ports_discovered p q B (xs i).1 side env domain s t d
    (xs i).2.1 h (xs i).2.2
  choose j k ran using one
  let size := fun i => max (j i) (k i)
  refine ⟨Finset.univ.sup size, fun i => ?_⟩
  have lim := Finset.le_sup (f := size) (Finset.mem_univ i)
  exact ⟨j i,(Nat.le_max_left _ _).trans lim,k i,(Nat.le_max_right _ _).trans lim,ran i⟩

/-- Each source leg of the ind-morphism can be represented at a
different target stage. There is a common stage where the entire family
replays. The legs agree along the prescribed arrows, including parallel
pairs. All later comparisons there detect equality of the proof images. -/
theorem simultaneous (f : X.value ⟶ Y.value)
    (u : V → X.I) (x : ∀ i, E (X.F.obj (u i)))
    (v : V → Y.I) (a : ∀ i, X.F.obj (u i) ⟶ Y.F.obj (v i))
    (rep : ∀ i, Represents f (u i) (v i) (a i))
    (links : List (Σ i j : V, v i ⟶ v j)) :
    ∃ (k : Y.I) (legs : ∀ i, v i ⟶ k),
      (∀ j ∈ links, j.2.2 ≫ legs j.2.1 = legs j.1) ∧
      let ys := fun i => move (a i ≫ Y.F.map (legs i)) (x i)
      (∀ i, act f (put X (u i) (x i)) = put Y k (ys i)) ∧
      (∃ n, ∀ i, ∃ j ≤ n, ∃ m ≤ n, replayPorts p q (Y.F.obj k) (ys i).1
        side env domain s t d (ys i).2.1 h j m = some (ys i).2.2) ∧
      ∀ i j l (g : k ⟶ l),
        act f (put X (u i) (x i)) = act f (put X (u j) (x j)) ↔
          move (Y.F.map g) (ys i) = move (Y.F.map g) (ys j) := by
  let z := fun i => move (a i) (x i)
  obtain ⟨k,legs,commute,agree⟩ :=
    detects (fun _ : V × V => Y.F ⋙ P) v links Prod.fst Prod.snd
      (fun ij => z ij.1) (fun ij => z ij.2)
  let ys := fun i => move (a i ≫ Y.F.map (legs i)) (x i)
  have carryTo (i) : act f (put X (u i) (x i)) = put Y k (ys i) := by
    rw [maps p q side env domain s t d (rep i)]
    unfold ys
    rw [composition]
    exact (ConcreteCategory.congr_hom (colimit.w (Y.F ⋙ P) (legs i)) (z i)).symm
  refine ⟨k,legs,commute,carryTo,bounded p q side env domain s t d h ys,?_⟩
  intro i j l g
  have later (b : V) : move (Y.F.map (legs b ≫ g)) (z b) = move (Y.F.map g) (ys b) := by
    rw [Functor.map_comp,composition]
    exact congrArg (move (Y.F.map g)) (composition (a b) (Y.F.map (legs b)) (x b)).symm
  rw [maps p q side env domain s t d (rep i),maps p q side env domain s t d (rep j)]
  exact (agree (i,j) l g).trans (iff_of_eq (congrArg₂ Eq (later i) (later j)))

end Finite

#print axioms executable
#print axioms cofinal
#print axioms simultaneous
#print axioms send_id
#print axioms send_comp

end

end Evidence
end SharedJudgments.Reading.ObjectProgram.Law

end Mettapedia.GSLT.Compilation.Correctness
