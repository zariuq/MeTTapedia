module

public import Mettapedia.GSLT.Compilation.Correctness.ExtensionAssembly
public import Mettapedia.GSLT.LanguageDef.InferenceProofMaterialization
public import Mettapedia.GSLT.Control.ListedStageRoutes
public import Mettapedia.CategoryTheory.IndExtensionColimits
public import Mettapedia.GSLT.Compilation.Correctness.PresentedComparisons

/-!
# Comparing complete inference receipts after a change of language

A checked judgment embedding replaces each inference by an open proof.
Its action on receipts reconstructs the submitted derivation, acts on it,
and keeps the receiving tree. The observation includes all rule arguments
and ordered uses of premises. Comparing the conclusions alone is weaker.

Equality of two classes of checked receipts can be witnessed by two routes
to one stage. The stage can be absent from the original question's listing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndJudgments

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.CertificateGSLT (EmbeddingObject JudgmentEmbedding)
open Mettapedia.GSLT.Control.FilteredEvaluationSearch (Probe Cofinal)
open Mettapedia.GSLT.Control.ListedStageRoutes (StageArrow routeProbes Presents routeProbes_cofinal)

structure Receipt (A : EmbeddingObject) where
  claim : Pattern
  proof : RawProof
  valid : checkRaw A.object.definition claim proof = true

namespace Receipt

variable {A B C : EmbeddingObject}

def read (A : EmbeddingObject) (x : Pattern) (p : RawProof) : Option (Receipt A) :=
  if ok : checkRaw A.object.definition x p then some ⟨x,p,ok⟩ else none

theorem read_iff (z : Receipt A) (x : Pattern) (p : RawProof) :
    read A x p = some z ↔ x = z.claim ∧ p = z.proof := by
  cases z with
  | mk y q ok =>
    unfold read
    split
    · simp
    · constructor
      · intro h; contradiction
      · rintro ⟨rfl,rfl⟩; contradiction

@[ext] theorem ext {x y : Receipt A} (proof : x.proof = y.proof) : x = y := by
  rcases x with ⟨a,p,hp⟩
  rcases y with ⟨b,q,hq⟩
  change p = q at proof
  subst q
  obtain rfl := checkRaw_goal_unique hp hq
  rfl

def tree (z : Receipt A) : Derivation A.object.definition z.claim :=
  (reconstruct z.proof z.valid).1

@[simp] theorem erase_tree (z : Receipt A) : z.tree.erase = z.proof :=
  (reconstruct z.proof z.valid).2

def map (f : A ⟶ B) (x : Receipt A) : Receipt B :=
  ⟨f.mapClaim x.claim, (f.mapDerivation x.tree).erase, checkRaw_erase _⟩

theorem map_tree (f : A ⟶ B) (x : Receipt A) :
    (map f x).tree = f.mapDerivation x.tree := by
  apply erase_injective
  exact erase_tree _

@[simp] theorem map_id (x : Receipt A) : map (𝟙 A) x = x := by
  apply ext
  change ((JudgmentEmbedding.identity _).mapDerivation x.tree).erase = _
  rw [JudgmentEmbedding.identity_mapDerivation, erase_tree]

theorem map_comp (f : A ⟶ B) (g : B ⟶ C) (x : Receipt A) :
    map (f ≫ g) x = map g (map f x) := by
  apply ext
  change ((JudgmentEmbedding.comp f g).mapDerivation x.tree).erase =
    (g.mapDerivation (map f x).tree).erase
  rw [map_tree, JudgmentEmbedding.comp_mapDerivation]
  rfl

def records : EmbeddingObject ⥤ Type where
  obj := Receipt
  map f := TypeCat.ofHom (map f)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => map_id x
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => map_comp f g x

/-- Forget the evidence, keeping its judgment in the compiled system. -/
def claims : records ⟶ program ⋙ InferenceTheory.judgments where
  app _ := TypeCat.ofHom claim
  naturality _ _ _ := rfl

mutual

def same : RawProof → RawProof → Bool
  | .node a ps, .node b qs =>
    decide (a.ruleId = b.ruleId) && decide (a.arguments = b.arguments) && sameList ps qs

def sameList : List RawProof → List RawProof → Bool
  | [], [] => true
  | p :: ps, q :: qs => same p q && sameList ps qs
  | _, _ => false

end

mutual

@[simp] theorem same_iff (p q : RawProof) : same p q = true ↔ p = q := by
  match p, q with
  | .node ⟨i,args⟩ ps, .node ⟨j,params⟩ qs =>
    simp only [same, Bool.and_eq_true, decide_eq_true_eq, sameList_iff ps qs,
      RawProof.node.injEq,RuleInstance.mk.injEq]
termination_by structural p

@[simp] theorem sameList_iff (ps qs : List RawProof) : sameList ps qs = true ↔ ps = qs := by
  match ps,qs with
  | [],[] | [],_::_ | _::_,[] => simp [sameList]
  | p::ps,q::qs =>
    simp only [sameList, Bool.and_eq_true, same_iff p q, sameList_iff ps qs, List.cons.injEq]
termination_by structural ps

end

#print axioms map_comp
#print axioms same_iff

section Classes

open Mettapedia.CategoryTheory.IndDiagram (canonical descend mapHom)
variable {X Y : IndDiagram EmbeddingObject} {i j : X.I}

noncomputable section

abbrev Class (X : IndDiagram EmbeddingObject) := colimit (X.F ⋙ records)

def includeAt (X : IndDiagram EmbeddingObject) (i : X.I) (x : Receipt (X.F.obj i)) : Class X :=
  colimit.ι (X.F ⋙ records) i x

theorem finite (r : Class X) : ∃ i x, includeAt X i x = r :=
  Types.jointly_surjective _ (colimit.isColimit _) r

theorem equal_iff (x : Receipt (X.F.obj i)) (y : Receipt (X.F.obj j)) :
    includeAt X i x = includeAt X j y ↔
      ∃ (k : X.I) (u : i ⟶ k) (v : j ⟶ k),
        (map (X.F.map u) x).proof = (map (X.F.map v) y).proof := by
  refine (Types.FilteredColimit.colimit_eq_iff (X.F ⋙ records)
    (i := i) (j := j) (xi := x) (xj := y)).trans ?_
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨congrArg proof,ext⟩

abbrev extension : Ind EmbeddingObject ⥤ Type :=
  IndDiagram.extend records (canonical records)

def original : records ≅ Ind.yoneda ⋙ extension :=
  IndDiagram.yonedaExtend records (canonical records)

def carry (f : X.value ⟶ Y.value) : Class X ⟶ Class Y :=
  descend records (canonical records X) (canonical records Y) f

theorem carry_at {f : X.value ⟶ Y.value} {k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj k} (h : Represents f i k a) (x : Receipt (X.F.obj i)) :
    carry f (includeAt X i x) = includeAt Y k (map a x) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_descend records
    (canonical records X) (canonical records Y) h) x

theorem natural (f : X.value ⟶ Y.value) :
    extension.map f ≫ (IndDiagram.extendIso records (canonical records) Y).hom =
      (IndDiagram.extendIso records (canonical records) X).hom ≫ carry f :=
  IndDiagram.extendIso_naturality records (canonical records) f

/-- The receiving judgment is independent of the proof route. -/
def conclusion (X : IndDiagram EmbeddingObject) : Class X ⟶ (theory X).Judgment :=
  colimMap (Functor.whiskerLeft X.F claims)

@[simp] theorem conclusion_at (x : Receipt (X.F.obj i)) :
    conclusion X (includeAt X i x) = atStage X i x.claim :=
  ConcreteCategory.congr_hom (ι_colimMap (Functor.whiskerLeft X.F claims) i) x

/-- The square for arbitrary ind-morphisms commutes with forgetting
proof evidence. The lower action is the compiled consequence map. -/
theorem square (f : X.value ⟶ Y.value) (r : Class X) :
    conclusion Y (carry f r) =
      (InferenceTheory.transport (mapHom program f)).map (conclusion X r) := by
  obtain ⟨k,x,rfl⟩ := finite r
  obtain ⟨l,a,h⟩ := IndDiagram.exists_rep f k
  rw [carry_at h,conclusion_at,conclusion_at]
  exact (InferenceTheory.transport_inject (h.map program) x.claim).symm

/-- The image of the projection to judgments is precisely the set
of answers of the realized Transform program. -/
theorem answers (z : (theory X).Judgment) :
    (theory X).Holds z ↔ ∃ r : Class X, conclusion X r = z := by
  constructor
  · intro yes
    obtain ⟨k,x,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit
      ((outputs X).F ⋙ InferenceTheory.judgments)) z
    obtain ⟨l,u,p,ok⟩ := (source_proof X k x).mp yes
    refine ⟨includeAt X l ⟨_,p,ok⟩,?_⟩
    rw [conclusion_at]
    exact InferenceTheory.along (outputs X).F u x
  · rintro ⟨r,rfl⟩
    obtain ⟨k,x,rfl⟩ := finite r
    rw [conclusion_at]
    refine (source_proof X k x.claim).mpr ⟨k,𝟙 _,x.proof,?_⟩
    rw [X.F.map_id]
    exact x.valid

#print axioms square
#print axioms answers

end

end Classes

section Search

variable {X Y : IndDiagram EmbeddingObject} {i j : X.I}
  (x : Receipt (X.F.obj i)) (y : Receipt (X.F.obj j))

/-- The receiving proof for this particular choice of the two legs. -/
def compareAt (c : Probe i j) : Option RawProof :=
  let a := (map (X.F.map c.first) x).proof
  let b := (map (X.F.map c.second) y).proof
  if same a b then some a else none

theorem compared (c : Probe i j) (p : RawProof) :
    compareAt x y c = some p ↔
      (map (X.F.map c.first) x).proof = p ∧ (map (X.F.map c.second) y).proof = p := by
  simp only [compareAt, same_iff]
  split <;> simp_all
  grind

/-- Receiving replay includes the actual transformed goals. -/
theorem replay {c : Probe i j} {p : RawProof} (hit : compareAt x y c = some p) :
    checkRaw (checked X c.stage) ((X.F.map c.first).mapClaim x.claim) p = true ∧
    checkRaw (checked X c.stage) ((X.F.map c.second).mapClaim y.claim) p = true := by
  obtain ⟨first,second⟩ := (compared x y c p).mp hit
  constructor
  · rw [← first]
    exact (map (X.F.map c.first) x).valid
  · rw [← second]
    exact (map (X.F.map c.second) y).valid

variable (probes : ℕ → Option (Probe i j))

def atRank (n : ℕ) : Option RawProof :=
  (probes n).bind (compareAt x y)

/-- Reject a changed rank or witness unless the supplied routes
really give that witness. -/
def verify (n : ℕ) (p : RawProof) : Bool :=
  (atRank x y probes n).any (same p)

theorem verifies (n : ℕ) (p : RawProof) :
    verify x y probes n p ↔ atRank x y probes n = some p := by
  unfold verify
  cases atRank x y probes n with
  | none => simp
  | some q =>
    change same p q = true ↔ some q = some p
    rw [same_iff,Option.some.injEq,eq_comm]

/-- Search one finite interval of ranks, retaining their addresses. -/
def search (first count : ℕ) : List (ℕ × RawProof) :=
  (List.range' first count).filterMap fun n => (atRank x y probes n).map (n,·)

theorem found {first count n : ℕ} {p : RawProof} :
    (n,p) ∈ search x y probes first count ↔
      first ≤ n ∧ n < first + count ∧ verify x y probes n p := by
  simp [search,List.mem_range',Option.map_eq_some_iff,verifies]
  constructor
  · rintro ⟨⟨d,h,e⟩,ok⟩
    exact ⟨by omega,by omega,ok⟩
  · rintro ⟨h,e,ok⟩
    exact ⟨⟨n-first,by omega,by omega⟩,ok⟩

theorem resume (first a b : ℕ) :
    search x y probes first (a+b) =
      search x y probes first a ++ search x y probes (first+a) b := by
  simp only [search,← List.filterMap_append,List.range'_append_1]

theorem sound {n : ℕ} {p : RawProof} (ok : verify x y probes n p) :
    includeAt X i x = includeAt X j y := by
  obtain ⟨c,_,hit⟩ := Option.bind_eq_some_iff.mp ((verifies x y probes n p).mp ok)
  obtain ⟨a,b⟩ := (compared x y c p).mp hit
  exact (equal_iff x y).mpr ⟨c.stage,c.first,c.second,a.trans b.symm⟩

/-- The list may omit the first common receiver entirely. A later
image of the matching trees will still be recognized. -/
theorem eventual (cofinal : Cofinal probes) :
    includeAt X i x = includeAt X j y ↔
      ∃ n p, ∀ b > n, (n,p) ∈ search x y probes 0 b := by
  constructor
  · intro eq
    obtain ⟨l,u,v,e⟩ := (equal_iff x y).mp eq
    obtain ⟨n,c,seen,h,first,second⟩ := cofinal ⟨l,u,v⟩
    change u ≫ h = c.first at first
    change v ≫ h = c.second at second
    have common : map (X.F.map c.first) x = map (X.F.map c.second) y := by
      rw [←first,←second,X.F.map_comp,X.F.map_comp,map_comp,map_comp,ext e]
    refine ⟨n,(map (X.F.map c.first) x).proof, fun b le => (found ..).mpr
      ⟨Nat.zero_le _, by omega, (verifies ..).mpr ?_⟩⟩
    rw [atRank, seen, Option.bind_some, compared]
    exact ⟨rfl,congrArg proof common.symm⟩
  · rintro ⟨n,p,hit⟩
    exact sound x y probes ((found ..).mp (hit (n+1) (by omega))).2.2

theorem generated [DecidableEq X.I] {arrows : ℕ → Option (StageArrow X.I)}
    (presents : Presents arrows) :
    includeAt X i x = includeAt X j y ↔
      ∃ n p, ∀ b > n, (n,p) ∈ search x y (routeProbes arrows i j) 0 b :=
  eventual _ _ _ (routeProbes_cofinal presents _ _)

#print axioms replay
#print axioms resume
#print axioms sound
#print axioms generated

end Search

section Common

open PresentedRoutes
open scoped _root_.CategoryTheory

variable {J : Type} [SmallCategory J] [DecidableEq J] {I : Finset J}
    (F : J ⥤ EmbeddingObject)

/-- Two receipts at named origins of one finite problem. -/
structure Question (I : Finset J) where
  left : I
  right : I
  first : Receipt (F.obj left.val)
  second : Receipt (F.obj right.val)

variable {F} (P : PresentedRoutes.Presentation J)
    (free : P.Free) (supported : P.Supported) (respects : P.Respects F)

/-- One route per origin is used throughout the batch. -/
def Question.matchesAt (a : Question F I) (k : J) (r : ∀ i ∈ I, i ⟶ k) : Bool :=
  same (map (F.map (r _ a.left.property)) a.first).proof
       (map (F.map (r _ a.right.property)) a.second).proof

def Question.agrees (a : Question F I) : Prop :=
  let X := P.diagram free supported F respects
  includeAt X (P.project.obj a.left.val) a.first =
    includeAt X (P.project.obj a.right.val) a.second

def Question.joins (a : Question F I) (k : _root_.CategoryTheory.Quotient P.relation)
    (r : ∀ i : I, P.project.obj i.val ⟶ k) : Prop :=
  let X := P.diagram free supported F respects
  map (X.F.map (r a.left)) a.first = map (X.F.map (r a.right)) a.second

variable {edges : List ℕ} (inside : P.Inside I edges)

theorem Question.later (a : Question F I) {k l : _root_.CategoryTheory.Quotient P.relation}
    (r : ∀ i : I, P.project.obj i.val ⟶ k) (t : k ⟶ l)
    (agree : a.joins P free supported respects k r) :
    a.joins P free supported respects l (fun i => r i ≫ t) := by
  unfold joins at agree ⊢
  dsimp only
  erw [Functor.map_comp,Functor.map_comp,map_comp,map_comp,agree]

include inside in
theorem Question.agrees_iff (a : Question F I) :
    a.agrees P free supported respects ↔
      ∃ k r, a.joins P free supported respects k r := by
  let X := P.diagram free supported F respects
  constructor
  · intro eq
    obtain ⟨k,u,v,met⟩ := (equal_iff (X := X) (i := P.project.obj a.left.val)
      (j := P.project.obj a.right.val) a.first a.second).mp eq
    let origins : Bool → I := fun b => if b then a.right else a.left
    let legs : ∀ b : Bool, P.project.obj (origins b).val ⟶ k :=
      fun b => by cases b; exact u; exact v
    obtain ⟨m,_,r,h,_,aligned⟩ := P.align free supported inside
      (fun b => (origins b).val) (fun b => (origins b).property) legs
    refine ⟨_,fun i => P.project.map (r i.val i.property),?_⟩
    have l : u ≫ h = P.project.map (r _ a.left.property) := aligned false
    have z : v ≫ h = P.project.map (r _ a.right.property) := aligned true
    unfold joins
    dsimp only
    erw [← l, ← z, Functor.map_comp, Functor.map_comp, map_comp, map_comp, ext met]
  · rintro ⟨k,r,ok⟩
    exact (equal_iff (X := X) (i := P.project.obj a.left.val)
      (j := P.project.obj a.right.val) a.first a.second).mpr
      ⟨k,r a.left,r a.right,congrArg proof ok⟩

variable (sites : List J) (ne : sites ≠ []) (links : List ℕ)

/-- This computation only reads words and equation certificates over
the original graph. It does not decide equality in a quotient. -/
def compareAll (pairs : List (Question F sites.toFinset)) (rank : ℕ) : Bool :=
  (P.visit sites ne links rank).any fun ⟨k,r⟩ => pairs.all fun a => a.matchesAt k r

/-- All the pairs agree in the proof colimit precisely when one
certified, enumerated cone makes their actual proof images equal.
Several requests from one stage must share its leg. -/
theorem compareAll_iff (good : P.Inside sites.toFinset links)
    (pairs : List (Question F sites.toFinset)) :
    (∃ n, compareAll P sites ne links pairs n) ↔
      ∀ a ∈ pairs, a.agrees P free supported respects := by
  let Q := fun i : Fin pairs.length => (pairs.get i).joins P free supported respects
  have common := P.one_cone free supported good Q
    (fun i => (pairs.get i).later P free supported respects)
  have both : (∀ a ∈ pairs, a.agrees P free supported respects) ↔
      ∀ a, ∃ k r, Q a k r := by
    constructor
    · exact fun h i => ((pairs.get i).agrees_iff P free supported respects good).mp
        (h _ (List.get_mem _ _))
    · intro h a mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact ((pairs.get i).agrees_iff P free supported respects good).mpr (h i)
  rw [both,common]
  constructor
  · rintro ⟨n,ok⟩
    unfold compareAll at ok
    cases seen : P.visit sites ne links n with
    | none => simp [seen] at ok
    | some c =>
      obtain ⟨k,r⟩ := c
      rw [seen] at ok
      obtain ⟨_,checked⟩ := P.visit_sound seen
      refine ⟨k,_,r,checked,fun a => ?_⟩
      have all : (pairs.all fun b => b.matchesAt k r) = true := ok
      exact ext ((same_iff _ _).mp (List.all_eq_true.mp all _ (List.get_mem pairs a)))
  · rintro ⟨k,w,r,cert,all⟩
    obtain ⟨n,seen⟩ := P.visit_complete ne good cert
    refine ⟨n,?_⟩
    rw [compareAll,seen]
    change (pairs.all fun b => b.matchesAt k r) = true
    apply List.all_eq_true.mpr
    intro a m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact (same_iff _ _).mpr (congrArg proof (all i))

#print axioms compareAll_iff

end Common

section Transport

variable {X Y : IndDiagram EmbeddingObject} {i : X.I} {j k : Y.I}

/-- Given any representative of an ind-morphism, compare its actual
proof image with a target receipt, even one issued at another stage.
The search need only cover the receiving diagram. -/
theorem carried_iff {f : X.value ⟶ Y.value} {a : X.F.obj i ⟶ Y.F.obj j}
    (leg : Represents f i j a) (x : Receipt (X.F.obj i)) (y : Receipt (Y.F.obj k))
    {probes : ℕ → Option (Probe j k)} (cofinal : Cofinal probes) :
    carry f (includeAt X i x) = includeAt Y k y ↔
      ∃ n p, ∀ b > n, (n,p) ∈ search (X := Y) (i := j) (j := k) (map a x) y probes 0 b := by
  rw [carry_at leg]
  exact eventual _ _ _ cofinal

/-- A receiving proof also has an executable decomposition by source
document when the receiver was independently compiled in parts. -/
theorem replay_part {i j : X.I} {x : Receipt (X.F.obj i)} {y : Receipt (X.F.obj j)}
    {parts : List ValidatedCalculusLanguageDef} {c : Probe i j} {p : RawProof}
    (hit : compareAt (X := X) x y c = some p)
    (given : AuthoredExtensions.Assembly.Presented (checked X c.stage) parts) :
    ∃! q : Fin parts.length,
      checkRaw (parts.get q) ((X.F.map c.first).mapClaim x.claim) p = true ∧
      checkRaw (parts.get q) ((X.F.map c.second).mapClaim y.claim) p = true := by
  obtain ⟨l,r⟩ := replay x y hit
  rw [← checkRaw_goal_unique l r]
  have pick := AuthoredExtensions.Assembly.owner_iff given.data.1 given.data.2 l
  obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp
    (AuthoredExtensions.Assembly.owner_some given.data.1 l)
  exact ⟨q,⟨(pick q).mp h,(pick q).mp h⟩,
    fun i hi => Option.some.inj (((pick i).mpr hi.1).symm.trans h)⟩

#print axioms carried_iff
#print axioms replay_part

end Transport

end Receipt

end Mettapedia.GSLT.Compilation.Correctness.IndJudgments
