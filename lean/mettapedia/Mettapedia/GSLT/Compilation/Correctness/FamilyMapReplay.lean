module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversionSteps
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader

/-!
# Replaying a supplied proof along a map of declaration families

A local query supplies the actual proof and both changes of representative.
Replay the source before looking for destination readings. For each
receiving list, carry the supplied witness, then check the resulting
record in the receiver. An unrelated proof of the same claim cannot
replace the one submitted.

Only the used formations and the two boundary conversions need images.
The test requires no global choice of receiving formations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap)
open ContextualReduction (Judgment)
open ResolvedCollections (Visit)
open Conversion (Record Observed EqAt)
open AuthoredStages.Structural (Table)

variable {A B C : Stage}

def decode (A : Stage) (x : Record A) :=
  x.data.mapM (ResolvedCollections.accept A.family.source.literals A.family.reading)

theorem decode_iff (x : Record A) (xs : List A.family.Use) :
    decode A x = some xs ↔ xs.map Visit.offer = x.data :=
  ResolvedCollections.decoded ..

variable (f : SyntaxMap A B) (j : Judgment) (s : Pattern) (x : Record A)

def send (ys : List B.family.Use) : Record B :=
  ⟨f.term x.before,f.rules.carry x.proof,f.term x.after,ys.map Visit.offer,f.term x.target⟩

/-- Filter each slot before taking products. In particular a proof
with many calls to an unambiguous rule needs only one word. -/
def options (xs : List A.family.Use) (n : ℕ) :=
  let menu := ResolvedCollections.table B.family.source.literals B.family.reading n
  (xs.map fun i =>
    let expected := image f (A.family.instruction i)
    menu.filter fun u => decide (B.family.instruction u = expected)).sections

private theorem product {I J D : Type} [DecidableEq D]
    (p : I → D) (q : J → D) (xs : List I) (ys menu : List J) :
    ys ∈ (xs.map fun i => menu.filter fun u => decide (q u = p i)).sections ↔
      ys ∈ (xs.map (fun _ => menu)).sections ∧ ys.map q = xs.map p := by
  simp only [List.mem_sections,List.forall₂_map_right_iff,List.mem_filter,decide_eq_true_eq]
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons i xs ih =>
    cases ys with
    | nil => simp
    | cons u us =>
      simp only [List.forall₂_cons,List.map_cons,List.cons.injEq,ih]
      exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem options_iff (xs : List A.family.Use) (ys : List B.family.Use) (n : ℕ) :
    ys ∈ options f xs n ↔ ys ∈ candidates f xs n := by
  unfold options candidates
  dsimp only
  erw [List.mem_filter,FormationImages.pairs_iff]
  change _ ↔ _ ∧ Matches f xs ys
  rw [matches_iff,word,word,List.map_map]
  exact product (image f ∘ A.family.instruction) B.family.instruction xs ys _

/-- An empty output at this bound leaves larger bounds open. -/
def run (n : ℕ) : List (Record B) :=
  if (Conversion.replay A j s x).run n then
    match decode A x with
    | none => []
    | some xs =>
      (options f xs n).filterMap fun ys =>
        let y := send f x ys
        if (Conversion.replay B (question f.symbols j) (f.term s) y).run n then some y else none
  else []

/-- The receiving conditions concern two conversions and declaration
images. The proof of the central firing is derived from the source. -/
structure Image (y : Record B) : Prop where
  source : Observed A j s x
  before : (EqAt B).r (f.term s) (f.term x.before)
  after : (EqAt B).r (f.term x.after) (f.term x.target)
  choices : ∃ xs ys, xs.map Visit.offer = x.data ∧ Matches f xs ys ∧ send f x ys = y

variable {f j s x} {y : Record B}

theorem Image.received (ok : Image f j s x y) :
    Observed B (question f.symbols j) (f.term s) y := by
  obtain ⟨xs,ys,read,matched,rfl⟩ := ok.choices
  obtain ⟨left,right,_,_,tr,order⟩ := ok.source
  obtain rfl := A.family.decoded.mp (order.trans read.symm)
  have seen := (A.family.issued_iff ..).mpr ⟨tr,rfl⟩
  have firing := transfer _ _ _ _ f _ ys matched seen
  obtain ⟨moved,exactly⟩ := (B.family.issued_iff ..).mp firing
  exact ⟨f.terms.typed left,f.terms.typed right,ok.before,ok.after,
    moved,congrArg (List.map Visit.offer) exactly⟩

theorem sound {n : ℕ} (hit : y ∈ run f j s x n) : Image f j s x y := by
  unfold run at hit
  split at hit
  · rename_i source
    split at hit
    · contradiction
    · rename_i xs read
      obtain ⟨ys,here,arrived⟩ := List.mem_filterMap.mp hit
      dsimp only at arrived
      split at arrived
      · rename_i checked
        cases arrived
        have h := (Conversion.replay B _ _ _).sound n checked
        exact ⟨(Conversion.replay A _ _ _).sound n source,h.2.2.1,h.2.2.2.1,
          xs,ys,(decode_iff ..).mp read,found f xs ys ((options_iff ..).mp here),rfl⟩
      · contradiction
  · contradiction

theorem Image.eventually (ok : Image f j s x y) :
    ∃ k, ∀ n ≥ k, y ∈ run f j s x n := by
  obtain ⟨u,source⟩ := (Conversion.replay A j s x).complete ok.source
  obtain ⟨v,target⟩ := (Conversion.replay B _ _ _).complete ok.received
  obtain ⟨xs,ys,read,matched,rfl⟩ := ok.choices
  obtain ⟨w,ready⟩ := (candidates_iff ..).mp matched
  refine ⟨max (max u v) w,fun n le => ?_⟩
  rw [run,ite_eq_left (source n (by omega)),(decode_iff ..).mpr read]
  exact List.mem_filterMap.mpr ⟨ys,(options_iff ..).mpr (ready n (by omega)),
    ite_eq_left (target n (by omega))⟩

theorem run_iff : (∃ n, y ∈ run f j s x n) ↔ Image f j s x y := by
  constructor
  · rintro ⟨_,hit⟩
    exact sound hit
  · intro h
    obtain ⟨n,ready⟩ := h.eventually
    exact ⟨n,ready n le_rfl⟩

theorem Image.word (ok : Image f j s x y) {xs : List A.family.Use} (read : decode A x = some xs) :
    ∃ ys, decode B y = some ys ∧ B.family.word ys = (A.family.word xs).map (image f) := by
  obtain ⟨us,ys,h,matched,rfl⟩ := ok.choices
  obtain rfl := Option.some.inj (read.symm.trans ((decode_iff ..).mpr h))
  exact ⟨ys,(decode_iff ..).mpr rfl,(matches_iff ..).mp matched⟩

/-- Alternative offers give the very same instruction word, even
if the lookup levels or the hidden parameter assignments differ. -/
theorem agreement {z : Record B} (a : Image f j s x y) (b : Image f j s x z) :
    y.before = z.before ∧ y.proof = z.proof ∧ y.after = z.after ∧ y.target = z.target ∧
    ∃ ys zs, decode B y = some ys ∧ decode B z = some zs ∧ B.family.word ys = B.family.word zs := by
  obtain ⟨xs,ys,read,m,rfl⟩ := a.choices
  obtain ⟨us,zs,seen,l,rfl⟩ := b.choices
  obtain rfl := A.family.decoded.mp (read.trans seen.symm)
  exact ⟨rfl,rfl,rfl,rfl,ys,zs,(decode_iff ..).mpr rfl,(decode_iff ..).mpr rfl,
    ((matches_iff ..).mp m).trans ((matches_iff ..).mp l).symm⟩

theorem selected (h : A ⟶ B) (safe : Conversion.supported h)
    (ok : Observed A j s x) :
    ∃ xs, decode A x = some xs ∧ ∃ k, ∀ n ≥ k,
      Conversion.translate h x (h.select xs) ∈ run h.syntaxMap j s x n := by
  obtain ⟨tr,read⟩ := ok.2.2.2.2
  refine ⟨_,(decode_iff ..).mpr read,Image.eventually ?_⟩
  exact ⟨ok,(Conversion.supported_iff h).mp safe ok.2.2.1,
    (Conversion.supported_iff h).mp safe ok.2.2.2.1,_,_,read,h.legal _,rfl⟩

/-- A structural table specifies the operation and sort maps and
the receiving ordinal of every rule. This entry point uses empty
relation providers. The root observation makes no frame queries. -/
def plain (a : Family) : Stage :=
  ⟨a,.empty,⟨fun _ _ _ _ _ _ => False,fun _ _ _ _ _ _ => False,
    fun _ _ _ _ _ _ _ => False,fun _ _ _ _ _ _ _ => False⟩⟩

def inspect (d : Table) (a b : Family) (j : Judgment) (s : Pattern)
    (x : Record (plain a)) (n : ℕ) : Option (List (Record (plain b))) :=
  (d.read a.signature b.signature).map fun f => run (A := plain a) (B := plain b) f j s x n

theorem inspect_iff (d : Table) (a b : Family) (j : Judgment) (s : Pattern)
    (x : Record (plain a)) (y : Record (plain b)) :
    (∃ n results, inspect d a b j s x n = some results ∧ y ∈ results) ↔
      ∃ f : SyntaxMap (plain a) (plain b), d.read a.signature b.signature = some f ∧ Image f j s x y := by
  constructor
  · rintro ⟨n,_,checked,seen⟩
    obtain ⟨f,read,rfl⟩ := Option.map_eq_some_iff.mp checked
    exact ⟨f,read,sound seen⟩
  · rintro ⟨f,read,ok⟩
    obtain ⟨n,seen⟩ := run_iff.mpr ok
    exact ⟨n,_,by unfold inspect;rw [read];rfl,seen⟩

#print axioms options_iff
#print axioms Image.received
#print axioms run_iff
#print axioms agreement
#print axioms selected
#print axioms inspect_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay
