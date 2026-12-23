module

public import Mettapedia.Validation.MeTTa.Relay.CatalogueReview
public import Mettapedia.Validation.MeTTa.Relay.GroundReplay
public import Mettapedia.Languages.MeTTa.Relay.OccurrenceWords
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionMaterial

/-!
# Reading a selected occurrence in a material graph

Read a natural or a nested pair, then the actual list over that
type. The evidence has to denote the claimed address in that very
list. This interpretation concerns the given List and Occurs
signatures; a different catalogue may still have its own typing
derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.OccurrenceReview

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.Relay
open MaterialOccurrence ProductRecursion
open Mettapedia.Tools.Formats.MeTTa.CatalogueQuestion (Request)

def shape : {n : ℕ} → (t : Tm Nat n) → Option {a : SortKey // a.typeAt n = t}
  | _,.const `Nat => some ⟨.number,rfl⟩
  | _,.sigma l r => do
    let i ← shape l
    let j ← shape r
    return ⟨.pair i.val j.val,by rw [SortKey.typeAt,i.property,j.property]⟩
  | _,_ => none

def datum : (a : SortKey) → (t : Plain) → Option {x : a.Value // value a x = t}
  | .number,t => MaterialWitness.digits t
  | .pair a b,t =>
    match t with
    | .pair l r => do
      let i ← datum a l
      let j ← datum b r
      return ⟨(i.val,j.val),by simp [value,i.property,j.property]⟩
    | _ => none

def sequence (a : SortKey) : (t : Plain) →
    Option {xs : List a.Value // OccurrenceWords.entries (a.typeAt 0) (value a) xs = t}
  | .app (.const `nil) k =>
    if h : a.typeAt 0 = k then some ⟨[],by rw [OccurrenceWords.entries,h]⟩ else none
  | .app (.app (.app (.const `cons) k) head) tail =>
    if h : a.typeAt 0 = k then do
      let i ← datum a head
      let j ← sequence a tail
      return ⟨i.val::j.val,by rw [OccurrenceWords.entries,i.property,j.property,h]⟩
    else none
  | _ => none

theorem shape_complete (a : SortKey) (n : ℕ) :
    shape (a.typeAt n) = some ⟨a,rfl⟩ := by
  induction a generalizing n with
  | number => rfl
  | pair a b ha hb => simp [SortKey.typeAt,shape,ha,hb]

theorem datum_complete (a : SortKey) (x : a.Value) :
    datum a (value a x) = some ⟨x,rfl⟩ := by
  induction a with
  | number => exact MaterialWitness.digits_numeral x
  | pair a b ha hb =>
    obtain ⟨l,r⟩ := x
    simp [value,datum,ha,hb]

theorem sequence_complete (a : SortKey) (xs : List a.Value) :
    sequence a (OccurrenceWords.entries (a.typeAt 0) (value a) xs) = some ⟨xs,rfl⟩ := by
  induction xs with
  | nil => simp [OccurrenceWords.entries,sequence]
  | cons x xs ih => simp [OccurrenceWords.entries,sequence,datum_complete,ih]

structure Goal (target : Plain) where
  a : SortKey
  x : a.Value
  xs : List a.Value
  target_eq : OccurrenceWords.claim (a.typeAt 0) (value a) x xs = target

def goal : (T : Plain) → Option (Goal T)
  | .app (.app (.app (.const `Occurs) k) t) ts => do
    let a ← shape k
    let x ← datum a.val t
    let xs ← sequence a.val ts
    return ⟨a.val,x.val,xs.val,by rw [OccurrenceWords.claim,x.property,xs.property,a.property]⟩
  | _ => none

theorem goal_complete (a : SortKey) (x : a.Value) (xs : List a.Value) :
    goal (OccurrenceWords.claim (a.typeAt 0) (value a) x xs) = some ⟨a,x,xs,rfl⟩ := by
  simp [OccurrenceWords.claim,goal,shape_complete,datum_complete,sequence_complete]

def equalValue (a : SortKey) : DecidableEq a.Value :=
  fun x y => decidable_of_iff (value a x = value a y) (value_injective a).eq_iff

def address (T t : Plain) : Option ℕ := do
  let g ← goal T
  letI := equalValue g.a
  (OccurrenceWords.locate (g.a.typeAt 0) (value g.a) g.x g.xs t).bind fun p => some p.val

def Meaning (T t : Plain) (i : ℕ) :=
  ∃ (a : SortKey) (x : a.Value) (xs : List a.Value) (w : Member a.present x xs),
    OccurrenceWords.claim (a.typeAt 0) (value a) x xs = T ∧
    OccurrenceWords.term (a.typeAt 0) (value a) x a.present xs w = t ∧
    (graphPositions a.present x xs w).val = i

theorem address_iff (T t : Plain) (i : ℕ) :
    address T t = some i ↔ Meaning T t i := by
  constructor
  · intro yes
    unfold address at yes
    obtain ⟨g,_,q⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨p,h,e⟩ := Option.bind_eq_some_iff.mp q
    change some p.val = some i at e
    let w := (positions g.a.present g.x g.xs).symm p
    have same := (positions g.a.present g.x g.xs).apply_symm_apply p
    refine ⟨g.a,g.x,g.xs,w,g.target_eq,?_,?_⟩
    · unfold OccurrenceWords.term w
      rw [same]
      let _ := equalValue g.a
      exact (OccurrenceWords.locate_iff _ _ _ _ _ _).mp h
    · exact (congrArg Subtype.val same).trans (Option.some.inj e)
  · rintro ⟨a,x,xs,w,rfl,rfl,rfl⟩
    unfold address
    rw [goal_complete]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_,rfl,?_⟩
    let _ := equalValue a
    exact Option.bind_eq_some_iff.mpr ⟨positions a.present x xs w,
      (OccurrenceWords.locate_iff _ _ _ _ _ _).mpr rfl,rfl⟩

def selected (q : Request) : Option ℕ :=
  if q.families = [MaterialList.source,MaterialOccurrence.source] then
    address q.claim.type.erase q.claim.term.erase
  else none

theorem selected_iff (q : Request) (i : ℕ) :
    selected q = some i ↔
      q.families = [MaterialList.source,MaterialOccurrence.source] ∧
        Meaning q.claim.type.erase q.claim.term.erase i := by
  unfold selected
  split
  · rename_i h
    rw [address_iff,and_iff_right h]
  · rename_i h
    simp [h]

open Mettapedia.Validation.GSLT.InferenceReceipt (Order)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open Transport (Stage Certified)
open ConstructorReview (Budget Failure)

def receive (S : Stage) (o : Order S.program) (level : Nat) (b : Budget)
    (q : Request) (i limit : Nat) (claim evidence : Atom) : Except Failure (Certified S) := do
  if selected q = some i then CatalogueReview.receive S o level b q limit claim evidence
  else throw (.unresolved "wrong list interpretation or address")

theorem sound {S : Stage} {o : Order S.program} {level : Nat} {b : Budget}
    {q : Request} {i limit : Nat} {claim evidence : Atom} {c : Certified S}
    (h : receive S o level b q i limit claim evidence = .ok c) :
    (q.families = [MaterialList.source,MaterialOccurrence.source] ∧
      Meaning q.claim.type.erase q.claim.term.erase i) ∧
    Nonempty (CatalogueReview.Supported b q) ∧ c.Supported ∧
    ∃ args j, q.arguments = some args ∧ declIndex S.heads "formedBy" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules c.goal := by
  unfold receive at h
  split at h
  · rename_i read
    exact ⟨(selected_iff q i).mp read,CatalogueReview.sound h⟩
  · contradiction

end Mettapedia.Validation.MeTTa.Relay.OccurrenceReview
