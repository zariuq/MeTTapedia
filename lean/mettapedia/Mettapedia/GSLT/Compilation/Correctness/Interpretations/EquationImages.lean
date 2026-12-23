module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationColumns

/-!
# Congruence of equations after a change of constructors

A selection of one receiving column per original column determines the
images of all permissions, including those beneath local binders. Only
the active operand is changed. The other operands need not be distinct.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Theory Query)

variable {T : Theory} {n : Nat} {A B : Program} {a : ActionOf A B}

namespace Column

private def opener : Term n → Option DeclName
  | .app u _ => opener u
  | .const c => some c
  | _ => none

private theorem named {i : ConstructorNames.Interpretation} {x : Term n}
    {σ : Assignment i.before.arity n} (read : unpack i x = some σ) : opener x = some i.name := by
  have peel {m : Nat} (args : Assignment m n) (head : Term n) :
      opener (DependentSignatures.ConstructorImage.applyAll args head) = opener head := by
    induction m with
    | zero => rfl
    | succ k ih => rw [DependentSignatures.ConstructorImage.applyAll,opener,ih]
  rw [← unpack_head _ _ _ read]
  unfold ConstructorNames.apply DependentSignatures.ConstructorImage.invoke
  rw [peel]
  rfl

private theorem unique_hit {α β γ : Type} {xs : List α} {op : α}
    (key : α → γ) (unique : (xs.map key).Nodup) {read : α → Option β} {v : β}
    (here : op ∈ xs) (hit : read op = some v)
    (matched : ∀ i w, read i = some w → key i = key op) :
    xs.findSome? read = some v := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp here with eq | inside
    · subst op; simp [hit]
    cases first : read i with
    | some w =>
      exact False.elim (fresh (List.mem_map.mpr ⟨op,inside,(matched _ _ first).symm⟩))
    | none => simpa [first] using ih rest inside

def distinct (T : Theory) := decide ((T.entry.view.map (·.name)).Nodup)

private theorem located_slot (c : Column) :
    (List.finRange c.head.before.arity).find?
      (fun p => (c.head.change.slots p).rev.val == (c.head.change.slots c.slot).rev.val) =
      some c.slot := by
  generalize eq : (List.finRange c.head.before.arity).find? _ = found
  cases found with
  | none =>
    have bad := List.find?_eq_none.mp eq c.slot (List.mem_finRange _)
    simp at bad
  | some l =>
    have hit := List.find?_some eq
    exact congrArg some (c.head.change.slots.injective
      (Fin.rev_injective (Fin.ext (eq_of_beq hit))))

theorem column {q r : Query T} (clear : distinct T) (h : Inside T q r) :
    ∃ k w, equationColumn T k q = some (w,r) := by
  cases h with
  | binder Γ hs a b x y => exact ⟨0,0,rfl⟩
  | @field n Γ hs t x y c present l r left right off m Δ ks b u v opened =>
    obtain ⟨mem,enabled,current,field,atHead,atSlot,width⟩ := (listed _).mp present
    let pos := (c.head.change.slots c.slot).rev.val
    refine ⟨pos,c.width,?_⟩
    simp only [equationColumn]
    generalize eq : List.findSome? _ T.entry.view = rest
    have step := named left
    suffices rest = some (c.width, (⟨_,Δ,ks,.equation b u v⟩ : Query T)) by
      cases t <;> try exact this
      cases x <;> first | exact this | contradiction
    rw [← eq]
    apply unique_hit _ (of_decide_eq_true clear) mem
    · unfold sort at opened
      simp only [enabled,left,right,pos,located_slot c,atHead,atSlot,width,off,opened,
        guard,bind,pure,Option.bind_some,↓reduceIte]
    · intro i w used
      simp only [bind,pure,Option.bind_eq_some_iff] at used
      obtain ⟨_,_,_,x',_⟩ := used
      exact Option.some.inj ((named x').symm.trans step)

theorem permission {q r : Query T} (clear : distinct T) (h : Inside T q r) :
    ∃ k w, equationContext T k q = some (w,r) := by
  obtain ⟨i,w,seen⟩ := column clear h
  obtain ⟨k,valid⟩ := equationContext_iff.mpr (.inl ⟨i,seen⟩)
  exact ⟨k,w,valid⟩

theorem binder_image (a : ActionOf A B) (Γ : Context n) (hs : List (Call A.root.judgments n))
    (t : Term n) (b x y : Term (n+1)) :
    Inside B.root (a.val.sequent ⟨n,Γ,hs,.equation (.pi t b) (.lam x) (.lam y)⟩)
      (a.val.sequent ⟨n+1,Γ.snoc t,hs.map Call.weaken,.equation b x y⟩) := by
  have same : (hs.map Call.weaken).map a.val.call = (hs.map a.val.call).map Call.weaken := by
    have commute (q : Call A.root.judgments n) :
        a.val.call q.weaken = (a.val.call q).weaken := by
      unfold OpenAction.call Call.atSub Call.weaken OpenAction.arguments
      simp only [ConstantExpansion.expand_rename,rename_subst]
    simp only [List.map_map,Function.comp_def,commute]
  simp only [OpenAction.sequent,OpenAction.goal,expand,expandCtx,same]
  exact .binder ..

end Column

def matchingColumns (a : ActionOf A B) : Bool :=
  (Column.columns A.root).all fun c =>
    (Column.columns B.root).any fun d => Column.fits a c d

def fieldImages (a : ActionOf A B) : Bool :=
  scalarFields A.root && scalarFields B.root && Column.distinct B.root && matchingColumns a

theorem subequation_of_columns (all : matchingColumns a) {q r : Query A.root} (used : Column.Inside A.root q r) :
    Column.Inside B.root (a.val.sequent q) (a.val.sequent r) := by
  cases used with
  | @binder n Γ hs t b x y =>
    exact Column.binder_image a Γ hs t b x y
  | @field n Γ hs t x y c present l r left right off m Δ ks b u v opened =>
    obtain ⟨d,mem,matchCol⟩ := List.any_eq_true.mp (List.all_eq_true.mp all c present)
    obtain ⟨f⟩ := Column.fits_iff.mp matchCol
    exact .field _ _ _ _ _ d mem _ _ (f.read left) (f.read right) (f.apart off) _ _ _ _ _
      (f.lift opened)

theorem subequation (h : fieldImages a) {q r : Query A.root} (used : Column.Inside A.root q r) :
    Column.Inside B.root (a.val.sequent q) (a.val.sequent r) :=
  subequation_of_columns (Bool.and_eq_true_iff.mp h).2 used

theorem at_field (ok : fieldImages a) (x y : A.Claim) (i : Nat)
    (granted : A.grants x (.inr (.inr (.inr i,y)))) :
    ∃ j, B.grants (a.claim x) (.inr (.inr (.inr j,a.claim y))) := by
  obtain ⟨_,w,hit⟩ := (A.congruence_iff ..).mp granted
  have tests := ok
  simp only [fieldImages,Bool.and_eq_true] at tests
  obtain ⟨⟨⟨source,_⟩,distinct⟩,_⟩ := tests
  have carried := subequation ok (Column.inside source x.property hit)
  obtain ⟨j,width,next⟩ := Column.permission distinct carried
  exact ⟨j,(B.congruence_iff ..).mpr ⟨rfl,width,next⟩⟩

#print axioms at_field

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
