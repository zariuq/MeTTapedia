module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessObservations
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTotal

/-! # Physical type substitution and source operator provenance

Instantiating the native traversal with injective operator labels exposes
the shape of every resulting type. Source vocabulary is needed only for the
types selected by the proof and its simultaneous maplets.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler
open HOLNativeInference.TypeInstantiation

def TypeMaplets (v : Vocabulary) (g : Graph) (es : Maplets) (source : List (Ty × Ty)) :=
  List.Forall₂ (fun e s => TypeAt v g e.1 s.1 ∧ TypeAt v g e.2 s.2) es source

theorem TypeMaplets.later (m : TypeMaplets v g es ss) (e : Extends g h) : TypeMaplets v h es ss :=
  m.imp fun _ _ z => ⟨z.1.later e,z.2.later e⟩

theorem TypeMaplets.valid (m : TypeMaplets v g es ss) : validTypeMap g es = true := by
  induction m with
  | nil => rfl
  | cons h _ ih => simpa [validTypeMap,h.1.live,h.2.live] using ih

protected def opTag (i : Id) : TypeOp := .mk ⟨List.replicate i "",""⟩ .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness (opTag)

protected theorem opTag_inj : Function.Injective opTag := fun _ _ eq => by
  have h := (TypeOp.mk.inj eq).1
  simpa using congrArg (fun n : Name => n.namespaceComponents.length) h
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness (opTag_inj)

mutual
  private inductive RT (v : Vocabulary) : Ty → Ty → Prop
    | var (n) : RT v (.var n) (.var n)
    | op (f : v.operators.findIdx? (TypeOp.same · o) = some k) (children : RTs v tagged source) :
        RT v (.op (opTag k) tagged) (.op o source)
  private inductive RTs (v : Vocabulary) : List Ty → List Ty → Prop
    | nil : RTs v [] []
    | cons (x : RT v l r) (xs : RTs v ls rs) : RTs v (l::ls) (r::rs)
end

mutual
  private theorem tag_type (m : TypeModel g opTag τ) (t : TypeAt v g i x) : RT v (τ i) x := by
    cases t with
    | var row => simpa [m _ _ row] using RT.var (v := v) _
    | op f row children => simpa [m _ _ row] using RT.op f (tag_types m children)
  private theorem tag_types (m : TypeModel g opTag τ) (ts : TypesAt v g ids xs) : RTs v (ids.map τ) xs := by
    cases ts with
    | nil => exact .nil
    | cons hd tl => exact .cons (tag_type m hd) (tag_types m tl)
end

private theorem untag_types {g v} {τ : Id → Ty} {ids : List Id} {ts : List Ty}
    (shapes : RTs v (ids.map τ) ts) (row : ∀ i ∈ ids, ∀ t, RT v (τ i) t → TypeAt v g i t) :
    TypesAt v g ids ts := by
  induction ids generalizing ts with
  | nil => cases shapes; exact .nil
  | cons i is ih =>
    cases shapes with | cons a rest =>
      exact .cons (row i List.mem_cons_self _ a) (ih rest (fun j m => row j (List.mem_cons_of_mem _ m)))

private theorem untag_type_aux {g : Graph} (m : TypeModel g opTag τ) (d : RT v tag source)
    (i : Id) (live : i < g.types.size) (same : τ i = tag)
    (older : TypeOrder g) : TypeAt v g i source := by
  induction i using Nat.strong_induction_on generalizing tag source with
  | ind i ih =>
    let key := g.types[i]
    have read : g.types[i]? = some key := Array.getElem?_eq_getElem live
    have exact := (m i key read).symm.trans same
    cases k : key with
    | var n =>
      rw [k] at exact read
      change Ty.var n = tag at exact
      rw [← exact] at d
      cases d with | var => exact .var read
    | op opcode children =>
      rw [k] at exact read
      change Ty.op (opTag opcode) (children.map τ) = tag at exact
      cases d with
      | var => cases exact
      | op found ds =>
        obtain ⟨cEq,argEq⟩ := Ty.op.inj exact
        cases opTag_inj cEq
        refine .op found read (untag_types (argEq.symm ▸ ds) ?_)
        intro j member ty rel
        have less := older i opcode children read j member
        exact ih j less rel (lt_trans less live) rfl

private def RP (v : Vocabulary) := fun (q s : Ty × Ty) => RT v q.1 s.1 ∧ RT v q.2 s.2

private theorem variable_action_exact (pairs : List.Forall₂ (RP v) ls rs) (n : Name) :
    RT v (SourceSubstitution.variableType ls n) (SourceSubstitution.variableType rs n) := by
  induction pairs with
  | nil => exact .var n
  | @cons l r _ _ p _ ih =>
    obtain ⟨a,b⟩ := l; obtain ⟨a',b'⟩ := r
    obtain ⟨val,key⟩ := p
    dsimp only at key val
    cases key with
    | var k =>
      by_cases eq : n = k
      · simpa [SourceSubstitution.variableType,eq] using val
      · simpa [SourceSubstitution.variableType,eq] using ih
    | op => exact ih

mutual
  private theorem action_exact (pairs : List.Forall₂ (RP v) ls rs) (t : RT v a b) :
      RT v (SourceSubstitution.typeAction ls a) (SourceSubstitution.typeAction rs b) := by
    cases t with
    | var n => simpa [SourceSubstitution.typeAction] using variable_action_exact pairs n
    | op f xs => simpa only [SourceSubstitution.typeAction] using RT.op f (actions_exact pairs xs)
  private theorem actions_exact (pairs : List.Forall₂ (RP v) ls rs) (ts : RTs v as bs) :
      RTs v (as.map (SourceSubstitution.typeAction ls)) (bs.map (SourceSubstitution.typeAction rs)) := by
    cases ts with
    | nil => exact .nil
    | cons h hs => exact .cons (action_exact pairs h) (actions_exact pairs hs)
end

/-- A semantic native type image is an exact structural source type image.
No interpretation of unrelated source constants is required. -/
theorem typeImage_exact (older : TypeOrder out) (ext : Extends g out) (p : TypeMaplets v g es entries)
    (action : TyImage es out old new) (live : new < out.types.size) (start : TypeAt v g old ty) :
    TypeAt v out new (SourceSubstitution.typeAction entries ty) := by
  let τ := interpretType out older opTag
  have model : TypeModel out opTag τ := interpretType_model out older opTag
  have src := (model_earlier model ext)
  have pairs : List.Forall₂ (RP v) (sourceEntries τ es) entries := by
    clear action
    induction p with
    | nil => exact .nil
    | cons pair _ ih => exact .cons ⟨tag_type src pair.1,tag_type src pair.2⟩ ih
  exact untag_type_aux model (action_exact pairs (tag_type src start)) _ live (action _ _ model) older

/-- The receiving table has one live address for each mapped type. -/
theorem typeImage_unique {g : Graph} (healthy : Healthy g) (older : TypeOrder g) (l : TyImage es g i a)
    (r : TyImage es g i b) (la : a < g.types.size) (lb : b < g.types.size) : a = b := by
  let τ := interpretType g older opTag
  have model : TypeModel g opTag τ := interpretType_model g older opTag
  exact model.injective_on_rows healthy.canonical older opTag_inj _ _ la lb
    ((l _ _ model).trans (r _ _ model).symm)

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
