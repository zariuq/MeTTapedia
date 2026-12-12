module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOps
public import Mettapedia.Languages.OpenTheory.PrimitiveRules
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Signature

/-! The two substitution phases of an OpenTheory article. LogicalFramework looks up the
first encoded maplet. The source article constructor normalizes duplicate keys
with the last occurrence winning. The correspondence uses the actual entries
of the decoded source substitution; raw duplicate-key lists have separate
controls below. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

abbrev Entries := List (SourceVar × CheckedSourceTerm)

def termPairs (es : Entries) : List (Tm × Tm) :=
  es.map fun (v, r) => (encVar v, encCT r.canonical)

/-- The term-map keys and post-type-phase variable occurrences must remain
distinguishable by this encoding of names and types. -/
def KeysOver (op : String → TypeOp) (es : Entries) : Prop :=
  ∀ e ∈ es, VarOverSig op e.1

def PostVars (op : String → TypeOp) (S : TypeSubst) : DBTerm → Prop
  | .const .. | .bound _ => True
  | .free x => VarOverSig op (S.applyVar x)
  | .app f x => PostVars op S f ∧ PostVars op S x
  | .abs _ b => PostVars op S b

private theorem miss (es : Entries) (d : Nat) (t : Tm) (h : ∀ v, encVar v ≠ t) :
    lookupAt (termPairs es) d t = none := by
  apply lookupAt_none_of
  intro p hp
  obtain ⟨⟨v,r⟩, _, rfl⟩ := List.mem_map.mp hp
  simpa only [lift_encVar] using h v

private theorem term_lookup (op : String → TypeOp) (es : Entries) (hk : KeysOver op es)
    (x : SourceVar) (hx : VarOverSig op x) (d : Nat) :
    lookupAt (termPairs es) d (encVar x) =
      ((es.find? (fun p => sourceVarSame p.1 x)).map (fun p => encCT p.2.canonical)) := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨v,r⟩ := p
    have hv := hk (v,r) (by simp)
    have ht := ih (fun q hq => hk q (by simp [hq]))
    have hl := Term.lift_of_supported 0 d (encCT r.canonical) (encCT_supported _)
    by_cases h : sourceVarSame v x = true
    · have he := (encVar_eq_iff op hv hx).mpr h
      simp [lookupAt, termPairs, lift_encVar, h, he, hl]
    · have he : encVar v ≠ encVar x := fun e => h ((encVar_eq_iff op hv hx).mp e)
      simp [lookupAt, termPairs, lift_encVar, h, he] at ht ⊢
      exact ht

private theorem descend (es : Entries) (d : Nat) (head : Head) (fs : Fields Head)
    (h : ∀ v, encVar v ≠ .node head fs) :
    substAt (termPairs es) d (.node head fs) = .node head (substFields (termPairs es) d fs) := by
  simp only [substAt, miss es d _ h]

private theorem atSym (es : Entries) (d : Nat) (s : String) :
    substAt (termPairs es) d (sym s) = sym s := by
  apply descend
  intro v
  simp [encVar, varT, ex, flds]

private theorem atStr (es : Entries) (d : Nat) (s : String) :
    substAt (termPairs es) d (str s) = str s := by
  apply descend
  intro v
  simp [encVar, varT, ex, flds]

mutual
private theorem atTy (es : Entries) (d : Nat) : ∀ ty : Ty,
    substAt (termPairs es) d (encTy ty) = encTy ty
  | .var _ => by
    simp only [encTy, tyvarT, ex]
    rw [descend _ _ _ _ (by intro v; simp [encVar, varT, ex, flds, sym])]
    simp only [flds, substFields, Nat.add_zero, atStr, atSym]
  | .op _ args => by
    simp only [encTy, tyappT, ex]
    rw [descend _ _ _ _ (by intro v; simp [encVar, varT, ex, flds, sym])]
    simp only [flds, substFields, Nat.add_zero, atStr, atSym, atTys es d args]
private theorem atTys (es : Entries) (d : Nat) : ∀ args : List Ty,
    substFields (termPairs es) d (flds (encTys args)) = flds (encTys args)
  | [] => rfl
  | t :: ts => by simp only [encTys, flds, substFields, Nat.add_zero, atTy es d t, atTys es d ts]
end

/-- After type instantiation, the term map uses the instantiated variable as
key. Values are inserted simultaneously. Closed replacement terms stay closed
under every binder encountered on the way to a variable. -/
theorem termPhase (op : String → TypeOp) (S : TermSubst) (hk : KeysOver op S.entries) :
    ∀ (t : DBTerm) (d : Nat), PostVars op S.types t →
      substAt (termPairs S.entries) d (encDB (TermSubst.applyDB ⟨S.types, []⟩ t)) =
      encDB (S.applyDB t)
  | .const c ty, d, _ => by
    simp only [TermSubst.applyDB, encDB, constT, ex]
    rw [descend _ _ _ _ (by intro v; simp [encVar, varT, ex, flds, sym])]
    simp only [flds, substFields, Nat.add_zero, atSym, atStr, atTy]
  | .bound i, d, _ => by
    simp [encDB, substAt, miss S.entries d (.idx i) (by
      intro v; simp [encVar, varT, ex])]
  | .app f x, d, ⟨hf,hx⟩ => by
    simp only [TermSubst.applyDB, encDB, combT, ex]
    rw [descend _ _ _ _ (by intro v; simp [encVar, varT, ex, flds, sym])]
    simp only [flds, substFields, Nat.add_zero, atSym, termPhase op S hk f d hf,
      termPhase op S hk x d hx]
  | .abs ty b, d, hb => by
    simp only [TermSubst.applyDB, encDB, bnd]
    rw [descend _ _ _ _ (by intro v; simp [encVar, varT, ex])]
    simp only [substFields, Nat.add_zero, atTy, termPhase op S hk b (d+1) hb]
  | .free x, d, hx => by
    let y := S.types.applyVar x
    have hl := term_lookup op S.entries hk y hx d
    rw [TermSubst.applyDB_free_of_lookup_none _ x (by simp [TermSubst.lookup])]
    change substAt (termPairs S.entries) d (encVar y) = encDB (S.applyDB (.free x))
    cases h : S.entries.find? (fun p => sourceVarSame p.1 y) with
    | none =>
      simp only [h, Option.map_none] at hl
      rw [show encVar y = .node .expr (flds [sym "hol:var",str y.name.component, encTy y.ty]) from rfl] at hl ⊢
      simp only [flds] at hl
      simp only [substAt, hl, flds, substFields, Nat.add_zero, atSym, atStr, atTy]
      simp [TermSubst.applyDB, TermSubst.lookup, TermSubst.keySame, ← show y = S.types.applyVar x from rfl,
        h, encDB, varT, ex, flds]
    | some p =>
      simp only [h, Option.map_some] at hl
      rw [show encVar y = .node .expr (flds [sym "hol:var",str y.name.component,encTy y.ty]) from rfl] at hl ⊢
      simp only [substAt, hl]
      simp [TermSubst.applyDB, TermSubst.lookup, TermSubst.keySame, ← show y = S.types.applyVar x from rfl,
        h, encCT]

/-- LogicalFramework's two computations implement the independently specified combined
source substitution for terms with signature-faithful keys. -/
theorem twoPhases (op : String → TypeOp) (S : TermSubst) (hT : TypeSubstGlobal S.types)
    (hK : KeysOver op S.entries) (t : DBTerm) (d : Nat) (hA : AnnotOverSig op t)
    (hF : PostVars op S.types t) :
    substAt (termPairs S.entries) d (substAt (encTypeSubst S.types) d (encDB t)) = encDB (S.applyDB t) := by
  rw [substAt_encDB_types op S.types hT t d hA, termPhase op S hK t d hF]

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution

/-! Actual rule instances for theorem substitution, including the list of
per-maplet obligations, extensional input and output hypothesis sets, and
the primitive's computed conclusion. -/

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def pairNode (p : Tm × Tm) := ex [p.1,p.2]
def pairsValue (ps : List (Tm × Tm)) := ex (ps.map pairNode)

theorem decode_pairsValue (ps : List (Tm × Tm)) : decodePairs (pairsValue ps) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [pairsValue, decodePairs, ex, flds, fieldsToList, pairOf, pairNode, List.mapM_cons] at ih ⊢
    rw [ih]; rfl

theorem typePairs_closed (S : TypeSubst) : pairsClosed (encTypeSubst S) = true := by
  simp [pairsClosed, encTypeSubst, List.all_eq_true, encTy_supported,
    tyvarT, ex, flds, sym, str, Term.supportedAt, Term.Fields.supportedAt]

theorem termPairs_closed (es : Entries) : pairsClosed (termPairs es) = true := by
  simp [pairsClosed, termPairs, List.all_eq_true, encVar_supported, encCT_supported]

private theorem elems_ex (xs : List Tm) : listElems (ex xs) = some xs := by
  change fieldsAtZero (flds xs) = some xs
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [fieldsAtZero, flds, ih]

private theorem each_pair (tag : String) (ps : List (Tm × Tm)) (σ : Subst Nat Tm) :
    eachJudgments (pairsValue ps) 5 (pjd tag [pv 5]) σ =
      some (ps.map (fun p => jd tag [pairNode p])) := by
  simp only [eachJudgments, pairsValue, elems_ex, Option.bind_some]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    rfl

def requests (tag : String) (ps : List (Tm × Tm)) (g p g' : Tm) : List Tm :=
  [jd "hol.thm" [g,p], givenTm (pairsValue ps)] ++
    ps.map (fun e => jd tag [pairNode e]) ++ [givenTm g']

def phaseRule (isType : Bool) := if isType then instTypeRule else instRule
def pairTag (isType : Bool) := if isType then "hol.type-pair" else "hol.inst-pair"

private theorem instance_of_checks (isType : Bool) (fr : Frame) (ps : List (Tm × Tm))
    (g p g' p' : Tm) (hi : imageOfOk g' (pairsValue ps) g = true)
    (hc : substVal (pairsValue ps) p = some p') :
    (phaseRule isType).instance fr [g,p,pairsValue ps,g',p'] =
      some (requests (pairTag isType) ps g p g', jd "hol.thm" [g',p']) := by
  let σ := substOf [g,p,pairsValue ps,g',p']
  have he := each_pair (pairTag isType) ps σ
  have v0 : (pv 0).inst σ = some g := rfl
  have v1 : (pv 1).inst σ = some p := rfl
  have v2 : (pv 2).inst σ = some (pairsValue ps) := rfl
  have v3 : (pv 3).inst σ = some g' := rfl
  have v4 : (pv 4).inst σ = some p' := rfl
  have j0 : (thmJ (pv 0) (pv 1)).inst σ = some (jd "hol.thm" [g,p]) := rfl
  have j1 : (thmJ (pv 3) (pv 4)).inst σ = some (jd "hol.thm" [g',p']) := rfl
  have s2 : (givenPat (pv 2)).inst σ = some (givenTm (pairsValue ps)) := rfl
  have s3 : (givenPat (pv 3)).inst σ = some (givenTm g') := rfl
  dsimp only [σ] at v0 v1 v2 v3 v4 j0 j1 s2 s3 he
  cases isType <;>
    simp only [phaseRule, instTypeRule, instRule, Rule.instance, Rule.kinds, Premise.kind,
      List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Bool.false_eq_true,
      ite_false, ite_true, instKinds, instAll, j0, j1, v0, v1, v2, v3, v4, s2, s3, hi,hc,
      Option.bind_some, instPairJ, typePairJ] <;>
    simp only [pairTag, Bool.false_eq_true, ite_false, ite_true] at he <;>
    rw [he] <;> rfl

/-- The term substitution rule alone; no type phase or signature conditions
are required to instantiate it from its actual computational checks. -/
theorem term_instance_of_checks (fr : Frame) (ps : List (Tm × Tm)) (g p g' p' : Tm)
    (hi : imageOfOk g' (pairsValue ps) g = true) (hc : substVal (pairsValue ps) p = some p') :
    instRule.instance fr [g,p,pairsValue ps,g',p'] =
      some (requests "hol.inst-pair" ps g p g', jd "hol.thm" [g',p']) :=
  instance_of_checks false fr ps g p g' p' hi hc

/-- Every representation of the input hypothesis set can be used, including
unsorted lists with repeated terms. Membership in the output is extensional. -/
theorem image_on_list (ps : List (Tm × Tm)) (closed : pairsClosed ps = true)
    (xs : List Tm) (hclosed : ∀ t ∈ xs, Term.supportedAt 0 t = true) :
    imageOfOk (setT (xs.map (substT ps))) (pairsValue ps) (setT xs) = true := by
  simp [imageOfOk, decode_pairsValue, setMembers_setT, closed, List.all_eq_true]
  exact ⟨hclosed,fun x hx => ⟨x,hx,rfl⟩⟩

def typeStep (S : TypeSubst) (t : CanonicalTerm) :=
  (TypeCorrectTermSubstitution.ofTypes S).apply t

/-- Domain on which the transmitted names and types distinguish the keys
matched by both kernel computations. -/
def InDomain (op : String → TypeOp) (S : TypeCorrectTermSubstitution) (t : CanonicalTerm) : Prop :=
  AnnotOverSig op t.term ∧ PostVars op S.raw.types t.term

private theorem typeAction (op : String → TypeOp) (S : TypeCorrectTermSubstitution)
    (ht : TypeSubstGlobal S.raw.types) (t : CanonicalTerm) (h : InDomain op S t) :
    substT (encTypeSubst S.raw.types) (encCT t) = encCT (typeStep S.raw.types t) :=
  substAt_encDB_types op S.raw.types ht t.term 0 h.1

private theorem termAction (op : String → TypeOp) (S : TypeCorrectTermSubstitution)
    (hk : KeysOver op S.raw.entries) (t : CanonicalTerm) (h : InDomain op S t) :
    substT (termPairs S.raw.entries) (encCT (typeStep S.raw.types t)) = encCT (S.apply t) :=
  termPhase op S.raw hk t.term 0 h.2

private theorem map_action {α : Type} (f g : α → Tm) (ps : List (Tm × Tm)) (xs : List α)
    (h : ∀ x ∈ xs, substT ps (f x) = g x) :
    (xs.map f).map (substT ps) = xs.map g := by
  rw [List.map_map]; apply List.map_congr_left; exact h

/-- The two installed rules on independently computed source results. All
maplet children are requested in order, even when the matched key is unused.
The same input axiom set belongs to the source result. -/
theorem primitive_instances (op : String → TypeOp) (S : TypeCorrectTermSubstitution)
    (ht : TypeSubstGlobal S.raw.types) (hk : KeysOver op S.raw.entries)
    (fr : Frame) (input : Theorem) (hs : List CanonicalTerm)
    (hmem : ∀ x, x ∈ hs ↔ x ∈ input.sequent.hyp)
    (hd : ∀ t ∈ input.sequent.concl :: hs, InDomain op S t) :
    let prior := input.sequent.concl
    let mid := typeStep S.raw.types
    let g₀ := setT (hs.map encCT)
    let g₁ := setT (hs.map (fun x => encCT (mid x)))
    let g₂ := setT (hs.map (fun x => encCT (S.apply x)))
    let τ := encTypeSubst S.raw.types
    let θ := termPairs S.raw.entries
    ∃ out, checkPrimitive (.subst S input) = some out ∧
      out.axioms = input.axioms ∧ EncSet g₂ out.sequent.hyp ∧
      instTypeRule.instance fr [g₀,encCT prior,pairsValue τ,g₁,encCT (mid prior)] =
        some (requests "hol.type-pair" τ g₀ (encCT prior) g₁, jd "hol.thm" [g₁,encCT (mid prior)]) ∧
      instRule.instance fr [g₁,encCT (mid prior),pairsValue θ,g₂,encCT out.sequent.concl] =
        some (requests "hol.inst-pair" θ g₁ (encCT (mid prior)) g₂, jd "hol.thm" [g₂,encCT out.sequent.concl]) := by
  dsimp only
  let mid := typeStep S.raw.types
  have dc := hd input.sequent.concl (by simp)
  have dh (t : CanonicalTerm) (h : t ∈ hs) := hd t (by simp [h])
  have htMap := map_action encCT (fun t => encCT (mid t)) (encTypeSubst S.raw.types) hs
    (fun t h => typeAction op S ht t (dh t h))
  have hmMap := map_action (fun t => encCT (mid t)) (fun t => encCT (S.apply t))
    (termPairs S.raw.entries) hs (fun t h => termAction op S hk t (dh t h))
  have hi₁ := image_on_list _ (typePairs_closed S.raw.types) (hs.map encCT)
    (by simpa using fun (x : CanonicalTerm) (_ : x ∈ hs) => encCT_supported x)
  have hi₂ := image_on_list _ (termPairs_closed S.raw.entries) (hs.map (fun x => encCT (mid x)))
    (by simpa using fun (x : CanonicalTerm) (_ : x ∈ hs) => encCT_supported (mid x))
  rw [htMap] at hi₁
  rw [hmMap] at hi₂
  refine ⟨substituteTheorem S input, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨_, setMembers_setT _, ?_⟩
    intro x
    change x ∈ hs.map (fun t => encCT (S.apply t)) ↔ ∃ z ∈ input.sequent.hyp.image S.apply, encCT z = x
    simp only [List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨a,ha,e⟩; exact ⟨_,⟨a,(hmem _).mp ha,rfl⟩,e⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,e⟩; exact ⟨a,(hmem _).mpr ha,e⟩
  · apply instance_of_checks true _ _ _ _ _ _ hi₁
    simp [substVal, decode_pairsValue, typePairs_closed, encCT_supported, typeAction op S ht _ dc]
  · apply instance_of_checks false _ _ _ _ _ _ hi₂
    change substVal _ _ = some (encCT (S.apply input.sequent.concl))
    simp [substVal, decode_pairsValue, termPairs_closed, encCT_supported, termAction op S hk _ dc]

mutual
private theorem emptyAt (d : Nat) : ∀ t : Tm, substAt [] d t = t
  | .idx _ => rfl
  | .node h fs => by
      change Term.node h (substFields [] d fs) = _
      rw [emptyFields d fs]
private theorem emptyFields (d : Nat) : ∀ fs : Fields Head, substFields [] d fs = fs
  | .nil => rfl
  | .cons e t rest => by simp only [substFields,emptyAt (d+e) t,emptyFields d rest]
end

/-- The article reader skips an empty phase by reusing the original child;
the nonempty branch is the installed rule. -/
def ReaderPhase (isType : Bool) (fr : Frame) (ps : List (Tm × Tm))
    (g p g' p' : Tm) : Prop :=
  match ps with
  | [] => g' = g ∧ p' = p
  | _ :: _ => (phaseRule isType).instance fr [g,p,pairsValue ps,g',p'] =
      some (requests (pairTag isType) ps g p g', jd "hol.thm" [g',p'])

private theorem readerPhase_of_actions (isType : Bool) (fr : Frame) (ps : List (Tm × Tm))
    (xs ys : List Tm) (p p' : Tm)
    (action : substT ps p = p') (hypAction : xs.map (substT ps) = ys)
    (hi : (phaseRule isType).instance fr [setT xs,p,pairsValue ps,setT ys,p'] =
      some (requests (pairTag isType) ps (setT xs) p (setT ys), jd "hol.thm" [setT ys,p'])) :
    ReaderPhase isType fr ps (setT xs) p (setT ys) p' := by
  cases ps with
  | nil =>
    have idMap : xs.map (substT []) = xs := by
      rw [show substT [] = id from funext (emptyAt 0)]
      simp
    exact ⟨congrArg setT (hypAction.symm.trans idMap), action.symm.trans (emptyAt 0 p)⟩
  | cons => exact hi

/-- The same correspondence with the reader's zero/one/two-rule schedule.
The hypotheses can be enumerated in any order, with duplicate occurrences. -/
theorem reader_primitive (op : String → TypeOp) (S : TypeCorrectTermSubstitution)
    (ht : TypeSubstGlobal S.raw.types) (hk : KeysOver op S.raw.entries)
    (fr : Frame) (input : Theorem) (hs : List CanonicalTerm)
    (hmem : ∀ x, x ∈ hs ↔ x ∈ input.sequent.hyp)
    (hd : ∀ t ∈ input.sequent.concl :: hs, InDomain op S t) :
    let prior := input.sequent.concl
    let mid := typeStep S.raw.types
    let g₀ := setT (hs.map encCT)
    let g₁ := setT (hs.map (fun x => encCT (mid x)))
    let g₂ := setT (hs.map (fun x => encCT (S.apply x)))
    ∃ out, checkPrimitive (.subst S input) = some out ∧
      out.axioms = input.axioms ∧ EncSet g₂ out.sequent.hyp ∧
      ReaderPhase true fr (encTypeSubst S.raw.types) g₀ (encCT prior) g₁ (encCT (mid prior)) ∧
      ReaderPhase false fr (termPairs S.raw.entries) g₁ (encCT (mid prior)) g₂ (encCT out.sequent.concl) := by
  obtain ⟨out,h,ha,hg,hi₁,hi₂⟩ := primitive_instances op S ht hk fr input hs hmem hd
  refine ⟨out,h,ha,hg,?_,?_⟩
  have hc := hd input.sequent.concl (by simp)
  have hh (t : CanonicalTerm) (mem : t ∈ hs) := hd t (by simp [mem])
  · apply readerPhase_of_actions _ _ _ _ _ _ _ _ _ hi₁
    · exact typeAction op S ht _ hc
    · exact map_action _ _ _ hs fun x hx => typeAction op S ht _ (hh x hx)
  · change some (substituteTheorem S input) = some out at h
    cases Option.some.inj h
    apply readerPhase_of_actions _ _ _ _ _ _ _ _ _ hi₂
    · exact termAction op S hk _ (hd _ (by simp))
    · exact map_action _ _ _ hs fun x hx => termAction op S hk _ (hd _ (by simp [hx]))

/-- Execute the reader's phase in the installed article logic. Data children
and pair checks are explicit premises. No premise asserts the result. -/
theorem ReaderPhase.derive {isType : Bool} {fr : Frame} {ps : List (Tm × Tm)} {g p g' p' : Tm}
    (phase : ReaderPhase isType fr ps g p g' p') (lib : List Tm)
    (prior : Derivable (presOf (articleEnv 4) fr) lib (jd "hol.thm" [g,p]))
    (data : ps ≠ [] → ∀ j ∈ givenTm (pairsValue ps) ::
        (ps.map (fun x => jd (pairTag isType) [pairNode x]) ++ [givenTm g']),
        Derivable (presOf (articleEnv 4) fr) lib j) :
    Derivable (presOf (articleEnv 4) fr) lib (jd "hol.thm" [g',p']) := by
  cases ps with
  | nil =>
    obtain ⟨rfl,rfl⟩ := phase
    exact prior
  | cons head tail =>
    have w : (phaseRule isType).instance fr [g,p,pairsValue (head :: tail),g',p'] =
      some (requests (pairTag isType) (head :: tail) g p g', jd "hol.thm" [g',p']) := phase
    let name := if isType then "hol:INST_TYPE" else "hol:INST"
    have installed : articleEnv 4 name = some (phaseRule isType) := by cases isType <;> rfl
    apply Derivable.rule (r := name) (a := [g,p,pairsValue (head :: tail),g',p'])
    · simpa only [presOf,installed] using w
    · intro j hj _
      simp only [requests,List.cons_append,List.nil_append,List.mem_cons] at hj
      rcases hj with rfl | rest
      · exact prior
      · exact data (by simp) _ (by simpa only [List.mem_cons] using rest)

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution
