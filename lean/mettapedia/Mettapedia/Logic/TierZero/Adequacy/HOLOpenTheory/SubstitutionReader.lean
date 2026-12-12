module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Substitution

/-! The article reader discards an entry if its key occurs later, retains the
relative order of the surviving entries, and can leave an explicit identity.
OpenTheory folds insertions left to right and erases identities. These are
different lists with the same simultaneous action. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Reader
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework

variable {K V : Type} [DecidableEq K]

/-- The order and test of the reader's `ot:last-wins`. -/
def lastWins : List (K × V) → List (K × V)
  | [] => []
  | p :: ps =>
    if p.1 ∈ ps.map Prod.fst then lastWins ps else p :: lastWins ps

private def first (k : K) : List (K × V) → Option V
  | [] => none
  | p :: ps => if p.1 = k then some p.2 else first k ps

private theorem first_none (k : K) (ps : List (K × V)) :
    first k ps = none ↔ k ∉ ps.map Prod.fst := by
  induction ps with
  | nil => simp [first]
  | cons p ps ih =>
    by_cases h : p.1 = k
    · simp [first,h]
    · simp [first,h,ih,Ne.symm h]

private theorem first_append (k : K) (xs ys : List (K × V)) :
    first k (xs ++ ys) = (first k xs).orElse (fun _ => first k ys) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : p.1 = k <;> simp [first,h,ih]

private theorem winner (k : K) (xs : List (K × V)) :
    first k (lastWins xs) = first k xs.reverse := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [lastWins, List.reverse_cons, first_append]
    by_cases tail : p.1 ∈ ps.map Prod.fst
    · simp only [tail,ite_true,ih]
      by_cases h : p.1 = k
      · have present : first k ps.reverse ≠ none := by
          intro missing
          have := (first_none _ _).mp missing
          apply this
          rw [List.map_reverse, List.mem_reverse, ← h]
          exact tail
        cases e : first k ps.reverse with
        | none => exact (present e).elim
        | some => rfl
      · cases first k ps.reverse <;> simp [first,h]
    · simp only [tail,ite_false,first,ih]
      by_cases h : p.1 = k
      · have absent : first k ps.reverse = none := (first_none _ _).mpr (by simpa [← List.map_reverse, ← h] using tail)
        simp [absent,h]
      · cases first k ps.reverse <;> simp [h]

/-- Commuting termination of the reader's normalization with key/value
encoding. Key reflection need hold only for entries in this article. -/
theorem encode_lastWins {K' V' : Type} [DecidableEq K'] (key : K → K') (value : V → V')
    (xs : List (K × V)) (inj : ∀ a ∈ xs, ∀ b ∈ xs, key a.1 = key b.1 → a.1 = b.1) :
    lastWins (xs.map (Prod.map key value)) = (lastWins xs).map (Prod.map key value) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have eqTest : key p.1 ∈ (ps.map (Prod.map key value)).map Prod.fst ↔ p.1 ∈ ps.map Prod.fst := by
      simp only [List.mem_map,exists_exists_and_eq_and]
      constructor
      · rintro ⟨b,hb,h⟩; exact ⟨b,hb,inj b (by simp [hb]) p (by simp) h⟩
      · rintro ⟨b,hb,h⟩; exact ⟨b,hb,congrArg key h⟩
    simp only [List.map_cons,lastWins,Prod.map_fst,eqTest]
    rw [ih (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))]
    split <;> rfl

scoped instance sourceVarDecEq : DecidableEq SourceVar := fun x y =>
  decidable_of_iff (sourceVarSame x y = true) (sourceVarSame_eq_true_iff x y)

private theorem type_lookup (es : List (Name × Ty)) (n : Name) :
    (TypeSubst.mk es).lookup n = first n es := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    by_cases e : p.1 = n
    · simp [TypeSubst.lookup,List.lookup,first,e]
    · have h : (n == p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simpa [TypeSubst.lookup,List.lookup,first,e,h] using ih

private theorem term_lookup (τ : TypeSubst) (es : Entries) (x : SourceVar) :
    (TermSubst.mk τ es).lookup x = first x es := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    by_cases e : p.1 = x
    · simp [TermSubst.lookup,TermSubst.keySame,first,e]
    · have h : sourceVarSame p.1 x = false := Bool.eq_false_iff.mpr (fun z => e ((sourceVarSame_eq_true_iff _ _).mp z))
      simpa [TermSubst.lookup,TermSubst.keySame,first,h,e] using ih

private theorem source_type_var (es : List (Name × Ty)) (n : Name) :
    (TypeSubst.ofList es).apply (.var n) = (first n es.reverse).getD (.var n) := by
  induction es using List.reverseRecOn with
  | nil => simp [TypeSubst.ofList, first]
  | append_singleton ps p ih =>
    obtain ⟨k,v⟩ := p
    rw [TypeSubst.ofList_append_singleton,List.reverse_append]
    by_cases h : n = k
    · subst k; rw [TypeSubst.apply_insert_same]; simp [first]
    · rw [TypeSubst.apply_insert_ne _ _ h,ih]
      simp [first,Ne.symm h]

private theorem reader_type_var (es : List (Name × Ty)) (n : Name) :
    (TypeSubst.mk (lastWins es)).apply (.var n) = (TypeSubst.ofList es).apply (.var n) := by
  rw [TypeSubst.apply_var, type_lookup,winner,source_type_var]

mutual
theorem typeAction (es : List (Name × Ty)) : ∀ t : Ty,
    (TypeSubst.mk (lastWins es)).apply t = (TypeSubst.ofList es).apply t
  | .var n => reader_type_var es n
  | .op _ args => by rw [TypeSubst.apply_op,TypeSubst.apply_op,typeActions es args]
private theorem typeActions (es : List (Name × Ty)) : ∀ xs : List Ty,
    xs.map (TypeSubst.mk (lastWins es)).apply = xs.map (TypeSubst.ofList es).apply
  | [] => rfl
  | x :: xs => by simp only [List.map_cons,typeAction es x,typeActions es xs]
end

private def atVar (S : TermSubst) (x : SourceVar) : DBTerm :=
  ((S.lookup x).map (fun r => r.canonical.term)).getD (.free x)

private theorem at_insert_same (S : TermSubst) (x : SourceVar) (r : CheckedSourceTerm) :
    atVar (S.insert x r) x = r.canonical.term := by
  rw [atVar,TermSubst.lookup_insert_same]
  split
  · rename_i h
    have eq := (SourceTerm.same_eq_true_iff _ _).mp h
    simp [CheckedSourceTerm.canonical,eq,SourceTerm.toDB,boundIndex]
  · rfl

private theorem first_erase (es : Entries) (k x : SourceVar) (h : x ≠ k) :
    first x (TermSubst.eraseKey k es) = first x es := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    by_cases e : p.1 = k
    · have hk := (sourceVarSame_eq_true_iff _ _).mpr e
      have ne : p.1 ≠ x := fun z => h (z.symm.trans e)
      simpa [TermSubst.eraseKey,TermSubst.keySame,hk,first,ne] using ih
    · have hk : sourceVarSame p.1 k = false := Bool.eq_false_iff.mpr (fun z => e ((sourceVarSame_eq_true_iff _ _).mp z))
      simp [TermSubst.eraseKey, TermSubst.keySame,hk,first] at ih ⊢
      rw [ih]

private theorem at_insert_ne (S : TermSubst) (k x : SourceVar) (r : CheckedSourceTerm) (h : x ≠ k) :
    atVar (S.insert k r) x = atVar S x := by
  cases S with
  | mk τ es =>
    unfold atVar TermSubst.insert
    split <;> simp only [term_lookup, first, Ne.symm h, ite_false,first_erase _ _ _ h]

private theorem source_term_var (τ : TypeSubst) (es : Entries) (x : SourceVar) :
    atVar (TermSubst.ofList τ es) x = ((first x es.reverse).map (fun r => r.canonical.term)).getD (.free x) := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih =>
    obtain ⟨k,v⟩ := p
    rw [TermSubst.ofList_append_singleton,List.reverse_append]
    by_cases h : x = k
    · subst k; simp [at_insert_same,first]
    · rw [at_insert_ne _ _ _ _ h,ih]
      simp [first,Ne.symm h]

/-- The executable term substitution that uses the reader's surviving
maplets. Its first-match lookup implements the source's last-write convention,
even when the winning maplet is an exact identity. -/
def retained (ts : List (Name × Ty)) (es : Entries) : TermSubst :=
  ⟨⟨lastWins ts⟩,lastWins es⟩

/-- All indices, binders, replacements and annotations agree. No distinct-key
or nonidentity hypothesis is required of the source lists. -/
theorem termAction (ts : List (Name × Ty)) (es : Entries) : ∀ t : DBTerm,
    (retained ts es).applyDB t = (TermSubst.ofList (TypeSubst.ofList ts) es).applyDB t
  | .bound _ => by simp
  | .const c a => by simp [retained,typeAction]
  | .app f x => by simp only [TermSubst.applyDB_app,termAction ts es f,termAction ts es x]
  | .abs ty b => by
    simp only [TermSubst.applyDB_abs,termAction ts es b,TermSubst.ofList_types]
    rw [show (retained ts es).types = ⟨lastWins ts⟩ from rfl,typeAction]
  | .free x => by
    let y := (TypeSubst.ofList ts).applyVar x
    have eq : (retained ts es).types.applyVar x = y := by
      simp [retained,y,TypeSubst.applyVar,typeAction]
    have eq' : (TermSubst.ofList (TypeSubst.ofList ts) es).types.applyVar x = y := by
      rw [TermSubst.ofList_types]
    have at_free (S : TermSubst) : S.applyDB (.free x) = atVar S (S.types.applyVar x) := by
      unfold atVar
      rw [TermSubst.applyDB]
      cases S.lookup (S.types.applyVar x) <;> rfl
    rw [at_free,at_free,eq,eq',source_term_var,atVar,retained,term_lookup,winner]

private theorem mem_of_lastWins (x : K × V) (xs : List (K × V)) (hm : x ∈ lastWins xs) :
    x ∈ xs := by
  induction xs with
  | nil => exact hm
  | cons p ps ih =>
    rw [lastWins] at hm
    split at hm
    · exact List.mem_cons_of_mem _ (ih hm)
    · rcases List.mem_cons.mp hm with e | e
      · simp [e]
      · exact List.mem_cons_of_mem _ (ih e)

private theorem first_of_mem (x : K × V) (xs : List (K × V)) (hm : x ∈ lastWins xs) :
    first x.1 (lastWins xs) = some x.2 := by
  induction xs with
  | nil => cases hm
  | cons p ps ih =>
    rw [lastWins] at hm ⊢
    split at hm
    · rename_i h; simp only [h,ite_true]; exact ih hm
    · rename_i h; simp only [h,ite_false,first]
      rcases List.mem_cons.mp hm with rfl | m
      · simp
      · have d : p.1 ≠ x.1 := fun e => h (List.mem_map.mpr ⟨_,mem_of_lastWins x ps m,e.symm⟩)
        simp only [d,ite_false,ih m]

/-- Every surviving reader pair has a type-correct witness when the stock
substitution is admitted. This covers a final identity which stock erases. -/
theorem retained_typeCorrect (ts : List (Name × Ty)) (es : Entries)
    (h : (TermSubst.ofList (TypeSubst.ofList ts) es).TypeCorrect) :
    (retained ts es).TypeCorrect := by
  let S := TermSubst.ofList (TypeSubst.ofList ts) es
  intro p hp
  have found := first_of_mem p es hp
  rw [winner] at found
  have acted := source_term_var (TypeSubst.ofList ts) es p.1
  rw [found] at acted
  change atVar S p.1 = p.2.canonical.term at acted
  have ht : (atVar S p.1).inferType [] = some p.1.ty := by
    unfold atVar
    cases hv : S.lookup p.1 with
    | none => simp [DBTerm.inferType]
    | some r =>
      change r.canonical.term.inferType [] = some p.1.ty
      rw [r.canonical.checked]
      exact congrArg some (TermSubst.typeCorrect_lookup h hv)
  rw [acted,p.2.canonical.checked] at ht
  exact Option.some.inj ht

theorem encoded_types (ts : List (Name × Ty)) (h : TypeSubstGlobal ⟨ts⟩) :
    lastWins (encTypeSubst ⟨ts⟩) = encTypeSubst ⟨lastWins ts⟩ := by
  apply encode_lastWins (fun n : Name => tyvarT n.component) encTy
  intro a ha b hb eq
  exact (tyvarT_inj (h a ha) (h b hb)).mp eq

theorem encoded_terms (op : String → TypeOp) (es : Entries) (h : KeysOver op es) :
    lastWins (termPairs es) = termPairs (lastWins es) := by
  apply encode_lastWins encVar (fun r : CheckedSourceTerm => encCT r.canonical)
  intro a ha b hb e
  exact (sourceVarSame_eq_true_iff _ _).mp ((encVar_eq_iff op (h a ha) (h b hb)).mp e)

/-- Concrete reader normalization on the encoded lists, followed by both
LogicalFramework substitution computations; the right hand side folds the original
source lists using OpenTheory's own constructors. -/
theorem article_twoPhases (op : String → TypeOp) (ts : List (Name × Ty)) (es : Entries)
    (ht : TypeSubstGlobal ⟨ts⟩) (hk : KeysOver op es) (t : DBTerm) (d : Nat)
    (ha : AnnotOverSig op t) (hf : PostVars op (retained ts es).types t) :
    substAt (lastWins (termPairs es)) d (substAt (lastWins (encTypeSubst ⟨ts⟩)) d (encDB t)) =
      encDB ((TermSubst.ofList (TypeSubst.ofList ts) es).applyDB t) := by
  rw [encoded_types ts ht,encoded_terms op es hk,← termAction ts es t]
  apply twoPhases op (retained ts es) _ _ _ _ ha hf
  · exact fun a h => ht a (mem_of_lastWins a ts h)
  · exact fun a h => hk a (mem_of_lastWins a es h)

/-- The newer article reader and the independently admitted OpenTheory
primitive reach the same theorem observation. Both actual LogicalFramework rules, and
the skip of either empty phase, use the reader's surviving pair order. -/
theorem article_primitive (op : String → TypeOp) (ts : List (Name × Ty)) (es : Entries)
    (ht : TypeSubstGlobal ⟨ts⟩) (hk : KeysOver op es)
    (ok : (TermSubst.ofList (TypeSubst.ofList ts) es).TypeCorrect)
    (fr : Frame) (input : Theorem) (hs : List CanonicalTerm)
    (hm : ∀ x, x ∈ hs ↔ x ∈ input.sequent.hyp)
    (hd : ∀ t ∈ input.sequent.concl :: hs,
      AnnotOverSig op t.term ∧ PostVars op (retained ts es).types t.term) :
    let S : TypeCorrectTermSubstitution := ⟨TermSubst.ofList (TypeSubst.ofList ts) es,ok⟩
    let mid := typeStep (TypeSubst.ofList ts)
    let g₀ := setT (hs.map encCT)
    let g₁ := setT (hs.map (fun x => encCT (mid x)))
    let g₂ := setT (hs.map (fun x => encCT (S.apply x)))
    ∃ out, checkPrimitive (.subst S input) = some out ∧
      out.axioms = input.axioms ∧ EncSet g₂ out.sequent.hyp ∧
      ReaderPhase true fr (lastWins (encTypeSubst ⟨ts⟩)) g₀ (encCT input.sequent.concl)
        g₁ (encCT (mid input.sequent.concl)) ∧
      ReaderPhase false fr (lastWins (termPairs es)) g₁ (encCT (mid input.sequent.concl))
        g₂ (encCT out.sequent.concl) := by
  let S : TypeCorrectTermSubstitution := ⟨TermSubst.ofList (TypeSubst.ofList ts) es,ok⟩
  let R : TypeCorrectTermSubstitution := ⟨retained ts es,retained_typeCorrect ts es ok⟩
  have act : R.apply = S.apply := by
    funext x
    apply CanonicalTerm.ext_term
    exact termAction ts es x.term
  have mid : typeStep R.raw.types = typeStep (TypeSubst.ofList ts) := by
    funext x
    apply CanonicalTerm.ext_term
    exact termAction ts [] x.term
  have ch : checkPrimitive (.subst R input) = checkPrimitive (.subst S input) := by
    change some (substituteTheorem R input) = some (substituteTheorem S input)
    simp only [substituteTheorem, TypeCorrectTermSubstitution.applyHypotheses,act]
  have hx := reader_primitive op R (fun a h => ht a (mem_of_lastWins a ts h))
    (fun a h => hk a (mem_of_lastWins a es h)) fr input hs hm hd
  dsimp only at hx ⊢
  rw [ch,act,mid] at hx
  rw [encoded_types ts ht,encoded_terms op es hk]
  exact hx

/-- A raw LogicalFramework pair list is first-match. Writing it in reverse order
makes the stock article decoder select the same winner for each key. -/
def articleTypeMap (s : TypeSubst) := TypeSubst.ofList s.entries.reverse

mutual
private theorem articleTypeAction (s : TypeSubst) : ∀ t : Ty,
    (articleTypeMap s).apply t = s.apply t
  | .var n => by
    rw [articleTypeMap,source_type_var,List.reverse_reverse,TypeSubst.apply_var]
    cases s with | mk es => rw [type_lookup es n]
  | .op _ args => by rw [TypeSubst.apply_op,TypeSubst.apply_op,articleTypesAction s args]
private theorem articleTypesAction (s : TypeSubst) : ∀ ts : List Ty,
    ts.map (articleTypeMap s).apply = ts.map s.apply
  | [] => rfl
  | t :: ts => by simp only [List.map_cons,articleTypeAction s t,articleTypesAction s ts]
end

def articleMap (s : TermSubst) := TermSubst.ofList (articleTypeMap s.types) s.entries.reverse

private theorem insert_typed (s : TermSubst) (k : SourceVar) (v : CheckedSourceTerm)
    (hs : s.TypeCorrect) (hv : v.ty = k.ty) : (s.insert k v).TypeCorrect := by
  intro p hp
  unfold TermSubst.insert at hp
  split at hp
  · exact hs p (List.mem_filter.mp hp).1
  · rcases List.mem_cons.mp hp with rfl | m
    · exact hv
    · exact hs p (List.mem_filter.mp m).1

theorem fold_typed (es : Entries) (good : ∀ e ∈ es, e.2.ty = e.1.ty)
    (s : TermSubst) (h : s.TypeCorrect) :
    (es.foldl (fun acc e => acc.insert e.1 e.2) s).TypeCorrect := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    exact ih (fun z hz => good z (by simp [hz])) _ (insert_typed s _ _ h (good e (by simp)))

def articleSubst (s : TypeCorrectTermSubstitution) : TypeCorrectTermSubstitution :=
  ⟨articleMap s.raw, fold_typed s.raw.entries.reverse
    (fun p hp => s.typeCorrect p (List.mem_reverse.mp hp)) _ (by simp [TermSubst.TypeCorrect])⟩

private theorem articleDB (s : TermSubst) : ∀ t, (articleMap s).applyDB t = s.applyDB t
  | .const c a => by simp [articleMap,articleTypeAction]
  | .bound _ => by simp
  | .abs ty t => by
    rw [TermSubst.applyDB_abs,TermSubst.applyDB_abs,articleDB s t]
    simp [articleMap,articleTypeAction]
  | .app f x => by simp only [TermSubst.applyDB_app,articleDB s f,articleDB s x]
  | .free x => by
    have act (r : TermSubst) : r.applyDB (.free x) = atVar r (r.types.applyVar x) := by
      unfold atVar; rw [TermSubst.applyDB]; cases r.lookup (r.types.applyVar x) <;> rfl
    rw [act,act]
    have k : (articleMap s).types.applyVar x = s.types.applyVar x := by
      simp [articleMap,TypeSubst.applyVar,articleTypeAction]
    rw [k,articleMap,source_term_var,List.reverse_reverse,atVar]
    cases s with | mk tys es => rw [term_lookup]

/-- Reflection can produce an ordinary stock article substitution, including
when a submitted raw rule uses repeated keys in first-match order. -/
theorem articleSubst_checks (s : TypeCorrectTermSubstitution) (input : Theorem) :
    checkPrimitive (.subst (articleSubst s) input) = checkPrimitive (.subst s input) := by
  have act : (articleSubst s).apply = s.apply := by
    funext x; apply CanonicalTerm.ext_term
    exact articleDB s.raw x.term
  change some (substituteTheorem (articleSubst s) input) = some (substituteTheorem s input)
  simp only [substituteTheorem, TypeCorrectTermSubstitution.applyHypotheses,act]

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Reader

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Reader
open Mettapedia.Logic.TierZero.LogicalFramework Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.OpenTheory

/-- After applying the type map, the article reader keeps a term pair exactly
when its key occurs in a hypothesis or in the conclusion. -/
def usedPairs (ps : List (Tm × Tm)) (observed : List Tm) :=
  ps.filter (fun pair => observed.any (occursIn pair.1))

private theorem lookup_filter (keep : Tm → Bool) (d : Nat) (t : Tm)
    (all : ∀ x : Tm, Term.lift 0 d x = t → keep x = true) (ps : List (Tm × Tm)) :
    lookupAt (ps.filter (fun p => keep p.1)) d t = lookupAt ps d t := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    by_cases hit : Term.lift 0 d x = t
    · simp [lookupAt,hit,all x hit]
    · cases retained : keep x <;>
        simpa [lookupAt,hit,retained] using ih

mutual
private theorem subst_filter (ps : List (Tm × Tm)) (keep : Tm → Bool) (d : Nat) (t : Tm)
    (all : ∀ k, occursAt k d t = true → keep k = true) :
    substAt (ps.filter (fun p => keep p.1)) d t = substAt ps d t := by
  cases t with
  | idx i =>
    simp only [substAt]
    rw [lookup_filter keep d _ (fun k h => all k (by simp [occursAt,h]))]
  | node h fs =>
    have head := lookup_filter keep d (.node h fs)
      (fun k eq => all k (by simp [occursAt,eq])) ps
    simp only [substAt,head]
    cases lookupAt ps d (.node h fs) with
    | some => rfl
    | none =>
      exact congrArg (Term.node h) (fields_filter ps keep d fs (fun k hk => all k (by simp [occursAt,hk])))
private theorem fields_filter (ps : List (Tm × Tm)) (keep : Tm → Bool) (d : Nat) (fs : Fields Head)
    (all : ∀ k, occursFields k d fs = true → keep k = true) :
    substFields (ps.filter (fun p => keep p.1)) d fs = substFields ps d fs := by
  cases fs with
  | nil => rfl
  | cons e t tail =>
    simp only [substFields]
    rw [subst_filter ps keep (d+e) t (fun k h => all k (by simp [occursFields,h])),
      fields_filter ps keep d tail (fun k h => all k (by simp [occursFields,h]))]
end

/-- Pruning preserves simultaneous capture-avoiding substitution on every
observed term. Operands of unused pairs are arbitrary, including ill-typed
ones. A retained pair still needs the kernel's independent typing proof. -/
theorem usedPairs_preserves (ps : List (Tm × Tm)) (observed : List Tm) {t : Tm} (mem : t ∈ observed) :
    substT (usedPairs ps observed) t = substT ps t :=
  subst_filter ps (fun k => observed.any (occursIn k)) 0 t
    (fun _ occurrence => List.any_eq_true.mpr ⟨t,mem,occurrence⟩)

/-- The used-pair optimization in the live reader computes the exact stock
raw term image for every post-type term that it observes. There is no global
well-typedness premise on the input map. -/
theorem article_used_twoPhases (op : String → TypeOp)
    (ts : List (Name × Ty)) (es : Entries)
    (ht : TypeSubstGlobal ⟨ts⟩) (hk : KeysOver op es) (t : DBTerm)
    (ha : AnnotOverSig op t) (hf : PostVars op (retained ts es).types t) (observed : List Tm)
    (mem : substT (lastWins (encTypeSubst ⟨ts⟩)) (encDB t) ∈ observed) :
    substT (usedPairs (lastWins (termPairs es)) observed) (substT (lastWins (encTypeSubst ⟨ts⟩)) (encDB t)) =
      encDB ((TermSubst.ofList (TypeSubst.ofList ts) es).applyDB t) := by
  rw [usedPairs_preserves _ _ mem]
  exact article_twoPhases op ts es ht hk t 0 ha hf

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Reader
