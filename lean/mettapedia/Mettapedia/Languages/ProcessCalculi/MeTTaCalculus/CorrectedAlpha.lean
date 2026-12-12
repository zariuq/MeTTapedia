module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.CorrectedReduction

/-!
# The manuscript's alpha-equivalence is the closed form, on tame processes

`alpha_alphaEq` shows that the manuscript's renaming rule, closed under
equivalence and under every constructor position except a guard's pattern,
preserves the closed form. This module proves the converse for *tame*
processes: calculus syntax in which every guard has a pattern, a channel and a
continuation, and every pattern is guard-free (`alpha_of_alphaEq`). On tame
processes the two relations coincide (`alpha_iff_alphaEq`).

The proof renames every bound variable to a canonical name chosen by the depth
of its guard and its position in the guard's frame (`canon`). The renaming is
a chain of instances of the manuscript's rule, applied from the innermost guard
outward (`alpha_canon`), and the canonical process is a function of the closed
form alone (`canon_eq_named`).

Tameness is needed: a process may contain a code, which the closed form
cannot tell apart from a bound occurrence, so two processes can have the same
closed form without being related by renaming (`alphaEq_not_alpha_with_code`).

## References

- N. G. de Bruijn (1972), *"Lambda Calculus Notation with Nameless Dummies"*,
  Indagationes Mathematicae 34(5), 381–392 (canonical nameless closed form).
- M. J. Gabbay & A. M. Pitts (2002), *"A New Approach to Abstract Syntax with
  Variable Binding"*, Formal Aspects of Computing 13(3–5), 341–363;
  A. M. Pitts (2003), *"Nominal Logic"*, Information and Computation 186(2),
  165–193 (alpha-equivalence via freshness and name swapping).
- B. Aydemir, A. Charguéraud, B. C. Pierce, R. Pollack & S. Weirich (2008),
  *"Engineering Formal Metatheory"*, POPL 2008, 3–15 (locally nameless
  closing/opening and canonical renaming).
- L. G. Meredith & M. Radestock (2005), *"A Reflective Higher-Order Calculus"*,
  ENTCS 141(5), 49–67 (reflective guard binders `for(t <- x)k`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Corrected

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm
  (psubst pvars PSubst psubst_congr psubst_comp pcomp)

/-! ## Structural eliminators & tame processes -/

private theorem pattern_rec_mem {P : Pattern → Prop}
    (bvar : ∀ n, P (.bvar n))
    (fvar : ∀ x, P (.fvar x))
    (apply : ∀ c args, (∀ q ∈ args, P q) → P (.apply c args))
    (lambda : ∀ nm body, P body → P (.lambda nm body))
    (multiLambda : ∀ n nms body, P body → P (.multiLambda n nms body))
    (subst : ∀ body repl, P body → P repl → P (.subst body repl))
    (collection : ∀ ct elems rest, (∀ q ∈ elems, P q) → P (.collection ct elems rest))
    (p : Pattern) : P p :=
  Pattern.rec (motive_2 := fun ps => ∀ q ∈ ps, P q)
    bvar fvar apply lambda multiLambda subst collection
    (fun _ h => nomatch h)
    (fun _ _ hd tl _ m => (List.mem_cons.mp m).elim (· ▸ hd) (tl _)) p

mutual
/-- Calculus syntax whose guards have exactly three arguments and a
guard-free calculus pattern. -/
def tame : Pattern → Bool
  | .bvar _ => false
  | .fvar _ => true
  | .apply c args => if c = "MFor" then tameFor args else tameList args
  | .lambda _ _ => false
  | .multiLambda _ _ _ => false
  | .subst _ _ => false
  | .collection _ elems rest => rest.isNone && tameList elems
def tameList : List Pattern → Bool
  | [] => true
  | p :: ps => tame p && tameList ps
def tameFor : List Pattern → Bool
  | [t, x, k] => calcTerm t && guardFree t && tame x && tame k
  | _ => false
end

theorem tameList_iff (ps : List Pattern) : tameList ps = true ↔ ∀ p ∈ ps, tame p = true := by
  induction ps with
  | nil => simp [tameList]
  | cons p ps ih => simp [tameList, ih]

theorem tameFor_iff (args : List Pattern) :
    tameFor args = true ↔ ∃ t x k, args = [t, x, k] ∧ calcTerm t = true ∧ guardFree t = true ∧
      tame x = true ∧ tame k = true := by
  constructor
  · intro h
    match args, h with
    | [t, x, k], h =>
        simp only [tameFor, Bool.and_eq_true] at h
        exact ⟨t, x, k, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨t, x, k, rfl, h1, h2, h3, h4⟩
    simp [tameFor, h1, h2, h3, h4]

/-- A tame guard. -/
theorem tame_pFor {t x k : Pattern} :
    tame (pFor t x k) = true ↔ calcTerm t = true ∧ guardFree t = true ∧ tame x = true ∧ tame k = true := by
  simp [pFor, tame, tameFor, and_assoc]

/-- Canonical structural eliminator for tame processes: exposes only the four
admissible constructors (`fvar`, well-formed guard `pFor`, non-guard `apply`,
and rest-free `collection`). -/
private theorem tame_rec {P : ∀ p, tame p = true → Prop}
    (fvar : ∀ x, P (.fvar x) rfl)
    (guard : ∀ t x k (cT : calcTerm t = true) (fT : guardFree t = true)
      (tX : tame x = true) (tK : tame k = true),
      P x tX → P k tK → P (pFor t x k) (tame_pFor.mpr ⟨cT, fT, tX, tK⟩))
    (apply : ∀ c args (hne : c ≠ "MFor") (ha : ∀ q ∈ args, tame q = true),
      (∀ q (m : q ∈ args), P q (ha q m)) → P (.apply c args) (by simpa [tame, hne, tameList_iff] using ha))
    (collection : ∀ ct elems (he : ∀ q ∈ elems, tame q = true),
      (∀ q (m : q ∈ elems), P q (he q m)) → P (.collection ct elems none) (by simpa [tame, tameList_iff] using he))
    (p : Pattern) (hp : tame p = true) : P p hp := by
  induction p using pattern_rec_mem with
  | bvar _ | lambda _ _ _ | multiLambda _ _ _ _ | subst _ _ _ _ => simp [tame] at hp
  | fvar x => exact fvar x
  | apply c args ih =>
      by_cases h : c = "MFor"
      · subst h; simp only [tame, ite_true] at hp
        obtain ⟨t, x, k, rfl, cT, fT, tX, tK⟩ := (tameFor_iff _).mp hp
        exact guard t x k cT fT tX tK (ih x (by simp) tX) (ih k (by simp) tK)
      · have ha : ∀ q ∈ args, tame q = true := by simpa [tame, h, tameList_iff] using hp
        exact apply c args h ha fun q m => ih q m (ha q m)
  | collection ct elems rest ih =>
      simp only [tame, Bool.and_eq_true, Option.isNone_iff_eq_none, tameList_iff] at hp
      rcases hp with ⟨rfl, hE⟩
      exact collection ct elems hE fun q m => ih q m (hE q m)

theorem tame_calcTerm (p : Pattern) (tameP : tame p = true) : calcTerm p = true := by
  induction p, tameP using tame_rec with
  | fvar _ => rfl
  | guard t x k cT _ _ _ ihX ihK =>
      simp [pFor, calcTerm, calcList_iff, cT, ihX, ihK]
  | apply c args _ _ ih =>
      simp only [calcTerm, calcList_iff]; exact ih
  | collection ct elems _ ih =>
      simp only [calcTerm, Option.isNone_none, Bool.true_and, calcList_iff]; exact ih

/-! ## Renaming, structurally -/

theorem rename_fvar (g : String → String) (x : String) : rename g (.fvar x) = .fvar (g x) := rfl

theorem rename_apply (g : String → String) (c : String) (args : List Pattern) :
    rename g (.apply c args) = .apply c (args.map (rename g)) := by
  show Pattern.apply c (psubst.psubstList _ args) = _
  rw [psubstList_eq_map]; rfl

theorem rename_collection (g : String → String) (ct : CollType) (elems : List Pattern)
    (rest : Option String) :
    rename g (.collection ct elems rest) = .collection ct (elems.map (rename g)) rest := by
  show Pattern.collection ct (psubst.psubstList _ elems) rest = _
  rw [psubstList_eq_map]; rfl

theorem rename_pFor (g : String → String) (t x k : Pattern) :
    rename g (pFor t x k) = pFor (rename g t) (rename g x) (rename g k) := by
  simp [pFor, rename_apply]

theorem rename_rename (f g : String → String) (p : Pattern) :
    rename f (rename g p) = rename (fun v => f (g v)) p := by
  unfold rename; rw [psubst_comp]
  exact psubst_congr _ _ _ fun _ _ => by simp [pcomp, psubst]

theorem rename_id (p : Pattern) : rename (fun v => v) p = p :=
  rename_of_fixed _ p fun _ _ => rfl

/-- Renaming renames the bound variables of inner guards. -/
theorem binders_rename (g : String → String) (p : Pattern) :
    binders (rename g p) = (binders p).map g := by
  induction p using pattern_rec_mem with
  | bvar _ | fvar _ => rfl
  | apply c args ih =>
      rw [rename_apply, binders_apply, binders_apply]
      by_cases guard : c = "MFor"
      · simp only [guard, ite_true]
        by_cases short : args.length < 3
        · rw [bindersFor_short _ (by simpa using short), bindersFor_short _ short,
            List.flatMap_map, List.map_flatMap]
          exact List.flatMap_congr ih
        · match args, short with
          | [_], h | [_, _], h => simp at h
          | t :: x :: k :: rest, _ =>
              simp only [List.map_cons]
              rw [bindersFor_cons3, bindersFor_cons3, pvars_rename, ih x (by simp), ih k (by simp),
                List.flatMap_map]
              simp only [List.map_append, List.map_flatMap]
              exact congrArg _ (List.flatMap_congr fun q m => ih q (by simp [m]))
      · simp only [guard, ite_false, List.flatMap_map, List.map_flatMap]
        exact List.flatMap_congr ih
  | lambda _ _ ih | multiLambda _ _ _ ih => simpa [rename, psubst, binders] using ih
  | subst _ _ ihb ihr =>
      simp only [rename, psubst, binders, List.map_append] at ihb ihr ⊢; rw [ihb, ihr]
  | collection _ _ _ ih =>
      rw [rename_collection]
      simp only [binders, bindersList_eq_flatMap, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr ih

theorem calcTerm_rename (g : String → String) (p : Pattern) : calcTerm (rename g p) = calcTerm p := by
  have calcMap (ps : List Pattern) (hps : ∀ q ∈ ps, calcTerm (rename g q) = calcTerm q) :
      calcList (ps.map (rename g)) = calcList ps := by
    rw [Bool.eq_iff_iff, calcList_iff, calcList_iff]
    exact ⟨fun h q m => hps q m ▸ h _ (List.mem_map_of_mem m),
      fun h _ m => by rcases List.mem_map.mp m with ⟨q, mq, rfl⟩; exact (hps q mq).trans (h q mq)⟩
  induction p using pattern_rec_mem with
  | bvar _ | fvar _ | lambda _ _ _ | multiLambda _ _ _ _ | subst _ _ _ _ => rfl
  | apply _ args ih => rw [rename_apply]; exact calcMap args ih
  | collection _ elems _ ih => rw [rename_collection]; simp only [calcTerm, calcMap elems ih]

/-! ## Canonical names -/

/-- Rename a frame `l` at depth `D` to canonical names. -/
def levelRename (n : ℕ → ℕ → String) (D : ℕ) (l : List String) (v : String) : String :=
  if v ∈ l then n D (l.idxOf v) else v

mutual
/-- Rename every bound variable to the canonical name of its guard's depth
and its position in the guard's frame. Free variables stay. -/
def canon (n : ℕ → ℕ → String) (D : ℕ) : Pattern → Pattern
  | .bvar k => .bvar k
  | .fvar x => .fvar x
  | .apply c args => .apply c (if c = "MFor" then canonFor n D args else canonList n D args)
  | .lambda nm b => .lambda nm b
  | .multiLambda k nms b => .multiLambda k nms b
  | .subst b r => .subst b r
  | .collection ct elems rest => .collection ct (canonList n D elems) rest
def canonList (n : ℕ → ℕ → String) (D : ℕ) : List Pattern → List Pattern
  | [] => []
  | p :: ps => canon n D p :: canonList n D ps
def canonFor (n : ℕ → ℕ → String) (D : ℕ) : List Pattern → List Pattern
  | [] => []
  | [p] => [canon n D p]
  | [p, q] => [canon n D p, canon n D q]
  | t :: x :: k :: rest =>
      rename (levelRename n D (frame t)) t :: canon n D x ::
        rename (levelRename n D (frame t)) (canon n (D + 1) k) :: canonList n D rest
end

theorem canonList_eq_map (n : ℕ → ℕ → String) (D : ℕ) (ps : List Pattern) :
    canonList n D ps = ps.map (canon n D) := by
  induction ps with | nil => rfl | cons _ _ ih => simp [canonList, ih]

theorem canon_pFor (n : ℕ → ℕ → String) (D : ℕ) (t x k : Pattern) :
    canon n D (pFor t x k) =
      pFor (rename (levelRename n D (frame t)) t) (canon n D x)
        (rename (levelRename n D (frame t)) (canon n (D + 1) k)) := by
  simp [pFor, canon, canonFor, canonList]

mutual
/-- Read a closed form back with canonical names: a code bound `r` guards
out, below `D` guards, names the guard at depth `D - 1 - r`. -/
def named (n : ℕ → ℕ → String) (D : ℕ) : Pattern → Pattern
  | .bvar c =>
      if (Nat.unpair c).1 < D then .fvar (n (D - 1 - (Nat.unpair c).1) (Nat.unpair c).2) else .bvar c
  | .fvar x => .fvar x
  | .apply c args => .apply c (if c = "MFor" then namedFor n D args else namedList n D args)
  | .lambda nm b => .lambda nm (named n D b)
  | .multiLambda k nms b => .multiLambda k nms (named n D b)
  | .subst b r => .subst (named n D b) (named n D r)
  | .collection ct elems rest => .collection ct (namedList n D elems) rest
def namedList (n : ℕ → ℕ → String) (D : ℕ) : List Pattern → List Pattern
  | [] => []
  | p :: ps => named n D p :: namedList n D ps
def namedFor (n : ℕ → ℕ → String) (D : ℕ) : List Pattern → List Pattern
  | [] => []
  | [p] => [named n D p]
  | [p, q] => [named n D p, named n D q]
  | t :: x :: k :: rest =>
      named n (D + 1) t :: named n D x :: named n (D + 1) k :: namedList n D rest
end

theorem namedList_eq_map (n : ℕ → ℕ → String) (D : ℕ) (ps : List Pattern) :
    namedList n D ps = ps.map (named n D) := by
  induction ps with | nil => rfl | cons _ _ ih => simp [namedList, ih]

theorem named_pFor (n : ℕ → ℕ → String) (D : ℕ) (t x k : Pattern) :
    named n D (pFor t x k) = pFor (named n (D + 1) t) (named n D x) (named n (D + 1) k) := by
  simp [pFor, named, namedFor, namedList]

/-- The canonical name of a variable bound in an environment. -/
def envName (n : ℕ → ℕ → String) (env : List (List String)) (v : String) : String :=
  match lookupBound env v with
  | some found => n (env.length - 1 - found.1) found.2
  | none => v

theorem envName_cons_mem (n : ℕ → ℕ → String) {f : List String} {env : List (List String)}
    {v : String} (member : v ∈ f) : envName n (f :: env) v = n env.length (f.idxOf v) := by
  simp [envName, lookupBound, member]

theorem envName_cons_not_mem (n : ℕ → ℕ → String) {f : List String} {env : List (List String)}
    {v : String} (outside : v ∉ f) : envName n (f :: env) v = envName n env v := by
  unfold envName; simp only [lookupBound, outside, ite_false]
  cases lookupBound env v with
  | none => rfl
  | some _ => simp only [Option.map_some, List.length_cons]; congr 1; omega

/-- A closed guard-free pattern, read back at depth `D + 1`, is its frame
renamed to the canonical names of depth `D`. -/
theorem named_closeIn_pattern (n : ℕ → ℕ → String) (D : ℕ) (l : List String) (t : Pattern)
    (calcT : calcTerm t = true) (free : guardFree t = true) (inside : ∀ v ∈ pvars t, v ∈ l) :
    named n (D + 1) (closeIn [l] t) = rename (fun v => n D (l.idxOf v)) t := by
  induction t using pattern_rec_mem with
  | bvar _ | lambda _ _ _ | multiLambda _ _ _ _ | subst _ _ _ _ => simp [calcTerm] at calcT
  | fvar v =>
      simp [closeIn, lookupBound_single_mem (inside v (by simp [pvars])), boundCode, named, rename_fvar]
  | apply c args ih =>
      simp only [calcTerm, calcList_iff] at calcT
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at free
      rw [closeIn_apply, ite_eq_right free.1, rename_apply]
      simp only [named, ite_eq_right free.1, namedList_eq_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun q m =>
        ih q m (calcT q m) (free.2 q m) fun v h => inside v (mem_pvars_apply_of m h))
  | collection _ _ _ ih =>
      simp only [calcTerm, Bool.and_eq_true, calcList_iff] at calcT
      simp only [guardFree, guardFreeList_iff] at free
      rw [rename_collection]
      simp only [closeIn, closeList_eq_map, named, namedList_eq_map, List.map_map]
      exact congrArg (fun es => Pattern.collection _ es _) (List.map_congr_left fun q m =>
        ih q m (calcT.2 q m) (free q m) fun v h => inside v (mem_pvars_collection_of m h))

/-- No canonical name is among `names`. -/
def AvoidsCanonical (n : ℕ → ℕ → String) (names : List String) : Prop :=
  ∀ v ∈ names, ∀ L i, n L i ≠ v

theorem lookupBound_canonical {n : ℕ → ℕ → String} {env : List (List String)}
    (clean : ∀ f ∈ env, AvoidsCanonical n f) (L i : ℕ) : lookupBound env (n L i) = none :=
  lookupBound_none_of_not_mem fun f member inside => clean f member _ inside L i rfl

/-- **Canonical renaming reads the closed form.** Below an environment of
frames free of canonical names, renaming the bound variables canonically and
then the environment's variables gives the closed form read back. -/
theorem named_closeIn (n : ℕ → ℕ → String) (p : Pattern) (tameP : tame p = true) :
    ∀ env : List (List String), (∀ f ∈ env, AvoidsCanonical n f) → AvoidsCanonical n (pvars p) →
      rename (envName n env) (canon n env.length p) = named n env.length (closeIn env p) := by
  induction p, tameP using tame_rec with
  | fvar v =>
      intro env _ _
      cases found : lookupBound env v with
      | none => simp [canon, rename_fvar, envName, found, closeIn, named]
      | some _ => simp [canon, rename_fvar, envName, found, closeIn, boundCode, named, lookupBound_lt found]
  | guard t x k calcT freeT _ _ ihX ihK =>
      intro env clean fresh
      have freshSub {q} (mq : q ∈ [t, x, k]) : AvoidsCanonical n (pvars q) :=
        fun v h => fresh v (mem_pvars_apply_of mq h)
      rw [canon_pFor, rename_pFor, closeIn_pFor, named_pFor]
      congr 1
      · rw [rename_rename, named_closeIn_pattern n env.length (frame t) t calcT freeT
          (by rw [frame_of_guardFree t freeT]; exact fun _ h => h)]
        exact rename_congr fun v h => by
          have m : v ∈ frame t := by rw [frame_of_guardFree t freeT]; exact h
          simp [levelRename, m, envName, lookupBound_canonical clean]
      · exact ihX env clean (freshSub (by simp))
      · rw [rename_rename]
        have step := ihK (frame t :: env) (fun f mf => (List.mem_cons.mp mf).elim
            (fun h => h ▸ fun v mv => freshSub (by simp) v (frame_subset t v mv)) (clean f))
          (freshSub (by simp))
        simp only [List.length_cons] at step
        rw [← step]; congr 1; funext v
        by_cases m : v ∈ frame t
        · rw [envName_cons_mem n m]; simp [levelRename, m, envName, lookupBound_canonical clean]
        · rw [envName_cons_not_mem n m]; simp [levelRename, m]
  | apply c args hne _ ih =>
      intro env clean fresh
      rw [closeIn_apply, ite_eq_right hne]
      simp only [canon, ite_eq_right hne, canonList_eq_map, named, namedList_eq_map, rename_apply, List.map_map]
      exact congrArg _ (List.map_congr_left fun q m =>
        ih q m env clean fun v h => fresh v (mem_pvars_apply_of m h))
  | collection _ _ _ ih =>
      intro env clean fresh
      simp only [canon, canonList_eq_map, rename_collection, closeIn, closeList_eq_map, named,
        namedList_eq_map, List.map_map]
      exact congrArg (fun es => Pattern.collection _ es _) (List.map_congr_left fun q m =>
        ih q m env clean fun v h => fresh v (mem_pvars_collection_of m h))

/-- **The canonical process is a function of the closed form.** -/
theorem canon_eq_named (n : ℕ → ℕ → String) (p : Pattern) (tameP : tame p = true)
    (fresh : AvoidsCanonical n (pvars p)) : canon n 0 p = named n 0 (close p) := by
  have h := named_closeIn n p tameP [] (by simp) fresh
  simp only [List.length_nil] at h
  exact (rename_of_fixed _ _ fun _ _ => by simp [envName, lookupBound]).symm.trans h

/-! ## Canonical renaming is a chain of alpha steps -/

theorem pvars_canon (n : ℕ → ℕ → String) (p : Pattern) (tameP : tame p = true) :
    ∀ D, ∀ w ∈ pvars (canon n D p), w ∈ pvars p ∨ ∃ L i, D ≤ L ∧ w = n L i := by
  induction p, tameP using tame_rec with
  | fvar _ => intro D w h; exact .inl (by simpa [canon] using h)
  | guard t x k _ freeT _ _ ihX ihK =>
      intro D w occurs
      rw [canon_pFor, pvars_pFor, List.mem_append, List.mem_append, pvars_rename, pvars_rename] at occurs
      rcases occurs with (inT | inX) | inK
      · obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp inT
        have m : v ∈ frame t := by rw [frame_of_guardFree t freeT]; exact vIn
        exact .inr ⟨D, (frame t).idxOf v, le_rfl, by simp [levelRename, m]⟩
      · exact (ihX D w inX).imp (mem_pvars_apply_of (by simp)) id
      · obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp inK
        by_cases m : v ∈ frame t
        · exact .inr ⟨D, (frame t).idxOf v, le_rfl, by simp [levelRename, m]⟩
        · simp only [levelRename, m, ite_false]
          exact (ihK (D + 1) v vIn).imp (mem_pvars_apply_of (by simp)) fun ⟨L, i, d, e⟩ => ⟨L, i, by omega, e⟩
  | apply c args hne _ ih =>
      intro D w occurs
      simp only [canon, ite_eq_right hne, canonList_eq_map, pvars_apply, pvarsList_eq_flatMap,
        List.flatMap_map, List.mem_flatMap] at occurs
      obtain ⟨q, m, inQ⟩ := occurs
      exact (ih q m D w inQ).imp (mem_pvars_apply_of m) id
  | collection _ _ _ ih =>
      intro D w occurs
      simp only [canon, canonList_eq_map, pvars, pvarsList_eq_flatMap, List.flatMap_map,
        List.mem_flatMap] at occurs
      obtain ⟨q, m, inQ⟩ := occurs
      exact (ih q m D w inQ).imp (mem_pvars_collection_of m) id

theorem binders_canon (n : ℕ → ℕ → String) (p : Pattern) (tameP : tame p = true) :
    ∀ D, ∀ w ∈ binders (canon n D p), ∃ L i, D ≤ L ∧ w = n L i := by
  induction p, tameP using tame_rec with
  | fvar _ => intro _ _ h; simp [canon, binders] at h
  | guard t x k _ freeT _ _ ihX ihK =>
      intro D w occurs
      rw [canon_pFor] at occurs
      simp only [pFor, binders_apply, ite_true] at occurs
      rw [bindersFor_cons3] at occurs
      simp only [List.flatMap_nil, List.append_nil, List.mem_append] at occurs
      rcases occurs with (inT | inX) | inK
      · rw [pvars_rename] at inT
        obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp inT
        have m : v ∈ frame t := by rw [frame_of_guardFree t freeT]; exact vIn
        exact ⟨D, (frame t).idxOf v, le_rfl, by simp [levelRename, m]⟩
      · exact ihX D w inX
      · rw [binders_rename] at inK
        obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp inK
        by_cases m : v ∈ frame t
        · exact ⟨D, (frame t).idxOf v, le_rfl, by simp [levelRename, m]⟩
        · simp only [levelRename, m, ite_false]
          obtain ⟨L, i, d, rfl⟩ := ihK (D + 1) v vIn
          exact ⟨L, i, by omega, rfl⟩
  | apply c args hne _ ih =>
      intro D w occurs
      simp only [canon, ite_eq_right hne, canonList_eq_map, binders_apply, List.flatMap_map,
        List.mem_flatMap] at occurs
      obtain ⟨q, m, inQ⟩ := occurs
      exact ih q m D w inQ
  | collection _ _ _ ih =>
      intro D w occurs
      simp only [canon, canonList_eq_map, binders, bindersList_eq_flatMap, List.flatMap_map,
        List.mem_flatMap] at occurs
      obtain ⟨q, m, inQ⟩ := occurs
      exact ih q m D w inQ

/-- Rename the variables `vs` of a frame, one at a time, by instances of the
manuscript's rule. -/
theorem alpha_rename_frame (n : ℕ → ℕ → String)
    (inj : ∀ L i L' i', n L i = n L' i' → L = L' ∧ i = i') (D : ℕ) (t X K : Pattern)
    (free : guardFree t = true) (freshT : AvoidsCanonical n (pvars t))
    (bodyNames : ∀ w ∈ pvars K, (∀ L i, n L i ≠ w) ∨ ∃ L i, D < L ∧ w = n L i)
    (bodyBinders : ∀ w ∈ binders K, ∃ L i, D < L ∧ w = n L i) :
    ∀ vs : List String, vs.Nodup → (∀ v ∈ vs, v ∈ frame t) →
      Alpha (pFor t X K)
        (pFor (rename (fun v => if v ∈ vs then levelRename n D (frame t) v else v) t) X
          (rename (fun v => if v ∈ vs then levelRename n D (frame t) v else v) K)) := by
  have frameIs : frame t = pvars t := frame_of_guardFree t free
  intro vs; induction vs with
  | nil =>
      intro _ _; simp only [List.not_mem_nil, ite_false]; rw [rename_id, rename_id]; exact .refl _
  | cons y vs ih =>
      intro nodup inside
      obtain ⟨yOut, vsNodup⟩ := List.nodup_cons.mp nodup
      have yFrame : y ∈ frame t := inside y (List.mem_cons_self ..)
      have yT : y ∈ pvars t := frame_subset t y yFrame
      have yClean : ∀ L i, n L i ≠ y := freshT y yT
      have insideVs : ∀ v ∈ vs, v ∈ frame t := fun v m => inside v (List.mem_cons_of_mem _ m)
      have before := ih vsNodup insideVs
      let h : String → String := fun v => if v ∈ vs then levelRename n D (frame t) v else v
      let z := n D ((frame t).idxOf y)
      have renamedCanon : ∀ w ∈ vs, h w = n D ((frame t).idxOf w) := fun w m => by
        simp [h, m, levelRename, insideVs w m]
      have notZ : ∀ w ∈ vs, h w ≠ z := fun w m same =>
        yOut (((List.idxOf_inj (insideVs w m)).mp (inj _ _ _ _ (renamedCanon w m ▸ same)).2) ▸ m)
      have rule := AlphaRule.rename (rename h t) X (rename h K) y z
        (by rw [pvars_rename]; exact List.mem_map.mpr ⟨y, yT, by simp [h, yOut]⟩)
        (by
          rw [pvars_rename]; rintro h'; obtain ⟨w, wIn, same⟩ := List.mem_map.mp h'
          by_cases m : w ∈ vs
          · exact notZ w m same
          · simp only [h, m, ite_false] at same; exact freshT w wIn D _ same.symm)
        (by
          rw [pvars_rename]; rintro h'; obtain ⟨w, wIn, same⟩ := List.mem_map.mp h'
          by_cases m : w ∈ vs
          · exact notZ w m same
          · simp only [h, m, ite_false] at same
            rcases bodyNames w wIn with clean | ⟨L, _, deeper, rfl⟩
            · exact clean D _ same.symm
            · have := (inj _ _ _ _ same).1; omega)
        (by
          rw [binders_rename]; rintro h'; obtain ⟨w, wIn, same⟩ := List.mem_map.mp h'
          obtain ⟨L, i, _, rfl⟩ := bodyBinders w wIn
          have notVs : n L i ∉ vs := fun m => freshT _ (frame_subset t _ (insideVs _ m)) L i rfl
          simp only [h, notVs, ite_false] at same; exact yClean L i same)
        (by rw [guardFree_rename]; exact free)
      have swapped (p : Pattern) : rename (swapTo y z) (rename h p) =
          rename (fun v => if v ∈ y :: vs then levelRename n D (frame t) v else v) p := by
        rw [rename_rename]; congr 1; funext v
        by_cases m : v ∈ vs
        · rw [renamedCanon v m]; simp [swapTo, yClean D _, m, levelRename, insideVs v m]
        · by_cases same : v = y
          · subst same; simp [h, m, swapTo, z, levelRename, yFrame]
          · simp [h, m, swapTo, same]
      rw [swapped t, swapped K] at rule
      exact .trans before (.rule rule)

private theorem alpha_ctx_map (ctx : List Pattern → Pattern)
    (step : ∀ before a a' after, Alpha a a' → Alpha (ctx (before ++ a :: after)) (ctx (before ++ a' :: after)))
    (f : Pattern → Pattern) :
    ∀ (before xs : List Pattern), (∀ a ∈ xs, Alpha a (f a)) →
      Alpha (ctx (before ++ xs)) (ctx (before ++ xs.map f)) := by
  intro before xs; induction xs generalizing before with
  | nil => intro _; simpa using Alpha.refl (ctx before)
  | cons a xs ih =>
      intro each
      have first := step before a (f a) xs (each a (List.mem_cons_self ..))
      have rest := ih (before ++ [f a]) fun b m => each b (List.mem_cons_of_mem _ m)
      simp only [List.append_assoc, List.singleton_append] at rest
      exact .trans first (by simpa using rest)

theorem alpha_apply_map (c : String) (notGuard : c ≠ "MFor") (f : Pattern → Pattern) :
    ∀ (before args : List Pattern), (∀ a ∈ args, Alpha a (f a)) →
      Alpha (.apply c (before ++ args)) (.apply c (before ++ args.map f)) :=
  alpha_ctx_map (.apply c) (fun b _ _ a h => Alpha.apply c b a (fun hc => notGuard hc.1) h) f

theorem alpha_collection_map (ct : CollType) (rest : Option String) (f : Pattern → Pattern) :
    ∀ (before elems : List Pattern), (∀ a ∈ elems, Alpha a (f a)) →
      Alpha (.collection ct (before ++ elems) rest) (.collection ct (before ++ elems.map f) rest) :=
  alpha_ctx_map (fun es => .collection ct es rest) (fun b _ _ a h => Alpha.collection ct b a rest h) f

/-- **Canonical renaming is alpha.** -/
theorem alpha_canon (n : ℕ → ℕ → String) (inj : ∀ L i L' i', n L i = n L' i' → L = L' ∧ i = i')
    (p : Pattern) (tameP : tame p = true) :
    ∀ D, AvoidsCanonical n (pvars p) → Alpha p (canon n D p) := by
  induction p, tameP using tame_rec with
  | fvar _ => intro _ _; exact .refl _
  | guard t x k _ freeT _ tameK ihX ihK =>
      intro D fresh
      have freshSub {q} (mq : q ∈ [t, x, k]) : AvoidsCanonical n (pvars q) :=
        fun v h => fresh v (mem_pvars_apply_of mq h)
      rw [canon_pFor]
      have channel : Alpha (pFor t x k) (pFor t (canon n D x) k) :=
        Alpha.apply "MFor" [t] [k] (by simp) (ihX D (freshSub (by simp)))
      have body : Alpha (pFor t (canon n D x) k) (pFor t (canon n D x) (canon n (D + 1) k)) :=
        Alpha.apply "MFor" [t, canon n D x] [] (by simp) (ihK (D + 1) (freshSub (by simp)))
      have hren := alpha_rename_frame n inj D t (canon n D x) (canon n (D + 1) k) freeT
        (freshSub (by simp))
        (fun w h => (pvars_canon n k tameK (D + 1) w h).imp (freshSub (by simp) w)
          fun ⟨L, i, d, e⟩ => ⟨L, i, by omega, e⟩)
        (fun w h => let ⟨L, i, d, e⟩ := binders_canon n k tameK (D + 1) w h; ⟨L, i, by omega, e⟩)
        (frame t).dedup (List.nodup_dedup _) fun _ m => List.mem_dedup.mp m
      have whole : (fun v => if v ∈ (frame t).dedup then levelRename n D (frame t) v else v) =
          levelRename n D (frame t) := by
        funext v; by_cases m : v ∈ frame t <;> simp [List.mem_dedup, m, levelRename]
      rw [whole] at hren
      exact .trans channel (.trans body hren)
  | apply c args hne _ ih =>
      intro D fresh
      simp only [canon, ite_eq_right hne, canonList_eq_map]
      simpa using alpha_apply_map c hne (canon n D) [] args fun a m =>
        ih a m D fun v h => fresh v (mem_pvars_apply_of m h)
  | collection ct elems _ ih =>
      intro D fresh
      simp only [canon, canonList_eq_map]
      simpa using alpha_collection_map ct none (canon n D) [] elems fun a m =>
        ih a m D fun v h => fresh v (mem_pvars_collection_of m h)

/-! ## The converse inclusion -/

/-- Canonical names fresh for `avoid`: one per depth and frame position. -/
def canonicalName (avoid : List String) (L i : ℕ) : String := freshName avoid (Nat.pair L i)

theorem canonicalName_injective (avoid : List String) :
    ∀ L i L' i', canonicalName avoid L i = canonicalName avoid L' i' → L = L' ∧ i = i' :=
  fun _ _ _ _ same => Nat.pair_eq_pair.mp (freshName_injective avoid same)

/-- **Converse alpha inclusion.** Tame processes with equal closed forms are
related by the manuscript's renaming rule, closed under equivalence and
contexts. -/
theorem alpha_of_alphaEq {p q : Pattern} (tameP : tame p = true) (tameQ : tame q = true)
    (same : AlphaEq p q) : Alpha p q := by
  let avoid := pvars p ++ pvars q
  let n := canonicalName avoid
  have inj := canonicalName_injective avoid
  have freshP : AvoidsCanonical n (pvars p) := fun v h L i eq =>
    freshName_not_mem avoid (Nat.pair L i) ((show freshName avoid (Nat.pair L i) = v from eq).symm ▸ List.mem_append_left _ h)
  have freshQ : AvoidsCanonical n (pvars q) := fun v h L i eq =>
    freshName_not_mem avoid (Nat.pair L i) ((show freshName avoid (Nat.pair L i) = v from eq).symm ▸ List.mem_append_right _ h)
  have meet : canon n 0 p = canon n 0 q := by
    rw [canon_eq_named n p tameP freshP, canon_eq_named n q tameQ freshQ]
    exact congrArg (named n 0) same
  exact .trans (meet ▸ alpha_canon n inj p tameP 0 freshP) (.symm (alpha_canon n inj q tameQ 0 freshQ))

/-- **On tame processes, the manuscript's alpha-equivalence is equality of
closed forms.** -/
theorem alpha_iff_alphaEq {p q : Pattern} (tameP : tame p = true) (tameQ : tame q = true) :
    Alpha p q ↔ AlphaEq p q :=
  ⟨alpha_alphaEq, alpha_of_alphaEq tameP tameQ⟩

/-! ## Tameness is needed -/

theorem calcList_append (before after : List Pattern) :
    calcList (before ++ after) = (calcList before && calcList after) := by
  induction before with
  | nil => simp [calcList]
  | cons _ _ ih => simp [calcList, ih, Bool.and_assoc]

/-- The renaming rule and its closure keep calculus syntax calculus syntax. -/
theorem alpha_calcTerm {p q : Pattern} (alpha : Alpha p q) : calcTerm p = calcTerm q := by
  induction alpha with
  | rule rule => cases rule with | rename _ _ _ _ _ _ _ _ _ _ => simp only [pFor, calcTerm, calcList, calcTerm_rename]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | apply _ _ _ _ _ ih | collection _ _ _ _ _ ih => simp only [calcTerm, calcList_append, calcList, ih]

/-- A guard whose continuation is a code at the guard's own frame. -/
def codeContinuation : Pattern := pFor (.fvar "x") demoChan (.bvar (Nat.pair 0 0))

/-- The same guard with a bound occurrence in place of the code. -/
def boundContinuation : Pattern := pFor (.fvar "x") demoChan (.fvar "x")

/-- **Separating control.** The closed form cannot tell a code from a bound
occurrence, so outside tame processes equal closed forms do not imply the
manuscript's alpha-equivalence. -/
theorem alphaEq_not_alpha_with_code :
    AlphaEq boundContinuation codeContinuation ∧ ¬ Alpha boundContinuation codeContinuation ∧
      tame boundContinuation = true ∧ tame codeContinuation = false := by
  refine ⟨by decide +kernel, fun alpha => ?_, by decide +kernel, by decide +kernel⟩
  have h := alpha_calcTerm alpha; revert h; decide +kernel

/-- Positive control: the canary and its renamed variant are tame, so their
alpha-equivalence follows from their closed forms alone. -/
theorem canary_alpha_of_closed_forms :
    Alpha demoCommSource (par (pFor (.fvar "a1") demoChan (.fvar "a1")) (pFor pZero demoChan (.fvar "a"))) :=
  alpha_of_alphaEq (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Corrected
