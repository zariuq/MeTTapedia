module

public import Mettapedia.Data.ScopedString
public import Mettapedia.Languages.MeTTa.HE.BindingRenamingResolution
public import Mettapedia.Languages.MeTTa.HE.CanonAbsorbsFreshening
public import Mettapedia.Languages.MeTTa.HE.LeaTTaBridge
public import Mettapedia.Languages.MeTTa.HE.VariantQueryCorrectness
public import Provenance.Util.ValueTypeString

@[expose] public section

open Mettapedia.Languages.MeTTa.HE.Spec.Match.SolutionTheory
open Mettapedia.Languages.MeTTa.HE.BindingComposition
open Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge

namespace Mettapedia.Languages.MeTTa.HE.CanonicalEquationBridge

open Metta
open Mettapedia.Languages.MeTTa.OSLFCore
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.LeaTTaBridge
open Mettapedia.Languages.MeTTa.HE.CanonAbsorbsFreshening

private def counterSuffix (counter : Nat) (v : String) : String :=
  v ++ "#" ++ toString counter

private def counterMapping (counter : Nat) (vars : List String) : List (String × String) :=
  vars.map fun v => (v, counterSuffix counter v)

private theorem counterSuffix_injective (counter : Nat) :
    Function.Injective (counterSuffix counter) := by
  intro x y same
  change ScopedString.encode counter x = ScopedString.encode counter y at same
  exact ((ScopedString.encode_equal_iff counter counter x y).mp same).2

private theorem counterMapping_find?
    (counter : Nat) :
    ∀ (vars : List String) (v : String),
      (counterMapping counter vars).find? (fun p => p.1 == v) =
        (vars.find? (fun x => x == v)).map (fun x => (x, counterSuffix counter x)) := by
  intro vars v
  induction vars with
  | nil =>
      simp [counterMapping]
  | cons x xs ih =>
      by_cases hx : x = v
      · subst hx
        simp [counterMapping]
      · have hbeq : (x == v) = false := by
          simp [hx]
        simp [counterMapping, hbeq]

private theorem counterSubst_lookup
    (counter : Nat) :
    ∀ (vars : List String) (v : String),
      Metta.Subst.lookup
          (vars.map fun x => (x, Metta.Atom.var (counterSuffix counter x))) v =
        (vars.find? (fun x => x == v)).map (fun x => Metta.Atom.var (counterSuffix counter x)) := by
  intro vars v
  induction vars with
  | nil =>
      simp [Metta.Subst.lookup]
  | cons x xs ih =>
      by_cases hx : x = v
      · subst hx
        simp [Metta.Subst.lookup]
      · have hbeq : (x == v) = false := by
          simp [hx]
        have hne : v ≠ x := by
          intro h
          exact hx h.symm
        have hbeq' : (v == x) = false := by
          simp [hne]
        simpa [Metta.Subst.lookup, hbeq, hbeq'] using ih

private theorem renameVars_eq_substApply_counterMapping
    (counter : Nat) (vars : List String) :
    ∀ a : Metta.Atom,
      Metta.renameVars (counterMapping counter vars) a =
        Metta.Subst.apply
          (vars.map fun x => (x, Metta.Atom.var (counterSuffix counter x))) a := by
  refine Metta.Atom.recAux ?_ ?_ ?_ ?_
  · intro s
    simp [Metta.renameVars, Metta.Subst.apply]
  · intro v
    rw [Metta.renameVars, Metta.Subst.apply,
      counterMapping_find?, counterSubst_lookup]
    cases hfind : List.find? (fun x => x == v) vars <;> simp
  · intro g
    simp [Metta.renameVars, Metta.Subst.apply]
  · intro xs ih
    simpa [Metta.renameVars, Metta.Subst.apply] using
      congrArg Metta.Atom.expr (List.map_congr_left ih)

private theorem applyRen_counterMapping_of_mem
    (counter : Nat) :
    ∀ {vars : List String} {v : String},
      v ∈ vars →
        applyRen (counterMapping counter vars) v = counterSuffix counter v := by
  intro vars v hv
  induction vars with
  | nil =>
      cases hv
  | cons x xs ih =>
      unfold applyRen
      by_cases hx : x = v
      · subst hx
        simp [counterMapping, counterSuffix]
      · have hvxs : v ∈ xs := (List.mem_cons.mp hv).resolve_left (fun h => hx h.symm)
        have hbeq : (x == v) = false := by
          simp [hx]
        simp [counterMapping, hbeq, counterSuffix]
        simpa [counterMapping, applyRen, counterSuffix] using ih hvxs

private theorem renameVars_counterMapping_eq_renBy_of_varsSubset
    (counter : Nat) (vars : List String) (a : Metta.Atom)
    (hvars : ∀ v ∈ a.vars, v ∈ vars) :
    Metta.renameVars (counterMapping counter vars) a = renBy (counterSuffix counter) a := by
  rw [renameVars_eq_renBy]
  refine renBy_congr ?_
  intro v hv
  exact applyRen_counterMapping_of_mem counter (hvars v hv)

private theorem subst_apply_renBy_comm_of_lookup
    {s₁ s₂ : Metta.Subst} {g : String → String} :
    ∀ a : Metta.Atom,
      (∀ v ∈ a.vars,
        Metta.Subst.lookup s₂ (g v) =
          Option.map (renBy g) (Metta.Subst.lookup s₁ v)) →
      Metta.Subst.apply s₂ (renBy g a) = renBy g (Metta.Subst.apply s₁ a) := by
  intro a hlookup
  induction a with
  | sym s =>
      simp [Metta.Subst.apply, renBy]
  | gnd gnd =>
      simp [Metta.Subst.apply, renBy]
  | var v =>
      have hlook :
          Metta.Subst.lookup s₂ (g v) =
            Option.map (renBy g) (Metta.Subst.lookup s₁ v) :=
        hlookup v (by simp [Metta.Atom.vars])
      cases hs₁ : Metta.Subst.lookup s₁ v with
      | none =>
          have hs₂ : Metta.Subst.lookup s₂ (g v) = none := by
            simpa [hs₁] using hlook
          simp [Metta.Subst.apply, hs₁, hs₂]
      | some val =>
          have hs₂ : Metta.Subst.lookup s₂ (g v) = some (renBy g val) := by
            simpa [hs₁] using hlook
          simp [Metta.Subst.apply, hs₁, hs₂]
  | expr xs ih =>
      have hmap :
          xs.map (fun x => Metta.Subst.apply s₂ (renBy g x)) =
            xs.map (fun x => renBy g (Metta.Subst.apply s₁ x)) := by
        refine List.map_congr_left ?_
        intro x hx
        exact ih x hx (fun v hv => hlookup v (by
          simp only [Metta.Atom.vars, List.mem_flatten, List.mem_map]
          exact ⟨x.vars, ⟨x, hx, rfl⟩, hv⟩))
      simpa [Metta.Subst.apply, renBy] using congrArg Metta.Atom.expr hmap

private theorem canonicalizeVars_subst_apply_renBy_eq_of_lookup
    {s₁ s₂ : Metta.Subst} {g : String → String} {a : Metta.Atom}
    (hlookup : ∀ v ∈ a.vars,
      Metta.Subst.lookup s₂ (g v) =
        Option.map (renBy g) (Metta.Subst.lookup s₁ v))
    (hinj : Set.InjOn g {v | v ∈ (Metta.Subst.apply s₁ a).vars}) :
    canonicalizeVars (Metta.Subst.apply s₂ (renBy g a)) =
      canonicalizeVars (Metta.Subst.apply s₁ a) := by
  rw [subst_apply_renBy_comm_of_lookup a hlookup]
  exact canonicalizeVars_renBy_of_injOn_vars hinj

/-- LeaTTa runtime freshening is alpha-inert on the LHS: canonicalization
forgets the fresh counter suffixes entirely. -/
theorem freshenRule_alphaEq_fst
    (counter : Nat) (lhs rhs : Metta.Atom) :
    Metta.AlphaEq (Metta.Minimal.freshenRule counter lhs rhs).1 lhs := by
  unfold Metta.AlphaEq
  unfold Metta.Minimal.freshenRule
  cases hvars : lhs.vars ++ rhs.vars with
  | nil =>
      simp
  | cons v vs =>
      simp
      have hrename :
          Metta.Subst.apply
              ((v, Metta.Atom.var (counterSuffix counter v)) ::
                vs.map fun x => (x, Metta.Atom.var (counterSuffix counter x))) lhs =
            Metta.renameVars (counterMapping counter (v :: vs)) lhs := by
        simpa [counterMapping] using
          (renameVars_eq_substApply_counterMapping counter (v :: vs) lhs).symm
      have hsubset : ∀ x ∈ lhs.vars, x ∈ v :: vs := by
        intro x hx
        rw [← hvars]
        exact List.mem_append_left rhs.vars hx
      calc
        canonicalizeVars
            (Metta.Subst.apply
              ((v, Metta.Atom.var (v ++ "#" ++ counter.repr)) ::
                vs.map fun x => (x, Metta.Atom.var (x ++ "#" ++ counter.repr))) lhs)
            =
              canonicalizeVars (Metta.renameVars (counterMapping counter (v :: vs)) lhs) := by
                simpa [counterSuffix] using congrArg canonicalizeVars hrename
        _ = canonicalizeVars (renBy (counterSuffix counter) lhs) := by
              rw [renameVars_counterMapping_eq_renBy_of_varsSubset counter (v :: vs) lhs hsubset]
        _ = canonicalizeVars lhs := canonicalizeVars_renBy_of_injective (counterSuffix_injective counter) lhs

/-- LeaTTa runtime freshening is alpha-inert on the RHS as well. -/
theorem freshenRule_alphaEq_snd
    (counter : Nat) (lhs rhs : Metta.Atom) :
    Metta.AlphaEq (Metta.Minimal.freshenRule counter lhs rhs).2 rhs := by
  unfold Metta.AlphaEq
  unfold Metta.Minimal.freshenRule
  cases hvars : lhs.vars ++ rhs.vars with
  | nil =>
      simp
  | cons v vs =>
      simp
      have hrename :
          Metta.Subst.apply
              ((v, Metta.Atom.var (counterSuffix counter v)) ::
                vs.map fun x => (x, Metta.Atom.var (counterSuffix counter x))) rhs =
            Metta.renameVars (counterMapping counter (v :: vs)) rhs := by
        simpa [counterMapping] using
          (renameVars_eq_substApply_counterMapping counter (v :: vs) rhs).symm
      have hsubset : ∀ x ∈ rhs.vars, x ∈ v :: vs := by
        intro x hx
        rw [← hvars]
        exact List.mem_append_right lhs.vars hx
      calc
        canonicalizeVars
            (Metta.Subst.apply
              ((v, Metta.Atom.var (v ++ "#" ++ counter.repr)) ::
                vs.map fun x => (x, Metta.Atom.var (x ++ "#" ++ counter.repr))) rhs)
            =
              canonicalizeVars (Metta.renameVars (counterMapping counter (v :: vs)) rhs) := by
                simpa [counterSuffix] using congrArg canonicalizeVars hrename
        _ = canonicalizeVars (renBy (counterSuffix counter) rhs) := by
              rw [renameVars_counterMapping_eq_renBy_of_varsSubset counter (v :: vs) rhs hsubset]
        _ = canonicalizeVars rhs := canonicalizeVars_renBy_of_injective (counterSuffix_injective counter) rhs

private def heFreshStep (st : List (String × String) × Nat) (v : String) :
    List (String × String) × Nat :=
  if st.1.any (fun p => p.1 == v) then st
  else ((v, s!"{v}#{st.2}") :: st.1, st.2 + 1)

private theorem freshMapping_eq_foldl_heFreshStep (counter : Nat) (vars : List String) :
    freshMapping counter vars = vars.foldl heFreshStep ([], counter) := by
  rfl

private theorem foldl_append_tail_invariant
    {x : String} {xs : List String} {acc : List (String × String)} {n : Nat} {xval : String}
    (hxs : x ∉ xs) (hacc : ∀ p ∈ acc, p.1 ≠ x) :
    List.foldl heFreshStep (acc ++ [(x, xval)], n) xs =
      let tail := List.foldl heFreshStep (acc, n) xs
      (tail.1 ++ [(x, xval)], tail.2) := by
  induction xs generalizing acc n with
  | nil =>
      simp
  | cons y ys ih =>
      have hyx : y ≠ x := by
        intro h
        apply hxs
        simp [h]
      have hys : x ∉ ys := by
        intro h
        exact hxs (List.mem_cons_of_mem _ h)
      simp only [List.foldl_cons, heFreshStep]
      have hsingle : ([(x, xval)] : List (String × String)).any (fun p => p.1 == y) = false := by
        simp
        intro h
        exact hyx h.symm
      have hany : ((acc ++ [(x, xval)]).any (fun p => p.1 == y)) = (acc.any (fun p => p.1 == y)) := by
        rw [List.any_append, hsingle]
        simp
      rw [hany]
      split
      · simpa using ih hys hacc
      · have hacc' : ∀ p ∈ ((y, s!"{y}#{n}") :: acc), p.1 ≠ x := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hyx
          · exact hacc p hp
        simpa [List.append_assoc] using ih hys hacc'

private theorem freshMapping_cons_of_not_mem
    {x : String} {xs : List String} (idx : Nat) (hx : x ∉ xs) :
    freshMapping idx (x :: xs) =
      let tail := freshMapping (idx + 1) xs
      (tail.1 ++ [(x, s!"{x}#{idx}")], tail.2) := by
  change List.foldl heFreshStep ([(x, s!"{x}#{idx}")], idx + 1) xs = _
  show
    List.foldl heFreshStep ([(x, s!"{x}#{idx}")], idx + 1) xs =
      let tail := List.foldl heFreshStep ([], idx + 1) xs
      (tail.1 ++ [(x, s!"{x}#{idx}")], tail.2)
  simpa [freshMapping_eq_foldl_heFreshStep]
    using
      (foldl_append_tail_invariant
        (acc := []) (n := idx + 1) (xval := s!"{x}#{idx}") hx
        (by intro p hp; cases hp))

private theorem nodup_eraseDups : (xs : List String) → xs.eraseDups.Nodup
  | [] => by
      simp
  | x :: xs => by
      rw [List.eraseDups_cons]
      refine List.Nodup.cons ?_ (nodup_eraseDups _)
      intro hx
      have : x ∈ List.filter (fun b => !b == x) xs := List.mem_eraseDups.mp hx
      simp at this
termination_by xs => xs.length
decreasing_by
  simpa using Nat.lt_succ_of_le (List.length_filter_le (fun b => !b == x) xs)

private theorem freshMapping_find?_of_not_mem_nodup
    {vars : List String} (hnd : vars.Nodup) (idx : Nat) {v : String}
    (hv : v ∉ vars) :
    List.find? (fun p => p.1 == v) (freshMapping idx vars).1 = none := by
  induction vars generalizing idx with
  | nil =>
      simp [freshMapping]
  | cons x xs ih =>
      cases hnd with
      | @cons _ _ hnotin hndxs =>
          have hxnot : x ∉ xs := by
            intro hx
            exact hnotin _ hx rfl
          have hvx : v ≠ x := by
            intro h
            subst h
            exact hv (by simp)
          have hvxs : v ∉ xs := by
            intro h
            exact hv (List.mem_cons_of_mem _ h)
          rw [freshMapping_cons_of_not_mem idx hxnot]
          rw [List.find?_append, ih hndxs (idx + 1) hvxs]
          have hxv : x ≠ v := by
            intro h
            exact hvx h.symm
          simp [hxv]

private theorem applyRen_freshMapping_of_not_mem_nodup
    {vars : List String} (hnd : vars.Nodup) (idx : Nat) {v : String}
    (hv : v ∉ vars) :
    applyRen (freshMapping idx vars).1 v = v := by
  induction vars generalizing idx with
  | nil =>
      simp [freshMapping, applyRen]
  | cons x xs ih =>
      cases hnd with
      | @cons _ _ hnotin hndxs =>
      have hxnot : x ∉ xs := by
        intro hx
        exact hnotin _ hx rfl
      have hvx : v ≠ x := by
        intro h
        subst h
        exact hv (by simp)
      have hvxs : v ∉ xs := by
        intro h
        exact hv (List.mem_cons_of_mem _ h)
      rw [freshMapping_cons_of_not_mem idx hxnot]
      unfold applyRen
      rw [List.find?_append]
      have htail : List.find? (fun p => p.1 == v) (freshMapping (idx + 1) xs).1 = none :=
        freshMapping_find?_of_not_mem_nodup hndxs (idx + 1) hvxs
      rw [htail]
      have hxv : x ≠ v := by
        intro h
        exact hvx h.symm
      simp [hxv]

private theorem freshMapping_applyRen_of_mem_nodup
    {vars : List String} (hnd : vars.Nodup) (idx : Nat) {v : String}
    (hv : v ∈ vars) :
    ∃ k, k < vars.length ∧ applyRen (freshMapping idx vars).1 v = v ++ "#" ++ toString (idx + k) := by
  induction vars generalizing idx with
  | nil =>
      cases hv
  | cons x xs ih =>
      cases hnd with
      | @cons _ _ hnotin hndxs =>
          have hxnot : x ∉ xs := by
            intro hx
            exact hnotin _ hx rfl
          rcases List.mem_cons.mp hv with rfl | hvxs
          · refine ⟨0, by simp, ?_⟩
            rw [freshMapping_cons_of_not_mem idx hxnot]
            unfold applyRen
            rw [List.find?_append]
            have hvnot : v ∉ xs := by
              simpa using hxnot
            have htail :
                List.find? (fun p => p.1 == v) (freshMapping (idx + 1) xs).1 = none :=
              freshMapping_find?_of_not_mem_nodup hndxs (idx + 1) hvnot
            rw [htail]
            simp [List.find?]
            rfl
          · rcases ih hndxs (idx + 1) hvxs with ⟨k, hk, happly⟩
            refine ⟨k + 1, by simp [hk], ?_⟩
            rw [freshMapping_cons_of_not_mem idx hxnot]
            have hvx : v ≠ x := by
              intro h
              subst h
              exact hxnot hvxs
            have hxv : x ≠ v := by
              intro h
              exact hvx h.symm
            simpa [applyRen, List.find?_append, hxv, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using happly

private theorem freshMapping_applyRen_injOn_of_nodup
    {vars : List String} (hnd : vars.Nodup) (idx : Nat) :
    Set.InjOn (applyRen (freshMapping idx vars).1) {v | v ∈ vars} := by
  intro u hu v hv huv
  rcases freshMapping_applyRen_of_mem_nodup hnd idx hu with ⟨ku, hku, hu'⟩
  rcases freshMapping_applyRen_of_mem_nodup hnd idx hv with ⟨kv, hkv, hv'⟩
  have same : ScopedString.encode (idx + ku) u = ScopedString.encode (idx + kv) v := by
    simpa [ScopedString.encode, hu', hv'] using huv
  exact ((ScopedString.encode_equal_iff (idx + ku) (idx + kv) u v).mp same).2

private theorem collectVars_eq_encodeModelAtom_vars_of_depth :
    ∀ fuel (a : OSLFCore.Atom), atomDepth a + 1 ≤ fuel →
      collectVars a fuel = (encodeModelAtom a).vars := by
  intro fuel
  induction fuel with
  | zero =>
      intro a hdepth
      omega
  | succ fuel ih =>
      intro a hdepth
      cases a with
      | symbol s =>
          simp [collectVars, encodeModelAtom, Metta.Atom.vars]
      | var v =>
          simp [collectVars, encodeModelAtom, Metta.Atom.vars]
      | grounded g =>
          simp [collectVars, encodeModelAtom, Metta.Atom.vars]
      | expression es =>
          have hlist :
              ∀ es : List OSLFCore.Atom, listDepth es + 1 ≤ fuel →
                collectVars.collectVarsList es fuel =
                  ((encodeModelAtoms es).map Metta.Atom.vars).flatten := by
            intro es
            induction es with
            | nil =>
                intro _
                simp [collectVars.collectVarsList, encodeModelAtoms]
            | cons e es ihEs =>
                intro hes
                simp [collectVars.collectVarsList, encodeModelAtoms, listDepth] at hes ⊢
                have hhead : atomDepth e + 1 ≤ fuel := by
                  omega
                have htail : listDepth es + 1 ≤ fuel := by
                  omega
                rw [ih e hhead, ihEs htail]
          have hes : listDepth es + 1 ≤ fuel := by
            simp [atomDepth] at hdepth
            omega
          simpa [collectVars, encodeModelAtom, Metta.Atom.vars] using hlist es hes

theorem freshenEquation_alphaEq_fst
    (idx : Nat) (lhs rhs : OSLFCore.Atom) (fuel : Nat)
    (hdepth : atomDepth lhs + 1 ≤ fuel) :
    Metta.AlphaEq (encodeModelAtom (freshenEquation idx lhs rhs fuel).1) (encodeModelAtom lhs) := by
  unfold Metta.AlphaEq
  let vars := (collectVars lhs fuel ++ collectVars rhs fuel).eraseDups
  have hrename :=
    encodeModelAtom_freshenEquation_fst idx lhs rhs fuel hdepth
  have hvarsEq : collectVars lhs fuel = (encodeModelAtom lhs).vars :=
    collectVars_eq_encodeModelAtom_vars_of_depth fuel lhs hdepth
  have hsubset : ∀ v ∈ (encodeModelAtom lhs).vars, v ∈ vars := by
    intro v hv
    apply List.mem_eraseDups.mpr
    rw [← hvarsEq] at hv
    exact List.mem_append_left _ hv
  have hnd : vars.Nodup := nodup_eraseDups _
  have hinj :
      Set.InjOn (applyRen (freshMapping idx vars).1) {v | v ∈ (encodeModelAtom lhs).vars} := by
    intro u hu v hv huv
    exact freshMapping_applyRen_injOn_of_nodup hnd idx (hsubset u hu) (hsubset v hv) huv
  calc
    canonicalizeVars (encodeModelAtom (freshenEquation idx lhs rhs fuel).1)
        = canonicalizeVars
            (Metta.renameVars (freshMapping idx vars).1 (encodeModelAtom lhs)) := by
              simpa [vars] using congrArg canonicalizeVars hrename
    _ = canonicalizeVars (encodeModelAtom lhs) :=
          canonicalizeVars_renameVars_of_injOn_vars hinj

theorem freshenEquation_alphaEq_snd
    (idx : Nat) (lhs rhs : OSLFCore.Atom) (fuel : Nat)
    (hdepth : atomDepth rhs + 1 ≤ fuel) :
    Metta.AlphaEq (encodeModelAtom (freshenEquation idx lhs rhs fuel).2) (encodeModelAtom rhs) := by
  unfold Metta.AlphaEq
  let vars := (collectVars lhs fuel ++ collectVars rhs fuel).eraseDups
  have hrename :=
    encodeModelAtom_freshenEquation_snd idx lhs rhs fuel hdepth
  have hvarsEq : collectVars rhs fuel = (encodeModelAtom rhs).vars :=
    collectVars_eq_encodeModelAtom_vars_of_depth fuel rhs hdepth
  have hsubset : ∀ v ∈ (encodeModelAtom rhs).vars, v ∈ vars := by
    intro v hv
    apply List.mem_eraseDups.mpr
    rw [← hvarsEq] at hv
    exact List.mem_append_right _ hv
  have hnd : vars.Nodup := nodup_eraseDups _
  have hinj :
      Set.InjOn (applyRen (freshMapping idx vars).1) {v | v ∈ (encodeModelAtom rhs).vars} := by
    intro u hu v hv huv
    exact freshMapping_applyRen_injOn_of_nodup hnd idx (hsubset u hu) (hsubset v hv) huv
  calc
    canonicalizeVars (encodeModelAtom (freshenEquation idx lhs rhs fuel).2)
        = canonicalizeVars
            (Metta.renameVars (freshMapping idx vars).1 (encodeModelAtom rhs)) := by
              simpa [vars] using congrArg canonicalizeVars hrename
    _ = canonicalizeVars (encodeModelAtom rhs) :=
          canonicalizeVars_renameVars_of_injOn_vars hinj

/-- The two independent freshening conventions already agree at the canonical
interface on the translated LHS: LeaTTa's runtime `freshenRule` and HE's
`freshenEquation` may choose different concrete names, but they land in the
same alpha-class. -/
theorem freshenRule_alphaEq_freshenEquation_fst
    (counter idx : Nat) (lhs rhs : OSLFCore.Atom) (fuel : Nat)
    (hdepth : atomDepth lhs + 1 ≤ fuel) :
    Metta.AlphaEq
      (Metta.Minimal.freshenRule counter (encodeModelAtom lhs) (encodeModelAtom rhs)).1
      (encodeModelAtom (freshenEquation idx lhs rhs fuel).1) := by
  unfold Metta.AlphaEq
  exact
    (freshenRule_alphaEq_fst counter (encodeModelAtom lhs) (encodeModelAtom rhs)).trans
      (freshenEquation_alphaEq_fst idx lhs rhs fuel hdepth).symm

/-- RHS companion to `freshenRule_alphaEq_freshenEquation_fst`. This is the
canonical-hub form of "same rule, different freshening discipline": the emitted
runtime RHS and the HE freshened RHS agree up to alpha-renaming. -/
theorem freshenRule_alphaEq_freshenEquation_snd
    (counter idx : Nat) (lhs rhs : OSLFCore.Atom) (fuel : Nat)
    (hdepth : atomDepth rhs + 1 ≤ fuel) :
    Metta.AlphaEq
      (Metta.Minimal.freshenRule counter (encodeModelAtom lhs) (encodeModelAtom rhs)).2
      (encodeModelAtom (freshenEquation idx lhs rhs fuel).2) := by
  unfold Metta.AlphaEq
  exact
    (freshenRule_alphaEq_snd counter (encodeModelAtom lhs) (encodeModelAtom rhs)).trans
      (freshenEquation_alphaEq_snd idx lhs rhs fuel hdepth).symm

private theorem encodeModelAtom_applyAtomTotal_eq_renBy
    (r : VarRenaming) :
    ∀ a : OSLFCore.Atom, encodeModelAtom (applyAtomTotal r a) = renBy r.rename (encodeModelAtom a)
  | .symbol _ => by simp [applyAtomTotal, encodeModelAtom, renBy]
  | .var _ => by simp [applyAtomTotal, encodeModelAtom]
  | .grounded _ => by simp [applyAtomTotal, encodeModelAtom, renBy]
  | .expression es =>
      by
        simp [applyAtomTotal, encodeModelAtom, encodeModelAtoms_applyAtomTotal_eq_map_renBy r es]
where
  encodeModelAtoms_applyAtomTotal_eq_map_renBy
      (r : VarRenaming) :
      ∀ es : List OSLFCore.Atom,
        encodeModelAtoms (es.map (applyAtomTotal r)) =
          (encodeModelAtoms es).map (renBy r.rename)
    | [] => rfl
    | e :: es => by
        simp [encodeModelAtoms_applyAtomTotal_eq_map_renBy r es,
          encodeModelAtom_applyAtomTotal_eq_renBy r e]

/-- Any injective HE variable renaming is invisible to LeaTTa's canonical
interface after translation: the renamed HE atom is alpha-equivalent to the
original one. This is the free-metavariable half of the canonical-hub story,
separate from the binder-level de Bruijn layer. -/
private theorem alphaEq_encodeModelAtom_applyAtomTotal_of_injective
    (r : VarRenaming) (hr : r.Injective) (a : OSLFCore.Atom) :
    Metta.AlphaEq (encodeModelAtom (applyAtomTotal r a)) (encodeModelAtom a) := by
  unfold Metta.AlphaEq
  rw [encodeModelAtom_applyAtomTotal_eq_renBy]
  exact canonicalizeVars_renBy_of_injective hr (encodeModelAtom a)

mutual

/-- Pure variable renaming is structurally depth-preserving on HE atoms. -/
private theorem atomDepth_applyAtomTotal_eq
    (r : VarRenaming) :
    ∀ a : OSLFCore.Atom, atomDepth (applyAtomTotal r a) = atomDepth a
  | .symbol _ => by simp [atomDepth, applyAtomTotal]
  | .var _ => by simp [atomDepth, applyAtomTotal]
  | .grounded _ => by simp [atomDepth, applyAtomTotal]
  | .expression es => by
      simp [atomDepth, applyAtomTotal, listDepth_applyAtomTotal_eq r es]

/-- List companion to `atomDepth_applyAtomTotal_eq`. -/
private theorem listDepth_applyAtomTotal_eq
    (r : VarRenaming) :
    ∀ es : List OSLFCore.Atom, listDepth (es.map (applyAtomTotal r)) = listDepth es
  | [] => by simp [listDepth]
  | e :: es => by
      simp [listDepth, atomDepth_applyAtomTotal_eq r e, listDepth_applyAtomTotal_eq r es]

end

/-- Packaged restricted bridge for the honest no-chain fragment: if a runtime
item already instantiates a key-renamed HE witness and the renamed matcher
values are fixed by the key renaming, then that same runtime item is already a
visible successor for the original HE witness up to α-equivalence. This keeps
the later repaired transport theorem honest: the remaining work is precisely to
construct the key-renamed runtime witness and prove the value-fix side
condition on the repaired visible-avoid interface. -/
theorem visible_successor_of_keyRenamed_instantiated_item
    {rhs : OSLFCore.Atom} {qb qb' : Bindings} {fuel : Nat} {prev : Metta.Minimal.Stack}
    {items : List Metta.Minimal.Item}
    (r : VarRenaming) (hr : r.Injective)
    (hrel : BindingsKeysRenamedBy r qb qb')
    (hno' : NoVarAssignmentValues qb')
    (heq' : qb'.equalities = [])
    (hkeys' : AssignmentsNodup qb')
    (hfresh' : ValueKeysFreshForValues (toLeaTTaMatchBindings qb'))
    (hfix : ∀ {v val}, qb.lookup v = some val → applyAtomTotal r val = val)
    (hdepthRenamed : atomDepth (applyAtomTotal r rhs) + 2 ≤ fuel)
    (hitem :
      Metta.Minimal.evalResult prev
          (Metta.instantiate (toLeaTTaMatchBindings qb') (encodeModelAtom (applyAtomTotal r rhs)))
          (toLeaTTaMatchBindings qb') ∈ items) :
    ∃ emitted m,
      Metta.Minimal.evalResult prev emitted m ∈ items ∧
      Metta.AlphaEq emitted (encodeModelAtom (qb.apply rhs fuel)) := by
  obtain ⟨emitted, m, hmem, halphaRenamed⟩ :=
    visible_successor_of_instantiated_item
      (rhs := applyAtomTotal r rhs) (qb := qb') (fuel := fuel)
      (prev := prev) (items := items)
      heq' hno' hkeys' hfresh' hdepthRenamed hitem
  rw [Bindings.applyFull_no_equalities heq'] at halphaRenamed
  have happly :
      qb'.apply (applyAtomTotal r rhs) fuel = applyAtomTotal r (qb.apply rhs fuel) :=
    apply_keysRenamed r hr hrel hfix fuel rhs
  have halphaApply :
      Metta.AlphaEq
        (encodeModelAtom (qb'.apply (applyAtomTotal r rhs) fuel))
        (encodeModelAtom (qb.apply rhs fuel)) := by
    rw [happly]
    exact alphaEq_encodeModelAtom_applyAtomTotal_of_injective r hr (qb.apply rhs fuel)
  refine ⟨emitted, m, hmem, ?_⟩
  unfold Metta.AlphaEq at halphaRenamed halphaApply ⊢
  exact halphaRenamed.trans halphaApply

/-- Same restricted bridge, but with the LeaTTa-side nodup and renamed-depth
facts discharged from an actual renamed successful match. This is the form the
next transport proof wants: once the renamed matcher witness has been built,
    the remaining obligations are the semantic no-var, equality-free,
    value-freshness, and value-fix conditions, not bookkeeping about duplicate
    keys or structural depth. -/
theorem visible_successor_of_keyRenamed_instantiated_item_of_match
    {lhs target rhs : OSLFCore.Atom}
    {qb qb' : Bindings} {fuel : Nat} {prev : Metta.Minimal.Stack}
    {items : List Metta.Minimal.Item}
    (r : VarRenaming) (hr : r.Injective)
    (hmatch' : simpleMatch (applyAtomTotal r lhs) target Bindings.empty fuel = some qb')
    (hrel : BindingsKeysRenamedBy r qb qb')
    (hno' : NoVarAssignmentValues qb')
    (heq' : qb'.equalities = [])
    (hfresh' : ValueKeysFreshForValues (toLeaTTaMatchBindings qb'))
    (hfix : ∀ {v val}, qb.lookup v = some val → applyAtomTotal r val = val)
    (hdepth : atomDepth rhs + 2 ≤ fuel)
    (hitem :
      Metta.Minimal.evalResult prev
          (Metta.instantiate (toLeaTTaMatchBindings qb') (encodeModelAtom (applyAtomTotal r rhs)))
          (toLeaTTaMatchBindings qb') ∈ items) :
    ∃ emitted m,
      Metta.Minimal.evalResult prev emitted m ∈ items ∧
      Metta.AlphaEq emitted (encodeModelAtom (qb.apply rhs fuel)) := by
  have hkeys' : AssignmentsNodup qb' :=
    simpleMatch_assignmentsNodup hmatch'
  have hdepthRenamed : atomDepth (applyAtomTotal r rhs) + 2 ≤ fuel := by
    simpa [atomDepth_applyAtomTotal_eq r rhs] using hdepth
  exact
    visible_successor_of_keyRenamed_instantiated_item
      (rhs := rhs) (qb := qb) (qb' := qb') (fuel := fuel)
      (prev := prev) (items := items)
      r hr hrel hno' heq' hkeys' hfresh' hfix hdepthRenamed hitem

private theorem applyAtomTotal_lookup_fixed_of_target_fixed_match
    (r : VarRenaming) (hr : r.Injective)
    {lhs target : OSLFCore.Atom} {qb : Bindings} {fuel : Nat}
    (htarget : applyAtomTotal r target = target)
    (hmatch : simpleMatch lhs target Bindings.empty fuel = some qb) :
    ∀ {v val}, qb.lookup v = some val → applyAtomTotal r val = val := by
  have hrel :=
    (simpleMatch_rename_bisim r hr fuel).1 lhs target
      Bindings.empty Bindings.empty (bindingsRenamedBy_empty r)
  have hmatchRenamed :
      simpleMatch lhs (applyAtomTotal r target) Bindings.empty fuel = some qb := by
    simpa [htarget] using hmatch
  rw [hmatch, hmatchRenamed] at hrel
  cases hrel with
  | some hrel =>
  intro v val hlookup
  have hlookup' := hrel.forward v val hlookup
  rw [hlookup] at hlookup'
  injection hlookup' with hEq
  exact hEq.symm

/-- Disjoint-name specialization of the restricted bridge: if the target atom
is literally fixed by the key renaming, then the matcher-value-fix condition is
automatic. This isolates a real sound fragment where the canonical-hub bridge
    needs only the renamed witness, explicit equality/freshness invariants,
    a no-var hypothesis, and the two successful matches. -/
theorem visible_successor_of_keyRenamed_instantiated_item_of_matches_targetFixed
    {lhs target rhs : OSLFCore.Atom}
    {qb qb' : Bindings} {fuel : Nat} {prev : Metta.Minimal.Stack}
    {items : List Metta.Minimal.Item}
    (r : VarRenaming) (hr : r.Injective)
    (htarget : applyAtomTotal r target = target)
    (hmatch : simpleMatch lhs target Bindings.empty fuel = some qb)
    (hmatch' : simpleMatch (applyAtomTotal r lhs) target Bindings.empty fuel = some qb')
    (hrel : BindingsKeysRenamedBy r qb qb')
    (hno' : NoVarAssignmentValues qb')
    (heq' : qb'.equalities = [])
    (hfresh' : ValueKeysFreshForValues (toLeaTTaMatchBindings qb'))
    (hdepth : atomDepth rhs + 2 ≤ fuel)
    (hitem :
      Metta.Minimal.evalResult prev
          (Metta.instantiate (toLeaTTaMatchBindings qb') (encodeModelAtom (applyAtomTotal r rhs)))
          (toLeaTTaMatchBindings qb') ∈ items) :
    ∃ emitted m,
      Metta.Minimal.evalResult prev emitted m ∈ items ∧
      Metta.AlphaEq emitted (encodeModelAtom (qb.apply rhs fuel)) := by
  have hfix :
      ∀ {v val}, qb.lookup v = some val → applyAtomTotal r val = val :=
    applyAtomTotal_lookup_fixed_of_target_fixed_match r hr htarget hmatch
  exact
    visible_successor_of_keyRenamed_instantiated_item_of_match
      (lhs := lhs) (target := target) (rhs := rhs)
      (qb := qb) (qb' := qb') (fuel := fuel)
      (prev := prev) (items := items)
      r hr hmatch' hrel hno' heq' hfresh' hfix hdepth hitem

end Mettapedia.Languages.MeTTa.HE.CanonicalEquationBridge
