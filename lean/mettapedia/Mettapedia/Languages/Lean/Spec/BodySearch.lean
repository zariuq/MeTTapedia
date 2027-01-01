module

public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Structural introduction by the declaration checker

At equal terms the search starts with congruence. Recover formation of
every submitted subterm, including erased arguments, in both the core
and the extended fragment. Type comparisons and weak-head steps on types
transport an already introduced expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.BodySearch

open Check
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open NatLitArith (NatOp)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U fuel : Nat} {s safety : DefinitionSafety} {Γ : List LocalDecl}
    {x A B : Expr} {eqL : List Equation} {ops : List NatOp} {rec tail : Task → Res Expr}

private def Moves (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A B : Expr) :=
  ∀ x, IntroducedAt ext pg E eqs U s Γ x A → IntroducedAt ext pg E eqs U s Γ x B

private theorem Moves.refl (A : Expr) : Moves ext pg E eqs U s Γ A A := fun _ h => h

private theorem Moves.one {u : VLevel} (path : TypedDefEq ext pg E eqs U s Γ A B (.sort u)) :
    Moves ext pg E eqs U s Γ A B := fun _ h => .cast h path

private def Strength (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat) (s : DefinitionSafety) (rec : Task → Res Expr) :=
  ∀ ⦃Γ T R⦄, rec (.whnfTy Γ T) = .ok R → Moves ext pg E eqs U s Γ T R

private theorem to_sort (h : Strength ext pg E eqs U s rec) {u : VLevel}
    (yes : toSort rec Γ A = .ok u) : Moves ext pg E eqs U s Γ A (.sort u) := by
  unfold toSort at yes
  split at yes
  · cases yes; exact .refl _
  · split at yes
    · rename_i hit
      cases yes
      exact h hit
    · cases yes
    · cases yes

private theorem to_pi (h : Strength ext pg E eqs U s rec) {T : Expr}
    (yes : toPi rec Γ T = .ok (A,B)) : Moves ext pg E eqs U s Γ T (.forallE A B) := by
  unfold toPi at yes
  split at yes
  · cases yes; exact .refl _
  · split at yes
    · rename_i hit
      cases yes
      exact h hit
    · cases yes
    · cases yes

private theorem convert (sound : ResSound ext pg E eqs U s rec)
    {result : Unit} (yes : conv rec Γ A B = .ok result) : Moves ext pg E eqs U s Γ A B := by
  unfold conv at yes
  split at yes
  · rename_i same
    rw [Expr.eqB_iff.mp same]
    exact .refl _
  · obtain ⟨S,found,yes⟩ := Res.bind_eq_ok yes
    obtain ⟨u,sort,_⟩ := Res.map_eq_ok yes
    exact .one (toSort_sound sound sort _ _ (sound _ _ found))

private theorem reduce (laws : ∀ df ∈ eqL, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (sound : ResSound ext pg E eqs U s rec)
    (later : Strength ext pg E eqs U s tail)
    (yes : whnfStep ext pg E eqL ops U s rec tail Γ A = .ok B) :
    Moves ext pg E eqs U s Γ A B := by
  unfold whnfStep at yes
  split at yes
  · cases yes; exact .refl _
  · cases yes; exact .refl _
  · rcases Res.bindElse_eq_ok yes with ⟨⟨w,T⟩,first,remain⟩ | ⟨_,finish⟩
    · obtain ⟨u,sort,next⟩ := Res.bind_eq_ok remain
      have step := stepJ_sound sound laws arith first
      have eq := toSort_sound sound sort _ _ step
      exact fun _ h => later next _ (.cast h eq)
    · cases finish; exact .refl _

private theorem chain (laws : ∀ df ∈ eqL, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (sound : ResSound ext pg E eqs U s rec) (n : Nat) :
    Strength ext pg E eqs U s (runChain ext pg E eqL ops U s rec n) := by
  induction n with
  | zero =>
    intro Γ T R yes
    rw [runChain,runChainAt,stepAt] at yes
    exact reduce (tail := fun _ => .out) laws arith sound (fun _ _ _ e => nomatch e) yes
  | succ n ih =>
    intro Γ T R yes
    rw [runChain,runChainAt,stepAt] at yes
    exact reduce laws arith sound ih yes

private theorem progress (laws : ∀ df ∈ eqL, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s) (fuel : Nat) :
    Strength ext pg E eqs U s (run ext pg E eqL ops U s fuel) := by
  cases fuel with
  | zero => intro Γ A B h; cases h
  | succ n =>
    intro Γ A B h
    rw [run] at h
    exact chain laws arith (run_sound laws arith n) _ h

private theorem projection (types : Strength ext pg E eqs U safety rec) (hrec : ResSound ext pg E eqs U safety rec) {Γ : List LocalDecl}
    {tn : Name} {i : Nat} {s₁ T A : Expr} (hs₀ : IntroducedAt ext pg E eqs U safety Γ s₁ T)
    (h : projAt ext pg E U rec Γ tn i s₁ T = .ok A) :
    IntroducedAt ext pg E eqs U safety Γ (.proj tn i s₁) A := by
  unfold projAt at h
  split at h
  · next hext =>
    split at h
    · next r hr =>
      obtain ⟨T', hT', h⟩ := Res.bind_eq_ok h
      split at h
      · next tn' ls args hsp =>
        split at h
        · next hc =>
          obtain ⟨_, hty, h⟩ := Res.bind_eq_ok h
          obtain ⟨⟨rs, ds, bs⟩, hw, h⟩ := Res.bind_eq_ok h
          split at h
          · next fieldTy fb hlast =>
            obtain ⟨S', hS', h⟩ := Res.bind_eq_ok h
            obtain ⟨fl, hfl, h⟩ := Res.bind_eq_ok h
            obtain ⟨_, hallow, rfl⟩ := Res.map_eq_ok h
            have hallow := Res.guard_eq_ok hallow
            obtain ⟨htn, hi, hlen, hu1, hu2, hwf, hlwf⟩ := hc
            obtain rfl := nameEqB_iff.mp htn
            obtain ⟨nN, allNms, isRefl, uInd, uCtor, hl1, hl2, hΓT, hΔC⟩ := structRec?_sound hr
            have hT'e : (Expr.const tn' ls).appN
                (args.take r.nP ++ args.drop r.nP) = T' := by
              rw [List.take_append_drop]; exact spine_eq hsp
            have hsT : TypedDefEq ext pg E eqs U safety Γ
                ((Expr.const tn' ls).appN (args.take r.nP ++ args.drop r.nP))
                ((Expr.const tn' ls).appN (args.take r.nP ++ args.drop r.nP))
                (.sort (r.lT.inst ls)) := by
              rw [hT'e]; exact typedAt_sound hrec hty
            have hs : IntroducedAt ext pg E eqs U safety Γ s₁
                ((Expr.const tn' ls).appN (args.take r.nP ++ args.drop r.nP)) := by
              rw [hT'e]; exact types hT' _ hs₀
            have hP : (args.take r.nP).length = r.nP := by
              rw [List.length_take]; omega
            have hI : (args.drop r.nP).length = r.nI := by
              rw [List.length_drop]; omega
            have hv : (args.take r.nP ++
                (List.range i).map fun j => Expr.proj tn' j s₁).length =
                r.nP + i := by
              rw [List.length_append, List.length_map, List.length_range, hP]
            obtain ⟨h1, h3, h4, h0, hst, hin, hgd⟩ :=
              walk_sound (G := fun k _ d b => r.nP ≤ k →
                  ¬ projStructNeverProp pg (r.lT.inst ls) → b.hasLooseBVar 0 = true →
                  TypedDefEq ext pg E eqs U safety Γ d d (.sort .zero))
                (fun k _ d b u hg => projGuard_sound hrec k d b u hg) hw
            rw [hv] at h1 h3 h4
            have hk : ∀ k : Fin (r.nP + i), k.val <
                (args.take r.nP ++
                  (List.range i).map fun j => Expr.proj tn' j s₁).length :=
              fun k => by rw [hv]; exact k.isLt
            exact .projection (params := args.take r.nP) (indices := args.drop r.nP) (vT := .zero)
              hext hl1 hl2 (.literal hΓT) (fun h => nomatch (Expr.arity?_literal hΓT).symm.trans h)
              hΔC hi hP hI hu1 hu2 hwf hlwf hsT hs h1 h3 h4 h0
              (fun k => hst k.val (hk k)) (fun k => hin k.val (hk k))
              (fun k hk' hnp hb => by
                have := hgd k.val (hk k)
                rw [Nat.zero_add] at this
                exact this hk' hnp hb)
              (getElem?_of_getD (by rw [h1]; omega) hlast)
              (toSort_sound hrec hfl _ _ (hrec _ _ hS'))
              (by
                rcases Bool.or_eq_true_iff.mp hallow with h | h
                · exact .inl (neverPropB_sound h)
                · exact .inr (of_decide_eq_true h))
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

private theorem diagonal (sound : ResSound ext pg E eqs U s rec)
    (types : Strength ext pg E eqs U s rec)
    (smaller : ∀ ⦃Γ e T⦄, rec (.synth Γ e e) = .ok T → IntroducedAt ext pg E eqs U s Γ e T)
    (found : cong ext pg E U s rec Γ x x = .ok A) : IntroducedAt ext pg E eqs U s Γ x A := by
  cases x with
  | bvar i =>
    simp only [cong,↓reduceIte] at found
    exact .var (localTy?_sound (Res.ofOption_eq_ok found))
  | sort l =>
    rw [cong] at found
    split at found
    · rename_i wf
      cases found
      exact .sort wf.1
    · cases found
  | const n ls =>
    rw [cong,ite_eq_left (nameEqB_iff.mpr rfl)] at found
    have result := Res.ofOption_eq_ok found
    unfold constJ at result
    split at result
    · rename_i ci hit
      split at result
      · rename_i valid
        cases result
        exact .const hit valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.2.1
      · cases result
    · cases result
  | app f a =>
    rw [cong] at found
    obtain ⟨T,fn,rest⟩ := Res.bind_eq_ok found
    obtain ⟨⟨X,Y⟩,arrow,rest⟩ := Res.bind_eq_ok rest
    obtain ⟨S,arg,rest⟩ := Res.bind_eq_ok rest
    obtain ⟨_,changeType,rfl⟩ := Res.map_eq_ok rest
    exact .app (to_pi types arrow _ (smaller fn)) (convert sound changeType _ (smaller arg))
  | lam T b =>
    rw [cong] at found
    obtain ⟨S,dom,rest⟩ := Res.bind_eq_ok found
    obtain ⟨u,sort,rest⟩ := Res.bind_eq_ok rest
    obtain ⟨B,body,rfl⟩ := Res.map_eq_ok rest
    exact .lam (to_sort types sort _ (smaller dom)) (smaller body)
  | forallE T b =>
    rw [cong] at found
    obtain ⟨S,dom,rest⟩ := Res.bind_eq_ok found
    obtain ⟨u,sort,rest⟩ := Res.bind_eq_ok rest
    obtain ⟨R,body,rest⟩ := Res.bind_eq_ok rest
    obtain ⟨v,target,rfl⟩ := Res.map_eq_ok rest
    exact .pi (to_sort types sort _ (smaller dom)) (to_sort types target _ (smaller body))
  | letE T v b =>
    rw [cong] at found
    split at found
    · rename_i enabled
      obtain ⟨S,dom,rest⟩ := Res.bind_eq_ok found
      obtain ⟨u,sort,rest⟩ := Res.bind_eq_ok rest
      obtain ⟨T',value,rest⟩ := Res.bind_eq_ok rest
      obtain ⟨_,conv,rest⟩ := Res.bind_eq_ok rest
      obtain ⟨B,body,rfl⟩ := Res.map_eq_ok rest
      exact .letE enabled (to_sort types sort _ (smaller dom))
        (convert sound conv _ (smaller value)) (smaller body)
    · cases found
  | lit l =>
    cases l with
    | natVal n =>
      rw [cong,ite_eq_left rfl] at found
      obtain ⟨_,ok,rfl⟩ := Res.map_eq_ok found
      have valid := natLitOK_sound sound ok
      unfold natLitOK at ok
      split at ok
      · rename_i ci hit
        split at ok
        · rename_i tests
          obtain ⟨enabled,right⟩ := Bool.and_eq_true_iff.mp tests
          exact .nat enabled (hit.trans (congrArg some (ConstInfo.isNatInductB_iff.mp right)))
            (.trans (.symm valid) valid)
        · cases ok
      · cases ok
    | strVal v =>
      rw [cong,ite_eq_left rfl] at found
      obtain ⟨_,ok,rfl⟩ := Res.map_eq_ok found
      have valid := strLitOK_sound sound ok
      unfold strLitOK at ok
      split at ok
      · rename_i ci hit
        split at ok
        · rename_i tests
          obtain ⟨enabled,right⟩ := Bool.and_eq_true_iff.mp tests
          exact .string enabled ⟨ci,hit,of_decide_eq_true right⟩ (.trans (.symm valid) valid)
        · cases ok
      · cases ok
  | proj =>
    rw [cong] at found
    split at found
    · obtain ⟨_,obj,field⟩ := Res.bind_eq_ok found
      exact projection types sound (smaller obj) field
    · cases found

theorem introduce (laws : ∀ df ∈ eqL, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (found : run ext pg E eqL ops U s fuel (.synth Γ x x) = .ok A) :
    IntroducedAt ext pg E eqs U s Γ x A := by
  induction fuel generalizing Γ x A with
  | zero => cases found
  | succ n ih =>
    rw [run,runChain,runChainAt,stepAt,synthStepAt,ite_eq_left (Expr.eqB_iff.mpr rfl)] at found
    exact diagonal (run_sound laws arith n) (progress laws arith n)
      (fun _ _ _ h => ih h) found

theorem checked (laws : ∀ df ∈ eqL, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (yes : check ext pg E eqL ops U s fuel Γ x x A = true) :
    IntroducedAt ext pg E eqs U s Γ x A := by
  unfold check checkRes at yes
  obtain ⟨_,ok⟩ := Res.isOk_eq_true yes
  obtain ⟨T,term,conversion⟩ := Res.bind_eq_ok ok
  exact convert (run_sound laws arith fuel) conversion _ (introduce laws arith term)

end Mettapedia.Languages.Lean.Spec.BodySearch
