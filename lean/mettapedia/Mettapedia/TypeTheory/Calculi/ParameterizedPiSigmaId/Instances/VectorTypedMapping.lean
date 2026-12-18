module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorMapping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorDeclarations

/-!
# Formed higher-order maps and their unique computed vectors

A map denotes a list map and is independently typable in the declared
formation-sensitive presentation. The construction below does not
assume a realization has a derivation in that presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples
open FormationSensitive
open VectorComputations (call goal)
open FamilyExamples (u0)

namespace FormedVector

variable {n m : ℕ} {Γ : Ctx Tower.Head n}

abbrev atType (A : Ty) : Term n := liftClosed (ty A)

theorem literal (k : ℕ) : Derives Γ (lit k) N := by
  induction k with
  | zero => exact origin
  | succ k ih => exact successor ih

theorem smallPi {A : Term n} {B : Term (n+1)}
    (d : Derives Γ A U) (t : Derives (.snoc Γ A) B U) :
    Derives Γ (.pi A B) U :=
  .cumul (.piForm d (.sort _) t (.sort _) (.sorts _ _)) (fun _ => le_rfl)

theorem introAt {A : Term n} {B body : Term (n+1)}
    (pi : HasSort Γ (.pi A B)) (t : Derives (.snoc Γ A) body B) :
    Derives Γ (.lam body) (.pi A B) := by
  obtain ⟨_,u,f⟩ := pi
  exact .lamIntro f u t

theorem type_formed (A : Ty) : Derives Γ (atType A) U := by
  induction A generalizing n with
  | num => exact number
  | arr X Y ih ik =>
    change Derives Γ (.pi (atType X) (rename (liftRen Fin.elim0) (liftClosed (ty Y) : Term 1))) U
    rw [rename_liftClosed]
    exact smallPi ih ik
  | prod X Y ih ik =>
    have made : Derives Γ (.sigma (atType X) (atType Y)) U :=
      .cumul (.sigmaForm ih (.sort _) ik (.sort _) (.sorts _ _)) (fun _ => le_rfl)
    change Derives Γ (.sigma (atType X) (rename (liftRen Fin.elim0) (liftClosed (ty Y) : Term 1))) U
    rw [rename_liftClosed]
    exact made
  | vec X k ih =>
    simpa only [atType,ty,liftClosed,rename,vector,rename_lit]
      using vectorAt (ih (Γ := Γ)) (literal k)

abbrev F (A B : Ty) : Term n := .pi (atType A) (atType B)
abbrev P (B : Ty) : Term n := .lam (.lam (vector (atType B) (.var 1)))

theorem motive_at (A B : Ty) : Derives Γ (P B) (mot (atType A)) := by
  let Δ := Ctx.snoc Γ N
  have v : Derives Δ (vector (rename wk (atType A)) (.var 0)) U := by
    rw [show rename (wk : Ren n (n+1)) (atType A) = atType A from rename_liftClosed ..]
    exact vectorAt (type_formed A) (.var 0)
  have tail := piOf (small v) univ
  exact introAt (piOf (small number) tail) (introAt tail (vectorAt (type_formed B) (.var 1)))

theorem target_beta (B : Ty) (i xs : Term n) :
    Related (goal (P B) i xs) (vector (atType B) i) := by
  have first : Related (.app (P B) i) (.lam (vector (atType B) (rename wk i))) := by
    have step := StepCore.betaPi (root := rulesElim.computation) (headEq := rulesElim.headEq)
      (.lam (vector (atType B) (.var 1))) i
    have eq : inst0 i (.lam (vector (atType B) (.var 1))) =
        .lam (vector (atType B) (rename wk i)) := by
      simp only [inst0,subst,vector,atType,subst_liftClosed]
      rfl
    rw [eq] at step
    exact .rel _ _ step
  refine .trans _ _ _ (Conv.congApp first (.refl xs)) ?_
  have step := StepCore.betaPi (root := rulesElim.computation) (headEq := rulesElim.headEq)
    (vector (atType B) (rename wk i)) xs
  have eq : inst0 xs (vector (atType B) (rename wk i)) = vector (atType B) i := by
    simp only [inst0,subst,vector,atType,subst_liftClosed, Tm.app.injEq,true_and]
    exact inst0_rename_wk xs i
  rw [eq] at step
  exact .rel _ _ step

theorem nil_b (A B : Ty) : Derives Γ (nilC B) (goal (P B) Z (nilOf (atType A))) :=
  .conv (nilAt (type_formed B)) (atMotive (motive_at A B) origin (nilAt (type_formed A)))
    (.sort _) (.symm _ _ (target_beta ..))

def method (A B : Ty) : Term n :=
  .pi N (.pi (atType A) (.pi (vector (atType A) (.var 1))
    (.pi (vector (atType B) (.var 2))
         (vector (atType B) (S (.var 3))))))

theorem method_formed (A B : Ty) : Derives Γ (method A B) U :=
  smallPi number (smallPi (type_formed A)
    (smallPi (vectorAt (type_formed A) (.var 1))
      (smallPi (vectorAt (type_formed B) (.var 2))
        (vectorAt (type_formed B) (successor (.var 3))))))

abbrev methodEnv (A B : Ty) : Sub Tower.Head 3 n :=
  consSub (nilC B) (consSub (P B) (consSub (atType A) Fin.elim0))

def expected (A B : Ty) : Term n :=
  .pi N (.pi (atType A) (.pi (vector (atType A) (.var 1))
    (.pi (goal (P B) (.var 2) (.var 0))
         (goal (P B) (S (.var 3)) (consOf (atType A) (.var 3) (.var 2) (.var 1))))))

@[simp] theorem renamedType (A : Ty) (ρ : Ren n m) :
    rename ρ (atType A) = atType A := rename_liftClosed ..

@[simp] theorem renameMotive (B : Ty) (ρ : Ren n m) :
    rename ρ (P B) = P B := by
  simp only [P,vector,rename,renamedType]
  rfl

theorem expected_method (A B : Ty) :
    subst (methodEnv (n := n) A B) consMethodType = expected A B := by
  have ha : methodEnv (n := n) A B 2 = atType A := rfl
  have hp : methodEnv (n := n) A B 1 = P B := rfl
  have first : liftSub (methodEnv (n := n) A B) 3 = atType A := by
    change rename wk (methodEnv (n := n) A B 2) = _
    rw [ha,renamedType]
  have next : liftSub (liftSub (methodEnv (n := n) A B)) 4 = atType A := by
    change rename wk (liftSub (methodEnv (n := n) A B) 3) = _
    rw [first,renamedType]
  have under : liftSub (liftSub (liftSub (methodEnv (n := n) A B))) 4 = P B := by
    change up3 (methodEnv (n := n) A B 1) = _
    simp only [up3,hp,renameMotive]
  have four : liftSub (liftSub (liftSub (liftSub (methodEnv (n := n) A B)))) 5 = P B := by
    change rename wk (liftSub (liftSub (liftSub (methodEnv (n := n) A B))) 4) = _
    rw [under,renameMotive]
  have last : liftSub (liftSub (liftSub (liftSub (methodEnv (n := n) A B)))) 6 = atType A := by
    change rename wk (rename wk (liftSub (liftSub (methodEnv (n := n) A B)) 4)) = _
    rw [next,renamedType,renamedType]
  simp only [consMethodType,subst,subst_appSpine,List.map_cons,List.map_nil,first,next,
    under,four,last]
  rfl

theorem method_conversion (A B : Ty) :
    Related (method A B : Term n) (subst (methodEnv A B) consMethodType) := by
  rw [expected_method]
  exact Conv.congPi (.refl _) (Conv.congPi (.refl _) (Conv.congPi (.refl _)
    (Conv.congPi (.symm _ _ (target_beta ..)) (.symm _ _ (target_beta ..)))))

theorem wk_function {A B : Ty} {f E : Term n} (func : Derives Γ f (F A B)) :
    Derives (.snoc Γ E) (rename wk f) (F A B) := by
  simpa only [F,rename,renamedType] using func.weaken (extension := E)

theorem apply_function {A B : Ty} {f x : Term n} (func : Derives Γ f (F A B))
    (arg : Derives Γ x (atType A)) : Derives Γ (.app f x) (atType B) := by
  have t := Typing.appElim func arg
  simpa only [F,atType,inst0,subst_liftClosed] using t

theorem introduce {A : Term n} {B t : Term (n+1)} (forms : Derives Γ (.pi A B) U)
    (body : Derives (.snoc Γ A) t B) : Derives Γ (.lam t) (.pi A B) :=
  introAt (small forms) body

set_option maxHeartbeats 650000 in
theorem method_typed {A B : Ty} {f : Term n} (func : Derives Γ f (F A B)) :
    Derives Γ (.lam (mapBody B f)) (method A B) := by
  let G := Ctx.snoc (.snoc (.snoc Γ N) (atType A)) (vector (atType A) (.var 1))
  let D := Ctx.snoc G (vector (atType B) (.var 2))
  have va : Derives (.snoc (.snoc Γ N) (atType A)) (vector (atType A) (.var 1)) U :=
    vectorAt (type_formed A) (.var 1)
  have vb : Derives G (vector (atType B) (.var 2)) U :=
    vectorAt (type_formed B) (.var 2)
  have value : Derives D (vector (atType B) (S (.var 3))) U :=
    vectorAt (type_formed B) (successor (.var 3))
  have moved : Derives D (up3 (rename wk f)) (F A B) :=
    wk_function (wk_function (wk_function (wk_function func)))
  have x : Derives D (.var 2) (atType A) := by
    have h : Derives D (.var 2) (rename wk (rename wk (rename wk (atType A)))) := .var 2
    simpa only [renamedType] using h
  have ih : Derives D (.var 0) (vector (atType B) (.var 3)) := by
    have h : Derives D (.var 0) (rename wk (vector (atType B) (.var 2))) := .var 0
    simp only [vector,rename,renamedType] at h
    exact h
  have body := consAt (type_formed B) (.var 3) (apply_function moved x) ih
  exact introduce (method_formed A B)
    (introduce (smallPi (type_formed A) (smallPi va (smallPi vb value)))
      (introduce (smallPi va (smallPi vb value)) (introduce (smallPi vb value) body)))

set_option maxHeartbeats 850000 in
theorem map_typed {A B : Ty} {f xs : Term n} {k : ℕ} (context : Formed Γ)
    (func : Derives Γ f (F A B)) (input : Derives Γ xs (vector (atType A) (lit k))) :
    Derives Γ (mapC A B k f xs) (vector (atType B) (lit k)) := by
  have E := applyExact (applyExact (applyExact (eliminator (Γ := Γ)) (type_formed A))
    (motive_at A B)) (nil_b A B)
  have method := feed context E (method_typed func) (method_conversion A B)
  have val := applyExact (applyExact method (literal k)) input
  have computed : Derives Γ (call (atType A) (P B) (nilC B) (.lam (mapBody B f)) (lit k) xs)
      (goal (P B) (lit k) xs) := val
  have fact : Derives Γ (call (atType A) (P B) (nilC B) (.lam (mapBody B f)) (lit k) xs)
      (vector (atType B) (lit k)) :=
    .conv computed (vectorAt (type_formed B) (literal k)) (.sort _) (target_beta ..)
  have lifted : (liftClosed (Family.atLength B).motive : Term n) = P B := renameMotive B Fin.elim0
  rw [mapC,foldC,lifted]
  exact fact

theorem compose_typed {A B C : Ty} {f g : Term 0}
    (first : Derives .nil f (F A B)) (second : Derives .nil g (F B C)) :
    Derives .nil (composed f g) (F A C) := by
  apply introduce (smallPi (type_formed A) (type_formed C))
  have here : Derives (.snoc .nil (atType A)) (.var 0) (atType A) := by
    have var : Derives (.snoc .nil (atType A)) (.var 0) (rename wk (atType A)) := .var 0
    rwa [renamedType] at var
  exact apply_function (wk_function second) (apply_function (wk_function first) here)

theorem data_typed (xs : List ℕ) :
    Derives Γ (spine .num (xs.map lit)) (vector N (lit xs.length)) := by
  induction xs with
  | nil => exact nilAt number
  | cons x xs ih =>
    rw [List.map_cons,spine,List.length_map]
    exact consAt number (literal xs.length) (literal x) ih

open Example

theorem close_typed : Derives .nil close (F .num arrow) := by
  have ty : Derives (.snoc .nil N) (.pi N N) U := smallPi number number
  apply introduce (smallPi number ty)
  exact introduce ty (successor (.var 1))

theorem invoke_typed : Derives .nil invoke (F arrow .num) := by
  apply introduce (smallPi (type_formed arrow) number)
  exact apply_function (A := .num) (B := .num) (.var 0) origin

theorem before_typed (xs : List ℕ) :
    FormationSensitive.Judgment rulesElim .nil (before xs) (vector N (lit xs.length)) :=
  ⟨.nil, map_typed .nil invoke_typed (map_typed .nil close_typed (data_typed xs))⟩

theorem after_typed (xs : List ℕ) :
    FormationSensitive.Judgment rulesElim .nil (after xs) (vector N (lit xs.length)) :=
  ⟨.nil,map_typed .nil (compose_typed close_typed invoke_typed) (data_typed xs)⟩

/-- For either term every intermediate result keeps its original
judgment and converges to the same canonical output. -/
theorem qualified_fusion (xs : List ℕ) {source : Term 0}
    (which : source = before xs ∨ source = after xs) {intermediate : Term 0}
    (steps : Run source intermediate) :
    FormationSensitive.Judgment rulesElim .nil intermediate (vector N (lit xs.length)) ∧
    Run intermediate (input (xs.map Nat.succ)) ∧
    ConstructorSystem.Normal rulesElim (input (xs.map Nat.succ)) := by
  rcases which with rfl | rfl
  · exact ⟨preserves (before_typed xs) steps, (higher_order xs).1 _ steps,
      Equations.vector_normal _⟩
  exact ⟨preserves (after_typed xs) steps, (higher_order xs).2 _ steps,
      Equations.vector_normal _⟩

/-- Agreement at the vector observer does not license identifying
the literal programs: one intermediate type is an arrow, one a numeral. -/
theorem sources_differ (xs : List ℕ) : before xs ≠ after xs := by
  intro eq
  have item := (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj
    (Tm.app.inj eq).1).1).1).1).1).2
  cases item

end FormedVector

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
