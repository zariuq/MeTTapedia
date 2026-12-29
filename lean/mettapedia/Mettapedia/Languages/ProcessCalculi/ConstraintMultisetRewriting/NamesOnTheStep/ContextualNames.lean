module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.OSLF.Syntax.ContextualRigidReflection

/-!
# Rigid names through native contextual substitution

Extend a binding signature by nullary operators at the chosen sort.
These operators are rigid in a contextual frame. The unknowns in the
frame remain instantiable at their declared parameter contexts. All
actions descend through every argument under its declared binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations canonicalOpening weakenNames)

namespace RigidNames

variable {S : Signature} {sort : S.Srt} {N : Type}

/-- The inner family supplies nullary operators. Only the *outer*
contextual declaration family can be solved by an assignment. -/
abbrev withAtoms (sort : S.Srt) (N : Type) :=
  signature S (fun _ : N => ([], sort))

variable {a b d : Frame (withAtoms sort N)} {Γ Δ : Ctx S} {k : S.Srt}

abbrev Tree (a : Frame (withAtoms sort N)) := Term (signature (withAtoms sort N) a.arity)
abbrev Children (a : Frame (withAtoms sort N)) := Args (signature (withAtoms sort N) a.arity)

def atom (n : N) : Tree a Γ sort := .op (.inl (.inr (.mk n))) .nil

mutual

/-- All syntactic occurrences, including arguments to higher-order unknowns. -/
def atoms : {Γ : Ctx S} → {k : S.Srt} → Tree a Γ k → List N
  | _, _, .var _ => []
  | _, _, .op (.inl (.inl _)) args => children args
  | _, _, .op (.inl (.inr (.mk n))) _ => [n]
  | _, _, .op (.inr _) args => children args

def children : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Children a as Γ → List N
  | _, _, .nil => []
  | _, _, .cons head tail => atoms head ++ children tail

end

mutual

def change (p : N → N) : {Γ : Ctx S} → {k : S.Srt} → Tree a Γ k → Tree a Γ k
  | _, _, .var x => .var x
  | _, _, .op (.inl (.inl o)) args => .op (.inl (.inl o)) (changeArgs p args)
  | _, _, .op (.inl (.inr (.mk n))) _ => atom (p n)
  | _, _, .op (.inr m) args => .op (.inr m) (changeArgs p args)

def changeArgs (p : N → N) : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Children a as Γ → Children a as Γ
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (change p head) (changeArgs p tail)

end

mutual

theorem atoms_change (p : N → N) :
    ∀ {Γ : Ctx S} {k : S.Srt} (t : Tree a Γ k), atoms (change p t) = (atoms t).map p
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.inl _)) args => children_change p args
  | _, _, .op (.inl (.inr (.mk _))) _ => rfl
  | _, _, .op (.inr _) args => children_change p args

theorem children_change (p : N → N) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Children a as Γ),
      children (changeArgs p args) = (children args).map p
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
    rw [children, changeArgs, children, atoms_change, children_change, List.map_append]

end

mutual

theorem change_fixed (p : N → N) :
    ∀ {Γ : Ctx S} {k : S.Srt} (t : Tree a Γ k), (∀ n ∈ atoms t, p n = n) → change p t = t
  | _, _, .var _, _ => rfl
  | _, _, .op (.inl (.inl _)) args, h => congrArg _ (changeArgs_fixed p args h)
  | Γ, _, .op (.inl (.inr (.mk n))) .nil, h => congrArg (atom (a := a) (Γ := Γ)) (h n List.mem_cons_self)
  | _, _, .op (.inr _) args, h => congrArg _ (changeArgs_fixed p args h)

theorem changeArgs_fixed (p : N → N) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Children a as Γ),
      (∀ n ∈ children args, p n = n) → changeArgs p args = args
  | _, _, .nil, _ => rfl
  | _, _, .cons head tail, h =>
    congrArg₂ Args.cons (change_fixed p head fun n hn => h n (List.mem_append_left _ hn))
      (changeArgs_fixed p tail fun n hn => h n (List.mem_append_right _ hn))

end

mutual

theorem change_comp (p q : N → N) :
    ∀ {Γ : Ctx S} {k : S.Srt} (t : Tree a Γ k), change q (change p t) = change (q ∘ p) t
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.inl _)) args => congrArg _ (changeArgs_comp p q args)
  | _, _, .op (.inl (.inr (.mk _))) _ => rfl
  | _, _, .op (.inr _) args => congrArg _ (changeArgs_comp p q args)

theorem changeArgs_comp (p q : N → N) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Children a as Γ),
      changeArgs q (changeArgs p args) = changeArgs (q ∘ p) args
  | _, _, .nil => rfl
  | _, _, .cons head tail => congrArg₂ Args.cons (change_comp p q head) (changeArgs_comp p q tail)

end

mutual

theorem change_rename (p : N → N) {Γ Δ : Ctx S} (ρ : Ren (signature (withAtoms sort N) a.arity) Γ Δ) :
    ∀ {k : S.Srt} (t : Tree a Γ k), change p (rename ρ t) = rename ρ (change p t)
  | _, .var _ => rfl
  | _, .op (.inl (.inl _)) args => congrArg _ (changeArgs_rename p ρ args)
  | _, .op (.inl (.inr (.mk _))) _ => rfl
  | _, .op (.inr _) args => congrArg _ (changeArgs_rename p ρ args)

theorem changeArgs_rename (p : N → N) {Γ Δ : Ctx S} (ρ : Ren (signature (withAtoms sort N) a.arity) Γ Δ) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : Children a as Γ),
      changeArgs p (renameArgs ρ args) = renameArgs ρ (changeArgs p args)
  | _, .nil => rfl
  | _, .cons (bs := bs) head tail =>
    congrArg₂ Args.cons (change_rename p (liftRen ρ bs) head) (changeArgs_rename p ρ tail)

end

theorem change_lift (p : N → N) {Γ Δ : Ctx S} (σ : Sub (signature (withAtoms sort N) a.arity) Γ Δ) :
    ∀ (bs : Ctx S) (k : S.Srt) (x : Var (bs ++ Γ) k),
      change p (liftSub σ bs k x) = liftSub (fun k x => change p (σ k x)) bs k x
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, k, .succ x => by
    simp only [liftSub, weaken, change_rename, change_lift p σ bs k x]

mutual

theorem change_bind (p : N → N) {Γ Δ : Ctx S} (σ : Sub (signature (withAtoms sort N) a.arity) Γ Δ) :
    ∀ {k : S.Srt} (t : Tree a Γ k),
      change p (bind σ t) = bind (fun k x => change p (σ k x)) (change p t)
  | _, .var _ => rfl
  | _, .op (.inl (.inl _)) args => congrArg _ (changeArgs_bind p σ args)
  | _, .op (.inl (.inr (.mk _))) _ => rfl
  | _, .op (.inr _) args => congrArg _ (changeArgs_bind p σ args)

theorem changeArgs_bind (p : N → N) {Γ Δ : Ctx S} (σ : Sub (signature (withAtoms sort N) a.arity) Γ Δ) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : Children a as Γ),
      changeArgs p (bindArgs σ args) = bindArgs (fun k x => change p (σ k x)) (changeArgs p args)
  | _, .nil => rfl
  | _, .cons (bs := bs) head tail => by
    have same : (fun k x => change p (liftSub σ bs k x)) =
        liftSub (fun k x => change p (σ k x)) bs := by
      funext k x
      exact change_lift p σ bs k x
    simp only [bindArgs, changeArgs, change_bind, changeArgs_bind, same]

end

theorem change_argsToSub (p : N → N) :
    ∀ {xs : Ctx S} (args : Children a (xs.map (fun k => ([], k))) Γ)
      (k : S.Srt) (x : Var xs k),
      change p (argsToSub args k x) = argsToSub (changeArgs p args) k x
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: _, .cons _ tail, _, .succ x => change_argsToSub p tail _ x

def onAssignment (p : N → N) (σ : Assignment a.arity b.arity) : Assignment a.arity b.arity :=
  fun i => change p (σ i)

mutual

theorem change_instantiate (p : N → N) (σ : Assignment a.arity b.arity) :
    ∀ {Γ : Ctx S} {k : S.Srt} (t : Tree a Γ k),
      change p (instantiate σ t) = instantiate (onAssignment p σ) (change p t)
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.inl _)) args => congrArg _ (changeArgs_instantiate p σ args)
  | _, _, .op (.inl (.inr (.mk _))) _ => rfl
  | _, _, .op (.inr (.mk i)) args => by
    simp only [instantiate, change, change_bind, change_argsToSub, changeArgs_instantiate,
      onAssignment]

theorem changeArgs_instantiate (p : N → N) (σ : Assignment a.arity b.arity) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Children a as Γ),
      changeArgs p (instantiateArgs σ args) = instantiateArgs (onAssignment p σ) (changeArgs p args)
  | _, _, .nil => rfl
  | _, _, .cons head tail =>
    congrArg₂ Args.cons (change_instantiate p σ head) (changeArgs_instantiate p σ tail)

end


/-- Relabelling commutes with the contextual operation at every sort
and object context. -/
def act (p : N → N) (t : Terms (withAtoms sort N) a) : Terms (withAtoms sort N) a :=
  ⟨t.1, t.2.1, change p t.2.2⟩

def names (t : Terms (withAtoms sort N) a) : Set N := {n | n ∈ atoms t.2.2}

theorem names_act (p : N → N) (t : Terms (withAtoms sort N) a) :
    names (act p t) = p '' names t := by
  ext n
  simp only [names, act, atoms_change, Set.mem_ofPred, Set.mem_image, List.mem_map]

theorem act_comp (p q : N → N) (t : Terms (withAtoms sort N) a) :
    act q (act p t) = act (q ∘ p) t := by
  simp only [act, change_comp]

theorem act_fixed (p : N → N) (t : Terms (withAtoms sort N) a)
    (fix : ∀ n ∈ names t, p n = n) : act p t = t := by
  unfold act
  rw [change_fixed p t.2.2 fix]

theorem act_inverse (π : Equiv.Perm N) (t : Terms (withAtoms sort N) a) :
    act π.symm (act π t) = t := by
  rw [act_comp]
  exact act_fixed _ _ fun n _ => π.symm_apply_apply n

theorem act_agree (π ρ : Equiv.Perm N) (t : Terms (withAtoms sort N) a)
    (agree : ∀ n ∈ names t, π n = ρ n) : act π t = act ρ t := by
  have eq : act (ρ.symm ∘ π) t = t := act_fixed _ _ fun n h =>
    ρ.symm_apply_eq.mpr (agree n h)
  rw [← act_comp] at eq
  exact (act_inverse ρ.symm (act π t)).symm.trans (congrArg (act ρ) eq)

theorem assignment_inverse (π : Equiv.Perm N) (σ : Assignment a.arity b.arity) :
    onAssignment π.symm (onAssignment π σ) = σ := by
  funext i
  unfold onAssignment
  rw [change_comp]
  exact change_fixed _ _ fun n _ => π.symm_apply_apply n

theorem act_apply (p : N → N) (σ : Assignment a.arity b.arity)
    (t : Terms (withAtoms sort N) a) :
    instantiateObservation (onAssignment p σ) (act p t) =
      act p (instantiateObservation σ t) :=
  congrArg observe (change_instantiate p σ t.2.2).symm

theorem change_selfArgs (p : N → N) : ∀ xs : Ctx S,
    changeArgs p (selfArgs (T := signature (withAtoms sort N) a.arity) xs) = selfArgs (T := signature (withAtoms sort N) a.arity) xs
  | [] => rfl
  | _ :: xs => by
    simp only [selfArgs, changeArgs, change, changeArgs_rename, change_selfArgs p xs]

theorem change_generator (p : N → N) (i : a.Names) :
    change p (generator a.arity i) = generator a.arity i := by
  simp only [generator, change, change_selfArgs]

theorem on_weaken (p : N → N) :
    onAssignment p (weakenNames (withAtoms sort N) a b) = weakenNames (withAtoms sort N) a b :=
  funext fun _ => change_generator _ _

theorem on_opening (p : N → N) :
    onAssignment p (canonicalOpening (withAtoms sort N) a b) =
      canonicalOpening (withAtoms sort N) a b :=
  funext fun _ => change_generator _ _

/-- A name absent from both the text and all used images cannot be
present after instantiation. The proof replaces just that name by another.
The resulting assignment agrees on the used unknowns, while the
replacement removes this name everywhere in the result. -/
theorem atoms_instantiate [Nontrivial N] (σ : Assignment a.arity b.arity)
    (t : Tree a Γ k) {n : N} (h : n ∈ atoms (instantiate σ t)) :
    n ∈ atoms t ∨ ∃ i ∈ support t, n ∈ atoms (σ i) := by
  classical
  by_contra no
  obtain ⟨m, different⟩ := exists_ne n
  let p (x : N) : N := if x = n then m else x
  have away : ∀ x, p x ≠ n := by
    intro x
    unfold p
    split
    · exact different
    · assumption
  have fixed : change p t = t :=
    change_fixed _ _ fun x hx => ite_eq_right (fun e : x = n => no (Or.inl (e ▸ hx)))
  have images : ∀ i ∈ support t, onAssignment p σ i = σ i :=
    fun i hi => change_fixed _ _ fun x hx =>
      ite_eq_right (fun e : x = n => no (Or.inr ⟨i, hi, e ▸ hx⟩))
  have same : change p (instantiate σ t) = instantiate σ t := by
    rw [change_instantiate, fixed]
    exact instantiate_congr _ _ _ images
  rw [← same, atoms_change] at h
  obtain ⟨x, _, hit⟩ := List.mem_map.mp h
  exact away x hit

theorem generator_empty [Nontrivial N] (i : a.Names) :
    atoms (generator a.arity i) = [] := by
  by_contra ne
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨m, different⟩ := exists_ne n
  rw [← change_generator (fun _ => m) i, atoms_change] at hn
  obtain ⟨_, _, eq⟩ := List.mem_map.mp hn
  exact different eq

theorem names_apply [Nontrivial N] (σ : Assignment a.arity b.arity)
    (t : Terms (withAtoms sort N) a) {n : N} (h : n ∈ names (instantiateObservation σ t)) :
    n ∈ names t ∨ ∃ i ∈ support t.2.2, n ∈ atoms (σ i) := atoms_instantiate σ _ h


mutual

/-- Extending a frame retains even atoms in the arguments of unknowns. -/
theorem atoms_weaken (b : Frame (withAtoms sort N)) :
    ∀ {Γ : Ctx S} {k : S.Srt} (t : Tree a Γ k),
      atoms (instantiate (weakenNames (withAtoms sort N) a b) t) = atoms t
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.inl _)) args => children_weaken b args
  | _, _, .op (.inl (.inr (.mk _))) _ => rfl
  | _, _, .op (.inr (.mk i)) args => by
    simp only [instantiate, weakenNames, generator, Mettapedia.OSLF.Binding.bind, atoms]
    exact (congrArg (children (a := Contextual.extend (withAtoms sort N) a b))
      (bindArgs_selfArgs (T := signature (withAtoms sort N) (Contextual.extend (withAtoms sort N) a b).arity) (a.arity i).1
      (instantiateArgs (weakenNames (withAtoms sort N) a b) args))).trans (children_weaken b args)

theorem children_weaken (b : Frame (withAtoms sort N)) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Children a as Γ),
      children (instantiateArgs (weakenNames (withAtoms sort N) a b) args) = children args
  | _, _, .nil => rfl
  | _, _, .cons head tail => congrArg₂ List.append (atoms_weaken b head) (children_weaken b tail)

end

theorem names_weaken_eq (t : Terms (withAtoms sort N) a) :
    names (instantiateObservation (weakenNames (withAtoms sort N) a b) t) = names t :=
  congrArg (fun l : List N => {n | n ∈ l}) (atoms_weaken b t.2.2)

theorem names_weaken [Nontrivial N] (t : Terms (withAtoms sort N) a) :
    names (instantiateObservation (weakenNames (withAtoms sort N) a b) t) ⊆ names t := by
  intro n h
  rcases names_apply _ _ h with old | ⟨i, _, generated⟩
  · exact old
  · have eq := generator_empty (a := Contextual.extend (withAtoms sort N) a b) (.inl i)
    exact (List.not_mem_nil ((congrArg (n ∈ ·) eq).mp generated)).elim

theorem names_opening [Nontrivial N] (t : Terms (withAtoms sort N) b) :
    names (instantiateObservation (canonicalOpening (withAtoms sort N) a b) t) ⊆ names t := by
  intro n h
  rcases names_apply _ _ h with old | ⟨i, _, generated⟩
  · exact old
  · have eq := generator_empty (a := Contextual.extend (withAtoms sort N) a b) (.inr i)
    exact (List.not_mem_nil ((congrArg (n ∈ ·) eq).mp generated)).elim

#print axioms change_bind
#print axioms change_instantiate
#print axioms atoms_instantiate
#print axioms names_opening

end RigidNames

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
