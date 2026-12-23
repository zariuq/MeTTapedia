module

public import Mettapedia.OSLF.Syntax.OpenAssignment
public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphismStrict
public import Mettapedia.OSLF.Syntax.ContextualFamilyABTInstantiation
public import Mettapedia.GSLT.LanguageDef.SchemeInstances

/-!
# Instances of contextual terms as instances of schemes

A term over a family of unknowns becomes a scheme when its sorts are forgotten (`skeleton`). Supplying the
unknowns in a context, after a change of sorts, gives the tree that the scheme gives for the same values
(`lower_instance`). Two instances can then be compared as plain trees, although their sorts and contexts
are different dependent types until the comparison is made.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.CommonABT

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapHeads mapFieldHeads)

variable {S T : Signature}

/-- Only a variable becomes an index. -/
theorem var_of_lower {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s} {i : Nat} (same : lower t = .idx i) :
    ∃ x : Var Γ s, t = .var x ∧ index x = i := by
  cases t with
  | var x => exact ⟨x, rfl, SignatureIndexedABT.Term.idx.inj same⟩
  | op o xs => simp [lower] at same

theorem index_weaken : ∀ (bs : Ctx S) {Γ : Ctx S} {s : S.Srt} (x : Var Γ s),
    index (weakenVar bs x) = index x + bs.length
  | [], _, _, _ => rfl
  | _ :: bs, _, _, x => by
      simp only [weakenVar, index, List.length_cons, index_weaken bs x]
      omega

theorem index_prefix : ∀ (bs : Ctx S) {Γ : Ctx S} {s : S.Srt} (x : Var bs s),
    index (injPrefix (Γ := Γ) bs x) = index x
  | [], _, _, x => nomatch x
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, _, _, .succ x => congrArg Nat.succ (index_prefix bs x)

theorem prefix_or_rest : ∀ (bs : Ctx S) {Γ : Ctx S} {s : S.Srt} (x : Var (bs ++ Γ) s),
    (∃ y : Var bs s, x = injPrefix bs y) ∨ ∃ y : Var Γ s, x = weakenVar bs y
  | [], _, _, x => .inr ⟨x, rfl⟩
  | _ :: _, _, _, .zero => .inl ⟨.zero, rfl⟩
  | _ :: bs, _, _, .succ x => by
      rcases prefix_or_rest bs x with ⟨y, same⟩ | ⟨y, same⟩
      · exact .inl ⟨.succ y, congrArg Var.succ same⟩
      · exact .inr ⟨y, congrArg Var.succ same⟩

/-- A substitution by variables at the same positions remains one below binders. -/
theorem lower_liftSub {Γ Δ : Ctx S} (σ : Sub S Γ Δ) (fixed : ∀ s (x : Var Γ s), lower (σ s x) = .idx (index x)) :
    ∀ (bs : Ctx S) (s : S.Srt) (x : Var (bs ++ Γ) s), lower (liftSub σ bs s x) = .idx (index x)
  | [], s, x => fixed s x
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ x => by
      obtain ⟨y, found, at_⟩ := var_of_lower (lower_liftSub σ fixed bs s x)
      simp only [liftSub, weaken, found, rename, lower, index, at_]

/-- The context of the surroundings, weakened past further binders. -/
theorem lower_weakenSub {Γ Δ : Ctx S} (ρ : Sub S Γ Δ) (depth : Nat)
    (shifted : ∀ s (x : Var Γ s), lower (ρ s x) = .idx (index x + depth)) (bs : Ctx S) (s : S.Srt) (x : Var Γ s) :
    lower (ContextualAssignment.weakenSub bs ρ s x) = .idx (index x + (depth + bs.length)) := by
  obtain ⟨y, found, at_⟩ := var_of_lower (shifted s x)
  simp only [ContextualAssignment.weakenSub, found, rename, lower, index_weaken, at_, Nat.add_assoc]

theorem children_lowerArgs : ∀ {parameters : Ctx S} {Γ : Ctx S}
    (arguments : Args S (parameters.map (fun sort => ([], sort))) Γ),
    SignatureIndexedABT.Scheme.children (lowerArgs arguments) = lowerSpine arguments
  | [], _, .nil => rfl
  | _ :: _, _, .cons _ rest => congrArg (List.cons _) (children_lowerArgs rest)

theorem lowerArgs_cast {as bs : List (List S.Srt × S.Srt)} (same : as = bs) {Γ : Ctx S} (xs : Args S as Γ) :
    lowerArgs (castArgsArity (T := S) same xs) = lowerArgs xs := by
  subst same
  rfl

/-- What a map of signatures does to the head of a tree. -/
def changeHead (F : SigMor S T) (head : Head S) : Head T := ⟨F.sortMap head.1, F.opMap head.2⟩

mutual
/-- **A map of signatures changes the heads of a tree and nothing else.** -/
theorem lower_mapTerm (F : SigMor S T) {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ)
    (fixed : ∀ s (x : Var Γ s), index (S := T) (ν s x) = index (S := S) x) {s : S.Srt} (t : Term S Γ s) :
    lower (mapTerm F ν t) = mapHeads (changeHead F) (lower t) := by
  match t with
  | .var x => exact congrArg _ (fixed _ x)
  | .op o xs =>
      simp only [mapTerm, lower, mapHeads, lowerArgs_cast, lowerArgs_mapArgs F ν fixed xs, changeHead]

theorem lowerArgs_mapArgs (F : SigMor S T) {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ)
    (fixed : ∀ s (x : Var Γ s), index (S := T) (ν s x) = index (S := S) x)
    {as : List (List S.Srt × S.Srt)} (xs : Args S as Γ) :
    lowerArgs (mapArgs F ν xs) = mapFieldHeads (changeHead F) (lowerArgs xs) := by
  match xs with
  | .nil => rfl
  | .cons (bs := bs) x rest =>
      have lifted : ∀ (cs : Ctx S) s (x : Var (cs ++ Γ) s),
          index (S := T) (liftVarMap F.sortMap ν cs s x) = index (S := S) x := by
        intro cs
        induction cs with
        | nil => exact fixed
        | cons _ cs ih =>
            intro s x
            cases x with
            | zero => rfl
            | succ x => exact congrArg Nat.succ (ih s x)
      simp only [mapArgs, lowerArgs, mapFieldHeads, List.length_map,
        lower_mapTerm F (liftVarMap F.sortMap ν bs) (lifted bs) x]
      exact congrArg _ (lowerArgs_mapArgs F ν fixed rest)
end

theorem index_mapVar {A : Signature} (f : S.Srt → A.Srt) : ∀ {Γ : Ctx S} (s : S.Srt) (x : Var Γ s),
    index (S := A) (mapVar f s x) = index (S := S) x
  | _, _, .zero => rfl
  | _, _, .succ x => congrArg Nat.succ (index_mapVar f _ x)

/-- In one context, equal trees have equal sorts. -/
theorem sort_of_lower {Γ : Ctx S} {s s' : S.Srt} (t : Term S Γ s) (t' : Term S Γ s')
    (same : lower t = lower t') : s = s' := by
  cases t with
  | var x =>
      obtain ⟨y, rfl, at_⟩ := var_of_lower same.symm
      clear same
      induction x with
      | zero =>
          cases y with
          | zero => rfl
          | succ y => simp [index] at at_
      | succ x ih =>
          cases y with
          | zero => simp [index] at at_
          | succ y => exact ih y (Nat.succ.inj at_)
  | op o xs =>
      cases t' with
      | var x => simp [lower] at same
      | op o' xs' => exact congrArg Sigma.fst (SignatureIndexedABT.Term.node.inj same).1

end Mettapedia.OSLF.Binding.CommonABT

namespace Mettapedia.OSLF.Binding.ContextualFamily.CommonABT

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapHeads mapFieldHeads mapHeads_comp mapFieldHeads_comp)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding.CommonABT

variable {S T : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}

/-- A head over a family of unknowns is an operation or an unknown. -/
def split : Head (signature S d) → Head S ⊕ V
  | ⟨s, .inl o⟩ => .inl ⟨s, o⟩
  | ⟨_, .inr (.mk i)⟩ => .inr i

/-- An operation, as a head over any family of unknowns. -/
def operation (h : Head S) : Head (signature S e) := ⟨h.1, .inl h.2⟩

/-- A term over a family of unknowns, with its sorts forgotten. -/
def skeleton {Γ : Ctx S} {s : S.Srt} (t : Term (signature S d) Γ s) : SignatureIndexedABT.Term (Head S ⊕ V) :=
  mapHeads split (lower t)

def skeletonArgs {Γ : Ctx S} {as : List (MetaArity S)} (xs : Args (signature S d) as Γ) :
    SignatureIndexedABT.Fields (Head S ⊕ V) :=
  mapFieldHeads split (lowerArgs xs)

variable {Γ : Ctx S} (a : OpenAssignment d e Γ)

mutual
/-- Supplying the unknowns of a term in a context gives the instance of its scheme. -/
theorem lower_act {Ξ Δ : Ctx S} {s : S.Srt} (depth : Nat)
    (ρ : Sub (signature S e) Γ Δ) (κ : Sub (signature S e) Ξ Δ)
    (shifted : ∀ s (x : Var Γ s), lower (ρ s x) = .idx (index (S := signature S e) x + depth))
    (fixed : ∀ s (x : Var Ξ s), lower (κ s x) = .idx (index (S := signature S e) x))
    (t : Term (signature S d) Ξ s) :
    lower (OpenAssignment.act a ρ κ t) = fill operation (fun i => lower (a i)) depth (skeleton t) := by
  match t with
  | .var x =>
      simp only [OpenAssignment.act, skeleton, lower, mapHeads, fill, fixed]
      exact congrArg _ (index_signature x)
  | .op (.inl o) xs =>
      simp only [OpenAssignment.act, skeleton, lower, mapHeads, split, fill,
        lowerArgs_actArgs depth ρ κ shifted fixed xs, operation]
      rfl
  | .op (.inr (.mk i)) xs =>
      simp only [OpenAssignment.act, skeleton, lower, mapHeads, split, fill]
      have fields := lowerArgs_actArgs depth ρ κ shifted fixed xs
      rw [skeletonArgs] at fields
      rw [← fields]
      refine lower_bind _ _ (fun r x => ?_) (a i)
      have count := lowerSpine_length (S := signature S e) (parameters := (d i).1)
        (OpenAssignment.actArgs a ρ κ xs)
      rw [children_lowerArgs (S := signature S e) (parameters := (d i).1)]
      rcases prefix_or_rest (S := signature S e) (d i).1 x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [ContextualAssignment.joinSub_prefix, index_prefix, supplied,
          lowerSpine_get (S := signature S e) (parameters := (d i).1) _ y]
        rfl
      · rw [ContextualAssignment.joinSub_ambient, index_weaken, supplied,
          List.getElem?_eq_none (by omega), shifted, count]
        simp only [Option.getD_none, Nat.add_sub_cancel]

theorem lowerArgs_actArgs {Ξ Δ : Ctx S} {as : List (MetaArity S)} (depth : Nat)
    (ρ : Sub (signature S e) Γ Δ) (κ : Sub (signature S e) Ξ Δ)
    (shifted : ∀ s (x : Var Γ s), lower (ρ s x) = .idx (index (S := signature S e) x + depth))
    (fixed : ∀ s (x : Var Ξ s), lower (κ s x) = .idx (index (S := signature S e) x))
    (xs : Args (signature S d) as Ξ) :
    lowerArgs (OpenAssignment.actArgs a ρ κ xs) =
      fillFields operation (fun i => lower (a i)) depth (skeletonArgs xs) := by
  match xs with
  | .nil => rfl
  | .cons (bs := bs) x rest =>
      simp only [OpenAssignment.actArgs, skeletonArgs, lowerArgs, mapFieldHeads, fillFields]
      refine congrArg₂ (SignatureIndexedABT.Fields.cons bs.length) ?_
        (lowerArgs_actArgs depth ρ κ shifted fixed rest)
      exact lower_act (depth + bs.length) _ _ (lower_weakenSub ρ depth shifted bs)
        (lower_liftSub κ fixed bs) x
end

theorem split_change (F : SigMor S T) (d : V → MetaArity S) :
    split ∘ changeHead (F.withFamily d) = Sum.map (changeHead F) id ∘ split := by
  funext h
  match h with
  | ⟨_, .inl _⟩ => rfl
  | ⟨_, .inr (.mk _)⟩ => rfl

/-- **An instance of a term, after a change of its signature, is the instance of its scheme.** -/
theorem lowerArgs_instance (F : SigMor S T) {d : V → MetaArity S} {e : W → MetaArity T} {Ω : Ctx T}
    (a : OpenAssignment (F.toDerived.mapDeclaration d) e Ω) {Ξ : Ctx S} {Δ : Ctx T} (depth : Nat)
    (ρ : Sub (signature T e) Ω Δ) (κ : Sub (signature T e) (Ξ.map F.sortMap) Δ)
    (shifted : ∀ s (x : Var Ω s), lower (ρ s x) = .idx (index (S := signature T e) x + depth))
    (fixed : ∀ s (x : Var (Ξ.map F.sortMap) s), lower (κ s x) = .idx (index (S := signature T e) x))
    {as : List (MetaArity S)} (xs : Args (signature S d) as Ξ) :
    lowerArgs (OpenAssignment.actArgs a ρ κ (mapArgs (F.withFamily d) (mapVar F.sortMap) xs)) =
      fillFields (operation ∘ changeHead F) (fun i => lower (a i)) depth (skeletonArgs xs) := by
  rw [lowerArgs_actArgs a depth ρ κ shifted fixed, skeletonArgs,
    lowerArgs_mapArgs (F.withFamily d) _ (fun s x => index_mapVar (S := signature S d)
      (A := signature T (F.toDerived.mapDeclaration d)) F.sortMap s x), mapFieldHeads_comp, split_change,
    ← mapFieldHeads_comp, fillFields_mapHeads]
  rfl

section Whole
variable {S T : Signature} {V W : Type}

/-- **An instance of a term, after a change of its signature, is the instance of its scheme.** -/
theorem lower_instance (F : SigMor S T) {d : V → MetaArity S} {e : W → MetaArity T} {Ω : Ctx T}
    (a : OpenAssignment (F.toDerived.mapDeclaration d) e Ω) {Ξ : Ctx S} {Ξ' Δ : Ctx T} (depth : Nat)
    (ν : VarMap F.sortMap Ξ Ξ') (places : ∀ s (x : Var Ξ s), index (S := T) (ν s x) = index (S := S) x)
    (ρ : Sub (signature T e) Ω Δ) (κ : Sub (signature T e) Ξ' Δ)
    (shifted : ∀ s (x : Var Ω s), lower (ρ s x) = .idx (index (S := signature T e) x + depth))
    (fixed : ∀ s (x : Var Ξ' s), lower (κ s x) = .idx (index (S := signature T e) x))
    {s : S.Srt} (t : Term (signature S d) Ξ s) :
    lower (OpenAssignment.act a ρ κ (mapTerm (F.withFamily d) ν t)) =
      fill (operation ∘ changeHead F) (fun i => lower (a i)) depth (skeleton t) := by
  have index_signature' {A : Signature} {N : Type} {d : N → MetaArity A} {Γ : Ctx A} {s : A.Srt} (x : Var Γ s) :
      index (S := signature A d) x = index (S := A) x := by
    induction x with
    | zero => rfl
    | succ x ih => exact congrArg Nat.succ ih
  rw [lower_act a depth ρ κ shifted fixed, skeleton,
    lower_mapTerm (F.withFamily d) _ (fun s x => (index_signature' (ν s x)).trans
      ((places s x).trans (index_signature' x).symm)), mapHeads_comp, split_change, ← mapHeads_comp, fill_mapHeads]
  rfl

/-- The arguments of an unknown at its own variables, renamed to consecutive positions. -/
theorem variables_selfArgs {N : Type} {d : N → MetaArity S} : ∀ (bs : Ctx S) {Δ : Ctx S} (r : Ren (signature S d) bs Δ)
    (c : Nat) (_ : ∀ s (v : Var bs s), index (S := signature S d) (r s v) = index (S := signature S d) v + c),
    variables? (skeletonArgs (renameArgs r (selfArgs (T := signature S d) bs))) = some (List.range' c bs.length)
  | [], _, _, _, _ => rfl
  | b :: bs, _, r, c, places => by
      have first := places _ (.zero : Var (b :: bs) b)
      have rest := variables_selfArgs (d := d) bs (fun s v => r s (.succ v)) (c + 1) fun s v => by
        rw [places s (.succ v)]
        simp only [index]
        omega
      have joined : renameArgs r (selfArgs (T := signature S d) (b :: bs)) =
          .cons (bs := []) (.var (r b .zero)) (renameArgs (fun s v => r s (.succ v)) (selfArgs (T := signature S d) bs)) :=
        congrArg (Args.cons (bs := []) (Term.var (S := signature S d) (r b .zero))) (renameArgs_comp _ _ _)
      rw [joined]
      simp only [skeletonArgs, lowerArgs, lower, mapFieldHeads, mapHeads, List.length_nil, variables?] at rest ⊢
      rw [rest, first]
      simp only [index, Option.map_some, List.length_cons, List.range'_succ, Nat.zero_add]

end Whole

end Mettapedia.OSLF.Binding.ContextualFamily.CommonABT

#print axioms Mettapedia.OSLF.Binding.ContextualFamily.CommonABT.lowerArgs_instance
