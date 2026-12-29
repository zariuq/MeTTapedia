module

public import Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.HigherOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Quotation
public import Mathlib.Data.List.Perm.Basic

/-!
# Delimited control in the space and contextual effect handlers

Delimited control (`all` / `collapse` and `one` / `first-one-wins`) is encoded
directly in higher-order constraint multiset rewriting (`RuleSyntax`) over a
native binding signature (`Mettapedia.OSLF.Binding.Signature`) using only
`take`, `read`, `make`, object binders, quotation (`@`), and contextual
activation (`*`).  No fresh-name generator, absence check, `await`, or `collect`
clause is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.DelimitedControl

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations canonical canonicalOpening canonical_fresh copair)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)

/-! ## Part I: General ground-space bisimulation for higher-order `RuleSyntax` -/

namespace GroundBridge

section Generic

variable {S : Signature}

/-- The ground declaration frame: no schematic metavariables. -/
abbrev ground (S : Signature) : Frame S := ⟨Empty, Empty.elim⟩

/-- Embed a closed binding term into any declaration frame as a rigid observation. -/
def label (a : Frame S) {Γ : Ctx S} {sort : S.Srt} (t : Term S Γ sort) : Terms S a :=
  observe (Rigid.includeTerm a.arity t)

theorem label_injective (a : Frame S) {Γ : Ctx S} {sort : S.Srt} :
    Function.Injective (fun t : Term S Γ sort => label a t) :=
  fun _ _ h => Rigid.include_injective a.arity _ _ (observe_injective h)

theorem label_at {a b : Frame S} (σ : Assignment a.arity b.arity)
    {Γ : Ctx S} {sort : S.Srt} (t : Term S Γ sort) :
    instantiateObservation σ (label a t) = label b t :=
  congrArg observe (Rigid.instantiate_include σ t)

mutual
/-- Strip the empty metavariable family from a ground contextual term. -/
def unincludeTerm : {Γ : Ctx S} → {sort : S.Srt} →
    Term (signature S (ground S).arity) Γ sort → Term S Γ sort
  | _, _, .var i => .var i
  | _, _, .op (.inl o) args => .op o (unincludeArgs args)
  | _, _, .op (.inr (.mk e)) _ => nomatch e

def unincludeArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (signature S (ground S).arity) as Γ → Args S as Γ
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (unincludeTerm h) (unincludeArgs t)
end

mutual
theorem includeTerm_unincludeTerm : ∀ {Γ : Ctx S} {sort : S.Srt}
    (t : Term (signature S (ground S).arity) Γ sort),
    Rigid.includeTerm (ground S).arity (unincludeTerm t) = t
  | _, _, .var _ => rfl
  | _, _, .op (.inl o) args =>
      congrArg (Term.op (S := signature S (ground S).arity) (.inl o)) (includeArgs_unincludeArgs args)
  | _, _, .op (.inr (.mk e)) _ => nomatch e

theorem includeArgs_unincludeArgs : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (args : Args (signature S (ground S).arity) as Γ),
    Rigid.includeArgs (ground S).arity (unincludeArgs args) = args
  | _, _, .nil => rfl
  | _, _, .cons h t =>
      congrArg₂ Args.cons (includeTerm_unincludeTerm h) (includeArgs_unincludeArgs t)
end

mutual
theorem unincludeTerm_includeTerm : ∀ {Γ : Ctx S} {sort : S.Srt} (t : Term S Γ sort),
    unincludeTerm (Rigid.includeTerm (ground S).arity t) = t
  | _, _, .var _ => rfl
  | _, _, .op o args => congrArg (Term.op o) (unincludeArgs_includeArgs args)

theorem unincludeArgs_includeArgs : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (args : Args S as Γ),
    unincludeArgs (Rigid.includeArgs (ground S).arity args) = args
  | _, _, .nil => rfl
  | _, _, .cons h t =>
      congrArg₂ Args.cons (unincludeTerm_includeTerm h) (unincludeArgs_includeArgs t)
end

theorem unincludeTerm_bind {Γ Δ : Ctx S} {sort : S.Srt}
    (env : Sub (signature S (ground S).arity) Γ Δ)
    (t : Term (signature S (ground S).arity) Γ sort) :
    unincludeTerm (S := S) (OSLF.Binding.bind env t) =
      OSLF.Binding.bind (fun s i => unincludeTerm (S := S) (env s i)) (unincludeTerm (S := S) t) := by
  apply Rigid.include_injective (ground S).arity
  rw [includeTerm_unincludeTerm, Rigid.include_bind, includeTerm_unincludeTerm]
  congr 1
  funext s i
  exact (includeTerm_unincludeTerm (env s i)).symm

theorem argsToSub_unincludeArgs :
    ∀ (params : Ctx S) {Γ : Ctx S}
      (args : Args (signature S (ground S).arity) (params.map fun s => ([], s)) Γ)
      (s : S.Srt) (i : Var params s),
      argsToSub (unincludeArgs args) s i = unincludeTerm (argsToSub args s i)
  | [], _, _, _, i => nomatch i
  | _ :: _, _, .cons _ _, _, .zero => rfl
  | _ :: rest, _, .cons _ tail, s, .succ i => argsToSub_unincludeArgs rest tail s i

mutual
/-- Constructor patterns over a declaration frame: variables, rigid signature
operators, and schematic metavariables applied to their formal parameters
(including higher-order metavariables beneath object binders). -/
inductive RigidMatchable {F : Frame S} :
    {Γ : Ctx S} → {sort : S.Srt} → Term (signature S F.arity) Γ sort → Prop where
  | var {Γ : Ctx S} {sort : S.Srt} (i : Var Γ sort) : RigidMatchable (.var i)
  | op {Γ : Ctx S} {sort : S.Srt} (o : S.Op sort)
      {args : Args (signature S F.arity) (S.arity o) Γ} :
      RigidMatchableArgs args → RigidMatchable (.op (.inl o) args)
  | gen (v : F.Names) : RigidMatchable (generator F.arity v)

inductive RigidMatchableArgs {F : Frame S} :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
      Args (signature S F.arity) as Γ → Prop where
  | nil {Γ : Ctx S} : RigidMatchableArgs (Args.nil (S := signature S F.arity) (Γ := Γ))
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h : Term (signature S F.arity) (bs ++ Γ) s}
      {t : Args (signature S F.arity) as Γ} :
      RigidMatchable h → RigidMatchableArgs t → RigidMatchableArgs (.cons h t)
end

mutual
/-- Whether metavariable `v` occurs anywhere in a contextual term. -/
def MentionsMeta {F : Frame S} (v : F.Names) :
    {Γ : Ctx S} → {sort : S.Srt} → Term (signature S F.arity) Γ sort → Prop
  | _, _, .var _ => False
  | _, _, .op (.inl _) args => MentionsMetaArgs v args
  | _, _, .op (.inr (.mk w)) args => v = w ∨ MentionsMetaArgs v args

def MentionsMetaArgs {F : Frame S} (v : F.Names) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
      Args (signature S F.arity) as Γ → Prop
  | _, _, .nil => False
  | _, _, .cons h t => MentionsMeta v h ∨ MentionsMetaArgs v t
end

mutual
theorem mentionsMeta_rename {F : Frame S} (v : F.Names) :
    ∀ {Γ Δ : Ctx S} {sort : S.Srt} (ρ : Ren S Γ Δ)
      (t : Term (signature S F.arity) Γ sort),
      MentionsMeta v (rename ρ t) → MentionsMeta v t
  | _, _, _, _, .var _, h => h
  | _, _, _, ρ, .op (.inl _) args, h => mentionsMetaArgs_renameArgs v ρ args h
  | _, _, _, ρ, .op (.inr (.mk _)) args, h =>
      h.imp_right (mentionsMetaArgs_renameArgs v ρ args)

theorem mentionsMetaArgs_renameArgs {F : Frame S} (v : F.Names) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ)
      (args : Args (signature S F.arity) as Γ),
      MentionsMetaArgs v (renameArgs ρ args) → MentionsMetaArgs v args
  | _, _, _, _, .nil, h => h
  | _, _, _, ρ, .cons (bs := bs) head tail, h =>
      h.imp (mentionsMeta_rename v (liftRen ρ bs) head) (mentionsMetaArgs_renameArgs v ρ tail)
end

theorem mentionsMetaArgs_selfArgs {F : Frame S} (v : F.Names) :
    ∀ (params : Ctx S),
      ¬ MentionsMetaArgs v (selfArgs (T := signature S F.arity) params)
  | [] => id
  | _ :: rest => by
      rintro (h0 | hrest)
      · exact h0
      · exact mentionsMetaArgs_selfArgs v rest (mentionsMetaArgs_renameArgs v _ _ hrest)

theorem mentionsMeta_generator_iff {F : Frame S} (v w : F.Names) :
    MentionsMeta v (generator F.arity w) ↔ v = w := by
  simp only [generator, MentionsMeta]
  exact ⟨fun h => h.resolve_right (mentionsMetaArgs_selfArgs v _), Or.inl⟩

mutual
/-- Any two assignments mapping the same rigid constructor pattern to the same
ground term must agree with a unique ground image on every metavariable in the
pattern, across arbitrary target frames. -/
theorem rigidMatch_invert_unique {F B B' : Frame S}
    {σ : Assignment F.arity B.arity} {σ' : Assignment F.arity B'.arity} :
    ∀ {Γ : Ctx S} {sort : S.Srt} {pat : Term (signature S F.arity) Γ sort},
      RigidMatchable pat →
      ∀ {t : Term S Γ sort},
        instantiate σ pat = Rigid.includeTerm B.arity t →
        instantiate σ' pat = Rigid.includeTerm B'.arity t →
        ∀ v, MentionsMeta v pat →
          ∃ g : Term S (F.arity v).1 (F.arity v).2,
            σ v = Rigid.includeTerm B.arity g ∧ σ' v = Rigid.includeTerm B'.arity g
  | _, _, _, .var _, _, _, _, _, hm => nomatch hm
  | _, _, _, .gen w, t, h1, h2, v, hm => by
      obtain rfl := (mentionsMeta_generator_iff v w).mp hm
      rw [instantiate_generator] at h1 h2
      exact ⟨t, h1, h2⟩
  | _, _, _, .op o hargs, t, h1, h2, v, hm => by
      cases t with
      | var => cases h1
      | op o' targs =>
          have hEqO : o = o' := Sum.inl.inj (Term.op.inj h1).1
          subst hEqO
          have h1' : instantiateArgs σ _ = Rigid.includeArgs B.arity targs :=
            eq_of_heq (Term.op.inj h1).2
          have h2' : instantiateArgs σ' _ = Rigid.includeArgs B'.arity targs :=
            eq_of_heq (Term.op.inj h2).2
          exact rigidMatch_invertArgs_unique hargs targs h1' h2' v hm

theorem rigidMatch_invertArgs_unique {F B B' : Frame S}
    {σ : Assignment F.arity B.arity} {σ' : Assignment F.arity B'.arity} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {pats : Args (signature S F.arity) as Γ},
      RigidMatchableArgs pats →
      ∀ (ts : Args S as Γ),
        instantiateArgs σ pats = Rigid.includeArgs B.arity ts →
        instantiateArgs σ' pats = Rigid.includeArgs B'.arity ts →
        ∀ v, MentionsMetaArgs v pats →
          ∃ g : Term S (F.arity v).1 (F.arity v).2,
            σ v = Rigid.includeTerm B.arity g ∧ σ' v = Rigid.includeTerm B'.arity g
  | _, _, _, .nil, _, _, _, _, hm => nomatch hm
  | _, _, _, .cons hp hps, .cons _ _, h1, h2, v, hm => by
      have p1 := Args.cons.inj h1
      have p2 := Args.cons.inj h2
      rcases hm with hHead | hTail
      · exact rigidMatch_invert_unique hp p1.1 p2.1 v hHead
      · exact rigidMatch_invertArgs_unique hps _ p1.2 p2.2 v hTail
end

mutual
/-- Instantiating any higher-order contextual term (including metavariable
applications beneath binders) along an assignment that agrees with a ground
assignment produces the rigid inclusion of the ground instantiation. -/
theorem instantiate_rigid_of_agree {F B : Frame S}
    {σ : Assignment F.arity B.arity} {h : Assignment F.arity (ground S).arity} :
    ∀ {Γ : Ctx S} {sort : S.Srt} (u : Term (signature S F.arity) Γ sort),
      (∀ v, MentionsMeta v u → σ v = Rigid.includeTerm B.arity (unincludeTerm (h v))) →
      instantiate σ u = Rigid.includeTerm B.arity (unincludeTerm (instantiate h u))
  | _, _, .var _, _ => rfl
  | _, _, .op (.inl o) args, hAgree =>
      congrArg (Term.op (S := signature S B.arity) (.inl o)) (instantiateArgs_rigid_of_agree args hAgree)
  | _, _, .op (.inr (.mk w)) args, hAgree => by
      have hw : σ w = Rigid.includeTerm B.arity (unincludeTerm (h w)) :=
        hAgree w (.inl rfl)
      have hargs : instantiateArgs σ args =
          Rigid.includeArgs B.arity (unincludeArgs (instantiateArgs h args)) :=
        instantiateArgs_rigid_of_agree args (fun v hv => hAgree v (.inr hv))
      have hArgSub : ∀ (params : Ctx S) {Γ : Ctx S}
          (as : Args S (params.map fun s => ([], s)) Γ) (s : S.Srt) (i : Var params s),
          argsToSub (Rigid.includeArgs B.arity as) s i =
            Rigid.includeTerm B.arity (argsToSub as s i) := by
        intro params
        induction params with
        | nil => intro _ _ _ idx; exact nomatch idx
        | cons _ rest ih =>
            intro _ as s idx
            cases as with
            | cons hd tl =>
                cases idx with
                | zero => rfl
                | succ idx' => exact ih tl s idx'
      simp only [instantiate, hw, hargs]
      rw [unincludeTerm_bind, Rigid.include_bind]
      congr 1
      funext s i
      rw [hArgSub _ (unincludeArgs (instantiateArgs h args)) s i, argsToSub_unincludeArgs]

theorem instantiateArgs_rigid_of_agree {F B : Frame S}
    {σ : Assignment F.arity B.arity} {h : Assignment F.arity (ground S).arity} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      (args : Args (signature S F.arity) as Γ),
      (∀ v, MentionsMetaArgs v args → σ v = Rigid.includeTerm B.arity (unincludeTerm (h v))) →
      instantiateArgs σ args =
        Rigid.includeArgs B.arity (unincludeArgs (instantiateArgs h args))
  | _, _, .nil, _ => rfl
  | _, _, .cons hd tl, hAgree =>
      congrArg₂ Args.cons
        (instantiate_rigid_of_agree hd (fun v hv => hAgree v (.inl hv)))
        (instantiateArgs_rigid_of_agree tl (fun v hv => hAgree v (.inr hv)))
end

/-- A rule uses only rigid constructor patterns of closed sort `atomSort` in
`take`/`read`, no `tell`/`checks`/`collect`, at most one `read` (so `take` and
`read` occurrences are always pairwise distinct), and binds every local
metavariable in `take ++ read`. -/
structure WellFormedRule (atomSort : S.Srt) (r : Rule (Terms S)) : Prop where
  noTell : r.body.tell = []
  noChecks : r.body.checks = []
  noCollect : r.collect = []
  atMostOneRead : r.body.read.length ≤ 1
  takeShape : ∀ obs ∈ r.body.take,
    ∃ (t : Term (signature S r.locals.arity) [] atomSort),
      obs = observe t ∧ RigidMatchable t
  readShape : ∀ obs ∈ r.body.read,
    ∃ (t : Term (signature S r.locals.arity) [] atomSort),
      obs = observe t ∧ RigidMatchable t
  prodShape : ∀ obs ∈ r.body.produce,
    ∃ (t : Term (signature S r.locals.arity) [] atomSort), obs = observe t
  covered : ∀ v : r.locals.Names,
    ∃ obs ∈ r.body.take ++ r.body.read, MentionsMeta v obs.2.2

/-- A single ground rule firing: some ground assignment realizes `take`, `read`,
and `produce` on closed atoms of sort `atomSort`. -/
def GroundRuleFires (atomSort : S.Srt) (r : Rule (Terms S))
    (taken read made : List (Term S [] atomSort)) : Prop :=
  ∃ h : Assignment r.locals.arity (ground S).arity,
    r.body.take.map (instantiateObservation h) = taken.map (label (ground S)) ∧
    r.body.read.map (instantiateObservation h) = read.map (label (ground S)) ∧
    r.body.produce.map (instantiateObservation h) = made.map (label (ground S))

/-- Multiset rewriting induced by a `RuleSyntax.Program` on closed atoms. -/
def MultisetStep (atomSort : S.Srt) (P : RuleSyntax.Program (Terms S))
    (M M' : Multiset (Term S [] atomSort)) : Prop :=
  open scoped Classical in
  ∃ r ∈ P, ∃ taken read made : List (Term S [] atomSort),
    GroundRuleFires atomSort r taken read made ∧
    Multiset.ofList taken + Multiset.ofList read ≤ M ∧
    M' = M - Multiset.ofList taken + Multiset.ofList made

/-- Every solution of `w.knowledge` evaluates occurrence `o` to the rigid ground
atom `a`. -/
def Carries {O : Type} {atomSort : S.Srt}
    (w : RuleSyntax.State (Terms S) O) (o : O) (a : Term S [] atomSort) : Prop :=
  ∀ (b : Frame S) (σ : Assignment w.frame.arity b.arity),
    (contextual S).Models σ w.knowledge →
    instantiateObservation σ (w.label o) = label b a

/-- A `RuleSyntax.State` carries a ground multiset `M` when its knowledge is
solvable and every present occurrence denotes a ground atom whose bag is `M`. -/
def CarriesBag {O : Type} {atomSort : S.Srt}
    (w : RuleSyntax.State (Terms S) O) (M : Multiset (Term S [] atomSort)) : Prop :=
  (contextual S).Solvable w.knowledge ∧
  ∃ term : O → Term S [] atomSort,
    (∀ o ∈ w.present, Carries w o (term o)) ∧
    w.present.val.map term = M

/-- Extract distinct occurrences matching a sub-multiset of labels. -/
private theorem exists_occs_of_le_map {O α : Type} [DecidableEq O]
    {s : Finset O} {f : O → α} :
    ∀ {l : List α}, Multiset.ofList l ≤ s.val.map f →
      ∃ os : List O, os.Nodup ∧ (∀ o ∈ os, o ∈ s) ∧ os.map f = l
  | [], _ => ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl⟩
  | b :: bs, hle => by
      have hb : b ∈ s.val.map f :=
        Multiset.mem_of_le hle (by simp)
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      have hErase : s.val = a ::ₘ (s.erase a).val := (Multiset.cons_erase ha).symm
      rw [hErase, Multiset.map_cons] at hle
      have hle' : Multiset.ofList bs ≤ (s.erase a).val.map f :=
        (Multiset.cons_le_cons_iff (f a)).mp hle
      obtain ⟨os, hnd, hsub, hmap⟩ := exists_occs_of_le_map hle'
      refine ⟨a :: os, List.nodup_cons.mpr ⟨fun hmem => (Finset.mem_erase.mp (hsub a hmem)).1 rfl, hnd⟩,
        fun o ho => ?_, by simp [hmap]⟩
      rcases List.mem_cons.mp ho with rfl | hrest
      · exact ha
      · exact Finset.mem_of_mem_erase (hsub o hrest)

/-- Pick `n` distinct fresh identifiers outside `avoid`. -/
private theorem reserve_fresh {O : Type} [DecidableEq O] [Infinite O]
    (avoid : Finset O) :
    ∀ n : Nat, ∃ os : List O, os.length = n ∧ os.Nodup ∧ ∀ o ∈ os, o ∉ avoid
  | 0 => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | n + 1 => by
      obtain ⟨os, hlen, hnd, hfree⟩ := reserve_fresh avoid n
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (avoid ∪ os.toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
      refine ⟨x :: os, by simp [hlen], List.nodup_cons.mpr ⟨hx.2, hnd⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact hx.1
      · exact hfree y hrest

private theorem map_zip_eq_iff {α β γ : Type} (f : α → γ) (g : β → γ) :
    ∀ (xs : List α) (ys : List β),
      xs.map f = ys.map g →
      xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, f p.1 = g p.2
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hcons := List.cons.inj h
      have ih := map_zip_eq_iff f g xs ys hcons.2
      refine ⟨congrArg Nat.succ ih.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hcons.1
      · exact ih.2 p hrest

private def relabelTerm {O α : Type} [DecidableEq O]
    (term : O → α) (made : List O) (madeVals : List α) (o : O) : α :=
  match (made.zip madeVals).find? (fun p => p.1 == o) with
  | some (_, v) => v
  | none => term o

private theorem relabel_bag {O α : Type} [DecidableEq O]
    {present : Finset O} {taken made : List O}
    (term : O → α) {madeVals : List α}
    (hTakenNd : taken.Nodup) (hTakenSub : ∀ o ∈ taken, o ∈ present)
    (hMadeNd : made.Nodup) (hMadeFresh : ∀ o ∈ made, o ∉ present)
    (hMadeLen : made.length = madeVals.length) :
    open scoped Classical in
    (∀ o ∈ present, o ∉ made → relabelTerm term made madeVals o = term o) ∧
    (∀ p ∈ made.zip madeVals, relabelTerm term made madeVals p.1 = p.2) ∧
    ((present \ taken.toFinset) ∪ made.toFinset).val.map (relabelTerm term made madeVals) =
      present.val.map term - Multiset.ofList (taken.map term) + Multiset.ofList madeVals := by
  classical
  let nextPresent := (present \ taken.toFinset) ∪ made.toFinset
  let term' := relabelTerm term made madeVals
  change (∀ o ∈ present, o ∉ made → term' o = term o) ∧
    (∀ p ∈ made.zip madeVals, term' p.1 = p.2) ∧
    nextPresent.val.map term' =
      present.val.map term - Multiset.ofList (taken.map term) + Multiset.ofList madeVals
  have hFindNone : ∀ {o : O}, o ∉ made →
      (made.zip madeVals).find? (fun p => p.1 == o) = none := by
    intro o ho
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    exact ho (heq ▸ (List.of_mem_zip hp).1)
  have hFindSome : ∀ {l : List O} {vs : List α}, l.Nodup → l.length = vs.length →
      ∀ p ∈ l.zip vs, (l.zip vs).find? (fun q => q.1 == p.1) = some p := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hp; simp at hp
    | cons a as ih =>
        intro vs hnd hlen p hp
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            rcases List.mem_cons.mp hp with rfl | hrest
            · simp
            · have hne : (a == p.1) = false := by
                simp only [beq_eq_false_iff_ne]
                intro hEq
                exact (List.nodup_cons.mp hnd).1 (hEq ▸ (List.of_mem_zip hrest).1)
              simp only [List.zip_cons_cons, List.find?_cons, hne]
              exact ih (List.nodup_cons.mp hnd).2 (Nat.succ.inj hlen) p hrest
  have hOld : ∀ o ∈ present, o ∉ made → term' o = term o := by
    intro o _ hnm
    simp [term', relabelTerm, hFindNone hnm]
  have hNew : ∀ p ∈ made.zip madeVals, term' p.1 = p.2 := by
    intro p hp
    simp [term', relabelTerm, hFindSome hMadeNd hMadeLen p hp]
  refine ⟨hOld, hNew, ?_⟩
  have hDisj : Disjoint (present \ taken.toFinset) made.toFinset := by
    rw [Finset.disjoint_left]
    intro o ho hmade
    exact hMadeFresh o (List.mem_toFinset.mp hmade) (Finset.mem_sdiff.mp ho).1
  have hUnion : nextPresent.val = (present \ taken.toFinset).val + made.toFinset.val := by
    rw [show nextPresent = (present \ taken.toFinset).disjUnion made.toFinset hDisj from
      (Finset.disjUnion_eq_union _ _ hDisj).symm]
    rfl
  have hTakenSub' : taken.toFinset ⊆ present := by
    intro o ho
    exact hTakenSub o (List.mem_toFinset.mp ho)
  have hTakenVal : taken.toFinset.val = Multiset.ofList taken := by
    simp [List.dedup_eq_self.mpr hTakenNd]
  have hDiffAdd : (present \ taken.toFinset).val + Multiset.ofList taken = present.val := by
    rw [← hTakenVal]
    have hEq := congrArg Finset.val (Finset.sdiff_union_of_subset hTakenSub')
    rw [← Finset.disjUnion_eq_union _ _ Finset.sdiff_disjoint] at hEq
    exact hEq
  have hDiffMap : (present \ taken.toFinset).val.map term' =
      (present \ taken.toFinset).val.map term := by
    apply Multiset.map_congr rfl
    intro o ho
    have hp : o ∈ present := (Finset.mem_sdiff.mp ho).1
    exact hOld o hp (fun hm => hMadeFresh o hm hp)
  have hLeft : (present \ taken.toFinset).val.map term =
      present.val.map term - Multiset.ofList (taken.map term) := by
    have hEq : (present \ taken.toFinset).val.map term + (Multiset.ofList taken).map term =
        present.val.map term := by
      rw [← Multiset.map_add, hDiffAdd]
    have hEq' : (present \ taken.toFinset).val.map term + Multiset.ofList (taken.map term) =
        present.val.map term := by simpa using hEq
    exact (tsub_eq_of_eq_add hEq'.symm).symm
  have hMadeVal : made.toFinset.val = Multiset.ofList made := by
    simp [List.dedup_eq_self.mpr hMadeNd]
  have hRight : made.toFinset.val.map term' = Multiset.ofList madeVals := by
    rw [hMadeVal]
    change Multiset.ofList (made.map term') = Multiset.ofList madeVals
    congr 1
    apply List.ext_getElem
    · rw [List.length_map, hMadeLen]
    · intro i hi1 hi2
      rw [List.getElem_map]
      have hMem : (made[i]'(by simpa using hi1), madeVals[i]'hi2) ∈ made.zip madeVals := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi2, hMadeLen], by simp⟩
      exact hNew _ hMem
  rw [hUnion, Multiset.map_add, hDiffMap, hLeft, hRight]

private theorem enabled_selection_iff {O : Type} [DecidableEq O]
    (present : Finset O) (sel : Selection O) :
    Enabled (fun _ : O => ()) present (sel.commit (T := Unit)) ↔
      (∀ o ∈ sel.taken, o ∈ present) ∧
      (∀ o ∈ sel.read, o ∈ present) ∧
      (∀ o ∈ sel.taken, o ∉ sel.read) ∧
      (∀ o ∈ sel.made, o ∉ present) := by
  constructor
  · intro h
    refine ⟨fun o ho => h.taken_subset (by simp [Selection.commit, ho]),
      fun o ho => h.kept_subset (by simp [Selection.commit, ho]),
      fun o ht hr => ?_,
      fun o hm hp => ?_⟩
    · have h1 : o ∈ (sel.commit (T := Unit)).taken := by simp [Selection.commit, ht]
      have h2 : o ∈ (sel.commit (T := Unit)).kept := by simp [Selection.commit, hr]
      exact Finset.disjoint_left.mp h.apart h1 h2
    · have h1 : o ∈ (sel.commit (T := Unit)).made := by simp [Selection.commit, hm]
      exact Finset.disjoint_left.mp h.fresh h1 hp
  · rintro ⟨ht, hr, hap, hfr⟩
    refine ⟨fun o ho => ht o (by simpa [Selection.commit] using ho),
      fun o ho => hr o (by simpa [Selection.commit] using ho),
      Finset.disjoint_left.mpr (fun o ho1 ho2 =>
        hap o (by simpa [Selection.commit] using ho1) (by simpa [Selection.commit] using ho2)),
      Finset.disjoint_left.mpr (fun o ho1 ho2 =>
        hfr o (by simpa [Selection.commit] using ho1) ho2),
      fun _ hq => nomatch hq⟩

/-- **Forward bisimulation**: every ground multiset step of a well-formed
`RuleSyntax.Program` lifts to a genuine admitted `RuleSyntax.Transition` over
`Frames.contextual S`, preserving `CarriesBag`. -/
theorem bisim_forward {O : Type} [DecidableEq O] [Infinite O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, WellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M M' : Multiset (Term S [] atomSort)}
    (hCarry : CarriesBag w M) (hStep : MultisetStep atomSort P M M') :
    ∃ w', RuleSyntax.Transition (contextual S) O (declarations S) P w w' ∧ CarriesBag w' M' := by
  classical
  obtain ⟨⟨b0, g0, hg0⟩, term, hTerm, rfl⟩ := hCarry
  obtain ⟨r, ⟨site, hSite⟩, taken, read, made, ⟨hG, hTakeEq, hReadEq, hProdEq⟩, hLe, rfl⟩ := hStep
  have wf : WellFormedRule atomSort r := hWF r ⟨site, hSite⟩
  have hLeApp : Multiset.ofList (taken ++ read) ≤ w.present.val.map term := by
    simpa [Multiset.coe_add] using hLe
  obtain ⟨allOccs, hAllNd, hAllSub, hAllMap⟩ := exists_occs_of_le_map hLeApp
  let takenOccs := allOccs.take taken.length
  let readOccs := allOccs.drop taken.length
  have hAllEq : takenOccs ++ readOccs = allOccs := List.take_append_drop _ _
  have hTakenMap : takenOccs.map term = taken := by
    have := congrArg (List.take taken.length) hAllMap
    rw [← List.map_take, List.take_left] at this
    exact this
  have hReadMap : readOccs.map term = read := by
    have := congrArg (List.drop taken.length) hAllMap
    rw [← List.map_drop, List.drop_left] at this
    exact this
  have hTakenNd : takenOccs.Nodup := (List.nodup_append.mp (hAllEq.symm ▸ hAllNd)).1
  have hApart : ∀ o ∈ takenOccs, o ∉ readOccs :=
    fun o ht hr => (List.nodup_append.mp (hAllEq.symm ▸ hAllNd)).2.2 o ht o hr rfl
  have hTakenSub : ∀ o ∈ takenOccs, o ∈ w.present :=
    fun o ho => hAllSub o (hAllEq ▸ List.mem_append_left _ ho)
  have hReadSub : ∀ o ∈ readOccs, o ∈ w.present :=
    fun o ho => hAllSub o (hAllEq ▸ List.mem_append_right _ ho)
  obtain ⟨madeOccs, hMadeLen, hMadeNd, hMadeFresh⟩ := reserve_fresh w.present made.length
  let sel : Selection O := ⟨takenOccs, readOccs, madeOccs⟩
  let f : Firing O (declarations S) P w.frame := canonical r ⟨site, hSite⟩ sel []
  have hTakeZip := map_zip_eq_iff (instantiateObservation hG) (label (ground S)) r.body.take taken hTakeEq
  have hReadZip := map_zip_eq_iff (instantiateObservation hG) (label (ground S)) r.body.read read hReadEq
  have hProdZip := map_zip_eq_iff (instantiateObservation hG) (label (ground S)) r.body.produce made hProdEq
  have hTakenLen : r.body.take.length = takenOccs.length := by
    rw [hTakeZip.1, ← hTakenMap, List.length_map]
  have hReadLen : r.body.read.length = readOccs.length := by
    rw [hReadZip.1, ← hReadMap, List.length_map]
  have hProdLen : r.body.produce.length = madeOccs.length := by
    rw [hProdZip.1, hMadeLen]
  -- Lift ground assignment `hG` to target frame `b0`.
  let h0 : Assignment r.locals.arity b0.arity :=
    fun v => Rigid.includeTerm b0.arity (unincludeTerm (hG v))
  have hEvalLift : ∀ obs : Terms S r.locals,
      obs.1 = [] → obs.2.1 = atomSort →
      ∀ a : Term S [] atomSort,
        instantiateObservation hG obs = label (ground S) a →
        instantiateObservation h0 obs = label b0 a := by
    intro ⟨Γ, srt, u⟩ hΓ hSrt a hEq
    subst hΓ; subst hSrt
    have hUn : unincludeTerm (instantiate hG u) = a := by
      have h1 := observe_injective hEq
      have h2 := congrArg (unincludeTerm (S := S)) h1
      exact h2.trans (unincludeTerm_includeTerm a)
    apply congrArg observe
    rw [instantiate_rigid_of_agree (h := hG) u (fun _ _ => rfl), hUn]
  let joint := copair S g0 h0
  have hJointModels : (contextual S).Models joint (f.information (contextual S) w) := by
    intro e he
    unfold Firing.information at he
    have hNoTell : (f.opened (contextual S)).tell = [] := by
      simp [f, canonical, Firing.opened, RuleInstance.map, wf.noTell]
    rw [hNoTell, List.append_nil] at he
    rcases List.mem_append.mp he with hKR | hReadM
    · rcases List.mem_append.mp hKR with hKnow | hTakeM
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hKnow
        change instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) e0.1) =
          instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) e0.2)
        rw [Contextual.copair_weaken, Contextual.copair_weaken]
        exact hg0 e0 he0
      · unfold Firing.matching at hTakeM
        rw [← List.map_uncurry_zip_eq_zipWith] at hTakeM
        obtain ⟨⟨pOpen, o⟩, hZip, rfl⟩ := List.mem_map.mp hTakeM
        rw [Firing.opened, RuleInstance.map, List.zip_map_left] at hZip
        obtain ⟨⟨p, o'⟩, hZip', hEqPair⟩ := List.mem_map.mp hZip
        have hEqO : o = o' := (Prod.mk.inj hEqPair).2.symm
        have hEqP : instantiateObservation (canonicalOpening S w.frame r.locals) p = pOpen :=
          (Prod.mk.inj hEqPair).1
        subst hEqO; subst hEqP
        change instantiateObservation joint (instantiateObservation (canonicalOpening S w.frame r.locals) p) =
          instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) (w.label o))
        erw [Contextual.copair_opening, Contextual.copair_weaken]
        have hInPair : (p, term o) ∈ r.body.take.zip taken := by
          rw [← hTakenMap, List.zip_map_right]
          exact List.mem_map.mpr ⟨(p, o), hZip', rfl⟩
        obtain ⟨t, rfl, _⟩ := wf.takeShape p (List.of_mem_zip hZip').1
        rw [hEvalLift (observe t) rfl rfl (term o) (hTakeZip.2 _ hInPair)]
        exact (hTerm o (hTakenSub o (List.of_mem_zip hZip').2) b0 g0 hg0).symm
    · unfold Firing.matching at hReadM
      rw [← List.map_uncurry_zip_eq_zipWith] at hReadM
      obtain ⟨⟨pOpen, o⟩, hZip, rfl⟩ := List.mem_map.mp hReadM
      rw [Firing.opened, RuleInstance.map, List.zip_map_left] at hZip
      obtain ⟨⟨p, o'⟩, hZip', hEqPair⟩ := List.mem_map.mp hZip
      have hEqO : o = o' := (Prod.mk.inj hEqPair).2.symm
      have hEqP : instantiateObservation (canonicalOpening S w.frame r.locals) p = pOpen :=
        (Prod.mk.inj hEqPair).1
      subst hEqO; subst hEqP
      change instantiateObservation joint (instantiateObservation (canonicalOpening S w.frame r.locals) p) =
        instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) (w.label o))
      erw [Contextual.copair_opening, Contextual.copair_weaken]
      have hInPair : (p, term o) ∈ r.body.read.zip read := by
        rw [← hReadMap, List.zip_map_right]
        exact List.mem_map.mpr ⟨(p, o), hZip', rfl⟩
      obtain ⟨t, rfl, _⟩ := wf.readShape p (List.of_mem_zip hZip').1
      rw [hEvalLift (observe t) rfl rfl (term o) (hReadZip.2 _ hInPair)]
      exact (hTerm o (hReadSub o (List.of_mem_zip hZip').2) b0 g0 hg0).symm
  have hAdmits : (RuleSyntax.step (contextual S) O (declarations S) P).Admits f := by
    refine ⟨⟨canonical_fresh w r ⟨site, hSite⟩ sel [], hTakenNd, hMadeNd, hTakenLen, hReadLen, hProdLen, ?_⟩,
      ?_, ⟨b0, joint, hJointModels⟩, ?_⟩
    · simp [f, canonical, wf.noCollect]
    · refine (enabled_selection_iff _ _).mpr ⟨hTakenSub, hReadSub, hApart, hMadeFresh⟩
    · intro b σ _
      refine ⟨fun c hc => ?_, fun q hq => ?_⟩
      · simp [f, canonical, Firing.opened, RuleInstance.map, wf.noChecks] at hc
        exact nomatch hc
      · simp [f, canonical, Firing.collectOpened, wf.noCollect] at hq
        exact nomatch hq
  -- Construct updated ground labeling and prove `CarriesBag` for `f.result`.
  let w' := f.result (contextual S) w
  refine ⟨w', ⟨f, hAdmits, rfl⟩, ⟨b0, joint, hJointModels⟩, ?_⟩
  have hRB := relabel_bag term hTakenNd hTakenSub hMadeNd hMadeFresh hMadeLen
  have hPres : w'.present = (w.present \ takenOccs.toFinset) ∪ madeOccs.toFinset := by
    ext o
    simp [w', f, canonical, Firing.result, mem_fire, Selection.commit, sel, Finset.mem_union, Finset.mem_sdiff]
  refine ⟨relabelTerm term madeOccs made, ?_, ?_⟩
  · intro o ho b σ hSol
    dsimp only [w', Firing.result] at σ hSol ⊢
    by_cases hMade : o ∈ madeOccs
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMade
      have hIdxProd : i < r.body.produce.length := by omega
      have hIdxMade : i < made.length := by omega
      have hPairProd : (madeOccs[i], (f.opened (contextual S)).produce[i]'(by simpa [f, canonical, Firing.opened, RuleInstance.map] using hIdxProd)) ∈
          f.selection.made.zip (f.opened (contextual S)).produce := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [f, canonical, sel, Firing.opened, RuleInstance.map, hIdxProd, hi], by simp [f, canonical, sel]⟩
      have hLbl := f.result_label_made hAdmits.1 hPairProd
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hTermVal : relabelTerm term madeOccs made madeOccs[i] = made[i] := by
        apply hRB.2.1 (madeOccs[i], made[i])
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hIdxMade], by simp⟩
      rw [hTermVal]
      let pObs := r.body.produce[i]'hIdxProd
      obtain ⟨uProd, huProd⟩ := wf.prodShape pObs (List.getElem_mem hIdxProd)
      -- Every metavariable in `r.locals` is forced by `take ++ read` to equal `hG`.
      have hMetaAgree : ∀ v : r.locals.Names,
          (Assignment.compose σ f.opening) v = Rigid.includeTerm b.arity (unincludeTerm (hG v)) := by
        intro v
        obtain ⟨patObs, hPatMem, hMent⟩ := wf.covered v
        rcases List.mem_append.mp hPatMem with hInTake | hInRead
        · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInTake
          obtain ⟨patT, hPatObsEq, hRM⟩ := wf.takeShape patObs hInTake
          have hjT : j < takenOccs.length := by omega
          have hZipTake : ((f.opened (contextual S)).take[j]'(by simpa [f, canonical, Firing.opened, RuleInstance.map] using hj),
              takenOccs[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [f, canonical, sel, Firing.opened, RuleInstance.map, hj, hjT], by simp [f, canonical, sel]⟩
          have hSolved := f.take_solved hSol hZipTake
          simp only [f, canonical, Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
          erw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
          have hRHS := hTerm (takenOccs[j]'hjT) (hTakenSub _ (List.getElem_mem hjT)) b
            (Assignment.compose σ ((declarations S).weaken f.ext)) (f.knowledge_solved hSol)
          erw [hRHS] at hSolved
          rw [hPatEq, hPatObsEq] at hSolved
          have hPairG : (r.body.take[j]'hj, taken[j]'(by omega)) ∈ r.body.take.zip taken := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [hj, show j < taken.length by omega], by simp⟩
          have hGroundEq := hTakeZip.2 _ hPairG
          rw [hPatEq, hPatObsEq] at hGroundEq
          have hTakenEq : term (takenOccs[j]'hjT) = taken[j]'(by omega) := by
            have := congrArg (fun l => l[j]?) hTakenMap
            simpa [hjT, show j < taken.length by omega] using this
          rw [hTakenEq] at hSolved
          have hMent' : MentionsMeta v patT := by
            rw [hPatObsEq] at hMent
            exact hMent
          obtain ⟨gVal, hg1, hg2⟩ := rigidMatch_invert_unique hRM
            (observe_injective hSolved) (observe_injective hGroundEq) v hMent'
          dsimp only [f, canonical]
          rw [hg1, hg2, unincludeTerm_includeTerm]
        · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInRead
          obtain ⟨patT, hPatObsEq, hRM⟩ := wf.readShape patObs hInRead
          have hjR : j < readOccs.length := by omega
          have hZipRead : ((f.opened (contextual S)).read[j]'(by simpa [f, canonical, Firing.opened, RuleInstance.map] using hj),
              readOccs[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [f, canonical, sel, Firing.opened, RuleInstance.map, hj, hjR], by simp [f, canonical, sel]⟩
          have hSolved := f.read_solved hSol hZipRead
          simp only [f, canonical, Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
          erw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
          have hRHS := hTerm (readOccs[j]'hjR) (hReadSub _ (List.getElem_mem hjR)) b
            (Assignment.compose σ ((declarations S).weaken f.ext)) (f.knowledge_solved hSol)
          erw [hRHS] at hSolved
          rw [hPatEq, hPatObsEq] at hSolved
          have hPairG : (r.body.read[j]'hj, read[j]'(by omega)) ∈ r.body.read.zip read := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [hj, show j < read.length by omega], by simp⟩
          have hGroundEq := hReadZip.2 _ hPairG
          rw [hPatEq, hPatObsEq] at hGroundEq
          have hReadValEq : term (readOccs[j]'hjR) = read[j]'(by omega) := by
            have := congrArg (fun l => l[j]?) hReadMap
            simpa [hjR, show j < read.length by omega] using this
          rw [hReadValEq] at hSolved
          have hMent' : MentionsMeta v patT := by
            rw [hPatObsEq] at hMent
            exact hMent
          obtain ⟨gVal, hg1, hg2⟩ := rigidMatch_invert_unique hRM
            (observe_injective hSolved) (observe_injective hGroundEq) v hMent'
          dsimp only [f, canonical]
          rw [hg1, hg2, unincludeTerm_includeTerm]
      have hPairG : (pObs, made[i]'hIdxMade) ∈ r.body.produce.zip made := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hIdxProd, hIdxMade], by simp [pObs]⟩
      have hProdG := hProdZip.2 _ hPairG
      rw [huProd, instantiateObservation_observe] at hProdG
      have hUnProd : unincludeTerm (instantiate hG uProd) = made[i]'hIdxMade := by
        have h1 := observe_injective hProdG
        have h2 := congrArg (unincludeTerm (S := S)) h1
        exact h2.trans (unincludeTerm_includeTerm _)
      simp only [f, canonical, Firing.opened, RuleInstance.map, List.getElem_map, contextual]
      erw [instantiateObservation_comp]
      change instantiateObservation (Assignment.compose σ f.opening) pObs = label b (made[i]'hIdxMade)
      rw [huProd]
      erw [instantiateObservation_observe]
      apply congrArg observe
      erw [instantiate_rigid_of_agree (h := hG) uProd (fun v _ => hMetaAgree v), hUnProd]
    · have hLbl := f.result_label_other (X := contextual S) (s := w) (by simpa [f, canonical, sel] using hMade)
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hOldMem : o ∈ w.present := by
        rw [hPres, Finset.mem_union, Finset.mem_sdiff] at ho
        exact ho.elim And.left (fun hm => absurd (List.mem_toFinset.mp hm) hMade)
      rw [hRB.1 o hOldMem hMade]
      dsimp only [Firing.row, contextual]
      rw [instantiateObservation_comp]
      exact hTerm o hOldMem b (Assignment.compose σ ((declarations S).weaken f.ext))
        (f.knowledge_solved hSol)
  · rw [hPres, hRB.2.2, hTakenMap]
    convert rfl

/-- **Backward bisimulation**: every admitted `RuleSyntax.Transition` from a
grounded state corresponds to an exact `MultisetStep`, preserving `CarriesBag`. -/
theorem bisim_backward {O : Type} [DecidableEq O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, WellFormedRule atomSort r)
    {w w' : RuleSyntax.State (Terms S) O} {M : Multiset (Term S [] atomSort)}
    (hCarry : CarriesBag w M)
    (hStep : RuleSyntax.Transition (contextual S) O (declarations S) P w w') :
    ∃ M', MultisetStep atomSort P M M' ∧ CarriesBag w' M' := by
  classical
  obtain ⟨_, term, hTerm, rfl⟩ := hCarry
  obtain ⟨f, hAdmits, rfl⟩ := hStep
  have wf : WellFormedRule atomSort f.rule := hWF f.rule f.member
  obtain ⟨b0, σ0, hSol0⟩ := hAdmits.2.2.1
  have hEnabled := (enabled_selection_iff _ _).mp hAdmits.2.1
  have hTakenNd : f.selection.taken.Nodup := hAdmits.1.2.1
  have hMadeNd : f.selection.made.Nodup := hAdmits.1.2.2.1
  have hTakenLen : f.rule.body.take.length = f.selection.taken.length := hAdmits.1.2.2.2.1
  have hReadLen : f.rule.body.read.length = f.selection.read.length := hAdmits.1.2.2.2.2.1
  have hProdLen : f.rule.body.produce.length = f.selection.made.length := hAdmits.1.2.2.2.2.2.1
  -- Extract ground assignment from `(b0, σ0)`.
  have hGroundEx : ∀ v : f.rule.locals.Names,
      ∃ g : Term S (f.rule.locals.arity v).1 (f.rule.locals.arity v).2,
        (Assignment.compose σ0 f.opening) v = Rigid.includeTerm b0.arity g := by
    intro v
    obtain ⟨patObs, hPatMem, hMent⟩ := wf.covered v
    rcases List.mem_append.mp hPatMem with hInTake | hInRead
    · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInTake
      obtain ⟨patT, hPatObsEq, hRM⟩ := wf.takeShape patObs hInTake
      have hjT : j < f.selection.taken.length := by omega
      have hZip : ((f.opened (contextual S)).take[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.taken[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hTakenLen, hjT], by simp⟩
      have hEq := f.take_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hEq
      erw [hTerm _ (hEnabled.1 _ (List.getElem_mem hjT)) b0 _ (f.knowledge_solved hSol0)] at hEq
      rw [hPatEq, hPatObsEq] at hEq
      have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
      obtain ⟨g, hg, _⟩ := rigidMatch_invert_unique hRM (observe_injective hEq) (observe_injective hEq) v hMent'
      exact ⟨g, hg⟩
    · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInRead
      obtain ⟨patT, hPatObsEq, hRM⟩ := wf.readShape patObs hInRead
      have hjR : j < f.selection.read.length := by omega
      have hZip : ((f.opened (contextual S)).read[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.read[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hReadLen, hjR], by simp⟩
      have hEq := f.read_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hEq
      erw [hTerm _ (hEnabled.2.1 _ (List.getElem_mem hjR)) b0 _ (f.knowledge_solved hSol0)] at hEq
      rw [hPatEq, hPatObsEq] at hEq
      have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
      obtain ⟨g, hg, _⟩ := rigidMatch_invert_unique hRM (observe_injective hEq) (observe_injective hEq) v hMent'
      exact ⟨g, hg⟩
  let hG : Assignment f.rule.locals.arity (ground S).arity :=
    fun v => Rigid.includeTerm (ground S).arity (Classical.choose (hGroundEx v))
  have hGSpec : ∀ v, (Assignment.compose σ0 f.opening) v =
      Rigid.includeTerm b0.arity (unincludeTerm (hG v)) := by
    intro v
    show (Assignment.compose σ0 f.opening) v =
      Rigid.includeTerm b0.arity (unincludeTerm (Rigid.includeTerm (ground S).arity (Classical.choose (hGroundEx v))))
    rw [unincludeTerm_includeTerm]
    exact Classical.choose_spec (hGroundEx v)
  let takenVals := f.selection.taken.map term
  let readVals := f.selection.read.map term
  let madeVals : List (Term S [] atomSort) :=
    f.rule.body.produce.attach.map fun ⟨obs, hMem⟩ =>
      unincludeTerm (instantiate hG (Classical.choose (wf.prodShape obs hMem)))
  have hTakeEq : f.rule.body.take.map (instantiateObservation hG) = takenVals.map (label (ground S)) := by
    apply List.ext_getElem
    · simp [takenVals, hTakenLen]
    · intro j hj1 hj2
      simp only [List.getElem_map, takenVals]
      have hj : j < f.rule.body.take.length := by simpa using hj1
      have hjT : j < f.selection.taken.length := by omega
      obtain ⟨patT, hPatEq, _⟩ := wf.takeShape (f.rule.body.take[j]'hj) (List.getElem_mem hj)
      have hZip : ((f.opened (contextual S)).take[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.taken[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hTakenLen, hjT], by simp⟩
      have hSolEq := f.take_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hSolEq
      erw [hTerm _ (hEnabled.1 _ (List.getElem_mem hjT)) b0 _ (f.knowledge_solved hSol0)] at hSolEq
      rw [hPatEq, instantiateObservation_observe] at hSolEq
      have hRig := instantiate_rigid_of_agree (h := hG) patT (fun v _ => hGSpec v)
      have hEqT : unincludeTerm (instantiate hG patT) = term (f.selection.taken[j]'hjT) :=
        Rigid.include_injective b0.arity _ _ (hRig.symm.trans (observe_injective hSolEq))
      rw [hPatEq, instantiateObservation_observe, label, ← hEqT, includeTerm_unincludeTerm]
  have hReadEq : f.rule.body.read.map (instantiateObservation hG) = readVals.map (label (ground S)) := by
    apply List.ext_getElem
    · simp [readVals, hReadLen]
    · intro j hj1 hj2
      simp only [List.getElem_map, readVals]
      have hj : j < f.rule.body.read.length := by simpa using hj1
      have hjR : j < f.selection.read.length := by omega
      obtain ⟨patT, hPatEq, _⟩ := wf.readShape (f.rule.body.read[j]'hj) (List.getElem_mem hj)
      have hZip : ((f.opened (contextual S)).read[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.read[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hReadLen, hjR], by simp⟩
      have hSolEq := f.read_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hSolEq
      erw [hTerm _ (hEnabled.2.1 _ (List.getElem_mem hjR)) b0 _ (f.knowledge_solved hSol0)] at hSolEq
      rw [hPatEq, instantiateObservation_observe] at hSolEq
      have hRig := instantiate_rigid_of_agree (h := hG) patT (fun v _ => hGSpec v)
      have hEqT : unincludeTerm (instantiate hG patT) = term (f.selection.read[j]'hjR) :=
        Rigid.include_injective b0.arity _ _ (hRig.symm.trans (observe_injective hSolEq))
      rw [hPatEq, instantiateObservation_observe, label, ← hEqT, includeTerm_unincludeTerm]
  have hProdEq : f.rule.body.produce.map (instantiateObservation hG) = madeVals.map (label (ground S)) := by
    apply List.ext_getElem
    · simp [madeVals]
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_attach, madeVals]
      have hj : j < f.rule.body.produce.length := by simpa using hj1
      have hSpec := Classical.choose_spec (wf.prodShape (f.rule.body.produce[j]'hj) (List.getElem_mem hj))
      conv_lhs => rw [hSpec]
      rw [instantiateObservation_observe, label, includeTerm_unincludeTerm]
  -- Check `(takenVals : Multiset _) + (readVals : Multiset _) ≤ w.present.val.map term`.
  have hReadNd : f.selection.read.Nodup := by
    have hLen : f.selection.read.length ≤ 1 := hReadLen ▸ wf.atMostOneRead
    cases hr : f.selection.read with
    | nil => exact List.nodup_nil
    | cons x xs =>
        cases xs with
        | nil => exact List.nodup_singleton x
        | cons y ys => simp [hr] at hLen
  have hCombNd : (f.selection.taken ++ f.selection.read).Nodup :=
    List.nodup_append.mpr ⟨hTakenNd, hReadNd, fun a ha b hb hEq => hEnabled.2.2.1 a ha (hEq ▸ hb)⟩
  have hCombSub : Multiset.ofList (f.selection.taken ++ f.selection.read) ≤ w.present.val := by
    rw [Multiset.le_iff_count]
    intro o
    have hNodupM : (Multiset.ofList (f.selection.taken ++ f.selection.read)).Nodup :=
      Multiset.coe_nodup.mpr hCombNd
    by_cases ho : o ∈ f.selection.taken ++ f.selection.read
    · have hMem : o ∈ w.present := by
        rcases List.mem_append.mp ho with ht | hr
        · exact hEnabled.1 o ht
        · exact hEnabled.2.1 o hr
      rw [Multiset.count_eq_one_of_mem hNodupM (Multiset.mem_coe.mpr ho),
        Multiset.count_eq_one_of_mem w.present.nodup hMem]
    · rw [Multiset.count_eq_zero.mpr (by simpa using ho)]
      exact Nat.zero_le _
  have hLeBag : Multiset.ofList takenVals + Multiset.ofList readVals ≤ w.present.val.map term := by
    have hMap := Multiset.map_le_map (f := term) hCombSub
    simpa [takenVals, readVals, Multiset.coe_add] using hMap
  have hMadeLen' : f.selection.made.length = madeVals.length := by
    simp [madeVals, hProdLen]
  have hRB := relabel_bag term hTakenNd hEnabled.1 hMadeNd hEnabled.2.2.2 hMadeLen'
  let M' := w.present.val.map term - Multiset.ofList takenVals + Multiset.ofList madeVals
  refine ⟨M', ⟨f.rule, f.member, takenVals, readVals, madeVals, ⟨hG, hTakeEq, hReadEq, hProdEq⟩, hLeBag, rfl⟩, ?_⟩
  rw [RuleSyntax.result_eq]
  refine ⟨⟨b0, σ0, hSol0⟩, ?_⟩
  have hPres : (f.result (contextual S) w).present =
      (w.present \ f.selection.taken.toFinset) ∪ f.selection.made.toFinset := by
    ext o
    simp [Firing.result, mem_fire, Selection.commit, Finset.mem_union, Finset.mem_sdiff]
  have hTakeZip := map_zip_eq_iff (instantiateObservation hG) (label (ground S)) f.rule.body.take takenVals hTakeEq
  have hReadZip := map_zip_eq_iff (instantiateObservation hG) (label (ground S)) f.rule.body.read readVals hReadEq
  refine ⟨relabelTerm term f.selection.made madeVals, ?_, ?_⟩
  · intro o ho b σ hSol
    dsimp only [Firing.result] at σ hSol ⊢
    by_cases hMade : o ∈ f.selection.made
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMade
      have hIdxProd : i < f.rule.body.produce.length := by omega
      have hIdxMade : i < madeVals.length := by omega
      have hPairProd : (f.selection.made[i],
          (f.opened (contextual S)).produce[i]'(by simpa [Firing.opened, RuleInstance.map] using hIdxProd)) ∈
          f.selection.made.zip (f.opened (contextual S)).produce := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [Firing.opened, RuleInstance.map, hIdxProd, hi], by simp⟩
      have hLbl := f.result_label_made hAdmits.1 hPairProd
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hTermVal : relabelTerm term f.selection.made madeVals f.selection.made[i] = madeVals[i] := by
        apply hRB.2.1 (f.selection.made[i], madeVals[i])
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hIdxMade], by simp⟩
      rw [hTermVal]
      have hMetaAgree : ∀ v : f.rule.locals.Names,
          (Assignment.compose σ f.opening) v = Rigid.includeTerm b.arity (unincludeTerm (hG v)) := by
        intro v
        obtain ⟨patObs, hPatMem, hMent⟩ := wf.covered v
        rcases List.mem_append.mp hPatMem with hInTake | hInRead
        · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInTake
          obtain ⟨patT, hPatObsEq, hRM⟩ := wf.takeShape patObs hInTake
          have hjT : j < f.selection.taken.length := by omega
          have hZip : ((f.opened (contextual S)).take[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
              f.selection.taken[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [Firing.opened, RuleInstance.map, hj, hjT], by simp⟩
          have hSolved := f.take_solved hSol hZip
          simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
          rw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
          erw [hTerm _ (hEnabled.1 _ (List.getElem_mem hjT)) b _ (f.knowledge_solved hSol)] at hSolved
          rw [hPatEq, hPatObsEq] at hSolved
          have hPairG : (f.rule.body.take[j]'hj, takenVals[j]'(by simp [takenVals, hjT])) ∈
              f.rule.body.take.zip takenVals := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [hj, takenVals, hjT], by simp⟩
          have hGroundEq := hTakeZip.2 _ hPairG
          rw [hPatEq, hPatObsEq] at hGroundEq
          simp only [takenVals, List.getElem_map] at hGroundEq
          have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
          obtain ⟨gVal, hg1, hg2⟩ := rigidMatch_invert_unique hRM
            (observe_injective hSolved) (observe_injective hGroundEq) v hMent'
          rw [hg1, hg2, unincludeTerm_includeTerm]
        · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInRead
          obtain ⟨patT, hPatObsEq, hRM⟩ := wf.readShape patObs hInRead
          have hjR : j < f.selection.read.length := by omega
          have hZip : ((f.opened (contextual S)).read[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
              f.selection.read[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [Firing.opened, RuleInstance.map, hj, hjR], by simp⟩
          have hSolved := f.read_solved hSol hZip
          simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
          rw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
          erw [hTerm _ (hEnabled.2.1 _ (List.getElem_mem hjR)) b _ (f.knowledge_solved hSol)] at hSolved
          rw [hPatEq, hPatObsEq] at hSolved
          have hPairG : (f.rule.body.read[j]'hj, readVals[j]'(by simp [readVals, hjR])) ∈
              f.rule.body.read.zip readVals := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [hj, readVals, hjR], by simp⟩
          have hGroundEq := hReadZip.2 _ hPairG
          rw [hPatEq, hPatObsEq] at hGroundEq
          simp only [readVals, List.getElem_map] at hGroundEq
          have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
          obtain ⟨gVal, hg1, hg2⟩ := rigidMatch_invert_unique hRM
            (observe_injective hSolved) (observe_injective hGroundEq) v hMent'
          rw [hg1, hg2, unincludeTerm_includeTerm]
      have hSpec := Classical.choose_spec (wf.prodShape (f.rule.body.produce[i]'hIdxProd) (List.getElem_mem hIdxProd))
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, contextual]
      rw [instantiateObservation_comp]
      conv_lhs => rw [hSpec]
      rw [instantiateObservation_observe]
      simp only [madeVals, List.getElem_map, List.getElem_attach]
      apply congrArg observe
      exact instantiate_rigid_of_agree (h := hG) _ (fun v _ => hMetaAgree v)
    · have hLbl := f.result_label_other (X := contextual S) (s := w) hMade
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hOldMem : o ∈ w.present := by
        rw [hPres, Finset.mem_union, Finset.mem_sdiff] at ho
        exact ho.elim And.left (fun hm => absurd (List.mem_toFinset.mp hm) hMade)
      rw [hRB.1 o hOldMem hMade]
      dsimp only [Firing.row, contextual]
      rw [instantiateObservation_comp]
      exact hTerm o hOldMem b (Assignment.compose σ ((declarations S).weaken f.ext))
        (f.knowledge_solved hSol)
  · rw [hPres, hRB.2.2]
    convert rfl

/-- Multi-step forward bisimulation along `Relation.ReflTransGen`. -/
theorem bisim_runs_forward {O : Type} [DecidableEq O] [Infinite O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, WellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M M' : Multiset (Term S [] atomSort)}
    (hCarry : CarriesBag w M)
    (hRun : Relation.ReflTransGen (MultisetStep atomSort P) M M') :
    ∃ w', Relation.ReflTransGen (RuleSyntax.Transition (contextual S) O (declarations S) P) w w' ∧
      CarriesBag w' M' := by
  induction hRun generalizing w with
  | refl => exact ⟨w, .refl, hCarry⟩
  | tail _ hLast ih =>
      obtain ⟨w1, hRun1, hCarry1⟩ := ih hCarry
      obtain ⟨w2, hStep2, hCarry2⟩ := bisim_forward hWF hCarry1 hLast
      exact ⟨w2, hRun1.tail hStep2, hCarry2⟩

/-- Multi-step backward bisimulation along `Relation.ReflTransGen`. -/
theorem bisim_runs_backward {O : Type} [DecidableEq O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, WellFormedRule atomSort r)
    {w w' : RuleSyntax.State (Terms S) O} {M : Multiset (Term S [] atomSort)}
    (hCarry : CarriesBag w M)
    (hRun : Relation.ReflTransGen (RuleSyntax.Transition (contextual S) O (declarations S) P) w w') :
    ∃ M', Relation.ReflTransGen (MultisetStep atomSort P) M M' ∧ CarriesBag w' M' := by
  induction hRun with
  | refl => exact ⟨M, .refl, hCarry⟩
  | tail _ hLast ih =>
      obtain ⟨M1, hRun1, hCarry1⟩ := ih
      obtain ⟨M2, hStep2, hCarry2⟩ := bisim_backward hWF hCarry1 hLast
      exact ⟨M2, hRun1.tail hStep2, hCarry2⟩

/-- Terminal states agree identically across the bisimulation. -/
theorem bisim_terminal_iff {O : Type} [DecidableEq O] [Infinite O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, WellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M : Multiset (Term S [] atomSort)}
    (hCarry : CarriesBag w M) :
    (∀ w', ¬ RuleSyntax.Transition (contextual S) O (declarations S) P w w') ↔
    (∀ M', ¬ MultisetStep atomSort P M M') := by
  constructor
  · intro hTerm M' hStep
    obtain ⟨w', hTr, _⟩ := bisim_forward hWF hCarry hStep
    exact hTerm w' hTr
  · intro hTerm w' hTr
    obtain ⟨M', hStep, _⟩ := bisim_backward hWF hCarry hTr
    exact hTerm M' hStep

/-- Build a canonical initial `RuleSyntax.State` over `Nat` carrying any finite
list of ground atoms as a multiset. -/
def initialState {atomSort : S.Srt} (defaultAtom : Term S [] atomSort)
    (atoms : List (Term S [] atomSort)) : RuleSyntax.State (Terms S) Nat where
  frame := ground S
  knowledge := []
  present := Finset.range atoms.length
  label i := label (ground S) (atoms.getD i defaultAtom)

theorem carriesBag_initialState {atomSort : S.Srt} (defaultAtom : Term S [] atomSort)
    (atoms : List (Term S [] atomSort)) :
    CarriesBag (initialState defaultAtom atoms) (Multiset.ofList atoms) := by
  refine ⟨⟨ground S, generator (ground S).arity, fun _ h => nomatch h⟩,
    fun i => atoms.getD i defaultAtom, ?_, ?_⟩
  · intro o _ b σ _
    exact label_at σ _
  · change Multiset.ofList ((List.range atoms.length).map (fun i => atoms.getD i defaultAtom)) = _
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [List.getD_eq_getElem?_getD, hi2]

end Generic

end GroundBridge

/-! ## Part II: The higher-order delimited-control binding signature and `RuleSyntax` rules -/

namespace ControlCalculus

open GroundBridge

/-- Sorts of the higher-order delimited-control calculus.
`lam` binds one value variable into an expression; `cont` quotes (`@`) an atom
abstracted over `(scope, path, world, value)`. -/
inductive ControlSrt where
  | atom
  | path
  | nat
  | state
  | intent
  | intents
  | trace
  | world
  | val
  | fn
  | expr
  | cont
  | lam
  | exprList
deriving DecidableEq

/-- Operators of the higher-order delimited-control signature, parameterized by
arbitrary `State`, `Answer`, `Intent`, and function-name `Fn` types. -/
inductive ControlOp (State Answer Intent Fn : Type) : ControlSrt → Type where
  -- Scope and branch path addresses
  | pRoot : ControlOp State Answer Intent Fn .path
  | pC    : ControlOp State Answer Intent Fn .path
  | pL    : ControlOp State Answer Intent Fn .path
  | pR    : ControlOp State Answer Intent Fn .path
  | pN    : ControlOp State Answer Intent Fn .path
  -- Peano branch counters
  | nZero : ControlOp State Answer Intent Fn .nat
  | nSucc : ControlOp State Answer Intent Fn .nat
  -- Private world components
  | stLit     (st : State)   : ControlOp State Answer Intent Fn .state
  | intentLit (req : Intent) : ControlOp State Answer Intent Fn .intent
  | iNil      : ControlOp State Answer Intent Fn .intents
  | iCons     : ControlOp State Answer Intent Fn .intents
  | trNil     : ControlOp State Answer Intent Fn .trace
  | trL       : ControlOp State Answer Intent Fn .trace
  | trR       : ControlOp State Answer Intent Fn .trace
  | mkWorld   : ControlOp State Answer Intent Fn .world
  -- Values (answers, collected lists, and full world results)
  | vAns   (a : Answer) : ControlOp State Answer Intent Fn .val
  | vNil   : ControlOp State Answer Intent Fn .val
  | vCons  : ControlOp State Answer Intent Fn .val
  | vWorld : ControlOp State Answer Intent Fn .val
  -- Function symbols
  | fnLit (f : Fn) : ControlOp State Answer Intent Fn .fn
  -- Control and effect expressions
  | eVal      : ControlOp State Answer Intent Fn .expr
  | eEmit     : ControlOp State Answer Intent Fn .expr
  | eLet      : ControlOp State Answer Intent Fn .expr
  | eCall     : ControlOp State Answer Intent Fn .expr
  | eBoth     : ControlOp State Answer Intent Fn .expr
  | eEmpty    : ControlOp State Answer Intent Fn .expr
  | eAll      : ControlOp State Answer Intent Fn .expr
  | eOne      : ControlOp State Answer Intent Fn .expr
  | eWrite    : ControlOp State Answer Intent Fn .expr
  | eIntent   : ControlOp State Answer Intent Fn .expr
  | eReadProg (next : State → Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent) :
      ControlOp State Answer Intent Fn .expr
  -- Native binders: value abstraction and quoted 4-argument continuation (`@`)
  | mkLam   : ControlOp State Answer Intent Fn .lam
  | mkQuote : ControlOp State Answer Intent Fn .cont
  -- Expression lists for the single-cell shared-state handler
  | elNil  : ControlOp State Answer Intent Fn .exprList
  | elCons : ControlOp State Answer Intent Fn .exprList
  -- Space atoms
  | aEv      : ControlOp State Answer Intent Fn .atom
  | aGot     : ControlOp State Answer Intent Fn .atom
  | aOpen    : ControlOp State Answer Intent Fn .atom
  | aAcc     : ControlOp State Answer Intent Fn .atom
  | aThen    : ControlOp State Answer Intent Fn .atom
  | aFirst   : ControlOp State Answer Intent Fn .atom
  | aShut    : ControlOp State Answer Intent Fn .atom
  | aDef     : ControlOp State Answer Intent Fn .atom
  | aDone    : ControlOp State Answer Intent Fn .atom
  | aCell    : ControlOp State Answer Intent Fn .atom
  | aSeq     : ControlOp State Answer Intent Fn .atom
  | aSeqDone : ControlOp State Answer Intent Fn .atom

/-- Binding arities of all operators in the delimited-control signature. -/
def controlArity {State Answer Intent Fn : Type} :
    {s : ControlSrt} → ControlOp State Answer Intent Fn s → List (List ControlSrt × ControlSrt)
  | _, .pRoot => []
  | _, .pC => [([], .path)]
  | _, .pL => [([], .path)]
  | _, .pR => [([], .path)]
  | _, .pN => [([], .path)]
  | _, .nZero => []
  | _, .nSucc => [([], .nat)]
  | _, .stLit _ => []
  | _, .intentLit _ => []
  | _, .iNil => []
  | _, .iCons => [([], .intent), ([], .intents)]
  | _, .trNil => []
  | _, .trL => [([], .trace)]
  | _, .trR => [([], .trace)]
  | _, .mkWorld => [([], .state), ([], .intents), ([], .trace)]
  | _, .vAns _ => []
  | _, .vNil => []
  | _, .vCons => [([], .val), ([], .val)]
  | _, .vWorld => [([], .trace), ([], .val), ([], .state), ([], .intents)]
  | _, .fnLit _ => []
  | _, .eVal => [([], .val)]
  | _, .eEmit => [([], .val)]
  | _, .eLet => [([], .expr), ([], .lam)]
  | _, .eCall => [([], .fn), ([], .val)]
  | _, .eBoth => [([], .expr), ([], .expr)]
  | _, .eEmpty => []
  | _, .eAll => [([], .expr)]
  | _, .eOne => [([], .expr)]
  | _, .eWrite => [([], .state), ([], .expr)]
  | _, .eIntent => [([], .intent), ([], .expr)]
  | _, .eReadProg _ => []
  | _, .mkLam => [([.val], .expr)]
  | _, .mkQuote => [([.path, .path, .world, .val], .atom)]
  | _, .elNil => []
  | _, .elCons => [([], .expr), ([], .exprList)]
  | _, .aEv => [([], .path), ([], .path), ([], .world), ([], .expr), ([], .cont)]
  | _, .aGot => [([], .path), ([], .world), ([], .val)]
  | _, .aOpen => [([], .path), ([], .nat)]
  | _, .aAcc => [([], .path), ([], .val)]
  | _, .aThen => [([], .path), ([], .path), ([], .path), ([], .world), ([], .cont)]
  | _, .aFirst => [([], .path), ([], .path), ([], .path), ([], .cont)]
  | _, .aShut => [([], .path)]
  | _, .aDef => [([], .fn), ([], .lam)]
  | _, .aDone => [([], .world), ([], .val)]
  | _, .aCell => [([], .state)]
  | _, .aSeq => [([], .exprList), ([], .val), ([], .intents)]
  | _, .aSeqDone => [([], .val), ([], .intents)]

/-- The many-sorted binding signature of higher-order delimited control. -/
abbrev controlSig (State Answer Intent Fn : Type) : Signature where
  Srt := ControlSrt
  Op := ControlOp State Answer Intent Fn
  arity := controlArity

section SyntaxAndRules

variable {State Answer Intent Fn : Type}

local notation "Sig" => controlSig State Answer Intent Fn

abbrev GroundTerm (State Answer Intent Fn : Type) (s : ControlSrt) :=
  Term (controlSig State Answer Intent Fn) [] s
abbrev GroundAtom (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .atom
abbrev GroundPath (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .path
abbrev GroundNat (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .nat
abbrev GroundState (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .state
abbrev GroundIntent (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .intent
abbrev GroundIntents (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .intents
abbrev GroundTrace (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .trace
abbrev GroundWorld (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .world
abbrev GroundVal (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .val
abbrev GroundFn (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .fn
abbrev GroundExpr (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .expr
abbrev GroundExprList (State Answer Intent Fn : Type) := GroundTerm State Answer Intent Fn .exprList
abbrev ContBody (State Answer Intent Fn : Type) :=
  Term (controlSig State Answer Intent Fn) [.path, .path, .world, .val] .atom
abbrev LamBody (State Answer Intent Fn : Type) :=
  Term (controlSig State Answer Intent Fn) [.val] .expr

local notation "GAtom" => GroundAtom State Answer Intent Fn
local notation "GPath" => GroundPath State Answer Intent Fn
local notation "GNat" => GroundNat State Answer Intent Fn
local notation "GIntents" => GroundIntents State Answer Intent Fn
local notation "GTrace" => GroundTrace State Answer Intent Fn
local notation "GWorld" => GroundWorld State Answer Intent Fn
local notation "GVal" => GroundVal State Answer Intent Fn
local notation "GExpr" => GroundExpr State Answer Intent Fn
local notation "CBody" => ContBody State Answer Intent Fn
local notation "LBody" => LamBody State Answer Intent Fn

/-! ### Ground term constructors and data encodings -/

def pRoot {Γ : Ctx Sig} : Term Sig Γ .path := .op .pRoot .nil
def pC {Γ : Ctx Sig} (p : Term Sig Γ .path) : Term Sig Γ .path := .op .pC (.cons p .nil)
def pL {Γ : Ctx Sig} (p : Term Sig Γ .path) : Term Sig Γ .path := .op .pL (.cons p .nil)
def pR {Γ : Ctx Sig} (p : Term Sig Γ .path) : Term Sig Γ .path := .op .pR (.cons p .nil)
def pN {Γ : Ctx Sig} (p : Term Sig Γ .path) : Term Sig Γ .path := .op .pN (.cons p .nil)

def nZero {Γ : Ctx Sig} : Term Sig Γ .nat := .op .nZero .nil
def nSucc {Γ : Ctx Sig} (n : Term Sig Γ .nat) : Term Sig Γ .nat := .op .nSucc (.cons n .nil)

def natToTerm : Nat → GNat
  | 0 => nZero
  | n + 1 => nSucc (natToTerm n)

theorem natToTerm_injective : Function.Injective (natToTerm (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  intro a b h
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b =>
          have h' := (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1
          exact congrArg Nat.succ (ih h')

def stLit {Γ : Ctx Sig} (st : State) : Term Sig Γ .state := .op (.stLit st) .nil
def intentLit {Γ : Ctx Sig} (req : Intent) : Term Sig Γ .intent := .op (.intentLit req) .nil
def iNil {Γ : Ctx Sig} : Term Sig Γ .intents := .op .iNil .nil
def iCons {Γ : Ctx Sig} (req : Term Sig Γ .intent) (rest : Term Sig Γ .intents) : Term Sig Γ .intents :=
  .op .iCons (.cons req (.cons rest .nil))

def intentsToTerm : List Intent → GIntents
  | [] => iNil
  | req :: rest => iCons (intentLit req) (intentsToTerm rest)

theorem intentsToTerm_injective :
    Function.Injective (intentsToTerm (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  intro a b h
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases b with
      | nil => cases h
      | cons y ys =>
          have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
          have h2 := Args.cons.inj h1.2
          have hxy : x = y := by
            have := (Term.op.inj h1.1).1
            exact ControlOp.intentLit.inj this
          subst hxy
          exact congrArg (List.cons x) (ih h2.1)

def trNil {Γ : Ctx Sig} : Term Sig Γ .trace := .op .trNil .nil
def trL {Γ : Ctx Sig} (tr : Term Sig Γ .trace) : Term Sig Γ .trace := .op .trL (.cons tr .nil)
def trR {Γ : Ctx Sig} (tr : Term Sig Γ .trace) : Term Sig Γ .trace := .op .trR (.cons tr .nil)

def traceToTerm : List Bool → GTrace
  | [] => trNil
  | false :: rest => trL (traceToTerm rest)
  | true :: rest => trR (traceToTerm rest)

theorem traceToTerm_injective :
    Function.Injective (traceToTerm (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  intro a b h
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons c _ => cases c <;> cases h
  | cons c xs ih =>
      cases b with
      | nil => cases c <;> cases h
      | cons d ys =>
          cases c <;> cases d
          · have h' := (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1
            exact congrArg (List.cons false) (ih h')
          · cases h
          · cases h
          · have h' := (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1
            exact congrArg (List.cons true) (ih h')

def mkWorld {Γ : Ctx Sig} (st : Term Sig Γ .state) (ints : Term Sig Γ .intents)
    (tr : Term Sig Γ .trace) : Term Sig Γ .world :=
  .op .mkWorld (.cons st (.cons ints (.cons tr .nil)))

def worldOf (st : State) (revInts : List Intent) (tr : List Bool) : GWorld :=
  mkWorld (stLit st) (intentsToTerm revInts) (traceToTerm tr)

def vAns {Γ : Ctx Sig} (a : Answer) : Term Sig Γ .val := .op (.vAns a) .nil
def vNil {Γ : Ctx Sig} : Term Sig Γ .val := .op .vNil .nil
def vCons {Γ : Ctx Sig} (hd tl : Term Sig Γ .val) : Term Sig Γ .val :=
  .op .vCons (.cons hd (.cons tl .nil))
def vWorld {Γ : Ctx Sig} (tr : Term Sig Γ .trace) (a : Term Sig Γ .val)
    (st : Term Sig Γ .state) (ints : Term Sig Γ .intents) : Term Sig Γ .val :=
  .op .vWorld (.cons tr (.cons a (.cons st (.cons ints .nil))))

def listToVal : List GVal → GVal
  | [] => vNil
  | v :: vs => vCons v (listToVal vs)

theorem listToVal_injective :
    Function.Injective (listToVal (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  intro a b h
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases b with
      | nil => cases h
      | cons y ys =>
          have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
          have h2 := Args.cons.inj h1.2
          exact congrArg₂ List.cons h1.1 (ih h2.1)

/-- Encode a `ContextualEffectHandlers.WorldResult` as a ground value (storing
its intents in reverse chronological order to match `intent` accumulation). -/
def worldResultToVal (r : Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.WorldResult State Answer Intent) :
    GVal :=
  vWorld (traceToTerm r.branch) (vAns r.answer) (stLit r.state) (intentsToTerm r.intents.reverse)

theorem worldResultToVal_injective :
    Function.Injective (worldResultToVal (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  intro r1 r2 h
  rcases r1 with ⟨b1, a1, s1, i1⟩
  rcases r2 with ⟨b2, a2, s2, i2⟩
  unfold worldResultToVal vWorld at h
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  have h3 := Args.cons.inj h2.2
  have h4 := Args.cons.inj h3.2
  have hb := traceToTerm_injective h1.1
  have ha : a1 = a2 := ControlOp.vAns.inj (Term.op.inj h2.1).1
  have hs : s1 = s2 := ControlOp.stLit.inj (Term.op.inj h3.1).1
  have hi : i1 = i2 := List.reverse_injective (intentsToTerm_injective h4.1)
  subst hb; subst ha; subst hs; subst hi; rfl

def fnLit {Γ : Ctx Sig} (f : Fn) : Term Sig Γ .fn := .op (.fnLit f) .nil

def eVal {Γ : Ctx Sig} (v : Term Sig Γ .val) : Term Sig Γ .expr := .op .eVal (.cons v .nil)
def eEmit {Γ : Ctx Sig} (v : Term Sig Γ .val) : Term Sig Γ .expr := .op .eEmit (.cons v .nil)
def eLet {Γ : Ctx Sig} (e : Term Sig Γ .expr) (b : Term Sig Γ .lam) : Term Sig Γ .expr :=
  .op .eLet (.cons e (.cons b .nil))
def eCall {Γ : Ctx Sig} (f : Term Sig Γ .fn) (a : Term Sig Γ .val) : Term Sig Γ .expr :=
  .op .eCall (.cons f (.cons a .nil))
def eBoth {Γ : Ctx Sig} (a b : Term Sig Γ .expr) : Term Sig Γ .expr :=
  .op .eBoth (.cons a (.cons b .nil))
def eEmpty {Γ : Ctx Sig} : Term Sig Γ .expr := .op .eEmpty .nil
def eAll {Γ : Ctx Sig} (e : Term Sig Γ .expr) : Term Sig Γ .expr := .op .eAll (.cons e .nil)
def eOne {Γ : Ctx Sig} (e : Term Sig Γ .expr) : Term Sig Γ .expr := .op .eOne (.cons e .nil)
def eWrite {Γ : Ctx Sig} (st : Term Sig Γ .state) (e : Term Sig Γ .expr) : Term Sig Γ .expr :=
  .op .eWrite (.cons st (.cons e .nil))
def eIntent {Γ : Ctx Sig} (req : Term Sig Γ .intent) (e : Term Sig Γ .expr) : Term Sig Γ .expr :=
  .op .eIntent (.cons req (.cons e .nil))
def eReadProg {Γ : Ctx Sig}
    (next : State → Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent) :
    Term Sig Γ .expr :=
  .op (.eReadProg next) .nil

def mkLam {Γ : Ctx Sig} (b : Term Sig (.val :: Γ) .expr) : Term Sig Γ .lam :=
  .op .mkLam (.cons b .nil)
def mkQuote {Γ : Ctx Sig} (k : Term Sig ([.path, .path, .world, .val] ++ Γ) .atom) : Term Sig Γ .cont :=
  .op .mkQuote (.cons k .nil)

def elNil {Γ : Ctx Sig} : Term Sig Γ .exprList := .op .elNil .nil
def elCons {Γ : Ctx Sig} (hd : Term Sig Γ .expr) (tl : Term Sig Γ .exprList) : Term Sig Γ .exprList :=
  .op .elCons (.cons hd (.cons tl .nil))

def aEv {Γ : Ctx Sig} (s p : Term Sig Γ .path) (w : Term Sig Γ .world)
    (e : Term Sig Γ .expr) (k : Term Sig Γ .cont) : Term Sig Γ .atom :=
  .op .aEv (.cons s (.cons p (.cons w (.cons e (.cons k .nil)))))
def aGot {Γ : Ctx Sig} (s : Term Sig Γ .path) (w : Term Sig Γ .world)
    (v : Term Sig Γ .val) : Term Sig Γ .atom :=
  .op .aGot (.cons s (.cons w (.cons v .nil)))
def aOpen {Γ : Ctx Sig} (s : Term Sig Γ .path) (n : Term Sig Γ .nat) : Term Sig Γ .atom :=
  .op .aOpen (.cons s (.cons n .nil))
def aAcc {Γ : Ctx Sig} (s : Term Sig Γ .path) (l : Term Sig Γ .val) : Term Sig Γ .atom :=
  .op .aAcc (.cons s (.cons l .nil))
def aThen {Γ : Ctx Sig} (s t p : Term Sig Γ .path) (w : Term Sig Γ .world)
    (k : Term Sig Γ .cont) : Term Sig Γ .atom :=
  .op .aThen (.cons s (.cons t (.cons p (.cons w (.cons k .nil)))))
def aFirst {Γ : Ctx Sig} (s t p : Term Sig Γ .path) (k : Term Sig Γ .cont) : Term Sig Γ .atom :=
  .op .aFirst (.cons s (.cons t (.cons p (.cons k .nil))))
def aShut {Γ : Ctx Sig} (s : Term Sig Γ .path) : Term Sig Γ .atom :=
  .op .aShut (.cons s .nil)
def aDef {Γ : Ctx Sig} (f : Term Sig Γ .fn) (b : Term Sig Γ .lam) : Term Sig Γ .atom :=
  .op .aDef (.cons f (.cons b .nil))
def aDone {Γ : Ctx Sig} (w : Term Sig Γ .world) (v : Term Sig Γ .val) : Term Sig Γ .atom :=
  .op .aDone (.cons w (.cons v .nil))
def aCell {Γ : Ctx Sig} (st : Term Sig Γ .state) : Term Sig Γ .atom :=
  .op .aCell (.cons st .nil)
def aSeq {Γ : Ctx Sig} (pending : Term Sig Γ .exprList) (saved : Term Sig Γ .val)
    (ints : Term Sig Γ .intents) : Term Sig Γ .atom :=
  .op .aSeq (.cons pending (.cons saved (.cons ints .nil)))
def aSeqDone {Γ : Ctx Sig} (saved : Term Sig Γ .val) (ints : Term Sig Γ .intents) : Term Sig Γ .atom :=
  .op .aSeqDone (.cons saved (.cons ints .nil))

/-! ### Native higher-order instantiation (`* (@apply ...)`) -/

/-- Fill a 1-argument expression binder with a value. -/
def inst1 (b : LBody) (v : GVal) : GExpr :=
  OSLF.Binding.bind (argsToSub (S := Sig) (.cons v .nil)) b

/-- Activate a quoted 4-argument continuation at `(s, p, w, v)` (capturing
`* (@apply $k $s $p $w $v)` natively via capture-avoiding substitution). -/
def inst4 (k : CBody) (s p : GPath) (w : GWorld) (v : GVal) : GAtom :=
  OSLF.Binding.bind (argsToSub (S := Sig) (.cons s (.cons p (.cons w (.cons v .nil))))) k

/-- The 4-argument continuation body built by `all` and `one`: `t. q. w'. v. got t w' v`. -/
def gotBody : CBody :=
  aGot (.var .zero) (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))

/-- The top-level observation continuation body: `t. q. w'. v. done w' v`. -/
def doneBody : CBody :=
  aDone (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))

/-- The inner 4 bound variables lifted past 4 outer binders, preserving capture
avoidance when `let` wraps an enclosing continuation `k`. -/
def lift4Args : Args Sig (([.path, .path, .world, .val] : Ctx Sig).map fun s => ([], s))
    ([.path, .path, .world, .val] ++ [.path, .path, .world, .val]) :=
  .cons (.var .zero)
    (.cons (.var (.succ .zero))
      (.cons (.var (.succ (.succ .zero)))
        (.cons (.var (.succ (.succ (.succ .zero)))) .nil)))

/-- The 4-argument continuation body built by `let`:
`t. q. w'. v. ev t q w' (b[v]) (@ k)`. -/
def letBody (b : LBody) (k : CBody) : CBody :=
  aEv (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero)))
    (OSLF.Binding.bind (argsToSub (S := Sig) (.cons (.var (.succ (.succ (.succ .zero)))) .nil)) b)
    (mkQuote (OSLF.Binding.bind (argsToSub (S := Sig) lift4Args) k))

@[simp] theorem inst4_gotBody (s p : GPath) (w : GWorld) (v : GVal) :
    inst4 gotBody s p w v = aGot s w v := rfl

@[simp] theorem inst4_doneBody (s p : GPath) (w : GWorld) (v : GVal) :
    inst4 doneBody s p w v = aDone w v := rfl

/-- Activating a `let`-constructed continuation delivers the substituted body
with the outer continuation intact and uncaptured. -/
@[simp] theorem inst4_letBody (b : LBody) (k : CBody)
    (s p : GPath) (w : GWorld) (v : GVal) :
    inst4 (letBody b k) s p w v = aEv s p w (inst1 b v) (mkQuote k) := by
  let σ : Sub Sig [.path, .path, .world, .val] [] :=
    argsToSub (S := Sig) (.cons s (.cons p (.cons w (.cons v .nil))))
  have hb : OSLF.Binding.bind σ
      (OSLF.Binding.bind (argsToSub (S := Sig) (.cons (.var (.succ (.succ (.succ .zero)))) .nil)) b) =
      inst1 b v := by
    rw [OSLF.Binding.bind_comp]
    unfold inst1
    congr 1
    funext srt idx
    cases idx with
    | zero => rfl
    | succ idx' => exact nomatch idx'
  have hk : OSLF.Binding.bind (liftSub σ [.path, .path, .world, .val])
      (OSLF.Binding.bind (argsToSub (S := Sig) lift4Args) k) = k := by
    rw [OSLF.Binding.bind_comp]
    conv_rhs => rw [← OSLF.Binding.bind_id (S := Sig) k]
    congr 1
    funext srt idx
    cases idx with
    | zero => rfl
    | succ i1 =>
        cases i1 with
        | zero => rfl
        | succ i2 =>
            cases i2 with
            | zero => rfl
            | succ i3 =>
                cases i3 with
                | zero => rfl
                | succ i4 => exact nomatch i4
  have h0 : σ .path .zero = s := rfl
  have h1 : σ .path (.succ .zero) = p := rfl
  have h2 : σ .world (.succ (.succ .zero)) = w := rfl
  have hEv : inst4 (letBody b k) s p w v =
      aEv (σ .path .zero) (σ .path (.succ .zero)) (σ .world (.succ (.succ .zero)))
        (OSLF.Binding.bind σ (OSLF.Binding.bind (argsToSub (S := Sig) (.cons (.var (.succ (.succ (.succ .zero)))) .nil)) b))
        (mkQuote (OSLF.Binding.bind (liftSub σ [.path, .path, .world, .val])
          (OSLF.Binding.bind (argsToSub (S := Sig) lift4Args) k))) := rfl
  rw [hEv, h0, h1, h2, hb, hk]

/-- Embed any `ContextualEffectHandlers.Program State Answer Intent` directly
into closed expressions of `controlSig`. -/
def embedProgram :
    Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent → GExpr
  | .pure a => eEmit (vAns a)
  | .choose l r => eBoth (embedProgram l) (embedProgram r)
  | .read next => eReadProg next
  | .write st' next => eWrite (stLit st') (embedProgram next)
  | .intent req next => eIntent (intentLit req) (embedProgram next)

/-! ### Helper infrastructure for finite-frame `RuleSyntax.Rule (Terms Sig)` definitions -/

/-- A declaration frame built from a list of metavariable arities. -/
abbrev frameOf (arities : List (MetaArity Sig)) : Frame Sig where
  Names := Fin arities.length
  arity i := arities[i]

/-- Lift a signature operator into any frame `F`. -/
def fop {F : Frame Sig} {Γ : Ctx Sig} {s : ControlSrt}
    (o : ControlOp State Answer Intent Fn s)
    (args : Args (signature Sig F.arity) (controlArity o) Γ) :
    Term (signature Sig F.arity) Γ s :=
  .op (.inl o) args

/-- A schematic metavariable generator in `frameOf arities`. -/
def mv {arities : List (MetaArity Sig)} (i : Fin arities.length) :
    Term (signature Sig (frameOf arities).arity) arities[i].1 arities[i].2 :=
  generator (frameOf arities).arity i

/-- Apply any contextual metavariable `v` of arity `(params, srt)` to arguments. -/
def appMeta {F : Frame Sig} {Γ : Ctx Sig} {params : Ctx Sig} {srt : ControlSrt}
    (v : F.Names) (hv : F.arity v = (params, srt))
    (args : Args (signature Sig F.arity) (params.map fun s => ([], s)) Γ) :
    Term (signature Sig F.arity) Γ srt :=
  cast (congrArg (Term (signature Sig F.arity) Γ) (congrArg Prod.snd hv))
    (Term.op (S := signature Sig F.arity) (.inr (.mk v))
      (cast (congrArg (fun ps : Ctx Sig => Args (signature Sig F.arity) (ps.map fun s => ([], s)) Γ)
        (congrArg Prod.fst hv).symm) args))

/-- Apply a 1-argument expression metavariable (`[.val] ⊢ .expr`) to an argument term. -/
def appLam {F : Frame Sig} {Γ : Ctx Sig} (v : F.Names)
    (hv : F.arity v = ([.val], .expr)) (arg : Term (signature Sig F.arity) Γ .val) :
    Term (signature Sig F.arity) Γ .expr :=
  appMeta v hv (.cons arg .nil)

/-- Activate a 4-argument continuation metavariable (`[.path, .path, .world, .val] ⊢ .atom`),
representing `* (@apply $k $s $p $w $v)` natively in `RuleSyntax`. -/
def appCont {F : Frame Sig} {Γ : Ctx Sig} (v : F.Names)
    (hv : F.arity v = ([.path, .path, .world, .val], .atom))
    (s p : Term (signature Sig F.arity) Γ .path)
    (w : Term (signature Sig F.arity) Γ .world)
    (x : Term (signature Sig F.arity) Γ .val) :
    Term (signature Sig F.arity) Γ .atom :=
  appMeta v hv (.cons s (.cons p (.cons w (.cons x .nil))))

/-- Lift an assignment of ground terms to an assignment into `ground Sig`. -/
def mkGroundAssign {F : Frame Sig}
    (g : (v : F.Names) → Term Sig (F.arity v).1 (F.arity v).2) :
    Assignment F.arity (ground Sig).arity :=
  fun v => Rigid.includeTerm (ground Sig).arity (g v)

theorem mkGroundAssign_surj {F : Frame Sig} (h : Assignment F.arity (ground Sig).arity) :
    h = mkGroundAssign (fun v => unincludeTerm (S := Sig) (h v)) := by
  funext v
  exact (includeTerm_unincludeTerm (S := Sig) (h v)).symm

@[simp] theorem instantiate_fop {F : Frame Sig} {W : Type} {β : W → MetaArity Sig}
    {Γ : Ctx Sig} {s : ControlSrt}
    (h : Assignment F.arity β)
    (o : ControlOp State Answer Intent Fn s)
    (args : Args (signature Sig F.arity) (controlArity o) Γ) :
    instantiate h (fop o args) = .op (.inl o) (instantiateArgs h args) := rfl

@[simp] theorem instantiate_mv {arities : List (MetaArity Sig)}
    (g : (v : (frameOf arities).Names) → Term Sig ((frameOf arities).arity v).1 ((frameOf arities).arity v).2)
    (i : Fin arities.length) :
    instantiate (mkGroundAssign g) (mv i) = Rigid.includeTerm (ground Sig).arity (g i) :=
  instantiate_generator (mkGroundAssign g) i

private theorem argsToSub_includeArgs {F : Frame Sig} :
    ∀ (params : Ctx Sig) {Γ : Ctx Sig}
      (argsG : Args Sig (params.map fun s => ([], s)) Γ) (s : ControlSrt) (idx : Var params s),
      argsToSub (S := signature Sig F.arity) (Rigid.includeArgs F.arity argsG) s idx =
        Rigid.includeTerm F.arity (argsToSub (S := Sig) argsG s idx)
  | [], _, _, _, idx => nomatch idx
  | _ :: _, _, .cons _ _, _, .zero => rfl
  | _ :: rest, _, .cons _ tl, s, .succ idx => argsToSub_includeArgs rest tl s idx

theorem instantiate_appMeta {F : Frame Sig} {Γ : Ctx Sig} {params : Ctx Sig} {srt : ControlSrt}
    (g : (v : F.Names) → Term Sig (F.arity v).1 (F.arity v).2)
    (v : F.Names) (hv : F.arity v = (params, srt))
    (args : Args (signature Sig F.arity) (params.map fun s => ([], s)) Γ)
    (argsG : Args Sig (params.map fun s => ([], s)) Γ)
    (hArgs : instantiateArgs (mkGroundAssign g) args = Rigid.includeArgs (ground Sig).arity argsG) :
    instantiate (mkGroundAssign g) (appMeta v hv args) =
      Rigid.includeTerm (ground Sig).arity
        (OSLF.Binding.bind (argsToSub (S := Sig) argsG)
          (cast (congrArg (fun p : MetaArity Sig => Term Sig p.1 p.2) hv) (g v))) := by
  unfold appMeta
  have hPair : ∀ (p : MetaArity Sig) (hp : F.arity v = p)
      (a : Args (signature Sig F.arity) (p.1.map fun s => ([], s)) Γ)
      (aG : Args Sig (p.1.map fun s => ([], s)) Γ),
      instantiateArgs (mkGroundAssign g) a = Rigid.includeArgs (ground Sig).arity aG →
      instantiate (mkGroundAssign g)
        (cast (congrArg (Term (signature Sig F.arity) Γ) (congrArg Prod.snd hp))
          (Term.op (S := signature Sig F.arity) (.inr (.mk v))
            (cast (congrArg (fun ps : Ctx Sig => Args (signature Sig F.arity) (ps.map fun s => ([], s)) Γ)
              (congrArg Prod.fst hp).symm) a))) =
        Rigid.includeTerm (ground Sig).arity
          (OSLF.Binding.bind (argsToSub (S := Sig) aG)
            (cast (congrArg (fun q : MetaArity Sig => Term Sig q.1 q.2) hp) (g v))) := by
    rintro _ rfl a aG hA
    simp only [cast_eq, instantiate, hA, mkGroundAssign]
    rw [Rigid.include_bind]
    congr 1
    funext s idx
    exact argsToSub_includeArgs (F := ground Sig) _ aG s idx
  exact hPair (params, srt) hv args argsG hArgs

theorem instantiate_appLam {F : Frame Sig} {Γ : Ctx Sig}
    {g : (v : F.Names) → Term Sig (F.arity v).1 (F.arity v).2}
    {v : F.Names} {hv : F.arity v = ([.val], .expr)}
    {arg : Term (signature Sig F.arity) Γ .val} (argG : Term Sig Γ .val)
    (hArg : instantiate (mkGroundAssign g) arg = Rigid.includeTerm (ground Sig).arity argG) :
    instantiate (mkGroundAssign g) (appLam v hv arg) =
      Rigid.includeTerm (ground Sig).arity
        (OSLF.Binding.bind (argsToSub (S := Sig) (.cons argG .nil))
          (cast (congrArg (fun p : MetaArity Sig => Term Sig p.1 p.2) hv) (g v))) :=
  instantiate_appMeta g v hv (.cons arg .nil) (.cons argG .nil) (by simp [instantiateArgs, Rigid.includeArgs, hArg])

theorem instantiate_appCont {F : Frame Sig} {Γ : Ctx Sig}
    {g : (v : F.Names) → Term Sig (F.arity v).1 (F.arity v).2}
    {v : F.Names} {hv : F.arity v = ([.path, .path, .world, .val], .atom)}
    {s p : Term (signature Sig F.arity) Γ .path}
    {w : Term (signature Sig F.arity) Γ .world}
    {x : Term (signature Sig F.arity) Γ .val}
    (sG pG : Term Sig Γ .path) (wG : Term Sig Γ .world) (xG : Term Sig Γ .val)
    (hs : instantiate (mkGroundAssign g) s = Rigid.includeTerm (ground Sig).arity sG)
    (hp : instantiate (mkGroundAssign g) p = Rigid.includeTerm (ground Sig).arity pG)
    (hw : instantiate (mkGroundAssign g) w = Rigid.includeTerm (ground Sig).arity wG)
    (hx : instantiate (mkGroundAssign g) x = Rigid.includeTerm (ground Sig).arity xG) :
    instantiate (mkGroundAssign g) (appCont v hv s p w x) =
      Rigid.includeTerm (ground Sig).arity
        (OSLF.Binding.bind (argsToSub (S := Sig) (.cons sG (.cons pG (.cons wG (.cons xG .nil)))))
          (cast (congrArg (fun p : MetaArity Sig => Term Sig p.1 p.2) hv) (g v))) :=
  instantiate_appMeta g v hv (.cons s (.cons p (.cons w (.cons x .nil))))
    (.cons sG (.cons pG (.cons wG (.cons xG .nil))))
    (by simp [instantiateArgs, Rigid.includeArgs, hs, hp, hw, hx])

/-- Pattern constructor helpers over any frame `F`. -/
def fPRoot {F : Frame Sig} {Γ : Ctx Sig} : Term (signature Sig F.arity) Γ .path := fop .pRoot .nil
def fPC {F : Frame Sig} {Γ : Ctx Sig} (p : Term (signature Sig F.arity) Γ .path) : Term (signature Sig F.arity) Γ .path := fop .pC (.cons p .nil)
def fPL {F : Frame Sig} {Γ : Ctx Sig} (p : Term (signature Sig F.arity) Γ .path) : Term (signature Sig F.arity) Γ .path := fop .pL (.cons p .nil)
def fPR {F : Frame Sig} {Γ : Ctx Sig} (p : Term (signature Sig F.arity) Γ .path) : Term (signature Sig F.arity) Γ .path := fop .pR (.cons p .nil)
def fPN {F : Frame Sig} {Γ : Ctx Sig} (p : Term (signature Sig F.arity) Γ .path) : Term (signature Sig F.arity) Γ .path := fop .pN (.cons p .nil)
def fNZero {F : Frame Sig} {Γ : Ctx Sig} : Term (signature Sig F.arity) Γ .nat := fop .nZero .nil
def fNSucc {F : Frame Sig} {Γ : Ctx Sig} (n : Term (signature Sig F.arity) Γ .nat) : Term (signature Sig F.arity) Γ .nat := fop .nSucc (.cons n .nil)
def fStLit {F : Frame Sig} {Γ : Ctx Sig} (st : State) : Term (signature Sig F.arity) Γ .state := fop (.stLit st) .nil
def fICons {F : Frame Sig} {Γ : Ctx Sig} (req : Term (signature Sig F.arity) Γ .intent)
    (ints : Term (signature Sig F.arity) Γ .intents) : Term (signature Sig F.arity) Γ .intents := fop .iCons (.cons req (.cons ints .nil))
def fTrL {F : Frame Sig} {Γ : Ctx Sig} (tr : Term (signature Sig F.arity) Γ .trace) : Term (signature Sig F.arity) Γ .trace := fop .trL (.cons tr .nil)
def fTrR {F : Frame Sig} {Γ : Ctx Sig} (tr : Term (signature Sig F.arity) Γ .trace) : Term (signature Sig F.arity) Γ .trace := fop .trR (.cons tr .nil)
def fMkWorld {F : Frame Sig} {Γ : Ctx Sig} (st : Term (signature Sig F.arity) Γ .state)
    (ints : Term (signature Sig F.arity) Γ .intents) (tr : Term (signature Sig F.arity) Γ .trace) : Term (signature Sig F.arity) Γ .world :=
  fop .mkWorld (.cons st (.cons ints (.cons tr .nil)))
def fVNil {F : Frame Sig} {Γ : Ctx Sig} : Term (signature Sig F.arity) Γ .val := fop .vNil .nil
def fVCons {F : Frame Sig} {Γ : Ctx Sig} (hd tl : Term (signature Sig F.arity) Γ .val) : Term (signature Sig F.arity) Γ .val :=
  fop .vCons (.cons hd (.cons tl .nil))
def fVWorld {F : Frame Sig} {Γ : Ctx Sig} (tr : Term (signature Sig F.arity) Γ .trace)
    (a : Term (signature Sig F.arity) Γ .val) (st : Term (signature Sig F.arity) Γ .state)
    (ints : Term (signature Sig F.arity) Γ .intents) : Term (signature Sig F.arity) Γ .val :=
  fop .vWorld (.cons tr (.cons a (.cons st (.cons ints .nil))))
def fEVal {F : Frame Sig} {Γ : Ctx Sig} (v : Term (signature Sig F.arity) Γ .val) : Term (signature Sig F.arity) Γ .expr := fop .eVal (.cons v .nil)
def fEEmit {F : Frame Sig} {Γ : Ctx Sig} (v : Term (signature Sig F.arity) Γ .val) : Term (signature Sig F.arity) Γ .expr := fop .eEmit (.cons v .nil)
def fELet {F : Frame Sig} {Γ : Ctx Sig} (e : Term (signature Sig F.arity) Γ .expr)
    (b : Term (signature Sig F.arity) Γ .lam) : Term (signature Sig F.arity) Γ .expr := fop .eLet (.cons e (.cons b .nil))
def fECall {F : Frame Sig} {Γ : Ctx Sig} (f : Term (signature Sig F.arity) Γ .fn)
    (a : Term (signature Sig F.arity) Γ .val) : Term (signature Sig F.arity) Γ .expr := fop .eCall (.cons f (.cons a .nil))
def fEBoth {F : Frame Sig} {Γ : Ctx Sig} (a b : Term (signature Sig F.arity) Γ .expr) : Term (signature Sig F.arity) Γ .expr :=
  fop .eBoth (.cons a (.cons b .nil))
def fEEmpty {F : Frame Sig} {Γ : Ctx Sig} : Term (signature Sig F.arity) Γ .expr := fop .eEmpty .nil
def fEAll {F : Frame Sig} {Γ : Ctx Sig} (e : Term (signature Sig F.arity) Γ .expr) : Term (signature Sig F.arity) Γ .expr := fop .eAll (.cons e .nil)
def fEOne {F : Frame Sig} {Γ : Ctx Sig} (e : Term (signature Sig F.arity) Γ .expr) : Term (signature Sig F.arity) Γ .expr := fop .eOne (.cons e .nil)
def fEWrite {F : Frame Sig} {Γ : Ctx Sig} (st : Term (signature Sig F.arity) Γ .state)
    (e : Term (signature Sig F.arity) Γ .expr) : Term (signature Sig F.arity) Γ .expr := fop .eWrite (.cons st (.cons e .nil))
def fEIntent {F : Frame Sig} {Γ : Ctx Sig} (req : Term (signature Sig F.arity) Γ .intent)
    (e : Term (signature Sig F.arity) Γ .expr) : Term (signature Sig F.arity) Γ .expr := fop .eIntent (.cons req (.cons e .nil))
def fEReadProg {F : Frame Sig} {Γ : Ctx Sig}
    (next : State → Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent) :
    Term (signature Sig F.arity) Γ .expr := fop (.eReadProg next) .nil
def fMkLam {F : Frame Sig} {Γ : Ctx Sig} (b : Term (signature Sig F.arity) (.val :: Γ) .expr) : Term (signature Sig F.arity) Γ .lam :=
  fop .mkLam (.cons b .nil)
def fMkQuote {F : Frame Sig} {Γ : Ctx Sig}
    (k : Term (signature Sig F.arity) ([.path, .path, .world, .val] ++ Γ) .atom) : Term (signature Sig F.arity) Γ .cont :=
  fop .mkQuote (.cons k .nil)
def fElNil {F : Frame Sig} {Γ : Ctx Sig} : Term (signature Sig F.arity) Γ .exprList := fop .elNil .nil
def fElCons {F : Frame Sig} {Γ : Ctx Sig} (hd : Term (signature Sig F.arity) Γ .expr)
    (tl : Term (signature Sig F.arity) Γ .exprList) : Term (signature Sig F.arity) Γ .exprList := fop .elCons (.cons hd (.cons tl .nil))
def fAEv {F : Frame Sig} {Γ : Ctx Sig} (s p : Term (signature Sig F.arity) Γ .path)
    (w : Term (signature Sig F.arity) Γ .world) (e : Term (signature Sig F.arity) Γ .expr)
    (k : Term (signature Sig F.arity) Γ .cont) : Term (signature Sig F.arity) Γ .atom :=
  fop .aEv (.cons s (.cons p (.cons w (.cons e (.cons k .nil)))))
def fAGot {F : Frame Sig} {Γ : Ctx Sig} (s : Term (signature Sig F.arity) Γ .path)
    (w : Term (signature Sig F.arity) Γ .world) (v : Term (signature Sig F.arity) Γ .val) : Term (signature Sig F.arity) Γ .atom :=
  fop .aGot (.cons s (.cons w (.cons v .nil)))
def fAOpen {F : Frame Sig} {Γ : Ctx Sig} (s : Term (signature Sig F.arity) Γ .path)
    (n : Term (signature Sig F.arity) Γ .nat) : Term (signature Sig F.arity) Γ .atom := fop .aOpen (.cons s (.cons n .nil))
def fAAcc {F : Frame Sig} {Γ : Ctx Sig} (s : Term (signature Sig F.arity) Γ .path)
    (l : Term (signature Sig F.arity) Γ .val) : Term (signature Sig F.arity) Γ .atom := fop .aAcc (.cons s (.cons l .nil))
def fAThen {F : Frame Sig} {Γ : Ctx Sig} (s t p : Term (signature Sig F.arity) Γ .path)
    (w : Term (signature Sig F.arity) Γ .world) (k : Term (signature Sig F.arity) Γ .cont) : Term (signature Sig F.arity) Γ .atom :=
  fop .aThen (.cons s (.cons t (.cons p (.cons w (.cons k .nil)))))
def fAFirst {F : Frame Sig} {Γ : Ctx Sig} (s t p : Term (signature Sig F.arity) Γ .path)
    (k : Term (signature Sig F.arity) Γ .cont) : Term (signature Sig F.arity) Γ .atom :=
  fop .aFirst (.cons s (.cons t (.cons p (.cons k .nil))))
def fAShut {F : Frame Sig} {Γ : Ctx Sig} (s : Term (signature Sig F.arity) Γ .path) : Term (signature Sig F.arity) Γ .atom :=
  fop .aShut (.cons s .nil)
def fADef {F : Frame Sig} {Γ : Ctx Sig} (f : Term (signature Sig F.arity) Γ .fn)
    (b : Term (signature Sig F.arity) Γ .lam) : Term (signature Sig F.arity) Γ .atom := fop .aDef (.cons f (.cons b .nil))
def fACell {F : Frame Sig} {Γ : Ctx Sig} (st : Term (signature Sig F.arity) Γ .state) : Term (signature Sig F.arity) Γ .atom :=
  fop .aCell (.cons st .nil)
def fASeq {F : Frame Sig} {Γ : Ctx Sig} (pend : Term (signature Sig F.arity) Γ .exprList)
    (saved : Term (signature Sig F.arity) Γ .val) (ints : Term (signature Sig F.arity) Γ .intents) : Term (signature Sig F.arity) Γ .atom :=
  fop .aSeq (.cons pend (.cons saved (.cons ints .nil)))
def fASeqDone {F : Frame Sig} {Γ : Ctx Sig} (saved : Term (signature Sig F.arity) Γ .val)
    (ints : Term (signature Sig F.arity) Γ .intents) : Term (signature Sig F.arity) Γ .atom := fop .aSeqDone (.cons saved (.cons ints .nil))

/-- Helper constructor for a guard-free, tell-free, collect-free `Rule (Terms Sig)`. -/
def mkRule (arities : List (MetaArity Sig))
    (takes reads produces : List (Term (signature Sig (frameOf arities).arity) [] .atom)) :
    Rule (Terms Sig) where
  locals := frameOf arities
  body := ⟨takes.map observe, reads.map observe, [], [], produces.map observe⟩
  collect := []

/-- Configuration selecting the rule set variant:
* `bare13`: `⟨false, false, false⟩` — the exact 13 prototype transforms;
* `disjoint13`: `⟨false, true, false⟩` — 13 transforms with disjoint `(l p)` child body;
* `propagated15`: `⟨true, true, false⟩` — 15 finite transforms adding `shut-then` and `shut-first`;
* `fullEffects`: `⟨true, true, true⟩` — the 15 transforms plus isolated-world `write`/`intent`/`emit`/`readProg`. -/
structure RuleConfig where
  propagateShut : Bool := true
  disjointBody  : Bool := true
  withEffects   : Bool := true
deriving DecidableEq

def RuleConfig.bare13 : RuleConfig := ⟨false, false, false⟩
def RuleConfig.disjoint13 : RuleConfig := ⟨false, true, false⟩
def RuleConfig.propagated15 : RuleConfig := ⟨true, true, false⟩
def RuleConfig.fullEffects : RuleConfig := ⟨true, true, true⟩

def bodyPath (cfg : RuleConfig) (p : GPath) : GPath :=
  if cfg.disjointBody then pL p else pN p

def fBodyPath {F : Frame Sig} (cfg : RuleConfig) (p : Term (signature Sig F.arity) [] .path) :
    Term (signature Sig F.arity) [] .path :=
  if cfg.disjointBody then fPL p else fPN p

/-! ### The 13 core delimited-control transforms as `RuleSyntax.Rule (Terms Sig)` -/

/-- 1. `value`: `(take (ev $s $p $w (val $v) $k)) (make (* (@apply $k $s (n $p) $w $v)))` -/
def ruleValue : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .path), ([], .path), ([], .world), ([], .val), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (fEVal (mv ⟨3, by simp [ar]⟩)) (fMkQuote (mv ⟨4, by simp [ar]⟩))]
    []
    [appCont ⟨4, by simp [ar]⟩ rfl (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩))
      (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩)]

/-- 2. `let`: `(take (ev $s $p $w (let $e (v. $b)) $k)) (make (ev $s (n $p) $w $e @(t. q. w'. v. ev t q w' $b[v] $k)))` -/
def ruleLet : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .world), ([], .expr), ([.val], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (fELet (mv ⟨3, by simp [ar]⟩) (fMkLam (mv ⟨4, by simp [ar]⟩)))
      (fMkQuote (mv ⟨5, by simp [ar]⟩))]
    []
    [fAEv (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩)) (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩)
      (fMkQuote (fAEv (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero)))
        (appLam ⟨4, by simp [ar]⟩ rfl (.var (.succ (.succ (.succ .zero)))))
        (fMkQuote (appCont ⟨5, by simp [ar]⟩ rfl (.var .zero) (.var (.succ .zero))
          (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))))))]

/-- 3. `call`: `(take (ev $s $p $w (call $f $a) $k)) (read (def $f (v. $b))) (make (ev $s (n $p) $w $b[$a] $k))` -/
def ruleCall : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .world), ([], .fn), ([], .val), ([.val], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (fECall (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)) (fMkQuote (mv ⟨6, by simp [ar]⟩))]
    [fADef (mv ⟨3, by simp [ar]⟩) (fMkLam (mv ⟨5, by simp [ar]⟩))]
    [fAEv (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩)) (mv ⟨2, by simp [ar]⟩)
      (appLam ⟨5, by simp [ar]⟩ rfl (mv ⟨4, by simp [ar]⟩)) (fMkQuote (mv ⟨6, by simp [ar]⟩))]

/-- 4. `both`: forks a branch into `(l $p)` and `(r $p)`, cloning private state and intents
while extending the branch trace with `false` (`trL`) and `true` (`trR`). -/
def ruleBoth : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .state), ([], .intents), ([], .trace),
     ([], .expr), ([], .expr), ([.path, .path, .world, .val], .atom), ([], .nat)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩))
      (fEBoth (mv ⟨5, by simp [ar]⟩) (mv ⟨6, by simp [ar]⟩)) (fMkQuote (mv ⟨7, by simp [ar]⟩)),
     fAOpen (mv ⟨0, by simp [ar]⟩) (mv ⟨8, by simp [ar]⟩)]
    []
    [fAOpen (mv ⟨0, by simp [ar]⟩) (fNSucc (mv ⟨8, by simp [ar]⟩)),
     fAEv (mv ⟨0, by simp [ar]⟩) (fPL (mv ⟨1, by simp [ar]⟩))
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (fTrL (mv ⟨4, by simp [ar]⟩)))
      (mv ⟨5, by simp [ar]⟩) (fMkQuote (mv ⟨7, by simp [ar]⟩)),
     fAEv (mv ⟨0, by simp [ar]⟩) (fPR (mv ⟨1, by simp [ar]⟩))
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (fTrR (mv ⟨4, by simp [ar]⟩)))
      (mv ⟨6, by simp [ar]⟩) (fMkQuote (mv ⟨7, by simp [ar]⟩))]

/-- 5. `empty`: `(take (ev $s $p $w empty $k)) (take (open $s (s $n))) (make (open $s $n))` -/
def ruleEmpty : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .world), ([.path, .path, .world, .val], .atom), ([], .nat)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩) fEEmpty (fMkQuote (mv ⟨3, by simp [ar]⟩)),
     fAOpen (mv ⟨0, by simp [ar]⟩) (fNSucc (mv ⟨4, by simp [ar]⟩))]
    []
    [fAOpen (mv ⟨0, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]

/-- 6. `all`: opens child scope `(c $p)` with counter `1`, accumulator `nil`, and `then` record. -/
def ruleAll (cfg : RuleConfig) : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .world), ([], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (fEAll (mv ⟨3, by simp [ar]⟩)) (fMkQuote (mv ⟨4, by simp [ar]⟩))]
    []
    [fAOpen (fPC (mv ⟨1, by simp [ar]⟩)) (fNSucc fNZero),
     fAAcc (fPC (mv ⟨1, by simp [ar]⟩)) fVNil,
     fAThen (fPC (mv ⟨1, by simp [ar]⟩)) (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)
      (mv ⟨2, by simp [ar]⟩) (fMkQuote (mv ⟨4, by simp [ar]⟩)),
     fAEv (fPC (mv ⟨1, by simp [ar]⟩)) (fBodyPath cfg (mv ⟨1, by simp [ar]⟩))
      (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩)
      (fMkQuote (fAGot (.var .zero) (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))))]

/-- 7. `keep`: collects one finished branch result `(got $s $w' $v)` into `(acc $s (cons $v $l))`. -/
def ruleKeep : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .path), ([], .world), ([], .world),
     ([], .val), ([], .val), ([.path, .path, .world, .val], .atom), ([], .nat)]
  mkRule ar
    [fAGot (mv ⟨0, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩) (mv ⟨5, by simp [ar]⟩),
     fAOpen (mv ⟨0, by simp [ar]⟩) (fNSucc (mv ⟨8, by simp [ar]⟩)),
     fAAcc (mv ⟨0, by simp [ar]⟩) (mv ⟨6, by simp [ar]⟩)]
    [fAThen (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (mv ⟨3, by simp [ar]⟩) (fMkQuote (mv ⟨7, by simp [ar]⟩))]
    [fAOpen (mv ⟨0, by simp [ar]⟩) (mv ⟨8, by simp [ar]⟩),
     fAAcc (mv ⟨0, by simp [ar]⟩) (fVCons (mv ⟨5, by simp [ar]⟩) (mv ⟨6, by simp [ar]⟩))]

/-- 8. `close`: when `(open $s z)` reaches zero, resumes the parent continuation with parent world `$w`
and collected list `$l`. -/
def ruleClose : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .path), ([], .world), ([], .val), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAOpen (mv ⟨0, by simp [ar]⟩) fNZero,
     fAAcc (mv ⟨0, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩),
     fAThen (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (mv ⟨3, by simp [ar]⟩) (fMkQuote (mv ⟨5, by simp [ar]⟩))]
    []
    [appCont ⟨5, by simp [ar]⟩ rfl (mv ⟨1, by simp [ar]⟩) (fPN (mv ⟨2, by simp [ar]⟩))
      (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]

/-- 9. `one`: opens child scope `(c $p)` with counter `1` and `first` commit boundary. -/
def ruleOne (cfg : RuleConfig) : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .world), ([], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (fEOne (mv ⟨3, by simp [ar]⟩)) (fMkQuote (mv ⟨4, by simp [ar]⟩))]
    []
    [fAOpen (fPC (mv ⟨1, by simp [ar]⟩)) (fNSucc fNZero),
     fAFirst (fPC (mv ⟨1, by simp [ar]⟩)) (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (fMkQuote (mv ⟨4, by simp [ar]⟩)),
     fAEv (fPC (mv ⟨1, by simp [ar]⟩)) (fBodyPath cfg (mv ⟨1, by simp [ar]⟩))
      (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩)
      (fMkQuote (fAGot (.var .zero) (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))))]

/-- 10. `win`: commits the first arriving branch's value `$v` and private world `$w'` across the boundary,
posting `(shut $s)`. -/
def ruleWin : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .path), ([], .world), ([], .val), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAGot (mv ⟨0, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩),
     fAFirst (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩) (fMkQuote (mv ⟨5, by simp [ar]⟩))]
    []
    [fAShut (mv ⟨0, by simp [ar]⟩),
     appCont ⟨5, by simp [ar]⟩ rfl (mv ⟨1, by simp [ar]⟩) (fPN (mv ⟨2, by simp [ar]⟩))
      (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]

/-- 11. `nothing`: when all branches in `one` fail (`open $s z`), decrements parent counter. -/
def ruleNothing : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .path), ([.path, .path, .world, .val], .atom), ([], .nat)]
  mkRule ar
    [fAOpen (mv ⟨0, by simp [ar]⟩) fNZero,
     fAFirst (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩) (fMkQuote (mv ⟨3, by simp [ar]⟩)),
     fAOpen (mv ⟨1, by simp [ar]⟩) (fNSucc (mv ⟨4, by simp [ar]⟩))]
    []
    [fAOpen (mv ⟨1, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]

/-- 12. `drop`: discards an evaluation atom in a shut scope. -/
def ruleDrop : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .world), ([], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (mv ⟨3, by simp [ar]⟩) (fMkQuote (mv ⟨4, by simp [ar]⟩))]
    [fAShut (mv ⟨0, by simp [ar]⟩)]
    []

/-- 13. `late`: discards a late result atom in a shut scope. -/
def ruleLate : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .path), ([], .world), ([], .val)]
  mkRule ar
    [fAGot (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)]
    [fAShut (mv ⟨0, by simp [ar]⟩)]
    []

/-! ### The 2 transitive child-scope cancellation transforms -/

/-- 14. `shut-then`: `(read (shut $t)) (take (then $s $t $p $w $k)) (make (shut $s))` -/
def ruleShutThen : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .path), ([], .world), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAThen (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)
      (mv ⟨3, by simp [ar]⟩) (fMkQuote (mv ⟨4, by simp [ar]⟩))]
    [fAShut (mv ⟨1, by simp [ar]⟩)]
    [fAShut (mv ⟨0, by simp [ar]⟩)]

/-- 15. `shut-first`: `(read (shut $t)) (take (first $s $t $p $k)) (make (shut $s))` -/
def ruleShutFirst : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .path), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAFirst (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩) (fMkQuote (mv ⟨3, by simp [ar]⟩))]
    [fAShut (mv ⟨1, by simp [ar]⟩)]
    [fAShut (mv ⟨0, by simp [ar]⟩)]

/-! ### Effect rules embedding `ContextualEffectHandlers.Program` -/

/-- 16. `write`: updates the branch-private state component. -/
def ruleWrite : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .state), ([], .state), ([], .intents), ([], .trace),
     ([], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩) (mv ⟨5, by simp [ar]⟩))
      (fEWrite (mv ⟨3, by simp [ar]⟩) (mv ⟨6, by simp [ar]⟩)) (fMkQuote (mv ⟨7, by simp [ar]⟩))]
    []
    [fAEv (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩))
      (fMkWorld (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩) (mv ⟨5, by simp [ar]⟩))
      (mv ⟨6, by simp [ar]⟩) (fMkQuote (mv ⟨7, by simp [ar]⟩))]

/-- 17. `intent`: records a deferred intent in the branch-private world without executing it. -/
def ruleIntent : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .state), ([], .intents), ([], .trace),
     ([], .intent), ([], .expr), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩))
      (fEIntent (mv ⟨5, by simp [ar]⟩) (mv ⟨6, by simp [ar]⟩)) (fMkQuote (mv ⟨7, by simp [ar]⟩))]
    []
    [fAEv (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩))
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (fICons (mv ⟨5, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩)) (mv ⟨4, by simp [ar]⟩))
      (mv ⟨6, by simp [ar]⟩) (fMkQuote (mv ⟨7, by simp [ar]⟩))]

/-- 18. `emit`: packages the branch's private `(trace, answer, state, revIntents)` as a `vWorld` value
and delivers it to `$k`. -/
def ruleEmit : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .state), ([], .intents), ([], .trace),
     ([], .val), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩))
      (fEEmit (mv ⟨5, by simp [ar]⟩)) (fMkQuote (mv ⟨6, by simp [ar]⟩))]
    []
    [appCont ⟨6, by simp [ar]⟩ rfl (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩))
      (fMkWorld (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩))
      (fVWorld (mv ⟨4, by simp [ar]⟩) (mv ⟨5, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩))]

/-- 19. `readProg`: dispatches a host state-reading continuation against the branch-private state. -/
def ruleReadProg (st : State)
    (next : State → Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent) :
    Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .path), ([], .path), ([], .intents), ([], .trace), ([.path, .path, .world, .val], .atom)]
  mkRule ar
    [fAEv (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)
      (fMkWorld (fStLit st) (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩))
      (fEReadProg next) (fMkQuote (mv ⟨4, by simp [ar]⟩))]
    []
    [fAEv (mv ⟨0, by simp [ar]⟩) (fPN (mv ⟨1, by simp [ar]⟩))
      (fMkWorld (fStLit st) (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩))
      (Rigid.includeTerm (frameOf ar).arity (embedProgram (next st)))
      (fMkQuote (mv ⟨4, by simp [ar]⟩))]

/-- The exact 13 core delimited-control rules as a list. -/
def core13Rules (cfg : RuleConfig) : List (Rule (Terms Sig)) :=
  [ruleValue, ruleLet, ruleCall, ruleBoth, ruleEmpty, ruleAll cfg, ruleKeep,
   ruleClose, ruleOne cfg, ruleWin, ruleNothing, ruleDrop, ruleLate]

/-- The 15 finite rules adding transitive child-scope cancellation (`shut-then`, `shut-first`). -/
def core15Rules (cfg : RuleConfig) : List (Rule (Terms Sig)) :=
  core13Rules cfg ++ [ruleShutThen, ruleShutFirst]

theorem core13Rules_length (cfg : RuleConfig) :
    (core13Rules (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg).length = 13 := rfl

theorem core15Rules_length (cfg : RuleConfig) :
    (core15Rules (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg).length = 15 := rfl

/-- The `readProg` rule family indexed by `(st, next)`. -/
def readProgProgram : RuleSyntax.Program.{1, 0, 1} (Terms Sig) where
  Site := ULift.{1} (State × (State → Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent))
  rule p := ruleReadProg p.down.1 p.down.2

/-- The complete `RuleSyntax.Program` for a given `RuleConfig`. -/
def controlProgram (cfg : RuleConfig) : RuleSyntax.Program.{1, 0, 1} (Terms Sig) :=
  let base := RuleSyntax.Program.ofList (if cfg.propagateShut then core15Rules cfg else core13Rules cfg)
  if cfg.withEffects then
    base + RuleSyntax.Program.ofList [ruleWrite, ruleIntent, ruleEmit] + readProgProgram
  else
    base

/-! ### Well-formedness of all rules (`WellFormedRule`) -/

private theorem mkRule_wf {arities : List (MetaArity Sig)}
    {takes reads produces : List (Term (signature Sig (frameOf arities).arity) [] .atom)}
    (hReadLen : reads.length ≤ 1)
    (hTake : ∀ t ∈ takes, RigidMatchable (S := Sig) t)
    (hRead : ∀ t ∈ reads, RigidMatchable (S := Sig) t)
    (hCov : ∀ v : Fin arities.length,
      ∃ t ∈ takes ++ reads, MentionsMeta (S := Sig) (F := frameOf arities) v t) :
    WellFormedRule (S := Sig) .atom (mkRule arities takes reads produces) := by
  refine ⟨rfl, rfl, rfl, by simpa [mkRule] using hReadLen, ?_, ?_, ?_, ?_⟩
  · intro obs hobs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hobs
    exact ⟨t, rfl, hTake t ht⟩
  · intro obs hobs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hobs
    exact ⟨t, rfl, hRead t ht⟩
  · intro obs hobs
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hobs
    exact ⟨t, rfl⟩
  · intro v
    obtain ⟨t, ht, hmv⟩ := hCov v
    refine ⟨observe t, ?_, hmv⟩
    change observe t ∈ takes.map observe ++ reads.map observe
    rw [← List.map_append]
    exact List.mem_map_of_mem ht

private theorem rm_fop {F : Frame Sig} {Γ : Ctx Sig} {s : ControlSrt}
    (o : ControlOp State Answer Intent Fn s)
    {args : Args (signature Sig F.arity) (controlArity o) Γ}
    (h : RigidMatchableArgs (S := Sig) args) : RigidMatchable (S := Sig) (fop o args) :=
  RigidMatchable.op (S := Sig) o h

private theorem rm_mv {arities : List (MetaArity Sig)} (i : Fin arities.length) :
    RigidMatchable (S := Sig) (mv (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) i) :=
  RigidMatchable.gen (S := Sig) (F := frameOf arities) i

private theorem wellFormed_core13 (cfg : RuleConfig) :
    ∀ r ∈ core13Rules (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg,
      WellFormedRule (S := Sig) .atom r := by
  have wfValue : WellFormedRule (S := Sig) .atom (ruleValue (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fEVal, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfLet : WellFormedRule (S := Sig) .atom (ruleLet (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))
          (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fELet, fMkLam, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfCall : WellFormedRule (S := Sig) .atom (ruleCall (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
          (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAEv, fECall, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fADef, fMkLam, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfBoth : WellFormedRule (S := Sig) .atom (ruleBoth (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _)
          (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil))))
            (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
              (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil))
    · intro _ h; cases h
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAEv, fMkWorld, fEBoth, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fAOpen, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfEmpty : WellFormedRule (S := Sig) .atom (ruleEmpty (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
          (.cons (rm_fop _ .nil) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))
    · intro _ h; cases h
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAEv, fEEmpty, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fAOpen, fNSucc, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfAll : WellFormedRule (S := Sig) .atom (ruleAll (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) .nil)) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fEAll, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfKeep : WellFormedRule (S := Sig) .atom (ruleKeep (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil))
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAGot, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fAOpen, fNSucc, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; simp [fAAcc, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩; simp [fAThen, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfClose : WellFormedRule (S := Sig) .atom (ruleClose (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ .nil) .nil))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
          (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAOpen, fNZero, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fAAcc, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; simp [fAThen, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfOne : WellFormedRule (S := Sig) .atom (ruleOne (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) .nil)) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fEOne, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfWin : WellFormedRule (S := Sig) .atom (ruleWin (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
          (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))))
    · intro _ h; cases h
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAGot, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fAFirst, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfNothing : WellFormedRule (S := Sig) .atom (ruleNothing (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ .nil) .nil))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
          (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))))
      · exact rm_fop _ (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))
    · intro _ h; cases h
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fAOpen, fNZero, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fAFirst, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; simp [fAOpen, fNSucc, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  have wfDrop : WellFormedRule (S := Sig) .atom (ruleDrop (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_mv _) (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) .nil)
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfLate : WellFormedRule (S := Sig) .atom (ruleLate (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) .nil)
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAGot, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  intro r hr
  simp only [core13Rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wfValue
  · exact wfLet
  · exact wfCall
  · exact wfBoth
  · exact wfEmpty
  · exact wfAll
  · exact wfKeep
  · exact wfClose
  · exact wfOne
  · exact wfWin
  · exact wfNothing
  · exact wfDrop
  · exact wfLate

private theorem wellFormed_shutProp :
    WellFormedRule (S := Sig) .atom (ruleShutThen (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) ∧
    WellFormedRule (S := Sig) .atom (ruleShutFirst (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  have wfShutThen : WellFormedRule (S := Sig) .atom (ruleShutThen (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) .nil)
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAThen, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfShutFirst : WellFormedRule (S := Sig) .atom (ruleShutFirst (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil))))
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) .nil)
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAFirst, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  exact ⟨wfShutThen, wfShutFirst⟩

private theorem wellFormed_effects :
    WellFormedRule (S := Sig) .atom (ruleWrite (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) ∧
    WellFormedRule (S := Sig) .atom (ruleIntent (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) ∧
    WellFormedRule (S := Sig) .atom (ruleEmit (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) ∧
    (∀ st next, WellFormedRule (S := Sig) .atom (ruleReadProg (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) st next)) := by
  have wfWrite : WellFormedRule (S := Sig) .atom (ruleWrite (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil))))
          (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
            (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fMkWorld, fEWrite, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfIntent : WellFormedRule (S := Sig) .atom (ruleIntent (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil))))
          (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
            (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fMkWorld, fEIntent, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfEmit : WellFormedRule (S := Sig) .atom (ruleEmit (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) (.cons (rm_mv _) .nil))))
          (.cons (rm_fop _ (.cons (rm_mv _) .nil))
            (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fMkWorld, fEEmit, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  have wfRead : ∀ st next, WellFormedRule (S := Sig) .atom (ruleReadProg (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) st next) := by
    intro st next
    apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _)
        (.cons (rm_fop _ (.cons (rm_fop _ .nil) (.cons (rm_mv _) (.cons (rm_mv _) .nil))))
          (.cons (rm_fop _ .nil)
            (.cons (rm_fop _ (.cons (rm_mv _) .nil)) .nil)))))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fAEv, fMkWorld, fStLit, fEReadProg, fMkQuote, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  exact ⟨wfWrite, wfIntent, wfEmit, wfRead⟩

/-- Every rule in `controlProgram cfg` satisfies `WellFormedRule`, so `GroundBridge`
gives a strong bisimulation between `RuleSyntax.Transition` and `MultisetStep`. -/
theorem wellFormed_controlProgram (cfg : RuleConfig) :
    ∀ r ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg,
      WellFormedRule (S := Sig) .atom r := by
  intro r hr
  unfold controlProgram at hr
  have dispatch : (r ∈ core13Rules cfg) ∨
      (r = ruleShutThen ∨ r = ruleShutFirst) ∨
      (r = ruleWrite ∨ r = ruleIntent ∨ r = ruleEmit ∨ ∃ st next, r = ruleReadProg st next) := by
    cases hProp : cfg.propagateShut <;> cases hEff : cfg.withEffects <;>
      simp only [hProp, hEff, ↓reduceIte, Bool.false_eq_true, Program.mem_add, Program.mem_ofList,
        core15Rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    · exact .inl hr
    · rcases hr with (h1 | h2) | ⟨⟨⟨st, next⟩⟩, rfl⟩
      · exact .inl h1
      · exact .inr (.inr (by tauto))
      · exact .inr (.inr (.inr (.inr (.inr ⟨st, next, rfl⟩))))
    · rcases hr with h1 | h2
      · exact .inl h1
      · exact .inr (.inl h2)
    · rcases hr with ((h1 | h2) | h3) | ⟨⟨⟨st, next⟩⟩, rfl⟩
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (by tauto))
      · exact .inr (.inr (.inr (.inr (.inr ⟨st, next, rfl⟩))))
  rcases dispatch with h13 | h15 | hEffR
  · exact wellFormed_core13 cfg r h13
  · rcases h15 with rfl | rfl
    · exact (wellFormed_shutProp (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)).1
    · exact (wellFormed_shutProp (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)).2
  · rcases hEffR with rfl | rfl | rfl | ⟨st, next, rfl⟩
    · exact (wellFormed_effects (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)).1
    · exact (wellFormed_effects (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)).2.1
    · exact (wellFormed_effects (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)).2.2.1
    · exact (wellFormed_effects (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)).2.2.2 st next

/-! ### Explicit algebraic multiset step relation `CtrlStep` equivalent to `MultisetStep` -/

open scoped Classical in
/-- One multiset step of the higher-order delimited-control rules under `cfg`. -/
inductive CtrlStep (cfg : RuleConfig) :
    Multiset GAtom → Multiset GAtom → Prop where
  | value {M s p w v k} :
      Multiset.ofList [aEv s p w (eVal v) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w (eVal v) (mkQuote k)] + Multiset.ofList [inst4 k s (pN p) w v])
  | letStep {M s p w e b k} :
      Multiset.ofList [aEv s p w (eLet e (mkLam b)) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w (eLet e (mkLam b)) (mkQuote k)] +
        Multiset.ofList [aEv s (pN p) w e (mkQuote (letBody b k))])
  | call {M s p w f a b k} :
      Multiset.ofList [aEv s p w (eCall f a) (mkQuote k)] + Multiset.ofList [aDef f (mkLam b)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w (eCall f a) (mkQuote k)] +
        Multiset.ofList [aEv s (pN p) w (inst1 b a) (mkQuote k)])
  | both {M s p st ints tr a b k n} :
      Multiset.ofList [aEv s p (mkWorld st ints tr) (eBoth a b) (mkQuote k), aOpen s n] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p (mkWorld st ints tr) (eBoth a b) (mkQuote k), aOpen s n] +
        Multiset.ofList [aOpen s (nSucc n),
          aEv s (pL p) (mkWorld st ints (trL tr)) a (mkQuote k),
          aEv s (pR p) (mkWorld st ints (trR tr)) b (mkQuote k)])
  | empty {M s p w k n} :
      Multiset.ofList [aEv s p w eEmpty (mkQuote k), aOpen s (nSucc n)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w eEmpty (mkQuote k), aOpen s (nSucc n)] +
        Multiset.ofList [aOpen s n])
  | all {M s p w e k} :
      Multiset.ofList [aEv s p w (eAll e) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w (eAll e) (mkQuote k)] +
        Multiset.ofList [aOpen (pC p) (nSucc nZero), aAcc (pC p) vNil,
          aThen (pC p) s p w (mkQuote k), aEv (pC p) (bodyPath cfg p) w e (mkQuote gotBody)])
  | keep {M s t p w w' v l k n} :
      Multiset.ofList [aGot s w' v, aOpen s (nSucc n), aAcc s l] + Multiset.ofList [aThen s t p w (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aGot s w' v, aOpen s (nSucc n), aAcc s l] +
        Multiset.ofList [aOpen s n, aAcc s (vCons v l)])
  | close {M s t p w l k} :
      Multiset.ofList [aOpen s nZero, aAcc s l, aThen s t p w (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aOpen s nZero, aAcc s l, aThen s t p w (mkQuote k)] +
        Multiset.ofList [inst4 k t (pN p) w l])
  | one {M s p w e k} :
      Multiset.ofList [aEv s p w (eOne e) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w (eOne e) (mkQuote k)] +
        Multiset.ofList [aOpen (pC p) (nSucc nZero), aFirst (pC p) s p (mkQuote k),
          aEv (pC p) (bodyPath cfg p) w e (mkQuote gotBody)])
  | win {M s t p w' v k} :
      Multiset.ofList [aGot s w' v, aFirst s t p (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aGot s w' v, aFirst s t p (mkQuote k)] +
        Multiset.ofList [aShut s, inst4 k t (pN p) w' v])
  | nothing {M s t p k n} :
      Multiset.ofList [aOpen s nZero, aFirst s t p (mkQuote k), aOpen t (nSucc n)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aOpen s nZero, aFirst s t p (mkQuote k), aOpen t (nSucc n)] +
        Multiset.ofList [aOpen t n])
  | drop {M s p w e k} :
      Multiset.ofList [aEv s p w e (mkQuote k)] + Multiset.ofList [aShut s] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p w e (mkQuote k)])
  | late {M s w v} :
      Multiset.ofList [aGot s w v] + Multiset.ofList [aShut s] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aGot s w v])
  | shutThen {M s t p w k} (hProp : cfg.propagateShut = true) :
      Multiset.ofList [aThen s t p w (mkQuote k)] + Multiset.ofList [aShut t] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aThen s t p w (mkQuote k)] + Multiset.ofList [aShut s])
  | shutFirst {M s t p k} (hProp : cfg.propagateShut = true) :
      Multiset.ofList [aFirst s t p (mkQuote k)] + Multiset.ofList [aShut t] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aFirst s t p (mkQuote k)] + Multiset.ofList [aShut s])
  | write {M s p st st' ints tr e k} (hEff : cfg.withEffects = true) :
      Multiset.ofList [aEv s p (mkWorld st ints tr) (eWrite st' e) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p (mkWorld st ints tr) (eWrite st' e) (mkQuote k)] +
        Multiset.ofList [aEv s (pN p) (mkWorld st' ints tr) e (mkQuote k)])
  | intent {M s p st ints tr req e k} (hEff : cfg.withEffects = true) :
      Multiset.ofList [aEv s p (mkWorld st ints tr) (eIntent req e) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p (mkWorld st ints tr) (eIntent req e) (mkQuote k)] +
        Multiset.ofList [aEv s (pN p) (mkWorld st (iCons req ints) tr) e (mkQuote k)])
  | emit {M s p st ints tr a k} (hEff : cfg.withEffects = true) :
      Multiset.ofList [aEv s p (mkWorld st ints tr) (eEmit a) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p (mkWorld st ints tr) (eEmit a) (mkQuote k)] +
        Multiset.ofList [inst4 k s (pN p) (mkWorld st ints tr) (vWorld tr a st ints)])
  | readProg {M s p st ints tr next k} (hEff : cfg.withEffects = true) :
      Multiset.ofList [aEv s p (mkWorld (stLit st) ints tr) (eReadProg next) (mkQuote k)] ≤ M →
      CtrlStep cfg M (M - Multiset.ofList [aEv s p (mkWorld (stLit st) ints tr) (eReadProg next) (mkQuote k)] +
        Multiset.ofList [aEv s (pN p) (mkWorld (stLit st) ints tr) (embedProgram (next st)) (mkQuote k)])

private theorem mkG_list {arities : List (MetaArity Sig)}
    {ps : List (Term (signature Sig (frameOf arities).arity) [] .atom)}
    {gs : List GAtom}
    (h : Assignment (frameOf arities).arity (ground Sig).arity) :
    (ps.map observe).map (instantiateObservation h) = gs.map (label (ground Sig)) ↔
      ps.map (fun t => unincludeTerm (S := Sig) (instantiate h t)) = gs := by
  rw [List.map_map]
  constructor
  · intro hEq
    apply List.ext_getElem
    · have := congrArg List.length hEq; simpa using this
    · intro i hi1 hi2
      have hAt := congrArg (fun l => l[i]?) hEq
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < ps.length by simpa using hi1),
        List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at hAt
      have h1 := observe_injective (by simpa [Function.comp, instantiateObservation_observe, label] using hAt)
      simpa using (congrArg (unincludeTerm (S := Sig)) h1).trans (unincludeTerm_includeTerm _)
  · intro hEq
    subst hEq
    rw [List.map_map]
    congr 1
    funext t
    simp only [Function.comp, instantiateObservation_observe, label]
    rw [includeTerm_unincludeTerm (S := Sig)]

private theorem multisetStep_to_ctrlStep (cfg : RuleConfig) (M M' : Multiset GAtom) :
    MultisetStep (S := Sig) .atom (controlProgram cfg) M M' → CtrlStep cfg M M' := by
  classical
  have un_inc : ∀ {Γ : Ctx Sig} {s : ControlSrt} (t : Term Sig Γ s),
      unincludeTerm (S := Sig) (Rigid.includeTerm (ground Sig).arity t) = t :=
    fun t => unincludeTerm_includeTerm t
  · rintro ⟨r, hr, taken, read, made, ⟨h, hT, hR, hP⟩, hLe, rfl⟩
    let g : (v : r.locals.Names) → Term Sig (r.locals.arity v).1 (r.locals.arity v).2 :=
      fun v => unincludeTerm (S := Sig) (h v)
    have hh : h = mkGroundAssign g := mkGroundAssign_surj h
    rw [hh] at hT hR hP
    clear hh
    unfold controlProgram at hr
    have dispatch : (r ∈ core13Rules cfg) ∨
        (cfg.propagateShut = true ∧ (r = ruleShutThen ∨ r = ruleShutFirst)) ∨
        (cfg.withEffects = true ∧ (r = ruleWrite ∨ r = ruleIntent ∨ r = ruleEmit ∨ ∃ st next, r = ruleReadProg st next)) := by
      cases hProp : cfg.propagateShut <;> cases hEff : cfg.withEffects <;>
        simp only [hProp, hEff, ↓reduceIte, Bool.false_eq_true, Program.mem_add, Program.mem_ofList,
          core15Rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      · exact .inl hr
      · rcases hr with (h1 | h2) | ⟨⟨⟨st, next⟩⟩, rfl⟩
        · exact .inl h1
        · exact .inr (.inr ⟨rfl, by tauto⟩)
        · exact .inr (.inr ⟨rfl, .inr (.inr (.inr ⟨st, next, rfl⟩))⟩)
      · rcases hr with h1 | h2
        · exact .inl h1
        · exact .inr (.inl ⟨rfl, h2⟩)
      · rcases hr with ((h1 | h2) | h3) | ⟨⟨⟨st, next⟩⟩, rfl⟩
        · exact .inl h1
        · exact .inr (.inl ⟨rfl, h2⟩)
        · exact .inr (.inr ⟨rfl, by tauto⟩)
        · exact .inr (.inr ⟨rfl, .inr (.inr (.inr ⟨st, next, rfl⟩))⟩)
    rcases dispatch with h13 | ⟨hProp, h15⟩ | ⟨hEff, hEffR⟩
    · simp only [core13Rules, List.mem_cons, List.not_mem_nil, or_false] at h13
      rcases h13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- value
        simp only [ruleValue, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (eVal (g ⟨3, by simp⟩)) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fEVal, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eVal, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [inst4 (g ⟨4, by simp⟩) (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩)] := by
          rw [← hP]; simp only [List.cons.injEq, and_true]
          rw [instantiate_appCont (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩)
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [mv, instantiate_generator, mkGroundAssign]), un_inc]; rfl
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.value (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- let
        simp only [ruleLet, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)
            (eLet (g ⟨3, by simp⟩) (mkLam (g ⟨4, by simp⟩))) (mkQuote (g ⟨5, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fELet, fMkLam, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eLet, mkLam, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aEv (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩)
            (mkQuote (letBody (g ⟨4, by simp⟩) (g ⟨5, by simp⟩)))] := by
          rw [← hP]; simp only [List.cons.injEq, and_true]
          simp only [fAEv, fPN, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign]
          rw [instantiate_appLam (.var (.succ (.succ (.succ .zero)))) rfl,
              instantiate_appCont (.var .zero) (.var (.succ .zero))
                (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) rfl rfl rfl rfl]
          simp [unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkQuote, letBody, lift4Args]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.letStep (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- call
        simp only [ruleCall, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)
            (eCall (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)) (mkQuote (g ⟨6, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fECall, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eCall, mkQuote]
        have hR' : read = [aDef (g ⟨3, by simp⟩) (mkLam (g ⟨5, by simp⟩))] := by
          rw [← hR]; simp [fADef, fMkLam, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aDef, mkLam]
        have hP' : made = [aEv (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩)
            (inst1 (g ⟨5, by simp⟩) (g ⟨4, by simp⟩)) (mkQuote (g ⟨6, by simp⟩))] := by
          rw [← hP]; simp only [List.cons.injEq, and_true]
          simp only [fAEv, fPN, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign]
          rw [instantiate_appLam (g ⟨4, by simp⟩) (by simp [instantiate_generator, mkGroundAssign])]
          simp [unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkQuote, inst1]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.call hLe
      · -- both
        simp only [ruleBoth, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)
            (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩))
            (eBoth (g ⟨5, by simp⟩) (g ⟨6, by simp⟩)) (mkQuote (g ⟨7, by simp⟩)),
            aOpen (g ⟨0, by simp⟩) (g ⟨8, by simp⟩)] := by
          rw [← hT]; simp [fAEv, fMkWorld, fEBoth, fMkQuote, fAOpen, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eBoth, mkQuote, aOpen]
        have hR' : read = [] := hR.symm
        have hP' : made = [aOpen (g ⟨0, by simp⟩) (nSucc (g ⟨8, by simp⟩)),
            aEv (g ⟨0, by simp⟩) (pL (g ⟨1, by simp⟩))
              (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (trL (g ⟨4, by simp⟩)))
              (g ⟨5, by simp⟩) (mkQuote (g ⟨7, by simp⟩)),
            aEv (g ⟨0, by simp⟩) (pR (g ⟨1, by simp⟩))
              (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (trR (g ⟨4, by simp⟩)))
              (g ⟨6, by simp⟩) (mkQuote (g ⟨7, by simp⟩))] := by
          rw [← hP]; simp [fAOpen, fNSucc, fAEv, fPL, fPR, fMkWorld, fTrL, fTrR, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, nSucc, aEv, pL, pR, mkWorld, trL, trR, mkQuote]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.both (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- empty
        simp only [ruleEmpty, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) eEmpty (mkQuote (g ⟨3, by simp⟩)),
            aOpen (g ⟨0, by simp⟩) (nSucc (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fEEmpty, fMkQuote, fAOpen, fNSucc, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eEmpty, mkQuote, aOpen, nSucc]
        have hR' : read = [] := hR.symm
        have hP' : made = [aOpen (g ⟨0, by simp⟩) (g ⟨4, by simp⟩)] := by
          rw [← hP]; simp [fAOpen, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.empty (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- all
        simp only [ruleAll, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (eAll (g ⟨3, by simp⟩)) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fEAll, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eAll, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aOpen (pC (g ⟨1, by simp⟩)) (nSucc nZero), aAcc (pC (g ⟨1, by simp⟩)) vNil,
            aThen (pC (g ⟨1, by simp⟩)) (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (mkQuote (g ⟨4, by simp⟩)),
            aEv (pC (g ⟨1, by simp⟩)) (bodyPath cfg (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (mkQuote gotBody)] := by
          rw [← hP]; cases hD : cfg.disjointBody <;>
            simp [fBodyPath, bodyPath, hD, fAOpen, fPC, fNSucc, fNZero, fAAcc, fVNil, fAThen, fAEv, fPL, fPN, fMkQuote, fAGot, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, pC, nSucc, nZero, aAcc, vNil, aThen, aEv, pL, pN, mkQuote, gotBody, aGot]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.all (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- keep
        simp only [ruleKeep, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aGot (g ⟨0, by simp⟩) (g ⟨4, by simp⟩) (g ⟨5, by simp⟩),
            aOpen (g ⟨0, by simp⟩) (nSucc (g ⟨8, by simp⟩)),
            aAcc (g ⟨0, by simp⟩) (g ⟨6, by simp⟩)] := by
          rw [← hT]; simp [fAGot, fAOpen, fNSucc, fAAcc, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aGot, aOpen, nSucc, aAcc]
        have hR' : read = [aThen (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (mkQuote (g ⟨7, by simp⟩))] := by
          rw [← hR]; simp [fAThen, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aThen, mkQuote]
        have hP' : made = [aOpen (g ⟨0, by simp⟩) (g ⟨8, by simp⟩), aAcc (g ⟨0, by simp⟩) (vCons (g ⟨5, by simp⟩) (g ⟨6, by simp⟩))] := by
          rw [← hP]; simp [fAOpen, fAAcc, fVCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, aAcc, vCons]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.keep hLe
      · -- close
        simp only [ruleClose, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aOpen (g ⟨0, by simp⟩) nZero, aAcc (g ⟨0, by simp⟩) (g ⟨4, by simp⟩),
            aThen (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (mkQuote (g ⟨5, by simp⟩))] := by
          rw [← hT]; simp [fAOpen, fNZero, fAAcc, fAThen, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, nZero, aAcc, aThen, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [inst4 (g ⟨5, by simp⟩) (g ⟨1, by simp⟩) (pN (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)] := by
          rw [← hP]; simp only [List.cons.injEq, and_true]
          rw [instantiate_appCont (g ⟨1, by simp⟩) (pN (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [mv, instantiate_generator, mkGroundAssign]), un_inc]; rfl
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.close (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- one
        simp only [ruleOne, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (eOne (g ⟨3, by simp⟩)) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fEOne, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eOne, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aOpen (pC (g ⟨1, by simp⟩)) (nSucc nZero),
            aFirst (pC (g ⟨1, by simp⟩)) (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (mkQuote (g ⟨4, by simp⟩)),
            aEv (pC (g ⟨1, by simp⟩)) (bodyPath cfg (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (mkQuote gotBody)] := by
          rw [← hP]; cases hD : cfg.disjointBody <;>
            simp [fBodyPath, bodyPath, hD, fAOpen, fPC, fNSucc, fNZero, fAFirst, fAEv, fPL, fPN, fMkQuote, fAGot, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, pC, nSucc, nZero, aFirst, aEv, pL, pN, mkQuote, gotBody, aGot]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.one (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- win
        simp only [ruleWin, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aGot (g ⟨0, by simp⟩) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩),
            aFirst (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (mkQuote (g ⟨5, by simp⟩))] := by
          rw [← hT]; simp [fAGot, fAFirst, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aGot, aFirst, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aShut (g ⟨0, by simp⟩),
            inst4 (g ⟨5, by simp⟩) (g ⟨1, by simp⟩) (pN (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)] := by
          rw [← hP]; simp only [List.cons.injEq, and_true]
          refine ⟨by simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut], ?_⟩
          rw [instantiate_appCont (g ⟨1, by simp⟩) (pN (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [mv, instantiate_generator, mkGroundAssign]), un_inc]; rfl
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.win (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- nothing
        simp only [ruleNothing, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aOpen (g ⟨0, by simp⟩) nZero,
            aFirst (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (mkQuote (g ⟨3, by simp⟩)),
            aOpen (g ⟨1, by simp⟩) (nSucc (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAOpen, fNZero, fAFirst, fMkQuote, fNSucc, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, nZero, aFirst, mkQuote, nSucc]
        have hR' : read = [] := hR.symm
        have hP' : made = [aOpen (g ⟨1, by simp⟩) (g ⟨4, by simp⟩)] := by
          rw [← hP]; simp [fAOpen, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.nothing (cfg := cfg) (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- drop
        simp only [ruleDrop, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkQuote]
        have hR' : read = [aShut (g ⟨0, by simp⟩)] := by
          rw [← hR]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        have hP' : made = [] := hP.symm
        subst hT'; subst hR'; subst hP'
        simpa only [Multiset.coe_nil, add_zero] using CtrlStep.drop (cfg := cfg) hLe
      · -- late
        simp only [ruleLate, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aGot (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)] := by
          rw [← hT]; simp [fAGot, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aGot]
        have hR' : read = [aShut (g ⟨0, by simp⟩)] := by
          rw [← hR]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        have hP' : made = [] := hP.symm
        subst hT'; subst hR'; subst hP'
        simpa only [Multiset.coe_nil, add_zero] using CtrlStep.late (cfg := cfg) hLe
    · rcases h15 with rfl | rfl
      · -- shut-then
        simp only [ruleShutThen, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aThen (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAThen, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aThen, mkQuote]
        have hR' : read = [aShut (g ⟨1, by simp⟩)] := by
          rw [← hR]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        have hP' : made = [aShut (g ⟨0, by simp⟩)] := by
          rw [← hP]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.shutThen hProp hLe
      · -- shut-first
        simp only [ruleShutFirst, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aFirst (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (mkQuote (g ⟨3, by simp⟩))] := by
          rw [← hT]; simp [fAFirst, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aFirst, mkQuote]
        have hR' : read = [aShut (g ⟨1, by simp⟩)] := by
          rw [← hR]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        have hP' : made = [aShut (g ⟨0, by simp⟩)] := by
          rw [← hP]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.shutFirst hProp hLe
    · rcases hEffR with rfl | rfl | rfl | ⟨st, next, rfl⟩
      · -- write
        simp only [ruleWrite, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)
            (mkWorld (g ⟨2, by simp⟩) (g ⟨4, by simp⟩) (g ⟨5, by simp⟩))
            (eWrite (g ⟨3, by simp⟩) (g ⟨6, by simp⟩)) (mkQuote (g ⟨7, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fMkWorld, fEWrite, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eWrite, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aEv (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩))
            (mkWorld (g ⟨3, by simp⟩) (g ⟨4, by simp⟩) (g ⟨5, by simp⟩))
            (g ⟨6, by simp⟩) (mkQuote (g ⟨7, by simp⟩))] := by
          rw [← hP]; simp [fAEv, fPN, fMkWorld, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkWorld, mkQuote]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.write (cfg := cfg) hEff (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- intent
        simp only [ruleIntent, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)
            (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩))
            (eIntent (g ⟨5, by simp⟩) (g ⟨6, by simp⟩)) (mkQuote (g ⟨7, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fMkWorld, fEIntent, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eIntent, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aEv (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩))
            (mkWorld (g ⟨2, by simp⟩) (iCons (g ⟨5, by simp⟩) (g ⟨3, by simp⟩)) (g ⟨4, by simp⟩))
            (g ⟨6, by simp⟩) (mkQuote (g ⟨7, by simp⟩))] := by
          rw [← hP]; simp [fAEv, fPN, fMkWorld, fICons, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkWorld, iCons, mkQuote]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.intent (cfg := cfg) hEff (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- emit
        simp only [ruleEmit, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)
            (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩))
            (eEmit (g ⟨5, by simp⟩)) (mkQuote (g ⟨6, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fMkWorld, fEEmit, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eEmit, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [inst4 (g ⟨6, by simp⟩) (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩))
            (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩))
            (vWorld (g ⟨4, by simp⟩) (g ⟨5, by simp⟩) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩))] := by
          rw [← hP]; simp only [List.cons.injEq, and_true]
          rw [instantiate_appCont (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩))
            (mkWorld (g ⟨2, by simp⟩) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩))
            (vWorld (g ⟨4, by simp⟩) (g ⟨5, by simp⟩) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩))
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [fMkWorld, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, mkWorld])
            (by simp [fVWorld, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, vWorld]), un_inc]; rfl
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.emit (cfg := cfg) hEff (by simpa only [Multiset.coe_nil, add_zero] using hLe)
      · -- readProg
        simp only [ruleReadProg, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
        have hT' : taken = [aEv (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)
            (mkWorld (stLit st) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩))
            (eReadProg next) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hT]; simp [fAEv, fMkWorld, fStLit, fEReadProg, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, stLit, eReadProg, mkQuote]
        have hR' : read = [] := hR.symm
        have hP' : made = [aEv (g ⟨0, by simp⟩) (pN (g ⟨1, by simp⟩))
            (mkWorld (stLit st) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩))
            (embedProgram (next st)) (mkQuote (g ⟨4, by simp⟩))] := by
          rw [← hP]; simp [fAEv, fPN, fMkWorld, fStLit, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.instantiate_include, unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkWorld, stLit, mkQuote]
        subst hT'; subst hR'; subst hP'
        exact CtrlStep.readProg (cfg := cfg) hEff (by simpa only [Multiset.coe_nil, add_zero] using hLe)

private theorem ctrlStep_to_multisetStep (cfg : RuleConfig) (M M' : Multiset GAtom) :
    CtrlStep cfg M M' → MultisetStep (S := Sig) .atom (controlProgram cfg) M M' := by
  classical
  have un_inc : ∀ {Γ : Ctx Sig} {s : ControlSrt} (t : Term Sig Γ s),
      unincludeTerm (S := Sig) (Rigid.includeTerm (ground Sig).arity t) = t :=
    fun t => unincludeTerm_includeTerm t
  intro hStep
  have mem13 : ∀ r ∈ core13Rules (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg,
      r ∈ controlProgram cfg := by
    intro r hr
    unfold controlProgram
    cases cfg.propagateShut <;> cases cfg.withEffects <;>
      simp [Program.mem_add, Program.mem_ofList, core15Rules, hr]
  cases hStep with
    | @value s p w v k hLe =>
        refine ⟨ruleValue, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleValue, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => v | ⟨4, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fEVal, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eVal, mkQuote]
        · rw [mkG_list]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          rw [instantiate_appCont s (pN p) w v
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [mv, instantiate_generator, mkGroundAssign]), un_inc]; rfl
    | @letStep s p w e b k hLe =>
        refine ⟨ruleLet, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleLet, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => e | ⟨4, _⟩ => b | ⟨5, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fELet, fMkLam, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eLet, mkLam, mkQuote]
        · rw [mkG_list]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          simp only [fAEv, fPN, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign]
          rw [instantiate_appLam (.var (.succ (.succ (.succ .zero)))) rfl,
              instantiate_appCont (.var .zero) (.var (.succ .zero))
                (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) rfl rfl rfl rfl]
          simp [unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkQuote, letBody, lift4Args]
    | @call s p w f a b k hLe =>
        refine ⟨ruleCall, mem13 _ (by simp [core13Rules]), _, _, _, ?_, hLe, rfl⟩
        simp only [ruleCall, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => f | ⟨4, _⟩ => a | ⟨5, _⟩ => b | ⟨6, _⟩ => k), ?_, ?_, ?_⟩
        · rw [mkG_list]; simp [fAEv, fECall, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eCall, mkQuote]
        · rw [mkG_list]; simp [fADef, fMkLam, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aDef, mkLam]
        · rw [mkG_list]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          simp only [fAEv, fPN, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign]
          rw [instantiate_appLam a (by simp [instantiate_generator, mkGroundAssign])]
          simp [unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkQuote, inst1]
    | @both s p st ints tr a b k n hLe =>
        refine ⟨ruleBoth, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleBoth, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => st | ⟨3, _⟩ => ints | ⟨4, _⟩ => tr | ⟨5, _⟩ => a | ⟨6, _⟩ => b | ⟨7, _⟩ => k | ⟨8, _⟩ => n), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fMkWorld, fEBoth, fMkQuote, fAOpen, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eBoth, mkQuote, aOpen]
        · rw [mkG_list]; simp [fAOpen, fNSucc, fAEv, fPL, fPR, fMkWorld, fTrL, fTrR, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, nSucc, aEv, pL, pR, mkWorld, trL, trR, mkQuote]
    | @empty s p w k n hLe =>
        refine ⟨ruleEmpty, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleEmpty, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => k | ⟨4, _⟩ => n), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fEEmpty, fMkQuote, fAOpen, fNSucc, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eEmpty, mkQuote, aOpen, nSucc]
        · rw [mkG_list]; simp [fAOpen, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen]
    | @all s p w e k hLe =>
        refine ⟨ruleAll cfg, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleAll, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => e | ⟨4, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fEAll, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eAll, mkQuote]
        · rw [mkG_list]; cases hD : cfg.disjointBody <;>
            simp [fBodyPath, bodyPath, hD, fAOpen, fPC, fNSucc, fNZero, fAAcc, fVNil, fAThen, fAEv, fPL, fPN, fMkQuote, fAGot, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, pC, nSucc, nZero, aAcc, vNil, aThen, aEv, pL, pN, mkQuote, gotBody, aGot]
    | @keep s t p w w' v l k n hLe =>
        refine ⟨ruleKeep, mem13 _ (by simp [core13Rules]), _, _, _, ?_, hLe, rfl⟩
        simp only [ruleKeep, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => p | ⟨3, _⟩ => w | ⟨4, _⟩ => w' | ⟨5, _⟩ => v | ⟨6, _⟩ => l | ⟨7, _⟩ => k | ⟨8, _⟩ => n), ?_, ?_, ?_⟩
        · rw [mkG_list]; simp [fAGot, fAOpen, fNSucc, fAAcc, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aGot, aOpen, nSucc, aAcc]
        · rw [mkG_list]; simp [fAThen, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aThen, mkQuote]
        · rw [mkG_list]; simp [fAOpen, fAAcc, fVCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, aAcc, vCons]
    | @close s t p w l k hLe =>
        refine ⟨ruleClose, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleClose, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => p | ⟨3, _⟩ => w | ⟨4, _⟩ => l | ⟨5, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAOpen, fNZero, fAAcc, fAThen, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, nZero, aAcc, aThen, mkQuote]
        · rw [mkG_list]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          rw [instantiate_appCont t (pN p) w l
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [mv, instantiate_generator, mkGroundAssign]), un_inc]; rfl
    | @one s p w e k hLe =>
        refine ⟨ruleOne cfg, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleOne, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => e | ⟨4, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fEOne, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, eOne, mkQuote]
        · rw [mkG_list]; cases hD : cfg.disjointBody <;>
            simp [fBodyPath, bodyPath, hD, fAOpen, fPC, fNSucc, fNZero, fAFirst, fAEv, fPL, fPN, fMkQuote, fAGot, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, pC, nSucc, nZero, aFirst, aEv, pL, pN, mkQuote, gotBody, aGot]
    | @win s t p w' v k hLe =>
        refine ⟨ruleWin, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleWin, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => p | ⟨3, _⟩ => w' | ⟨4, _⟩ => v | ⟨5, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAGot, fAFirst, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aGot, aFirst, mkQuote]
        · rw [mkG_list]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          refine ⟨by simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut], ?_⟩
          rw [instantiate_appCont t (pN p) w' v
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [mv, instantiate_generator, mkGroundAssign]), un_inc]; rfl
    | @nothing s t p k n hLe =>
        refine ⟨ruleNothing, mem13 _ (by simp [core13Rules]), _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleNothing, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => p | ⟨3, _⟩ => k | ⟨4, _⟩ => n), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAOpen, fNZero, fAFirst, fMkQuote, fNSucc, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen, nZero, aFirst, mkQuote, nSucc]
        · rw [mkG_list]; simp [fAOpen, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aOpen]
    | @drop s p w e k hLe =>
        refine ⟨ruleDrop, mem13 _ (by simp [core13Rules]), _, _, [], ?_, hLe, by simp only [Multiset.coe_nil, add_zero]⟩
        simp only [ruleDrop, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => w | ⟨3, _⟩ => e | ⟨4, _⟩ => k), ?_, ?_, rfl⟩
        · rw [mkG_list]; simp [fAEv, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkQuote]
        · rw [mkG_list]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
    | @late s w v hLe =>
        refine ⟨ruleLate, mem13 _ (by simp [core13Rules]), _, _, [], ?_, hLe, by simp only [Multiset.coe_nil, add_zero]⟩
        simp only [ruleLate, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => w | ⟨2, _⟩ => v), ?_, ?_, rfl⟩
        · rw [mkG_list]; simp [fAGot, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aGot]
        · rw [mkG_list]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
    | @shutThen s t p w k hProp hLe =>
        have hMem : ruleShutThen ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg := by
          unfold controlProgram; cases cfg.withEffects <;> simp [hProp, Program.mem_add, Program.mem_ofList, core15Rules]
        refine ⟨ruleShutThen, hMem, _, _, _, ?_, hLe, rfl⟩
        simp only [ruleShutThen, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => p | ⟨3, _⟩ => w | ⟨4, _⟩ => k), ?_, ?_, ?_⟩
        · rw [mkG_list]; simp [fAThen, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aThen, mkQuote]
        · rw [mkG_list]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        · rw [mkG_list]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
    | @shutFirst s t p k hProp hLe =>
        have hMem : ruleShutFirst ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg := by
          unfold controlProgram; cases cfg.withEffects <;> simp [hProp, Program.mem_add, Program.mem_ofList, core15Rules]
        refine ⟨ruleShutFirst, hMem, _, _, _, ?_, hLe, rfl⟩
        simp only [ruleShutFirst, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => p | ⟨3, _⟩ => k), ?_, ?_, ?_⟩
        · rw [mkG_list]; simp [fAFirst, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aFirst, mkQuote]
        · rw [mkG_list]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
        · rw [mkG_list]; simp [fAShut, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aShut]
    | @write s p st st' ints tr e k hEff hLe =>
        have hMem : ruleWrite ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg := by
          unfold controlProgram; simp [hEff, Program.mem_add, Program.mem_ofList]
        refine ⟨ruleWrite, hMem, _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleWrite, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => st | ⟨3, _⟩ => st' | ⟨4, _⟩ => ints | ⟨5, _⟩ => tr | ⟨6, _⟩ => e | ⟨7, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fMkWorld, fEWrite, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eWrite, mkQuote]
        · rw [mkG_list]; simp [fAEv, fPN, fMkWorld, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkWorld, mkQuote]
    | @intent s p st ints tr req e k hEff hLe =>
        have hMem : ruleIntent ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg := by
          unfold controlProgram; simp [hEff, Program.mem_add, Program.mem_ofList]
        refine ⟨ruleIntent, hMem, _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleIntent, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => st | ⟨3, _⟩ => ints | ⟨4, _⟩ => tr | ⟨5, _⟩ => req | ⟨6, _⟩ => e | ⟨7, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fMkWorld, fEIntent, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eIntent, mkQuote]
        · rw [mkG_list]; simp [fAEv, fPN, fMkWorld, fICons, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkWorld, iCons, mkQuote]
    | @emit s p st ints tr a k hEff hLe =>
        have hMem : ruleEmit ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg := by
          unfold controlProgram; simp [hEff, Program.mem_add, Program.mem_ofList]
        refine ⟨ruleEmit, hMem, _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleEmit, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => st | ⟨3, _⟩ => ints | ⟨4, _⟩ => tr | ⟨5, _⟩ => a | ⟨6, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fMkWorld, fEEmit, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, eEmit, mkQuote]
        · rw [mkG_list]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          rw [instantiate_appCont s (pN p) (mkWorld st ints tr) (vWorld tr a st ints)
            (by simp [mv, instantiate_generator, mkGroundAssign])
            (by simp [fPN, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, pN])
            (by simp [fMkWorld, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, mkWorld])
            (by simp [fVWorld, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.includeTerm, Rigid.includeArgs, vWorld]), un_inc]; rfl
    | @readProg s p st ints tr next k hEff hLe =>
        have hMem : ruleReadProg st next ∈ controlProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg := by
          unfold controlProgram; simp only [hEff, ↓reduceIte, Program.mem_add]; exact .inr ⟨ULift.up (st, next), rfl⟩
        refine ⟨ruleReadProg st next, hMem, _, [], _, ?_, by simpa only [Multiset.coe_nil, add_zero] using hLe, rfl⟩
        simp only [ruleReadProg, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => s | ⟨1, _⟩ => p | ⟨2, _⟩ => ints | ⟨3, _⟩ => tr | ⟨4, _⟩ => k), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fAEv, fMkWorld, fStLit, fEReadProg, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aEv, mkWorld, stLit, eReadProg, mkQuote]
        · rw [mkG_list]; simp [fAEv, fPN, fMkWorld, fStLit, fMkQuote, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, Rigid.instantiate_include, unincludeTerm, unincludeArgs, un_inc, aEv, pN, mkWorld, stLit, mkQuote]

/-- Exact equivalence between `MultisetStep` of `controlProgram cfg` and `CtrlStep cfg`. -/
theorem multisetStep_iff_ctrlStep (cfg : RuleConfig) (M M' : Multiset GAtom) :
    MultisetStep (S := Sig) .atom (controlProgram cfg) M M' ↔ CtrlStep cfg M M' :=
  ⟨multisetStep_to_ctrlStep cfg M M', ctrlStep_to_multisetStep cfg M M'⟩

/-- **Main Bridge Theorem (Forward)**: every `CtrlStep` run lifts to a genuine
admitted `RuleSyntax.Transition` run over `Frames.contextual (controlSig ...)`. -/
theorem ctrlRun_to_ruleSyntax {cfg : RuleConfig}
    {w : RuleSyntax.State (Terms Sig) Nat} {M M' : Multiset GAtom}
    (hCarry : CarriesBag w M)
    (hRun : Relation.ReflTransGen (CtrlStep cfg) M M') :
    ∃ w', Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg)) w w' ∧
      CarriesBag w' M' := by
  refine bisim_runs_forward (wellFormed_controlProgram cfg) hCarry ?_
  exact Relation.ReflTransGen.mono (fun _ _ h => (multisetStep_iff_ctrlStep cfg _ _).mpr h) M M' hRun

/-- **Main Bridge Theorem (Backward)**: every genuine `RuleSyntax.Transition`
run projects to a `CtrlStep` run with the exact same multiset of carried atoms. -/
theorem ruleSyntax_to_ctrlRun {cfg : RuleConfig}
    {w w' : RuleSyntax.State (Terms Sig) Nat} {M : Multiset GAtom}
    (hCarry : CarriesBag w M)
    (hRun : Relation.ReflTransGen
      (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg)) w w') :
    ∃ M', Relation.ReflTransGen (CtrlStep cfg) M M' ∧ CarriesBag w' M' := by
  obtain ⟨M', hRun', hCarry'⟩ := bisim_runs_backward (wellFormed_controlProgram cfg) hCarry hRun
  exact ⟨M', Relation.ReflTransGen.mono (fun _ _ h => (multisetStep_iff_ctrlStep cfg _ _).mp h) M M' hRun', hCarry'⟩

/-- Terminal states of `RuleSyntax.Transition` and `CtrlStep` coincide identically. -/
theorem ruleSyntax_terminal_iff_ctrl {cfg : RuleConfig}
    {w : RuleSyntax.State (Terms Sig) Nat} {M : Multiset GAtom}
    (hCarry : CarriesBag w M) :
    (∀ w', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) w w') ↔
    (∀ M', ¬ CtrlStep cfg M M') := by
  rw [bisim_terminal_iff (wellFormed_controlProgram cfg) hCarry]
  exact ⟨fun h M' hs => h M' ((multisetStep_iff_ctrlStep cfg _ _).mpr hs),
         fun h M' hs => h M' ((multisetStep_iff_ctrlStep cfg _ _).mp hs)⟩

/-- Link to `Reflection.Quotation`: in constructor-law pattern matching, `*(@ p)`
cancels to `p` at every context position (`Quotation.drop_quote`), matching our
strict higher-order contextual activation `inst4` of a `mkQuote` continuation. -/
theorem quotation_activation_cancel (kind : Mettapedia.OSLF.MeTTaIL.Syntax.CollType)
    (unit : Option String) (p : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    (Quotation.laws kind unit).canonical (Quotation.dropped (Quotation.quoted p)) =
      (Quotation.laws kind unit).canonical p :=
  Quotation.drop_quote kind unit .hole p

/-! ## Part III: Path-Disjointness Invariant & Scope Freshness Without a Fresh Primitive

We prove that the structural path tree built from `pRoot`, `pC`, `pL`, `pR`, `pN`
endows every concurrent branch and every nested scope with pairwise disjoint
address cones whenever `cfg.disjointBody = true` (child body at `pL p`, outer
continuation at `pN p`, child scope name at `pC p`).  Consequently, every `all`
and `one` opening mints a provably fresh scope name strictly distinct from every
active or historically shut scope in the space—without requiring any `(fresh $s)`
primitive.

We also exhibit a concrete negative control showing that when `disjointBody = false`
(using `pN p` for both child body and outer continuation), sequential `one` scopes
can collide on an already-shut scope name. -/

mutual
/-- Structural depth of a ground term in `controlSig`. -/
def termDepth : {Γ : Ctx Sig} → {s : ControlSrt} → Term Sig Γ s → Nat
  | _, _, .var _ => 0
  | _, _, .op _ args => argsDepth args

/-- Structural depth sum of an argument list in `controlSig`. -/
def argsDepth : {as : List (List ControlSrt × ControlSrt)} → {Γ : Ctx Sig} → Args Sig as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons hd tl => termDepth hd + 1 + argsDepth tl
end

/-- Tree depth of a ground path address. -/
def pathDepth (p : GPath) : Nat := termDepth p

@[simp] theorem pathDepth_pRoot : pathDepth (pRoot (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) = 0 := rfl
@[simp] theorem pathDepth_pC (p : GPath) : pathDepth (pC p) = pathDepth p + 1 := rfl
@[simp] theorem pathDepth_pL (p : GPath) : pathDepth (pL p) = pathDepth p + 1 := rfl
@[simp] theorem pathDepth_pR (p : GPath) : pathDepth (pR p) = pathDepth p + 1 := rfl
@[simp] theorem pathDepth_pN (p : GPath) : pathDepth (pN p) = pathDepth p + 1 := rfl

theorem pC_inj {p q : GPath} (h : pC p = pC q) : p = q :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1
theorem pL_inj {p q : GPath} (h : pL p = pL q) : p = q :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1
theorem pR_inj {p q : GPath} (h : pR p = pR q) : p = q :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1
theorem pN_inj {p q : GPath} (h : pN p = pN q) : p = q :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

/-- `Extends p q` holds when path `p` lies in the subtree rooted at `q`
(i.e. `p` is obtained from `q` by zero or more `pC`/`pL`/`pR`/`pN` constructors). -/
inductive Extends : GPath → GPath → Prop where
  | refl (p : GPath) : Extends p p
  | c {p q : GPath} : Extends p q → Extends (pC p) q
  | l {p q : GPath} : Extends p q → Extends (pL p) q
  | r {p q : GPath} : Extends p q → Extends (pR p) q
  | n {p q : GPath} : Extends p q → Extends (pN p) q

theorem extends_depth_ge {p q : GPath} (h : Extends p q) : pathDepth q ≤ pathDepth p := by
  induction h with
  | refl => exact Nat.le_refl _
  | c _ ih => exact Nat.le_succ_of_le ih
  | l _ ih => exact Nat.le_succ_of_le ih
  | r _ ih => exact Nat.le_succ_of_le ih
  | n _ ih => exact Nat.le_succ_of_le ih

theorem extends_trans {p q r : GPath} (h1 : Extends p q) (h2 : Extends q r) : Extends p r := by
  induction h1 with
  | refl => exact h2
  | c _ ih => exact .c (ih h2)
  | l _ ih => exact .l (ih h2)
  | r _ ih => exact .r (ih h2)
  | n _ ih => exact .n (ih h2)

theorem extends_antisymm {p q : GPath} (h1 : Extends p q) (h2 : Extends q p) : p = q := by
  cases h1 with
  | refl => rfl
  | c h1' =>
      have := extends_depth_ge h1'; have := extends_depth_ge h2
      simp only [pathDepth_pC] at *; omega
  | l h1' =>
      have := extends_depth_ge h1'; have := extends_depth_ge h2
      simp only [pathDepth_pL] at *; omega
  | r h1' =>
      have := extends_depth_ge h1'; have := extends_depth_ge h2
      simp only [pathDepth_pR] at *; omega
  | n h1' =>
      have := extends_depth_ge h1'; have := extends_depth_ge h2
      simp only [pathDepth_pN] at *; omega

theorem extends_c_left {p q : GPath} (h : Extends (pC p) q) : pC p = q ∨ Extends p q := by
  suffices ∀ x, Extends x q → x = pC p → pC p = q ∨ Extends p q from this _ h rfl
  intro x hx hEq
  cases hx with
  | refl => exact .inl hEq.symm
  | c h' => exact .inr (pC_inj hEq ▸ h')
  | l _ => cases hEq
  | r _ => cases hEq
  | n _ => cases hEq

theorem extends_l_left {p q : GPath} (h : Extends (pL p) q) : pL p = q ∨ Extends p q := by
  suffices ∀ x, Extends x q → x = pL p → pL p = q ∨ Extends p q from this _ h rfl
  intro x hx hEq
  cases hx with
  | refl => exact .inl hEq.symm
  | l h' => exact .inr (pL_inj hEq ▸ h')
  | c _ => cases hEq
  | r _ => cases hEq
  | n _ => cases hEq

theorem extends_r_left {p q : GPath} (h : Extends (pR p) q) : pR p = q ∨ Extends p q := by
  suffices ∀ x, Extends x q → x = pR p → pR p = q ∨ Extends p q from this _ h rfl
  intro x hx hEq
  cases hx with
  | refl => exact .inl hEq.symm
  | r h' => exact .inr (pR_inj hEq ▸ h')
  | c _ => cases hEq
  | l _ => cases hEq
  | n _ => cases hEq

theorem extends_n_left {p q : GPath} (h : Extends (pN p) q) : pN p = q ∨ Extends p q := by
  suffices ∀ x, Extends x q → x = pN p → pN p = q ∨ Extends p q from this _ h rfl
  intro x hx hEq
  cases hx with
  | refl => exact .inl hEq.symm
  | n h' => exact .inr (pN_inj hEq ▸ h')
  | c _ => cases hEq
  | l _ => cases hEq
  | r _ => cases hEq

/-- In the structural path tree, any two ancestors of a common descendant are comparable. -/
theorem extends_total_ancestors {x p q : GPath}
    (hp : Extends x p) (hq : Extends x q) : Extends p q ∨ Extends q p := by
  induction hp with
  | refl => exact .inl hq
  | @c x' _ hp' ih =>
      rcases extends_c_left hq with rfl | hq'
      · exact .inr (.c hp')
      · exact ih hq'
  | @l x' _ hp' ih =>
      rcases extends_l_left hq with rfl | hq'
      · exact .inr (.l hp')
      · exact ih hq'
  | @r x' _ hp' ih =>
      rcases extends_r_left hq with rfl | hq'
      · exact .inr (.r hp')
      · exact ih hq'
  | @n x' _ hp' ih =>
      rcases extends_n_left hq with rfl | hq'
      · exact .inr (.n hp')
      · exact ih hq'

/-- Two path addresses are disjoint iff their address subtrees do not overlap
(neither extends the other). -/
def PathDisjoint (p q : GPath) : Prop := ¬ Extends p q ∧ ¬ Extends q p

theorem pathDisjoint_symm {p q : GPath} (h : PathDisjoint p q) : PathDisjoint q p :=
  ⟨h.2, h.1⟩

theorem pathDisjoint_irrefl (p : GPath) : ¬ PathDisjoint p p :=
  fun h => h.1 (.refl p)

theorem PathDisjoint.ne {p q : GPath} (h : PathDisjoint p q) : p ≠ q :=
  fun heq => h.1 (heq ▸ .refl p)

/-- Disjointness is downward-closed under arbitrary path extensions. -/
theorem PathDisjoint.mono {p p' q q' : GPath}
    (h : PathDisjoint p q) (hp : Extends p' p) (hq : Extends q' q) : PathDisjoint p' q' := by
  constructor
  · intro h1
    rcases extends_total_ancestors (extends_trans h1 hq) hp with hqp | hpq
    · exact h.2 hqp
    · exact h.1 hpq
  · intro h2
    rcases extends_total_ancestors (extends_trans h2 hp) hq with hpq | hqp
    · exact h.1 hpq
    · exact h.2 hqp

theorem pathDisjoint_iff_no_common_ext (p q : GPath) :
    PathDisjoint p q ↔ ∀ x, ¬ (Extends x p ∧ Extends x q) := by
  constructor
  · rintro h x ⟨hxp, hxq⟩
    rcases extends_total_ancestors hxp hxq with hpq | hqp
    · exact h.1 hpq
    · exact h.2 hqp
  · intro h
    exact ⟨fun hpq => h p ⟨.refl p, hpq⟩, fun hqp => h q ⟨hqp, .refl q⟩⟩

theorem pathDisjoint_c_l (p : GPath) : PathDisjoint (pC p) (pL p) := by
  constructor
  · intro h; rcases extends_c_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pL] at this; omega
  · intro h; rcases extends_l_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pC] at this; omega

theorem pathDisjoint_c_n (p : GPath) : PathDisjoint (pC p) (pN p) := by
  constructor
  · intro h; rcases extends_c_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pN] at this; omega
  · intro h; rcases extends_n_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pC] at this; omega

theorem pathDisjoint_l_r (p : GPath) : PathDisjoint (pL p) (pR p) := by
  constructor
  · intro h; rcases extends_l_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pR] at this; omega
  · intro h; rcases extends_r_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pL] at this; omega

theorem pathDisjoint_l_n (p : GPath) : PathDisjoint (pL p) (pN p) := by
  constructor
  · intro h; rcases extends_l_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pN] at this; omega
  · intro h; rcases extends_n_left h with h1 | h2
    · cases h1
    · have := extends_depth_ge h2; simp only [pathDepth_pL] at this; omega

/-- Continuation bodies reachable from `doneBody`, `gotBody`, and `letBody`. -/
inductive GoodCont : CBody → Prop where
  | done : GoodCont doneBody
  | got  : GoodCont gotBody
  | letC (b : LBody) {k : CBody} : GoodCont k → GoodCont (letBody b k)

/-- Exclusive address cones owned by a single ground atom. -/
def atomCones : GAtom → List GPath
  | .var i => nomatch i
  | .op .aEv (.cons _ (.cons p (.cons _ (.cons _ (.cons _ .nil))))) => [p]
  | .op .aThen (.cons _ (.cons _ (.cons p (.cons _ (.cons _ .nil))))) => [pN p]
  | .op .aFirst (.cons _ (.cons _ (.cons p (.cons _ .nil)))) => [pN p]
  | .op .aGot _ => []
  | .op .aOpen _ => []
  | .op .aAcc _ => []
  | .op .aShut _ => []
  | .op .aDef _ => []
  | .op .aDone _ => []
  | .op .aCell _ => []
  | .op .aSeq _ => []
  | .op .aSeqDone _ => []

/-- Scope names referenced by a single ground atom. -/
def atomScopes : GAtom → List GPath
  | .var i => nomatch i
  | .op .aEv (.cons s (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) => [s]
  | .op .aGot (.cons s (.cons _ (.cons _ .nil))) => [s]
  | .op .aOpen (.cons s (.cons _ .nil)) => [s]
  | .op .aAcc (.cons s (.cons _ .nil)) => [s]
  | .op .aThen (.cons s (.cons t (.cons _ (.cons _ (.cons _ .nil))))) => [s, t]
  | .op .aFirst (.cons s (.cons t (.cons _ (.cons _ .nil)))) => [s, t]
  | .op .aShut (.cons s .nil) => [s]
  | .op .aDef _ => []
  | .op .aDone _ => []
  | .op .aCell _ => []
  | .op .aSeq _ => []
  | .op .aSeqDone _ => []

/-- Every continuation carried inside an atom is built from `doneBody`/`gotBody`/`letBody`. -/
def AtomGoodCont (a : GAtom) : Prop :=
  ∀ k, ((∃ s p w e, a = aEv s p w e (mkQuote k)) ∨
        (∃ s t p w, a = aThen s t p w (mkQuote k)) ∨
        (∃ s t p, a = aFirst s t p (mkQuote k))) → GoodCont k

theorem aEv_inj {s1 s2 p1 p2 : GPath} {w1 w2 : GWorld} {e1 e2 : GExpr} {k1 k2 : GroundTerm State Answer Intent Fn .cont}
    (h : aEv s1 p1 w1 e1 k1 = aEv s2 p2 w2 e2 k2) :
    s1 = s2 ∧ p1 = p2 ∧ w1 = w2 ∧ e1 = e2 ∧ k1 = k2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  have h3 := Args.cons.inj h2.2
  have h4 := Args.cons.inj h3.2
  have h5 := Args.cons.inj h4.2
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1⟩

theorem aThen_inj {s1 s2 t1 t2 p1 p2 : GPath} {w1 w2 : GWorld} {k1 k2 : GroundTerm State Answer Intent Fn .cont}
    (h : aThen s1 t1 p1 w1 k1 = aThen s2 t2 p2 w2 k2) :
    s1 = s2 ∧ t1 = t2 ∧ p1 = p2 ∧ w1 = w2 ∧ k1 = k2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  have h3 := Args.cons.inj h2.2
  have h4 := Args.cons.inj h3.2
  have h5 := Args.cons.inj h4.2
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1⟩

theorem aFirst_inj {s1 s2 t1 t2 p1 p2 : GPath} {k1 k2 : GroundTerm State Answer Intent Fn .cont}
    (h : aFirst s1 t1 p1 k1 = aFirst s2 t2 p2 k2) :
    s1 = s2 ∧ t1 = t2 ∧ p1 = p2 ∧ k1 = k2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  have h3 := Args.cons.inj h2.2
  have h4 := Args.cons.inj h3.2
  exact ⟨h1.1, h2.1, h3.1, h4.1⟩

theorem mkQuote_inj {k1 k2 : CBody} (h : mkQuote k1 = mkQuote k2) : k1 = k2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem mkLam_inj {b1 b2 : LBody} (h : mkLam b1 = mkLam b2) : b1 = b2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem atomGoodCont_aEv {s p : GPath} {w : GWorld} {e : GExpr} {k : CBody}
    (h : GoodCont k) : AtomGoodCont (aEv s p w e (mkQuote k)) := by
  intro k' hk'
  rcases hk' with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩
  · exact (mkQuote_inj (aEv_inj hEq).2.2.2.2) ▸ h
  · cases hEq
  · cases hEq

theorem atomGoodCont_aThen {s t p : GPath} {w : GWorld} {k : CBody}
    (h : GoodCont k) : AtomGoodCont (aThen s t p w (mkQuote k)) := by
  intro k' hk'
  rcases hk' with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩
  · cases hEq
  · exact (mkQuote_inj (aThen_inj hEq).2.2.2.2) ▸ h
  · cases hEq

theorem atomGoodCont_aFirst {s t p : GPath} {k : CBody}
    (h : GoodCont k) : AtomGoodCont (aFirst s t p (mkQuote k)) := by
  intro k' hk'
  rcases hk' with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩
  · cases hEq
  · cases hEq
  · exact (mkQuote_inj (aFirst_inj hEq).2.2.2) ▸ h

theorem atomGoodCont_nonCont {a : GAtom}
    (h1 : ∀ s p w e k, a ≠ aEv s p w e (mkQuote k))
    (h2 : ∀ s t p w k, a ≠ aThen s t p w (mkQuote k))
    (h3 : ∀ s t p k, a ≠ aFirst s t p (mkQuote k)) : AtomGoodCont a := by
  intro k hk
  rcases hk with ⟨s, p, w, e, rfl⟩ | ⟨s, t, p, w, rfl⟩ | ⟨s, t, p, rfl⟩
  · exact absurd rfl (h1 s p w e k)
  · exact absurd rfl (h2 s t p w k)
  · exact absurd rfl (h3 s t p k)

/-- All owned address cones in a space bag. -/
def conesOf (M : Multiset GAtom) : Multiset GPath :=
  M.bind fun a => Multiset.ofList (atomCones a)

@[simp] theorem conesOf_add (M₁ M₂ : Multiset GAtom) : conesOf (M₁ + M₂) = conesOf M₁ + conesOf M₂ :=
  Multiset.add_bind _ _ _

@[simp] theorem conesOf_zero : conesOf (0 : Multiset GAtom) = 0 := rfl

@[simp] theorem conesOf_cons (a : GAtom) (M : Multiset GAtom) :
    conesOf (a ::ₘ M) = Multiset.ofList (atomCones a) + conesOf M :=
  Multiset.cons_bind _ _ _

@[simp] theorem conesOf_singleton (a : GAtom) :
    conesOf (Multiset.ofList [a]) = Multiset.ofList (atomCones a) := by
  change conesOf (a ::ₘ 0) = _
  rw [conesOf_cons, conesOf_zero, add_zero]

/-- Every two distinct cone occurrences in `C` are `PathDisjoint`. -/
def PairwiseDisjointBag (C : Multiset GPath) : Prop :=
  ∀ p q, Multiset.ofList [p, q] ≤ C → PathDisjoint p q

private theorem add_ofList_singleton {α : Type} (C : Multiset α) (p : α) :
    C + Multiset.ofList [p] = p ::ₘ C := by
  rw [add_comm]; rfl

private theorem two_le_add_singleton {C : Multiset GPath} {p x y : GPath}
    (h : Multiset.ofList [x, y] ≤ C + Multiset.ofList [p]) :
    Multiset.ofList [x, y] ≤ C ∨ (x = p ∧ y ∈ C) ∨ (y = p ∧ x ∈ C) := by
  classical
  have h' : x ::ₘ y ::ₘ 0 ≤ p ::ₘ C := by
    rw [← add_ofList_singleton C p]; exact h
  by_cases hxp : x = p
  · subst hxp
    right; left; refine ⟨rfl, ?_⟩
    have hy : y ::ₘ 0 ≤ C := (Multiset.cons_le_cons_iff x).mp h'
    exact Multiset.singleton_le.mp hy
  · have hxC : x ∈ C := by
      have : x ∈ p ::ₘ C := Multiset.mem_of_le h' (by simp)
      rcases Multiset.mem_cons.mp this with rfl | hmem
      · exact absurd rfl hxp
      · exact hmem
    by_cases hyp : y = p
    · exact .inr (.inr ⟨hyp, hxC⟩)
    · left
      have hcount : ∀ z, Multiset.count z (x ::ₘ y ::ₘ 0) ≤ Multiset.count z C := by
        intro z
        have hc := Multiset.le_iff_count.mp h' z
        by_cases hzp : z = p
        · subst hzp
          have : Multiset.count z (x ::ₘ y ::ₘ 0) = 0 := by
            simp [Ne.symm hxp, Ne.symm hyp]
          omega
        · simpa [Multiset.count_cons, hzp] using hc
      exact Multiset.le_iff_count.mpr hcount

theorem pairwiseDisjoint_of_le {C₁ C₂ : Multiset GPath}
    (h : PairwiseDisjointBag C₂) (hle : C₁ ≤ C₂) : PairwiseDisjointBag C₁ :=
  fun p q hpq => h p q (le_trans hpq hle)

theorem pairwiseDisjoint_replace1 {R : Multiset GPath} {p p' : GPath}
    (hR : PairwiseDisjointBag (R + Multiset.ofList [p]))
    (hExt : Extends p' p) : PairwiseDisjointBag (R + Multiset.ofList [p']) := by
  intro x y hxy
  rcases two_le_add_singleton hxy with hIn | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
  · exact hR x y (le_trans hIn (Multiset.le_add_right R _))
  · have hpq : PathDisjoint p y := by
      apply hR p y
      rw [add_ofList_singleton]
      exact Multiset.cons_le_cons p (Multiset.singleton_le.mpr hy)
    exact hpq.mono hExt (.refl y)
  · have hqp : PathDisjoint x p := by
      apply hR x p
      rw [add_ofList_singleton]
      change x ::ₘ p ::ₘ 0 ≤ p ::ₘ R
      rw [Multiset.cons_swap]
      exact Multiset.cons_le_cons p (Multiset.singleton_le.mpr hx)
    exact hqp.mono (.refl x) hExt

theorem pairwiseDisjoint_replace2 {R : Multiset GPath} {p p₁ p₂ : GPath}
    (hR : PairwiseDisjointBag (R + Multiset.ofList [p]))
    (hDisj : PathDisjoint p₁ p₂) (h1 : Extends p₁ p) (h2 : Extends p₂ p) :
    PairwiseDisjointBag (R + Multiset.ofList [p₁, p₂]) := by
  have hEq : R + Multiset.ofList [p₁, p₂] = (R + Multiset.ofList [p₁]) + Multiset.ofList [p₂] := by
    rw [add_assoc]; congr 1
  rw [hEq]
  intro x y hxy
  rcases two_le_add_singleton hxy with hIn | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
  · exact pairwiseDisjoint_replace1 hR h1 x y hIn
  · rcases Multiset.mem_add.mp hy with hyR | hy1
    · have hpq : PathDisjoint p y := by
        apply hR p y
        rw [add_ofList_singleton]
        exact Multiset.cons_le_cons p (Multiset.singleton_le.mpr hyR)
      exact hpq.mono h2 (.refl y)
    · have hyEq : y = p₁ := by simpa using hy1
      subst hyEq
      exact pathDisjoint_symm hDisj
  · rcases Multiset.mem_add.mp hx with hxR | hx1
    · have hqp : PathDisjoint x p := by
        apply hR x p
        rw [add_ofList_singleton]
        change x ::ₘ p ::ₘ 0 ≤ p ::ₘ R
        rw [Multiset.cons_swap]
        exact Multiset.cons_le_cons p (Multiset.singleton_le.mpr hxR)
      exact hqp.mono (.refl x) h2
    · have hxEq : x = p₁ := by simpa using hx1
      subst hxEq
      exact hDisj

/-- Global path-disjointness invariant across a space `M` and its monotonic set `U`
of historically opened scopes:
1. All active address cones (`ev` paths and reserved `then`/`first` continuation paths) are pairwise disjoint;
2. No historically opened scope lies inside any currently owned address cone;
3. Every scope referenced by any atom in `M` belongs to `U`;
4. Every continuation atom carries a well-formed continuation body. -/
structure PathDisjointInv (U : Set GPath) (M : Multiset GAtom) : Prop where
  disjCones : PairwiseDisjointBag (conesOf M)
  freshCones : ∀ q ∈ conesOf M, ∀ u ∈ U, ¬ Extends u q
  scopesIn : ∀ a ∈ M, ∀ s ∈ atomScopes a, s ∈ U
  goodConts : ∀ a ∈ M, AtomGoodCont a

/-- Any top-level evaluation seeded at `pRoot` with branch path `pN pRoot` satisfies `PathDisjointInv`. -/
theorem pathDisjointInv_init (w : GWorld) (e : GExpr) :
    PathDisjointInv ({pRoot} : Set GPath)
      (Multiset.ofList [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w e (mkQuote doneBody)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hCones : conesOf (Multiset.ofList [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w e (mkQuote doneBody)]) =
        Multiset.ofList [pN pRoot] := by
      simp [conesOf, atomCones, aOpen, aEv]
    rw [hCones] at hxy
    have hcard := Multiset.card_le_card hxy
    simp at hcard
  · intro q hq u hu hExt
    have hq' : q = pN pRoot := by simpa [conesOf, atomCones, aOpen, aEv] using hq
    have hu' : u = pRoot := by simpa using hu
    subst hq'; subst hu'
    have := extends_depth_ge hExt
    simp only [pathDepth_pRoot, pathDepth_pN] at this
    omega
  · intro a ha s hs
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simpa [atomScopes, aOpen, aEv] using hs
  · intro a ha
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
    · exact atomGoodCont_aEv .done

private theorem inst4_preserve_cones_scopes {U : Set GPath} {k : CBody} {s p : GPath} {w : GWorld} {v : GVal}
    (hk : GoodCont k) (hs : s ∈ U) :
    (atomCones (inst4 k s p w v) = [] ∨ atomCones (inst4 k s p w v) = [p]) ∧
    (∀ u ∈ atomScopes (inst4 k s p w v), u ∈ U) ∧
    AtomGoodCont (inst4 k s p w v) := by
  cases hk with
  | done =>
      refine ⟨.inl (by simp [atomCones, aDone]), ?_, ?_⟩
      · intro u hu; simp [atomScopes, aDone] at hu
      · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
  | got =>
      refine ⟨.inl (by simp [atomCones, aGot]), ?_, ?_⟩
      · intro u hu; simp [atomScopes, aGot] at hu; exact hu ▸ hs
      · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
  | letC b hk' =>
      rw [inst4_letBody]
      refine ⟨.inr (by simp [atomCones, aEv]), ?_, atomGoodCont_aEv hk'⟩
      intro u hu; simp [atomScopes, aEv] at hu; exact hu ▸ hs

open scoped Classical in
private theorem step_preserve_single_cone {U : Set GPath} {M T P : Multiset GAtom} {p p' : GPath}
    (hInv : PathDisjointInv U M) (hLe : T ≤ M)
    (hCT : conesOf T = Multiset.ofList [p])
    (hCP : conesOf P = 0 ∨ conesOf P = Multiset.ofList [p'])
    (hExt : Extends p' p)
    (hScopes : ∀ a ∈ P, ∀ u ∈ atomScopes a, u ∈ U)
    (hConts : ∀ a ∈ P, AtomGoodCont a) :
    PathDisjointInv U (M - T + P) := by
  classical
  have hM : M = (M - T) + T := (tsub_add_cancel_of_le hLe).symm
  have hConesM : conesOf M = conesOf (M - T) + Multiset.ofList [p] := by
    conv_lhs => rw [hM]; rw [conesOf_add, hCT]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conesOf_add]
    rcases hCP with h0 | h1
    · rw [h0, add_zero]
      exact pairwiseDisjoint_of_le hInv.disjCones (by rw [hConesM]; exact Multiset.le_add_right _ _)
    · rw [h1]
      exact pairwiseDisjoint_replace1 (hConesM ▸ hInv.disjCones) hExt
  · intro q hq u hu hExtU
    rw [conesOf_add] at hq
    rcases Multiset.mem_add.mp hq with hqR | hqP
    · exact hInv.freshCones q (by rw [hConesM]; exact Multiset.mem_add.mpr (.inl hqR)) u hu hExtU
    · rcases hCP with h0 | h1
      · rw [h0] at hqP; exact absurd hqP (by simp)
      · rw [h1] at hqP
        have hqp' : q = p' := by simpa using hqP
        subst hqp'
        exact hInv.freshCones p (by rw [hConesM]; exact Multiset.mem_add.mpr (.inr (by simp)))
          u hu (extends_trans hExtU hExt)
  · intro a ha u hu
    rcases Multiset.mem_add.mp ha with haR | haP
    · exact hInv.scopesIn a (Multiset.mem_of_le (Multiset.sub_le_self M T) haR) u hu
    · exact hScopes a haP u hu
  · intro a ha
    rcases Multiset.mem_add.mp ha with haR | haP
    · exact hInv.goodConts a (Multiset.mem_of_le (Multiset.sub_le_self M T) haR)
    · exact hConts a haP

open scoped Classical in
private theorem step_preserve_zero_cones {U : Set GPath} {M T P : Multiset GAtom}
    (hInv : PathDisjointInv U M) (hLe : T ≤ M)
    (hCP : conesOf P = 0)
    (hScopes : ∀ a ∈ P, ∀ u ∈ atomScopes a, u ∈ U)
    (hConts : ∀ a ∈ P, AtomGoodCont a) :
    PathDisjointInv U (M - T + P) := by
  classical
  have hSub : conesOf (M - T + P) ≤ conesOf M := by
    rw [conesOf_add, hCP, add_zero]
    conv_rhs => rw [← tsub_add_cancel_of_le hLe, conesOf_add]
    exact Multiset.le_add_right _ _
  refine ⟨pairwiseDisjoint_of_le hInv.disjCones hSub, ?_, ?_, ?_⟩
  · intro q hq u hu; exact hInv.freshCones q (Multiset.mem_of_le hSub hq) u hu
  · intro a ha u hu
    rcases Multiset.mem_add.mp ha with haR | haP
    · exact hInv.scopesIn a (Multiset.mem_of_le (Multiset.sub_le_self M T) haR) u hu
    · exact hScopes a haP u hu
  · intro a ha
    rcases Multiset.mem_add.mp ha with haR | haP
    · exact hInv.goodConts a (Multiset.mem_of_le (Multiset.sub_le_self M T) haR)
    · exact hConts a haP

open scoped Classical in
private theorem step_preserve_open_scope {U : Set GPath} {M T P : Multiset GAtom} {p : GPath}
    (hInv : PathDisjointInv U M) (hLe : T ≤ M)
    (hCT : conesOf T = Multiset.ofList [p])
    (hCP : conesOf P = Multiset.ofList [pN p, pL p])
    (hScopes : ∀ a ∈ P, ∀ u ∈ atomScopes a, u ∈ insert (pC p) U)
    (hConts : ∀ a ∈ P, AtomGoodCont a) :
    PathDisjointInv (insert (pC p) U) (M - T + P) := by
  classical
  have hM : M = (M - T) + T := (tsub_add_cancel_of_le hLe).symm
  have hConesM : conesOf M = conesOf (M - T) + Multiset.ofList [p] := by
    conv_lhs => rw [hM]; rw [conesOf_add, hCT]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conesOf_add, hCP]
    exact pairwiseDisjoint_replace2 (hConesM ▸ hInv.disjCones)
      (pathDisjoint_symm (pathDisjoint_l_n p)) (.n (.refl p)) (.l (.refl p))
  · intro q hq u hu hExtU
    rw [conesOf_add, hCP] at hq
    rcases Set.mem_insert_iff.mp hu with rfl | huOld
    · rcases Multiset.mem_add.mp hq with hqR | hqP
      · have hpq : PathDisjoint p q := by
          apply (hConesM ▸ hInv.disjCones) p q
          rw [add_ofList_singleton]
          exact Multiset.cons_le_cons p (Multiset.singleton_le.mpr hqR)
        rcases extends_total_ancestors (Extends.c (.refl p)) hExtU with h1 | h2
        · exact hpq.1 h1
        · exact hpq.2 h2
      · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hqP
        rcases hqP with rfl | rfl
        · exact (pathDisjoint_c_n p).1 hExtU
        · exact (pathDisjoint_c_l p).1 hExtU
    · rcases Multiset.mem_add.mp hq with hqR | hqP
      · exact hInv.freshCones q (by rw [hConesM]; exact Multiset.mem_add.mpr (.inl hqR)) u huOld hExtU
      · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hqP
        rcases hqP with rfl | rfl
        · exact hInv.freshCones p (by rw [hConesM]; exact Multiset.mem_add.mpr (.inr (by simp)))
            u huOld (extends_trans hExtU (.n (.refl p)))
        · exact hInv.freshCones p (by rw [hConesM]; exact Multiset.mem_add.mpr (.inr (by simp)))
            u huOld (extends_trans hExtU (.l (.refl p)))
  · intro a ha u hu
    rcases Multiset.mem_add.mp ha with haR | haP
    · exact Set.mem_insert_of_mem _ (hInv.scopesIn a (Multiset.mem_of_le (Multiset.sub_le_self M T) haR) u hu)
    · exact hScopes a haP u hu
  · intro a ha
    rcases Multiset.mem_add.mp ha with haR | haP
    · exact hInv.goodConts a (Multiset.mem_of_le (Multiset.sub_le_self M T) haR)
    · exact hConts a haP

/-- **Path-Disjointness Preservation Theorem**: when `cfg.disjointBody = true`,
every step of `CtrlStep cfg` (covering all 19 rules) preserves `PathDisjointInv`
with a monotonically growing set `U ⊆ U'` of opened scopes. -/
theorem pathDisjointInv_step {cfg : RuleConfig} (hDisj : cfg.disjointBody = true)
    {U : Set GPath} {M M' : Multiset GAtom}
    (hInv : PathDisjointInv U M) (hStep : CtrlStep cfg M M') :
    ∃ U', U ⊆ U' ∧ PathDisjointInv U' M' := by
  classical
  cases hStep with
  | @value s p w v k hLe =>
      have hMem : aEv s p w (eVal v) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, w, eVal v, rfl⟩)
      obtain ⟨hC, hS, hG⟩ := inst4_preserve_cones_scopes (p := pN p) (w := w) (v := v) hk hs
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by rw [conesOf_singleton]; rfl)
        (hC.imp (fun h0 => by rw [conesOf_singleton, h0]; rfl)
          (fun h1 => by rw [conesOf_singleton, h1]))
        (.n (.refl p))
        (by intro a ha u hu; simp at ha; subst ha; exact hS u hu)
        (by intro a ha; simp at ha; subst ha; exact hG)⟩
  | @letStep s p w e b k hLe =>
      have hMem : aEv s p w (eLet e (mkLam b)) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, w, eLet e (mkLam b), rfl⟩)
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by simp [conesOf, atomCones, aEv])
        (.inr (by simp [conesOf, atomCones, aEv]))
        (.n (.refl p))
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aEv] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha; exact atomGoodCont_aEv (.letC b hk))⟩
  | @call s p w f a b k hLe =>
      have hLeT : Multiset.ofList [aEv s p w (eCall f a) (mkQuote k)] ≤ M :=
        le_trans (Multiset.le_add_right _ _) hLe
      have hMem : aEv s p w (eCall f a) (mkQuote k) ∈ M := Multiset.mem_of_le hLeT (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, w, eCall f a, rfl⟩)
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLeT
        (by simp [conesOf, atomCones, aEv])
        (.inr (by simp [conesOf, atomCones, aEv]))
        (.n (.refl p))
        (by intro a' ha' u hu; simp at ha'; subst ha'; simp [atomScopes, aEv] at hu; exact hu ▸ hs)
        (by intro a' ha'; simp at ha'; subst ha'; exact atomGoodCont_aEv hk)⟩
  | @both s p st ints tr a b k n hLe =>
      have hMem : aEv s p (mkWorld st ints tr) (eBoth a b) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, mkWorld st ints tr, eBoth a b, rfl⟩)
      let T := Multiset.ofList [aEv s p (mkWorld st ints tr) (eBoth a b) (mkQuote k), aOpen s n]
      let P := Multiset.ofList [aOpen s (nSucc n),
        aEv s (pL p) (mkWorld st ints (trL tr)) a (mkQuote k),
        aEv s (pR p) (mkWorld st ints (trR tr)) b (mkQuote k)]
      have hM : M = (M - T) + T := (tsub_add_cancel_of_le hLe).symm
      have hConesM : conesOf M = conesOf (M - T) + Multiset.ofList [p] := by
        rw [hM, conesOf_add]; congr 1; simp [T, conesOf, atomCones, aEv, aOpen]
      have hCP : conesOf P = Multiset.ofList [pL p, pR p] := by
        simp [P, conesOf, atomCones, aOpen, aEv]
      refine ⟨U, Set.Subset.rfl, ⟨?_, ?_, ?_, ?_⟩⟩
      · change PairwiseDisjointBag (conesOf (M - T + P))
        rw [conesOf_add, hCP]
        exact pairwiseDisjoint_replace2 (hConesM ▸ hInv.disjCones)
          (pathDisjoint_l_r p) (.l (.refl p)) (.r (.refl p))
      · intro q hq u hu hExtU
        change q ∈ conesOf (M - T + P) at hq
        rw [conesOf_add, hCP] at hq
        rcases Multiset.mem_add.mp hq with hqR | hqP
        · exact hInv.freshCones q (by rw [hConesM]; exact Multiset.mem_add.mpr (.inl hqR)) u hu hExtU
        · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hqP
          rcases hqP with rfl | rfl
          · exact hInv.freshCones p (by rw [hConesM]; exact Multiset.mem_add.mpr (.inr (by simp)))
              u hu (extends_trans hExtU (.l (.refl p)))
          · exact hInv.freshCones p (by rw [hConesM]; exact Multiset.mem_add.mpr (.inr (by simp)))
              u hu (extends_trans hExtU (.r (.refl p)))
      · intro x hx u hu
        change x ∈ M - T + P at hx
        rcases Multiset.mem_add.mp hx with hxR | hxP
        · exact hInv.scopesIn x (Multiset.mem_of_le (Multiset.sub_le_self M T) hxR) u hu
        · simp only [P, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hxP
          rcases hxP with rfl | rfl | rfl <;>
            (simp [atomScopes, aOpen, aEv] at hu; exact hu ▸ hs)
      · intro x hx
        change x ∈ M - T + P at hx
        rcases Multiset.mem_add.mp hx with hxR | hxP
        · exact hInv.goodConts x (Multiset.mem_of_le (Multiset.sub_le_self M T) hxR)
        · simp only [P, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hxP
          rcases hxP with rfl | rfl | rfl
          · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
          · exact atomGoodCont_aEv hk
          · exact atomGoodCont_aEv hk
  | @empty s p w k n hLe =>
      have hMem : aOpen s (nSucc n) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aOpen])
      refine ⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLe
        (by simp [conesOf, atomCones, aOpen])
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aOpen] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha
            exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h))⟩
  | @all s p w e k hLe =>
      have hMem : aEv s p w (eAll e) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, w, eAll e, rfl⟩)
      refine ⟨insert (pC p) U, Set.subset_insert _ _, step_preserve_open_scope hInv hLe
        (by simp [conesOf, atomCones, aEv])
        (by simp [bodyPath, hDisj, conesOf, atomCones, aOpen, aAcc, aThen, aEv])
        (by intro a ha u hu
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · simp [atomScopes, aOpen] at hu; exact hu ▸ Set.mem_insert _ _
            · simp [atomScopes, aAcc] at hu; exact hu ▸ Set.mem_insert _ _
            · simp [atomScopes, aThen] at hu
              rcases hu with rfl | rfl
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ hs
            · simp [atomScopes, aEv] at hu; exact hu ▸ Set.mem_insert _ _)
        (by intro a ha
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
            · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
            · exact atomGoodCont_aThen hk
            · exact atomGoodCont_aEv .got)⟩
  | @keep s t p w w' v l k n hLe =>
      have hLeT : Multiset.ofList [aGot s w' v, aOpen s (nSucc n), aAcc s l] ≤ M :=
        le_trans (Multiset.le_add_right _ _) hLe
      have hMem : aOpen s (nSucc n) ∈ M := Multiset.mem_of_le hLeT (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aOpen])
      refine ⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLeT
        (by simp [conesOf, atomCones, aOpen, aAcc])
        (by intro a ha u hu
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> (simp [atomScopes, aOpen, aAcc] at hu; exact hu ▸ hs))
        (by intro a ha
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;>
              exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h))⟩
  | @close s t p w l k hLe =>
      have hMem : aThen s t p w (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have ht : t ∈ U := hInv.scopesIn _ hMem t (by simp [atomScopes, aThen])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inr (.inl ⟨s, t, p, w, rfl⟩))
      obtain ⟨hC, hS, hG⟩ := inst4_preserve_cones_scopes (p := pN p) (w := w) (v := l) hk ht
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by change conesOf (_ ::ₘ _ ::ₘ _ ::ₘ 0) = _; rw [conesOf_cons, conesOf_cons, conesOf_cons, conesOf_zero]; rfl)
        (hC.imp (fun h0 => by rw [conesOf_singleton, h0]; rfl)
          (fun h1 => by rw [conesOf_singleton, h1]))
        (.refl (pN p))
        (by intro a ha u hu; simp at ha; subst ha; exact hS u hu)
        (by intro a ha; simp at ha; subst ha; exact hG)⟩
  | @one s p w e k hLe =>
      have hMem : aEv s p w (eOne e) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, w, eOne e, rfl⟩)
      refine ⟨insert (pC p) U, Set.subset_insert _ _, step_preserve_open_scope hInv hLe
        (by simp [conesOf, atomCones, aEv])
        (by simp [bodyPath, hDisj, conesOf, atomCones, aOpen, aFirst, aEv])
        (by intro a ha u hu
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · simp [atomScopes, aOpen] at hu; exact hu ▸ Set.mem_insert _ _
            · simp [atomScopes, aFirst] at hu
              rcases hu with rfl | rfl
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ hs
            · simp [atomScopes, aEv] at hu; exact hu ▸ Set.mem_insert _ _)
        (by intro a ha
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
            · exact atomGoodCont_aFirst hk
            · exact atomGoodCont_aEv .got)⟩
  | @win s t p w' v k hLe =>
      have hMem : aFirst s t p (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aFirst])
      have ht : t ∈ U := hInv.scopesIn _ hMem t (by simp [atomScopes, aFirst])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inr (.inr ⟨s, t, p, rfl⟩))
      obtain ⟨hC, hS, hG⟩ := inst4_preserve_cones_scopes (p := pN p) (w := w') (v := v) hk ht
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by change conesOf (_ ::ₘ _ ::ₘ 0) = _; rw [conesOf_cons, conesOf_cons, conesOf_zero]; rfl)
        (hC.imp
          (fun h0 => by change conesOf (_ ::ₘ _ ::ₘ 0) = 0; rw [conesOf_cons, conesOf_cons, conesOf_zero, h0]; rfl)
          (fun h1 => by change conesOf (_ ::ₘ _ ::ₘ 0) = _; rw [conesOf_cons, conesOf_cons, conesOf_zero, h1]; rfl))
        (.refl (pN p))
        (by intro a ha u hu
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · simp [atomScopes, aShut] at hu; exact hu ▸ hs
            · exact hS u hu)
        (by intro a ha
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
            · exact hG)⟩
  | @nothing s t p k n hLe =>
      have hMem : aOpen t (nSucc n) ∈ M := Multiset.mem_of_le hLe (by simp)
      have ht : t ∈ U := hInv.scopesIn _ hMem t (by simp [atomScopes, aOpen])
      refine ⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLe
        (by simp [conesOf, atomCones, aOpen])
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aOpen] at hu; exact hu ▸ ht)
        (by intro a ha; simp at ha; subst ha
            exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h))⟩
  | @drop s p w e k hLe =>
      have hLeT : Multiset.ofList [aEv s p w e (mkQuote k)] ≤ M :=
        le_trans (Multiset.le_add_right _ _) hLe
      simpa using (⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLeT (P := 0) rfl
        (by intro _ h; exact absurd h (by simp)) (by intro _ h; exact absurd h (by simp))⟩ :
          ∃ U', U ⊆ U' ∧ PathDisjointInv U' (M - Multiset.ofList [aEv s p w e (mkQuote k)] + 0))
  | @late s w v hLe =>
      have hLeT : Multiset.ofList [aGot s w v] ≤ M :=
        le_trans (Multiset.le_add_right _ _) hLe
      simpa using (⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLeT (P := 0) rfl
        (by intro _ h; exact absurd h (by simp)) (by intro _ h; exact absurd h (by simp))⟩ :
          ∃ U', U ⊆ U' ∧ PathDisjointInv U' (M - Multiset.ofList [aGot s w v] + 0))
  | @shutThen s t p w k _ hLe =>
      have hLeT : Multiset.ofList [aThen s t p w (mkQuote k)] ≤ M :=
        le_trans (Multiset.le_add_right _ _) hLe
      have hMem : aThen s t p w (mkQuote k) ∈ M := Multiset.mem_of_le hLeT (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aThen])
      refine ⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLeT
        (by simp [conesOf, atomCones, aShut])
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aShut] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha
            exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h))⟩
  | @shutFirst s t p k _ hLe =>
      have hLeT : Multiset.ofList [aFirst s t p (mkQuote k)] ≤ M :=
        le_trans (Multiset.le_add_right _ _) hLe
      have hMem : aFirst s t p (mkQuote k) ∈ M := Multiset.mem_of_le hLeT (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aFirst])
      refine ⟨U, Set.Subset.rfl, step_preserve_zero_cones hInv hLeT
        (by simp [conesOf, atomCones, aShut])
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aShut] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha
            exact atomGoodCont_nonCont (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h))⟩
  | @write s p st st' ints tr e k _ hLe =>
      have hMem : aEv s p (mkWorld st ints tr) (eWrite st' e) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, mkWorld st ints tr, eWrite st' e, rfl⟩)
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by simp [conesOf, atomCones, aEv])
        (.inr (by simp [conesOf, atomCones, aEv]))
        (.n (.refl p))
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aEv] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha; exact atomGoodCont_aEv hk)⟩
  | @intent s p st ints tr req e k _ hLe =>
      have hMem : aEv s p (mkWorld st ints tr) (eIntent req e) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, mkWorld st ints tr, eIntent req e, rfl⟩)
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by simp [conesOf, atomCones, aEv])
        (.inr (by simp [conesOf, atomCones, aEv]))
        (.n (.refl p))
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aEv] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha; exact atomGoodCont_aEv hk)⟩
  | @emit s p st ints tr a k _ hLe =>
      have hMem : aEv s p (mkWorld st ints tr) (eEmit a) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, mkWorld st ints tr, eEmit a, rfl⟩)
      obtain ⟨hC, hS, hG⟩ := inst4_preserve_cones_scopes (p := pN p) (w := mkWorld st ints tr)
        (v := vWorld tr a st ints) hk hs
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by rw [conesOf_singleton]; rfl)
        (hC.imp (fun h0 => by rw [conesOf_singleton, h0]; rfl)
          (fun h1 => by rw [conesOf_singleton, h1]))
        (.n (.refl p))
        (by intro x hx u hu; simp at hx; subst hx; exact hS u hu)
        (by intro x hx; simp at hx; subst hx; exact hG)⟩
  | @readProg s p st ints tr next k _ hLe =>
      have hMem : aEv s p (mkWorld (stLit st) ints tr) (eReadProg next) (mkQuote k) ∈ M := Multiset.mem_of_le hLe (by simp)
      have hs : s ∈ U := hInv.scopesIn _ hMem s (by simp [atomScopes, aEv])
      have hk : GoodCont k := hInv.goodConts _ hMem k (.inl ⟨s, p, mkWorld (stLit st) ints tr, eReadProg next, rfl⟩)
      refine ⟨U, Set.Subset.rfl, step_preserve_single_cone hInv hLe
        (by simp [conesOf, atomCones, aEv])
        (.inr (by simp [conesOf, atomCones, aEv]))
        (.n (.refl p))
        (by intro a ha u hu; simp at ha; subst ha; simp [atomScopes, aEv] at hu; exact hu ▸ hs)
        (by intro a ha; simp at ha; subst ha; exact atomGoodCont_aEv hk)⟩

/-- Multi-step preservation of `PathDisjointInv` across arbitrary `CtrlStep` runs. -/
theorem pathDisjointInv_run {cfg : RuleConfig} (hDisj : cfg.disjointBody = true)
    {U : Set GPath} {M M' : Multiset GAtom}
    (hInv : PathDisjointInv U M) (hRun : Relation.ReflTransGen (CtrlStep cfg) M M') :
    ∃ U', U ⊆ U' ∧ PathDisjointInv U' M' := by
  induction hRun with
  | refl => exact ⟨U, Set.Subset.rfl, hInv⟩
  | tail _ hStep ih =>
      obtain ⟨U₁, hSub1, hInv1⟩ := ih
      obtain ⟨U₂, hSub2, hInv2⟩ := pathDisjointInv_step hDisj hInv1 hStep
      exact ⟨U₂, Set.Subset.trans hSub1 hSub2, hInv2⟩

/-- **Freshness Without `(fresh $s)`**: in every reachable state from an initial
evaluation under `cfg.disjointBody = true`, whenever an `aEv s p ...` atom is
about to open a new scope `pC p`, `pC p` has NEVER been used before (`pC p ∉ U`)
and is strictly distinct from every scope name currently in the space (active or shut). -/
theorem scope_fresh_on_open {U : Set GPath} {M : Multiset GAtom}
    (hInv : PathDisjointInv U M) {s p : GPath} {w : GWorld} {e : GExpr}
    {k : GroundTerm State Answer Intent Fn .cont}
    (hMem : aEv s p w e k ∈ M) :
    pC p ∉ U ∧ ∀ a ∈ M, ∀ u ∈ atomScopes a, pC p ≠ u := by
  have hpCone : p ∈ conesOf M := by
    rw [conesOf, Multiset.mem_bind]
    exact ⟨aEv s p w e k, hMem, by simp [atomCones, aEv]⟩
  have hNotU : pC p ∉ U := fun hIn => hInv.freshCones p hpCone (pC p) hIn (.c (.refl p))
  exact ⟨hNotU, fun a ha u hu hEq => hNotU (hEq ▸ hInv.scopesIn a ha u hu)⟩

/-- Canonical `RuleSyntax.State` carrying a finite list of ground control atoms. -/
def ctrlState (atoms : List GAtom) : RuleSyntax.State (Terms Sig) Nat :=
  initialState (aOpen pRoot nZero) atoms

theorem carriesBag_ctrlState (atoms : List GAtom) :
    CarriesBag (ctrlState atoms) (Multiset.ofList atoms) :=
  carriesBag_initialState (aOpen pRoot nZero) atoms

/-- Lifted to genuine `RuleSyntax.Transition`: every state reachable from an initial
top-level evaluation under `cfg.disjointBody = true` preserves `PathDisjointInv`
and guarantees fresh scope opening on every `aEv` atom. -/
theorem ruleSyntax_pathDisjoint_and_fresh {cfg : RuleConfig} (hDisj : cfg.disjointBody = true)
    (w0 : GWorld) (e : GExpr)
    {st' : RuleSyntax.State (Terms Sig) Nat}
    (hRun : Relation.ReflTransGen
      (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
      (ctrlState [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w0 e (mkQuote doneBody)])
      st') :
    ∃ M' U', CarriesBag st' M' ∧ ({pRoot} : Set GPath) ⊆ U' ∧ PathDisjointInv U' M' := by
  obtain ⟨M', hCtrl, hCarry⟩ := ruleSyntax_to_ctrlRun (carriesBag_ctrlState _) hRun
  obtain ⟨U', hSub, hInv⟩ := pathDisjointInv_run hDisj (pathDisjointInv_init w0 e) hCtrl
  exact ⟨M', U', hCarry, hSub, hInv⟩

open scoped Classical in
/-- **Negative Control (Sequential `one` Scope Collision when `disjointBody = false`)**:
under `RuleConfig.bare13` (which places both a child body and an outer continuation
at `pN p`), evaluating `let (one (one (val v))) (x. one (val x))` reaches a genuine
`RuleSyntax.Transition` state where the second `one` opens a scope `sCol` that
ALREADY has `aShut sCol` in the space, enabling `drop` to kill the second `one`'s
live branch. -/
theorem bare13_sequential_one_collision (w0 : GWorld) (v : GVal) :
    let eSeq : GExpr := eLet (eOne (eOne (eVal v))) (mkLam (eOne (eVal (.var .zero))))
    let initAtoms : List GAtom := [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w0 eSeq (mkQuote doneBody)]
    let sCol : GPath := pC (pN (pN (pN pRoot)))
    ∃ st' M',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram .bare13))
        (ctrlState initAtoms) st' ∧
      CarriesBag st' M' ∧
      Multiset.ofList [aEv sCol (pN (pN (pN (pN pRoot)))) w0 (eVal v) (mkQuote gotBody)] +
        Multiset.ofList [aShut sCol] ≤ M' ∧
      ∃ M'', CtrlStep .bare13 M' M'' ∧
        M'' = M' - Multiset.ofList [aEv sCol (pN (pN (pN (pN pRoot)))) w0 (eVal v) (mkQuote gotBody)] := by
  intro eSeq initAtoms sCol
  let initM : Multiset GAtom := Multiset.ofList initAtoms
  let p1 : GPath := pN pRoot
  let p2 : GPath := pN p1
  let p3 : GPath := pN p2
  let p4 : GPath := pN p3
  let s1 : GPath := pC p2
  let s2 : GPath := pC p3
  let kLet : CBody := letBody (eOne (eVal (.var .zero))) doneBody
  let oR : GAtom := aOpen pRoot (nSucc nZero)
  let o1 : GAtom := aOpen s1 (nSucc nZero)
  let o2 : GAtom := aOpen s2 (nSucc nZero)
  let f1 : GAtom := aFirst s1 pRoot p2 (mkQuote kLet)
  let f2 : GAtom := aFirst s2 s1 p3 (mkQuote gotBody)
  let sh1 : GAtom := aShut s1
  let sh2 : GAtom := aShut s2
  let ev0 : GAtom := aEv pRoot p1 w0 eSeq (mkQuote doneBody)
  let ev1 : GAtom := aEv pRoot p2 w0 (eOne (eOne (eVal v))) (mkQuote kLet)
  let ev2 : GAtom := aEv s1 p3 w0 (eOne (eVal v)) (mkQuote gotBody)
  let ev3 : GAtom := aEv s2 p4 w0 (eVal v) (mkQuote gotBody)
  let g2 : GAtom := aGot s2 w0 v
  let g1 : GAtom := aGot s1 w0 v
  let ev4 : GAtom := aEv pRoot p3 w0 (eOne (eVal v)) (mkQuote doneBody)
  have hInitEq : initM = Multiset.ofList [oR] + Multiset.ofList [ev0] := by
    change Multiset.ofList [oR, ev0] = _; exact (Multiset.coe_add [oR] [ev0]).symm
  have st1 : CtrlStep .bare13 (Multiset.ofList [oR] + Multiset.ofList [ev0])
      (Multiset.ofList [oR] + Multiset.ofList [ev1]) := by
    have h := CtrlStep.letStep (cfg := .bare13) (M := Multiset.ofList [oR] + Multiset.ofList [ev0])
      (s := pRoot) (p := p1) (w := w0) (e := eOne (eOne (eVal v))) (b := eOne (eVal (.var .zero))) (k := doneBody)
      (Multiset.le_add_left _ _)
    change CtrlStep .bare13 (Multiset.ofList [oR] + Multiset.ofList [ev0])
      (Multiset.ofList [oR] + Multiset.ofList [ev0] - Multiset.ofList [ev0] + Multiset.ofList [ev1]) at h
    rwa [add_tsub_cancel_right] at h
  have st2 : CtrlStep .bare13 (Multiset.ofList [oR] + Multiset.ofList [ev1])
      (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev2]) := by
    have h := CtrlStep.one (cfg := .bare13) (M := Multiset.ofList [oR] + Multiset.ofList [ev1])
      (s := pRoot) (p := p2) (w := w0) (e := eOne (eVal v)) (k := kLet) (Multiset.le_add_left _ _)
    change CtrlStep .bare13 (Multiset.ofList [oR] + Multiset.ofList [ev1])
      (Multiset.ofList [oR] + Multiset.ofList [ev1] - Multiset.ofList [ev1] + Multiset.ofList [o1, f1, ev2]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]; rfl
  have st3 : CtrlStep .bare13 (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev2])
      (Multiset.ofList [oR, o1, f1, o2, f2] + Multiset.ofList [ev3]) := by
    have h := CtrlStep.one (cfg := .bare13) (M := Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev2])
      (s := s1) (p := p3) (w := w0) (e := eVal v) (k := gotBody) (Multiset.le_add_left _ _)
    change CtrlStep .bare13 (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev2])
      (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev2] - Multiset.ofList [ev2] + Multiset.ofList [o2, f2, ev3]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]; rfl
  have st4 : CtrlStep .bare13 (Multiset.ofList [oR, o1, f1, o2, f2] + Multiset.ofList [ev3])
      (Multiset.ofList [oR, o1, f1, o2] + Multiset.ofList [g2, f2]) := by
    have h := CtrlStep.value (cfg := .bare13) (M := Multiset.ofList [oR, o1, f1, o2, f2] + Multiset.ofList [ev3])
      (s := s2) (p := p4) (w := w0) (v := v) (k := gotBody) (Multiset.le_add_left _ _)
    change CtrlStep .bare13 (Multiset.ofList [oR, o1, f1, o2, f2] + Multiset.ofList [ev3])
      (Multiset.ofList [oR, o1, f1, o2, f2] + Multiset.ofList [ev3] - Multiset.ofList [ev3] + Multiset.ofList [g2]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    exact List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1 (List.Perm.cons o2 (List.Perm.swap _ _ _))))
  have st5 : CtrlStep .bare13 (Multiset.ofList [oR, o1, f1, o2] + Multiset.ofList [g2, f2])
      (Multiset.ofList [oR, o1, o2, sh2] + Multiset.ofList [g1, f1]) := by
    have h := CtrlStep.win (cfg := .bare13) (M := Multiset.ofList [oR, o1, f1, o2] + Multiset.ofList [g2, f2])
      (s := s2) (t := s1) (p := p3) (w' := w0) (v := v) (k := gotBody) (Multiset.le_add_left _ _)
    change CtrlStep .bare13 (Multiset.ofList [oR, o1, f1, o2] + Multiset.ofList [g2, f2])
      (Multiset.ofList [oR, o1, f1, o2] + Multiset.ofList [g2, f2] - Multiset.ofList [g2, f2] + Multiset.ofList [sh2, g1]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    refine List.Perm.cons oR (List.Perm.cons o1 ?_)
    exact List.perm_append_singleton f1 [o2, sh2, g1]
  have hInst : inst4 kLet pRoot (pN p2) w0 v = ev4 := by
    simp [kLet, inst4_letBody, inst1, ev4, p3, eOne, eVal, OSLF.Binding.bind, OSLF.Binding.bindArgs, liftSub]; rfl
  have st6 : CtrlStep .bare13 (Multiset.ofList [oR, o1, o2, sh2] + Multiset.ofList [g1, f1])
      (Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [ev4]) := by
    have h := CtrlStep.win (cfg := .bare13) (M := Multiset.ofList [oR, o1, o2, sh2] + Multiset.ofList [g1, f1])
      (s := s1) (t := pRoot) (p := p2) (w' := w0) (v := v) (k := kLet) (Multiset.le_add_left _ _)
    rw [hInst] at h
    change CtrlStep .bare13 (Multiset.ofList [oR, o1, o2, sh2] + Multiset.ofList [g1, f1])
      (Multiset.ofList [oR, o1, o2, sh2] + Multiset.ofList [g1, f1] - Multiset.ofList [g1, f1] + Multiset.ofList [sh1, ev4]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]; rfl
  let Mcol : Multiset GAtom := Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [o2, aFirst s2 pRoot p3 (mkQuote doneBody), ev3]
  have st7 : CtrlStep .bare13 (Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [ev4]) Mcol := by
    have h := CtrlStep.one (cfg := .bare13) (M := Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [ev4])
      (s := pRoot) (p := p3) (w := w0) (e := eVal v) (k := doneBody) (Multiset.le_add_left _ _)
    change CtrlStep .bare13 (Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [ev4])
      (Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [ev4] - Multiset.ofList [ev4] +
        Multiset.ofList [o2, aFirst s2 pRoot p3 (mkQuote doneBody), ev3]) at h
    rwa [add_tsub_cancel_right] at h
  have hRun : Relation.ReflTransGen (CtrlStep .bare13) initM Mcol :=
    hInitEq ▸ Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail
              (Relation.ReflTransGen.tail
                (Relation.ReflTransGen.single st1) st2) st3) st4) st5) st6) st7
  obtain ⟨st', hRS, hCarry⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState initAtoms) hRun
  have hDropLe : Multiset.ofList [aEv sCol p4 w0 (eVal v) (mkQuote gotBody)] + Multiset.ofList [aShut sCol] ≤ Mcol := by
    change Multiset.ofList [ev3] + Multiset.ofList [sh2] ≤ Mcol
    rw [Multiset.le_iff_exists_add]
    let fTop : GAtom := aFirst s2 pRoot p3 (mkQuote doneBody)
    refine ⟨Multiset.ofList [oR, o1, o2, sh1, o2, fTop], ?_⟩
    change Multiset.ofList [oR, o1, o2, sh2, sh1] + Multiset.ofList [o2, fTop, ev3] =
      Multiset.ofList [ev3] + Multiset.ofList [sh2] + Multiset.ofList [oR, o1, o2, sh1, o2, fTop]
    rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    have h1 : ([oR, o1, o2, sh2, sh1, o2, fTop] ++ [ev3]).Perm (ev3 :: [oR, o1, o2, sh2, sh1, o2, fTop]) :=
      List.perm_append_singleton ev3 _
    have h2 : ([oR, o1, o2] ++ sh2 :: [sh1, o2, fTop]).Perm (sh2 :: ([oR, o1, o2] ++ [sh1, o2, fTop])) :=
      List.perm_middle
    exact h1.trans (List.Perm.cons ev3 h2)
  exact ⟨st', Mcol, hRS, hCarry, hDropLe, _, CtrlStep.drop hDropLe, rfl⟩

/-! ## Part IV: Exact Multiset Adequacy for `all` (`collapse`) and `ContextualEffectHandlers.runWorlds`

We connect the higher-order delimited-control space directly to
`Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.runWorlds`:
- Every finite `ContextualEffectHandlers.Program State Answer Intent` evaluated
  under `eAll` terminates in at most `progFuel prog s₀ + 3` steps;
- Every terminal reachable `RuleSyntax.Transition` space delivers an answer list
  `acc` that is a permutation (`List.Perm`) of `runWorlds prog s₀`, preserving
  each branch's trace, answer, private final state, and deferred intents (while
  leaving the parent world untouched, matching `discardWorlds`);
- Completeness: every permutation `L` of `runWorlds prog s₀` is realized by an
  admitted `RuleSyntax.Transition` run! -/

section ControlAdequacy

open scoped Classical
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers hiding Program

abbrev EffectProg (State Answer Intent : Type) :=
  Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent

/-! ### Constructor injectivity and `embedProgram` inversion lemmas -/

theorem aGot_inj {s1 s2 : GPath} {w1 w2 : GWorld} {v1 v2 : GVal}
    (h : aGot s1 w1 v1 = aGot s2 w2 v2) : s1 = s2 ∧ w1 = w2 ∧ v1 = v2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  have h3 := Args.cons.inj h2.2
  exact ⟨h1.1, h2.1, h3.1⟩

theorem aOpen_inj {s1 s2 : GPath} {n1 n2 : GNat}
    (h : aOpen s1 n1 = aOpen s2 n2) : s1 = s2 ∧ n1 = n2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1⟩

theorem aAcc_inj {s1 s2 : GPath} {l1 l2 : GVal}
    (h : aAcc s1 l1 = aAcc s2 l2) : s1 = s2 ∧ l1 = l2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1⟩

theorem aShut_inj {s1 s2 : GPath} (h : aShut s1 = aShut s2) : s1 = s2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem aDone_inj {w1 w2 : GWorld} {v1 v2 : GVal}
    (h : aDone w1 v1 = aDone w2 v2) : w1 = w2 ∧ v1 = v2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1⟩

theorem mkWorld_inj {st1 st2 : GroundState State Answer Intent Fn}
    {i1 i2 : GIntents} {t1 t2 : GTrace}
    (h : mkWorld st1 i1 t1 = mkWorld st2 i2 t2) : st1 = st2 ∧ i1 = i2 ∧ t1 = t2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  have h3 := Args.cons.inj h2.2
  exact ⟨h1.1, h2.1, h3.1⟩

theorem stLit_inj {s1 s2 : State}
    (h : (stLit s1 : GroundState State Answer Intent Fn) = stLit s2) : s1 = s2 :=
  ControlOp.stLit.inj (Term.op.inj h).1

theorem intentLit_inj {r1 r2 : Intent}
    (h : (intentLit r1 : GroundIntent State Answer Intent Fn) = intentLit r2) : r1 = r2 :=
  ControlOp.intentLit.inj (Term.op.inj h).1

theorem vAns_inj {a1 a2 : Answer}
    (h : (vAns a1 : GVal) = vAns a2) : a1 = a2 :=
  ControlOp.vAns.inj (Term.op.inj h).1

theorem eBoth_inj {a1 a2 b1 b2 : GExpr}
    (h : eBoth a1 b1 = eBoth a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1⟩

theorem eWrite_inj {s1 s2 : GroundState State Answer Intent Fn} {e1 e2 : GExpr}
    (h : eWrite s1 e1 = eWrite s2 e2) : s1 = s2 ∧ e1 = e2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1⟩

theorem eIntent_inj {r1 r2 : GroundIntent State Answer Intent Fn} {e1 e2 : GExpr}
    (h : eIntent r1 e1 = eIntent r2 e2) : r1 = r2 ∧ e1 = e2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1⟩

theorem eEmit_inj {a1 a2 : GVal} (h : eEmit a1 = eEmit a2) : a1 = a2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem eReadProg_inj {n1 n2 : State → EffectProg State Answer Intent}
    (h : (eReadProg n1 : GExpr) = eReadProg n2) : n1 = n2 :=
  ControlOp.eReadProg.inj (Term.op.inj h).1

theorem eAll_inj {e1 e2 : GExpr} (h : eAll e1 = eAll e2) : e1 = e2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem eOne_inj {e1 e2 : GExpr} (h : eOne e1 = eOne e2) : e1 = e2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem embedProgram_ne_eVal (p : EffectProg State Answer Intent) (v : GVal) :
    embedProgram p ≠ eVal v := by cases p <;> intro h <;> cases h
theorem embedProgram_ne_eLet (p : EffectProg State Answer Intent) (e : GExpr) (b : GroundTerm State Answer Intent Fn .lam) :
    embedProgram p ≠ eLet e b := by cases p <;> intro h <;> cases h
theorem embedProgram_ne_eCall (p : EffectProg State Answer Intent) (f : GroundFn State Answer Intent Fn) (a : GVal) :
    embedProgram p ≠ eCall f a := by cases p <;> intro h <;> cases h
theorem embedProgram_ne_eEmpty (p : EffectProg State Answer Intent) :
    embedProgram p ≠ (eEmpty : GExpr) := by cases p <;> intro h <;> cases h
theorem embedProgram_ne_eAll (p : EffectProg State Answer Intent) (e : GExpr) :
    embedProgram p ≠ eAll e := by cases p <;> intro h <;> cases h
theorem embedProgram_ne_eOne (p : EffectProg State Answer Intent) (e : GExpr) :
    embedProgram p ≠ eOne e := by cases p <;> intro h <;> cases h

theorem embedProgram_eq_eBoth_iff {p : EffectProg State Answer Intent} {a b : GExpr} :
    embedProgram p = eBoth a b ↔ ∃ l r, p = .choose l r ∧ a = embedProgram l ∧ b = embedProgram r := by
  constructor
  · intro h; cases p with
    | choose l r => obtain ⟨h1, h2⟩ := eBoth_inj h; exact ⟨l, r, rfl, h1.symm, h2.symm⟩
    | _ => cases h
  · rintro ⟨l, r, rfl, rfl, rfl⟩; rfl

theorem embedProgram_eq_eWrite_iff {p : EffectProg State Answer Intent}
    {st : GroundState State Answer Intent Fn} {e : GExpr} :
    embedProgram p = eWrite st e ↔ ∃ st' next, p = .write st' next ∧ st = stLit st' ∧ e = embedProgram next := by
  constructor
  · intro h; cases p with
    | write st' next => obtain ⟨h1, h2⟩ := eWrite_inj h; exact ⟨st', next, rfl, h1.symm, h2.symm⟩
    | _ => cases h
  · rintro ⟨st', next, rfl, rfl, rfl⟩; rfl

theorem embedProgram_eq_eIntent_iff {p : EffectProg State Answer Intent}
    {req : GroundIntent State Answer Intent Fn} {e : GExpr} :
    embedProgram p = eIntent req e ↔ ∃ req' next, p = .intent req' next ∧ req = intentLit req' ∧ e = embedProgram next := by
  constructor
  · intro h; cases p with
    | intent req' next => obtain ⟨h1, h2⟩ := eIntent_inj h; exact ⟨req', next, rfl, h1.symm, h2.symm⟩
    | _ => cases h
  · rintro ⟨req', next, rfl, rfl, rfl⟩; rfl

theorem embedProgram_eq_eEmit_iff {p : EffectProg State Answer Intent} {a : GVal} :
    embedProgram p = eEmit a ↔ ∃ ans, p = .pure ans ∧ a = vAns ans := by
  constructor
  · intro h; cases p with
    | pure ans => exact ⟨ans, rfl, (eEmit_inj h).symm⟩
    | _ => cases h
  · rintro ⟨ans, rfl, rfl⟩; rfl

theorem embedProgram_eq_eReadProg_iff {p : EffectProg State Answer Intent}
    {next : State → EffectProg State Answer Intent} :
    embedProgram (Fn := Fn) p = eReadProg next ↔ p = .read next := by
  constructor
  · intro h; cases p with
    | read next' => rw [eReadProg_inj h]
    | _ => cases h
  · rintro rfl; rfl

/-! ### General bounded-termination machinery for decreasing measures -/

/-- Exactly `k` consecutive steps of a relation `R`. -/
inductive StepN {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  | zero (x : α) : StepN R 0 x x
  | succ {k : Nat} {x y z : α} : R x y → StepN R k y z → StepN R (k + 1) x z

theorem stepN_to_reflTransGen {α : Type} {R : α → α → Prop} {k : Nat} {x y : α}
    (h : StepN R k x y) : Relation.ReflTransGen R x y := by
  induction h with
  | zero => exact .refl
  | succ hxy _ ih => exact Relation.ReflTransGen.head hxy ih

theorem bounded_termination_of_measure {α : Type} {R : α → α → Prop}
    (Inv : α → Prop) (μ : α → Nat)
    (hStep : ∀ x y, Inv x → R x y → Inv y ∧ μ y < μ x) :
    (∀ k x y, Inv x → StepN R k x y → k ≤ μ x ∧ Inv y) ∧
    (∀ x, Inv x → ∃ k y, k ≤ μ x ∧ StepN R k x y ∧ Inv y ∧ ∀ z, ¬ R y z) := by
  have hBound : ∀ k x y, Inv x → StepN R k x y → k ≤ μ x ∧ Inv y := by
    intro k x y hx hRun
    induction hRun with
    | zero => exact ⟨Nat.zero_le _, hx⟩
    | succ hxy _ ih =>
        obtain ⟨hy, hlt⟩ := hStep _ _ hx hxy
        obtain ⟨hk, hz⟩ := ih hy
        exact ⟨by omega, hz⟩
  have hReach : ∀ m x, μ x ≤ m → Inv x → ∃ k y, k ≤ μ x ∧ StepN R k x y ∧ Inv y ∧ ∀ z, ¬ R y z := by
    intro m
    induction m with
    | zero =>
        intro x hμ hx
        refine ⟨0, x, Nat.zero_le _, .zero x, hx, ?_⟩
        intro z hxz
        have hlt := (hStep x z hx hxz).2
        omega
    | succ m ih =>
        intro x hμ hx
        by_cases hHas : ∃ y, R x y
        · obtain ⟨y, hxy⟩ := hHas
          obtain ⟨hy, hlt⟩ := hStep x y hx hxy
          obtain ⟨k, z, hk, hRun, hz, hTerm⟩ := ih y (by omega) hy
          exact ⟨k + 1, z, by omega, .succ hxy hRun, hz, hTerm⟩
        · push Not at hHas
          exact ⟨0, x, Nat.zero_le _, .zero x, hx, hHas⟩
  exact ⟨hBound, fun x hx => hReach (μ x) x (Nat.le_refl _) hx⟩

/-! ### `runWorlds` with reversed-intent accumulator and fuel bound -/

/-- `runWorldsAt` prefixed with a reversed list of already-recorded intents, matching
the exact `iCons` accumulation in `worldOf st revInts tr`. -/
def runWorldsRev (prog : EffectProg State Answer Intent) (st : State)
    (revInts : List Intent) (tr : List Bool) : List (WorldResult State Answer Intent) :=
  (runWorldsAt prog st tr).map fun r => { r with intents := revInts.reverse ++ r.intents }

@[simp] theorem runWorldsRev_pure (a : Answer) (st : State) (revInts : List Intent) (tr : List Bool) :
    runWorldsRev (.pure a) st revInts tr = [{ branch := tr, answer := a, state := st, intents := revInts.reverse }] := by
  simp [runWorldsRev, runWorldsAt]

@[simp] theorem runWorldsRev_choose (l r : EffectProg State Answer Intent)
    (st : State) (revInts : List Intent) (tr : List Bool) :
    runWorldsRev (.choose l r) st revInts tr =
      runWorldsRev l st revInts (false :: tr) ++ runWorldsRev r st revInts (true :: tr) := by
  simp [runWorldsRev, runWorldsAt]

@[simp] theorem runWorldsRev_read (next : State → EffectProg State Answer Intent)
    (st : State) (revInts : List Intent) (tr : List Bool) :
    runWorldsRev (.read next) st revInts tr = runWorldsRev (next st) st revInts tr := rfl

@[simp] theorem runWorldsRev_write (st' : State) (next : EffectProg State Answer Intent)
    (st : State) (revInts : List Intent) (tr : List Bool) :
    runWorldsRev (.write st' next) st revInts tr = runWorldsRev next st' revInts tr := rfl

@[simp] theorem runWorldsRev_intent (req : Intent) (next : EffectProg State Answer Intent)
    (st : State) (revInts : List Intent) (tr : List Bool) :
    runWorldsRev (.intent req next) st revInts tr = runWorldsRev next st (req :: revInts) tr := by
  simp [runWorldsRev, runWorldsAt, List.map_map, Function.comp, List.reverse_cons, List.append_assoc]

@[simp] theorem runWorldsRev_root (prog : EffectProg State Answer Intent) (s₀ : State) :
    runWorldsRev prog s₀ [] [] = runWorlds prog s₀ := by
  simp [runWorldsRev, runWorlds]

theorem runWorldsRev_nonempty (prog : EffectProg State Answer Intent)
    (st : State) (revInts : List Intent) (tr : List Bool) :
    runWorldsRev prog st revInts tr ≠ [] := by
  induction prog generalizing st revInts tr with
  | pure a => simp
  | choose l r ihl _ =>
      simp only [runWorldsRev_choose, ne_eq, List.append_eq_nil_iff, not_and]
      intro hl; exact absurd hl (ihl st revInts (false :: tr))
  | read next ih => exact ih st st revInts tr
  | write st' next ih => exact ih st' revInts tr
  | intent req next ih => rw [runWorldsRev_intent]; exact ih st (req :: revInts) tr

theorem runWorlds_nonempty (prog : EffectProg State Answer Intent) (s₀ : State) :
    runWorlds prog s₀ ≠ [] := by
  rw [← runWorldsRev_root]; exact runWorldsRev_nonempty prog s₀ [] []

/-- Exact step-fuel upper bound for executing a finite `EffectProg` inside `all`/`one`. -/
def progFuel : EffectProg State Answer Intent → State → Nat
  | .pure _, _ => 1
  | .choose l r, st => 2 + progFuel l st + progFuel r st
  | .read next, st => 1 + progFuel (next st) st
  | .write st' next, _ => 1 + progFuel next st'
  | .intent _ next, st => 1 + progFuel next st

/-- An active branch item inside an `all` or `one` scope executing an `EffectProg`. -/
inductive BranchItem where
  | eval (p : GPath) (st : State) (revInts : List Intent) (tr : List Bool)
      (prog : EffectProg State Answer Intent)
  | got (r : WorldResult State Answer Intent)

local notation "BItem" => BranchItem (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)

def BranchItem.toAtom (s : GPath) : BItem → GAtom
  | .eval p st revInts tr prog =>
      aEv s p (worldOf st revInts tr) (embedProgram prog) (mkQuote gotBody)
  | .got r =>
      aGot s (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)

def BranchItem.results : BItem → List (WorldResult State Answer Intent)
  | .eval _ st revInts tr prog => runWorldsRev prog st revInts tr
  | .got r => [r]

def BranchItem.fuel : BItem → Nat
  | .eval _ st _ _ prog => progFuel prog st + 1
  | .got _ => 1

def itemsFuel (items : List BItem) : Nat :=
  (items.map BranchItem.fuel).sum

private theorem itemsFuel_perm {l1 l2 : List BItem}
    (h : l1.Perm l2) : itemsFuel l1 = itemsFuel l2 :=
  (h.map BranchItem.fuel).sum_eq

private theorem itemsFuel_cons (x : BItem)
    (xs : List BItem) :
    itemsFuel (x :: xs) = x.fuel + itemsFuel xs := rfl

private theorem itemsFuel_append (l1 l2 : List BItem) :
    itemsFuel (l1 ++ l2) = itemsFuel l1 + itemsFuel l2 := by
  simp [itemsFuel]

private theorem branchItem_toAtom_eq_aEv {s s' p : GPath} {w : GWorld} {e : GExpr}
    {k : GroundTerm State Answer Intent Fn .cont} {item : BItem}
    (h : item.toAtom s = aEv s' p w e k) :
    ∃ st revInts tr prog,
      item = .eval p st revInts tr prog ∧ s' = s ∧ w = worldOf st revInts tr ∧
      e = embedProgram prog ∧ k = mkQuote gotBody := by
  cases item with
  | eval p0 st revInts tr prog =>
      obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h
      exact ⟨st, revInts, tr, prog, by rw [hp], hs.symm, hw.symm, he.symm, hk.symm⟩
  | got r => cases h

private theorem branchItem_toAtom_eq_aGot {s s' : GPath} {w : GWorld} {v : GVal}
    {item : BItem}
    (h : item.toAtom s = aGot s' w v) :
    ∃ r, item = .got r ∧ s' = s ∧ w = worldOf r.state r.intents.reverse r.branch ∧
      v = worldResultToVal r := by
  cases item with
  | eval _ _ _ _ _ => cases h
  | got r =>
      obtain ⟨hs, hw, hv⟩ := aGot_inj h
      exact ⟨r, rfl, hs.symm, hw.symm, hv.symm⟩

private theorem branchItem_toAtom_ne_aOpen {s s' : GPath} {n : GNat} (item : BItem) :
    item.toAtom s ≠ aOpen s' n := by cases item <;> intro h <;> cases h
private theorem branchItem_toAtom_ne_aAcc {s s' : GPath} {l : GVal} (item : BItem) :
    item.toAtom s ≠ aAcc s' l := by cases item <;> intro h <;> cases h
private theorem branchItem_toAtom_ne_aThen {s s' t p : GPath} {w : GWorld} {k : GroundTerm State Answer Intent Fn .cont}
    (item : BItem) :
    item.toAtom s ≠ aThen s' t p w k := by cases item <;> intro h <;> cases h
private theorem branchItem_toAtom_ne_aFirst {s s' t p : GPath} {k : GroundTerm State Answer Intent Fn .cont}
    (item : BItem) :
    item.toAtom s ≠ aFirst s' t p k := by cases item <;> intro h <;> cases h
private theorem branchItem_toAtom_ne_aShut {s s' : GPath} (item : BItem) :
    item.toAtom s ≠ aShut s' := by cases item <;> intro h <;> cases h
private theorem branchItem_toAtom_ne_aDef {s : GPath} {f : GroundFn State Answer Intent Fn}
    {b : GroundTerm State Answer Intent Fn .lam} (item : BItem) :
    item.toAtom s ≠ aDef f b := by cases item <;> intro h <;> cases h

private theorem root_ne_childScope :
    (pRoot : GPath) ≠ pC (pN (pRoot : GPath)) := by
  intro h; cases h

private theorem flatMap_perm {α β : Type} {f : α → List β} {l1 l2 : List α}
    (h : l1.Perm l2) : (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => simpa using ih.append_left (f x)
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact (List.perm_append_comm).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sub_item_from_frame {F : Multiset GAtom} {s : GPath}
    {items : List BItem} {item : BItem}
    (hMem : item ∈ items) :
    (F + Multiset.ofList (items.map (BranchItem.toAtom s))) - Multiset.ofList [item.toAtom s] =
      F + Multiset.ofList ((items.erase item).map (BranchItem.toAtom s)) := by
  have hPerm : items.Perm (item :: items.erase item) := List.perm_cons_erase hMem
  have hBag : (Multiset.ofList (items.map (BranchItem.toAtom s)) : Multiset GAtom) =
      Multiset.ofList ((items.erase item).map (BranchItem.toAtom s)) + Multiset.ofList [item.toAtom s] := by
    rw [Multiset.coe_eq_coe.mpr (hPerm.map (BranchItem.toAtom s)), add_ofList_singleton]
    rfl
  rw [hBag, ← add_assoc, add_tsub_cancel_right]

/-! ### `AllPhase`: invariant, bounded termination, exact `List.Perm` soundness, and full permutation completeness -/

/-- Canonical child scope name opened by a top-level `all` or `one` at `pN pRoot`. -/
def topChildScope : GPath := pC (pN pRoot)

/-- Initial atom list for evaluating `all (embedProgram prog)` from state `s₀`. -/
def initAllAtoms (s₀ : State) (prog : EffectProg State Answer Intent) : List GAtom :=
  [aOpen pRoot (nSucc nZero),
   aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eAll (embedProgram prog)) (mkQuote doneBody)]

/-- Three-phase invariant characterizing EVERY reachable bag during `all (embedProgram prog)`. -/
inductive AllPhase (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State) :
    Multiset GAtom → Prop where
  | start :
      AllPhase cfg prog s₀ (Multiset.ofList (initAllAtoms s₀ prog))
  | running (items : List BItem)
      (acc : List (WorldResult State Answer Intent))
      (hPerm : (items.flatMap BranchItem.results ++ acc).Perm (runWorlds prog s₀)) :
      AllPhase cfg prog s₀
        (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aOpen topChildScope (natToTerm items.length),
          aAcc topChildScope (listToVal (acc.map worldResultToVal)),
          aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
          Multiset.ofList (items.map (BranchItem.toAtom topChildScope)))
  | done (acc : List (WorldResult State Answer Intent))
      (hPerm : acc.Perm (runWorlds prog s₀)) :
      AllPhase cfg prog s₀
        (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))])

/-- Strictly decreasing termination measure over `AllPhase` states. -/
noncomputable def allMeasure (_cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State)
    (M : Multiset GAtom) : Nat :=
  if M = Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) then progFuel prog s₀ + 3
  else if h : ∃ (items : List BItem) (acc : List (WorldResult State Answer Intent)),
      M = Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aAcc topChildScope (listToVal (acc.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) then
    itemsFuel (Classical.choose h) + 1
  else 0

private theorem allBag_ne_start (items : List BItem)
    (acc : List (WorldResult State Answer Intent)) (s₀ : State) (prog : EffectProg State Answer Intent) :
    (Multiset.ofList [aOpen pRoot (nSucc nZero),
      aOpen topChildScope (natToTerm items.length),
      aAcc topChildScope (listToVal (acc.map worldResultToVal)),
      aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
      Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) ≠
      Multiset.ofList (initAllAtoms s₀ prog) := by
  intro hEq
  have hMem : (aAcc topChildScope (listToVal (acc.map worldResultToVal)) : GAtom) ∈
      (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) := by
    rw [← hEq]; simp
  simp only [initAllAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h <;> cases h

private theorem doneBag_ne_start (acc : List (WorldResult State Answer Intent))
    (s₀ : State) (prog : EffectProg State Answer Intent) :
    (Multiset.ofList [aOpen pRoot (nSucc nZero),
      aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] : Multiset GAtom) ≠
      Multiset.ofList (initAllAtoms s₀ prog) := by
  intro hEq
  have hMem : (aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal)) : GAtom) ∈
      (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) := by
    rw [← hEq]; simp
  simp only [initAllAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h <;> cases h

private theorem doneBag_ne_running (acc acc' : List (WorldResult State Answer Intent))
    (items : List BItem) (s₀ : State) :
    (Multiset.ofList [aOpen pRoot (nSucc nZero),
      aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] : Multiset GAtom) ≠
    Multiset.ofList [aOpen pRoot (nSucc nZero),
      aOpen topChildScope (natToTerm items.length),
      aAcc topChildScope (listToVal (acc'.map worldResultToVal)),
      aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
      Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) := by
  intro hEq
  have hMem : (aAcc topChildScope (listToVal (acc'.map worldResultToVal)) : GAtom) ∈
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] : Multiset GAtom) := by
    rw [hEq]; simp
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h <;> cases h

private theorem embedProgram_injective :
    Function.Injective (embedProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn)) := by
  intro p1 p2 he
  induction p1 generalizing p2 with
  | pure a1 =>
      cases p2 with
      | pure a2 => exact congrArg _ (vAns_inj (eEmit_inj he))
      | _ => cases he
  | choose l1 r1 ihl ihr =>
      cases p2 with
      | choose l2 r2 =>
          obtain ⟨hl, hrr⟩ := eBoth_inj he
          exact congrArg₂ _ (ihl hl) (ihr hrr)
      | _ => cases he
  | read n1 =>
      cases p2 with
      | read n2 => exact congrArg _ (eReadProg_inj he)
      | _ => cases he
  | write s1 n1 ih =>
      cases p2 with
      | write s2 n2 =>
          obtain ⟨hs', hn⟩ := eWrite_inj he
          exact congrArg₂ _ (stLit_inj hs') (ih hn)
      | _ => cases he
  | intent q1 n1 ih =>
      cases p2 with
      | intent q2 n2 =>
          obtain ⟨hq', hn⟩ := eIntent_inj he
          exact congrArg₂ _ (intentLit_inj hq') (ih hn)
      | _ => cases he

private theorem branchItem_toAtom_inj (s : GPath) :
    Function.Injective (BranchItem.toAtom (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) s) := by
  intro x y h
  cases x with
  | eval p1 st1 r1 t1 prog1 =>
      cases y with
      | eval p2 st2 r2 t2 prog2 =>
          obtain ⟨_, hp, hw, he, _⟩ := aEv_inj h
          obtain ⟨hst, hr, ht⟩ := mkWorld_inj hw
          have hst' := stLit_inj hst
          have hr' := intentsToTerm_injective hr
          have ht' := traceToTerm_injective ht
          have hprog := embedProgram_injective he
          subst hp; subst hst'; subst hr'; subst ht'; subst hprog; rfl
      | got _ => cases h
  | got r1 =>
      cases y with
      | eval _ _ _ _ _ => cases h
      | got r2 =>
          obtain ⟨_, _, hv⟩ := aGot_inj h
          exact congrArg _ (worldResultToVal_injective hv)

private theorem perm_of_map_perm_inj {α β : Type _} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : (l₁.map f).Perm (l₂.map f)) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact .nil
      | cons _ _ => exact absurd h.length_eq (by simp)
  | cons a t ih =>
      have hMem : f a ∈ l₂.map f := h.subset (by simp)
      obtain ⟨a', ha', hfa⟩ := List.mem_map.mp hMem
      have haEq : a' = a := hf hfa
      subst a'
      classical
      have hPerm2 : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha'
      have hSub : (a :: t).map f |>.Perm ((a :: l₂.erase a).map f) :=
        h.trans (hPerm2.map f)
      have hTail : (t.map f).Perm ((l₂.erase a).map f) := (List.perm_cons (f a)).mp (by simpa using hSub)
      exact (List.Perm.cons a (ih hTail)).trans hPerm2.symm

private theorem allMeasure_running (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State)
    (items : List (BItem)) (acc : List (WorldResult State Answer Intent)) :
    allMeasure cfg prog s₀
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aAcc topChildScope (listToVal (acc.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope))) =
      itemsFuel items + 1 := by
  unfold allMeasure
  simp only [allBag_ne_start items acc s₀ prog, ↓reduceIte]
  have hEx : ∃ (items' : List BItem) (acc' : List (WorldResult State Answer Intent)),
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aAcc topChildScope (listToVal (acc.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) =
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aAcc topChildScope (listToVal (acc'.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := ⟨items, acc, rfl⟩
  simp only [hEx, ↓reduceDIte]
  generalize hci : Classical.choose hEx = items'
  have hSpecEx := Classical.choose_spec hEx
  rw [hci] at hSpecEx
  obtain ⟨acc', hSpec⟩ := hSpecEx
  have hAccMem : aAcc topChildScope (listToVal (Fn := Fn) (acc.map worldResultToVal)) ∈
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aAcc topChildScope (listToVal (acc'.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
    rw [← hSpec]; simp
  have hAccEq : (listToVal (Fn := Fn) (acc.map worldResultToVal) : GVal) =
      listToVal (acc'.map worldResultToVal) := by
    rcases Multiset.mem_add.mp hAccMem with hF | hI
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · exact (aAcc_inj h3).2
      · cases h4
    · simp only [Multiset.mem_coe, List.mem_map] at hI
      obtain ⟨it, _, hEq⟩ := hI
      exact absurd hEq (branchItem_toAtom_ne_aAcc it)
  have hLenMem : aOpen topChildScope (natToTerm (Fn := Fn) items.length) ∈
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aAcc topChildScope (listToVal (acc'.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
    rw [← hSpec]; simp
  have hLenEq : (natToTerm (Fn := Fn) items.length : GNat) = natToTerm items'.length := by
    rcases Multiset.mem_add.mp hLenMem with hF | hI
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with h1 | h2 | h3 | h4
      · exact absurd (aOpen_inj h1).1.symm root_ne_childScope
      · exact (aOpen_inj h2).2
      · cases h3
      · cases h4
    · simp only [Multiset.mem_coe, List.mem_map] at hI
      obtain ⟨it, _, hEq⟩ := hI
      exact absurd hEq (branchItem_toAtom_ne_aOpen it)
  rw [hAccEq, hLenEq] at hSpec
  have hMapEq : (Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) =
      Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) :=
    add_left_cancel hSpec
  have hPerm : items.Perm items' :=
    perm_of_map_perm_inj (branchItem_toAtom_inj topChildScope) (Multiset.coe_eq_coe.mp hMapEq)
  rw [itemsFuel_perm hPerm]

private theorem allMeasure_start (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State) :
    allMeasure (Fn := Fn) cfg prog s₀ (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog)) = progFuel prog s₀ + 3 := by
  simp [allMeasure]

private theorem allMeasure_done (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State)
    (acc : List (WorldResult State Answer Intent)) :
    allMeasure (Fn := Fn) cfg prog s₀
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))]) = 0 := by
  unfold allMeasure
  have hNotEx : ¬ ∃ (items : List BItem) (acc' : List (WorldResult State Answer Intent)),
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] : Multiset GAtom) =
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aAcc topChildScope (listToVal (acc'.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) := by
    rintro ⟨items, acc', hEq⟩
    exact doneBag_ne_running acc acc' items s₀ hEq
  simp only [doneBag_ne_start (Fn := Fn) acc s₀ prog, hNotEx, ↓reduceIte, ↓reduceDIte]

private theorem multiset_sub_eq_of_eq_add {α : Type _} [DecidableEq α] {a b c : Multiset α}
    (h : a = c + b) : a - b = c := by
  rw [h, add_tsub_cancel_right]

private theorem multiset_add_singleton_cons {α : Type _} (x : α) (xs : List α) :
    Multiset.ofList xs + Multiset.ofList [x] = Multiset.ofList (x :: xs) := by
  rw [add_comm, Multiset.coe_add]; rfl

private theorem multiset_le_add_head {α : Type _} (R : Multiset α) (x : α) (xs : List α) :
    Multiset.ofList [x] ≤ R + Multiset.ofList (x :: xs) := by
  rw [← multiset_add_singleton_cons x xs, ← add_assoc]
  exact Multiset.le_add_left _ _

private theorem mem_le_head {α : Type _} {a : α} {l : List α} {M : Multiset α}
    (h : Multiset.ofList (a :: l) ≤ M) : a ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_coe.mpr List.mem_cons_self)

private theorem mem_le_second {α : Type _} {a b : α} {l : List α} {M : Multiset α}
    (h : Multiset.ofList (a :: b :: l) ≤ M) : b ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem mem_le_third {α : Type _} {a b c : α} {l : List α} {M : Multiset α}
    (h : Multiset.ofList (a :: b :: c :: l) ≤ M) : c ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem mem_le_add_left_head {α : Type _} {a : α} {l : List α} {R M : Multiset α}
    (h : Multiset.ofList (a :: l) + R ≤ M) : a ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr List.mem_cons_self)))

private theorem mem_le_add_left_second {α : Type _} {a b : α} {l : List α} {R M : Multiset α}
    (h : Multiset.ofList (a :: b :: l) + R ≤ M) : b ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self))))

private theorem mem_le_add_left_third {α : Type _} {a b c : α} {l : List α} {R M : Multiset α}
    (h : Multiset.ofList (a :: b :: c :: l) + R ≤ M) : c ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

private theorem mem_le_add_right_head {α : Type _} {a : α} {l : List α} {L M : Multiset α}
    (h : L + Multiset.ofList (a :: l) ≤ M) : a ∈ M :=
  Multiset.mem_of_le h (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr List.mem_cons_self)))

/-- Every single `CtrlStep` from an `AllPhase` state preserves `AllPhase` and
strictly decreases `allMeasure`. -/
theorem all_step_preserves {cfg : RuleConfig} (prog : EffectProg State Answer Intent) (s₀ : State)
    {M M' : Multiset GAtom} (hInv : AllPhase cfg prog s₀ M) (hStep : CtrlStep cfg M M') :
    AllPhase cfg prog s₀ M' ∧ allMeasure cfg prog s₀ M' < allMeasure cfg prog s₀ M := by
  cases hInv with
  | start =>
      -- Only `CtrlStep.all` can fire from `initAllAtoms s₀ prog`.
      have hOnlyAll : ∀ s p w e k,
          aEv s p w e (mkQuote k) ∈ (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) →
          s = pRoot ∧ p = pN pRoot ∧ w = worldOf s₀ [] [] ∧ e = eAll (embedProgram prog) ∧ k = doneBody := by
        intro s p w e k hMem
        simp only [initAllAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with h1 | h2
        · cases h1
        · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h2
          exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
      have hNoOther : ∀ a : GAtom, a ∈ (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) →
          (∀ s w v, a ≠ aGot s w v) ∧ (∀ s t p w k, a ≠ aThen s t p w k) ∧
          (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) := by
        intro a ha
        simp only [initAllAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          refine ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ _ _ h; cases h),
                  (by intro _ _ _ _ h; cases h), (by intro _ h; cases h)⟩
      cases hStep with
      | all hLe =>
          obtain ⟨rfl, rfl, rfl, he, rfl⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe)
          have he' : _ = embedProgram prog := eAll_inj he
          subst he'
          have hSub : (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) -
              Multiset.ofList [aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eAll (embedProgram prog)) (mkQuote doneBody)] =
              Multiset.ofList [aOpen pRoot (nSucc nZero)] := by
            apply multiset_sub_eq_of_eq_add
            rw [Multiset.coe_add]; rfl
          have hM' : (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) -
              Multiset.ofList [aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eAll (embedProgram prog)) (mkQuote doneBody)] +
              Multiset.ofList [aOpen (pC (pN pRoot)) (nSucc nZero), aAcc (pC (pN pRoot)) vNil,
                aThen (pC (pN pRoot)) pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody),
                aEv (pC (pN pRoot)) (bodyPath cfg (pN pRoot)) (worldOf s₀ [] []) (embedProgram prog) (mkQuote gotBody)] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm ([BranchItem.eval (bodyPath cfg (pN pRoot)) s₀ [] [] prog] : List (BItem)).length),
                aAcc topChildScope (listToVal (([] : List (WorldResult State Answer Intent)).map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                Multiset.ofList (([BranchItem.eval (bodyPath cfg (pN pRoot)) s₀ [] [] prog] : List (BItem)).map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, Multiset.coe_add, Multiset.coe_add]; rfl
          rw [hM']
          refine ⟨AllPhase.running [.eval (bodyPath cfg (pN pRoot)) s₀ [] [] prog] [] (by simp [BranchItem.results]), ?_⟩
          rw [allMeasure_running, allMeasure_start]
          simp [itemsFuel, BranchItem.fuel]
      | value hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | call hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_add_left_head hLe); cases he
      | both hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | empty hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | one hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | write _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | intent _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | emit _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | readProg _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyAll _ _ _ _ _ (mem_le_head hLe); cases he
      | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
      | close hLe => exact absurd rfl ((hNoOther _ (mem_le_third hLe)).2.1 _ _ _ _ _)
      | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _)
      | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.2.1 _ _ _ _)
      | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
      | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
      | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.1 _ _ _ _ _)
      | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _)
  | running items acc hPerm =>
      let F : Multiset GAtom := Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aAcc topChildScope (listToVal (acc.map worldResultToVal)),
        aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)]
      let B : Multiset GAtom := Multiset.ofList (items.map (BranchItem.toAtom topChildScope))
      have hEvIn : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ F + B →
          ∃ st revInts tr sub,
            BranchItem.eval p st revInts tr sub ∈ items ∧ s = topChildScope ∧
            w = worldOf st revInts tr ∧ e = embedProgram sub ∧ k = gotBody := by
        intro s p w e k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, hit, hEq⟩ := hB
          obtain ⟨st, revInts, tr, sub, rfl, rfl, rfl, rfl, hk⟩ := branchItem_toAtom_eq_aEv hEq
          exact ⟨st, revInts, tr, sub, hit, rfl, rfl, rfl, mkQuote_inj hk⟩
      have hGotIn : ∀ s w v, aGot s w v ∈ F + B →
          ∃ r, BranchItem.got r ∈ items ∧ s = topChildScope ∧
            w = worldOf r.state r.intents.reverse r.branch ∧ v = worldResultToVal r := by
        intro s w v hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, hit, hEq⟩ := hB
          obtain ⟨r, rfl, rfl, rfl, rfl⟩ := branchItem_toAtom_eq_aGot hEq
          exact ⟨r, hit, rfl, rfl, rfl⟩
      have hNoFirst : ∀ s t p k, aFirst s t p k ∉ F + B := by
        intro s t p k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact branchItem_toAtom_ne_aFirst it hEq
      have hNoShut : ∀ s, aShut s ∉ F + B := by
        intro s hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact branchItem_toAtom_ne_aShut it hEq
      have hOpenChild : ∀ n, aOpen topChildScope n ∈ F + B → n = natToTerm items.length := by
        intro n hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h1 | h2 | h3 | h4
          · exact absurd (aOpen_inj h1).1.symm root_ne_childScope
          · exact (aOpen_inj h2).2
          · cases h3
          · cases h4
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact absurd hEq (branchItem_toAtom_ne_aOpen it)
      have hAccChild : ∀ l, aAcc topChildScope l ∈ F + B → l = listToVal (acc.map worldResultToVal) := by
        intro l hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h1 | h2 | h3 | h4
          · cases h1
          · cases h2
          · exact (aAcc_inj h3).2
          · cases h4
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact absurd hEq (branchItem_toAtom_ne_aAcc it)
      have hThenIn : ∀ s t p w k, aThen s t p w (mkQuote k) ∈ F + B →
          s = topChildScope ∧ t = pRoot ∧ p = pN pRoot ∧ w = worldOf s₀ [] [] ∧ k = doneBody := by
        intro s t p w k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h1 | h2 | h3 | h4
          · cases h1
          · cases h2
          · cases h3
          · obtain ⟨hs, ht, hp, hw, hk⟩ := aThen_inj h4
            exact ⟨hs, ht, hp, hw, mkQuote_inj hk⟩
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact absurd hEq (branchItem_toAtom_ne_aThen it)
      cases hStep with
      | value hLe =>
          obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          exact absurd he.symm (embedProgram_ne_eVal sub _)
      | letStep hLe =>
          obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          exact absurd he.symm (embedProgram_ne_eLet sub _ _)
      | call hLe =>
          obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_add_left_head hLe)
          exact absurd he.symm (embedProgram_ne_eCall sub _ _)
      | empty hLe =>
          obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          exact absurd he.symm (embedProgram_ne_eEmpty sub)
      | all hLe =>
          obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          exact absurd he.symm (embedProgram_ne_eAll sub _)
      | one hLe =>
          obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          exact absurd he.symm (embedProgram_ne_eOne sub _)
      | win hLe => exact absurd (mem_le_second hLe) (hNoFirst _ _ _ _)
      | nothing hLe => exact absurd (mem_le_second hLe) (hNoFirst _ _ _ _)
      | drop hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | late hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | shutThen _ hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | shutFirst _ hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | @both s p st ints tr a b k n hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨l, r, rfl, rfl, rfl⟩ := embedProgram_eq_eBoth_iff.mp he.symm
          have hn : n = natToTerm items.length := hOpenChild n (mem_le_second hLe)
          subst hn
          let it : BItem := .eval p stV revInts trV (.choose l r)
          let rest := items.erase it
          let itL : BItem := .eval (pL p) stV revInts (false :: trV) l
          let itR : BItem := .eval (pR p) stV revInts (true :: trV) r
          let items' := itL :: itR :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length + 1 := by
            have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results ++ acc).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm
                (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, itL, itR, BranchItem.results, List.append_assoc]
            rw [hEq1]
            exact (hFM.symm.append_right acc).trans hPerm
          let oR : GAtom := aOpen pRoot (nSucc nZero)
          let oOld : GAtom := aOpen topChildScope (natToTerm items.length)
          let oNew : GAtom := aOpen topChildScope (natToTerm items'.length)
          let acA : GAtom := aAcc topChildScope (listToVal (acc.map worldResultToVal))
          let thA : GAtom := aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)
          let xOld : GAtom := it.toAtom topChildScope
          let xL : GAtom := itL.toAtom topChildScope
          let xR : GAtom := itR.toAtom topChildScope
          let Rrest : Multiset GAtom := Multiset.ofList (rest.map (BranchItem.toAtom topChildScope))
          have hB : B = Multiset.ofList [xOld] + Rrest := by
            change Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) = _
            rw [Multiset.coe_add]
            exact Multiset.coe_eq_coe.mpr (hPermIt.map (BranchItem.toAtom topChildScope))
          have hSub : F + B - Multiset.ofList [xOld, oOld] = Multiset.ofList [oR, acA, thA] + Rrest := by
            apply multiset_sub_eq_of_eq_add
            change Multiset.ofList [oR, oOld, acA, thA] + B = Multiset.ofList [oR, acA, thA] + Rrest + Multiset.ofList [xOld, oOld]
            rw [hB]
            have h1 : Multiset.ofList [oR, oOld, acA, thA] + (Multiset.ofList [xOld] + Rrest) =
                Multiset.ofList [oR, oOld, acA, thA, xOld] + Rrest := by
              rw [← add_assoc, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, acA, thA] + Rrest + Multiset.ofList [xOld, oOld] =
                Multiset.ofList [oR, acA, thA, xOld, oOld] + Rrest := by
              rw [add_right_comm, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            apply Multiset.coe_eq_coe.mpr
            exact List.Perm.cons oR (List.perm_append_singleton oOld [acA, thA, xOld]).symm
          have hBagEq : F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew, xL, xR] =
              Multiset.ofList [oR, oNew, acA, thA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub]
            have h1 : Multiset.ofList [oR, acA, thA] + Rrest + Multiset.ofList [oNew, xL, xR] =
                Multiset.ofList [oR, acA, thA, oNew, xL, xR] + Rrest := by
              rw [add_right_comm, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, oNew, acA, thA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) =
                Multiset.ofList [oR, oNew, acA, thA, xL, xR] + Rrest := by
              change Multiset.ofList [oR, oNew, acA, thA] + Multiset.ofList ([xL, xR] ++ rest.map (BranchItem.toAtom topChildScope)) = _
              rw [← Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            apply Multiset.coe_eq_coe.mpr
            exact List.Perm.cons oR ((List.Perm.cons acA (List.Perm.swap oNew thA [xL, xR])).trans
              (List.Perm.swap oNew acA [thA, xL, xR]))
          have hoNew : (nSucc (natToTerm items.length) : GNat) = natToTerm items'.length := by
            rw [hLen]; rfl
          have hGoalEq : F + B - Multiset.ofList [aEv topChildScope p (worldOf stV revInts trV)
                (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody),
                aOpen topChildScope (natToTerm items.length)] +
              Multiset.ofList [aOpen topChildScope (nSucc (natToTerm items.length)),
                aEv topChildScope (pL p) (mkWorld (stLit stV) (intentsToTerm revInts) (trL (traceToTerm trV))) (embedProgram l) (mkQuote gotBody),
                aEv topChildScope (pR p) (mkWorld (stLit stV) (intentsToTerm revInts) (trR (traceToTerm trV))) (embedProgram r) (mkQuote gotBody)] =
              Multiset.ofList [oR, oNew, acA, thA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hoNew]; exact hBagEq
          change AllPhase cfg prog s₀ (F + B - Multiset.ofList [aEv topChildScope p (worldOf stV revInts trV)
                (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody),
                aOpen topChildScope (natToTerm items.length)] +
              Multiset.ofList [aOpen topChildScope (nSucc (natToTerm items.length)),
                aEv topChildScope (pL p) (mkWorld (stLit stV) (intentsToTerm revInts) (trL (traceToTerm trV))) (embedProgram l) (mkQuote gotBody),
                aEv topChildScope (pR p) (mkWorld (stLit stV) (intentsToTerm revInts) (trR (traceToTerm trV))) (embedProgram r) (mkQuote gotBody)]) ∧
            allMeasure cfg prog s₀ (F + B - Multiset.ofList [aEv topChildScope p (worldOf stV revInts trV)
                (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody),
                aOpen topChildScope (natToTerm items.length)] +
              Multiset.ofList [aOpen topChildScope (nSucc (natToTerm items.length)),
                aEv topChildScope (pL p) (mkWorld (stLit stV) (intentsToTerm revInts) (trL (traceToTerm trV))) (embedProgram l) (mkQuote gotBody),
                aEv topChildScope (pR p) (mkWorld (stLit stV) (intentsToTerm revInts) (trR (traceToTerm trV))) (embedProgram r) (mkQuote gotBody)]) <
              allMeasure cfg prog s₀ (F + B)
          rw [hGoalEq]
          refine ⟨AllPhase.running items' acc hPerm', ?_⟩
          dsimp only [oR, oNew, acA, thA]
          rw [allMeasure_running, allMeasure_running]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, itL, itR, BranchItem.fuel, progFuel]
          omega
      | @write s p st st' ints tr e k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨stNew, next, rfl, rfl, rfl⟩ := embedProgram_eq_eWrite_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.write stNew next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) stNew revInts trV next
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by
            have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results ++ acc).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', BranchItem.results]
            rw [hEq1]; exact (hFM.symm.append_right acc).trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm items'.length),
                aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          change AllPhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope]) ∧
            allMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope]) < allMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨AllPhase.running items' acc hPerm', ?_⟩
          rw [allMeasure_running, allMeasure_running]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @intent s p st ints tr req e k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨reqV, next, rfl, rfl, rfl⟩ := embedProgram_eq_eIntent_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.intent reqV next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) stV (reqV :: revInts) trV next
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by
            have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results ++ acc).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', BranchItem.results]
            rw [hEq1]; exact (hFM.symm.append_right acc).trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm items'.length),
                aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          change AllPhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope]) ∧
            allMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope]) < allMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨AllPhase.running items' acc hPerm', ?_⟩
          rw [allMeasure_running, allMeasure_running]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @emit s p st ints tr a k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨ans, rfl, rfl⟩ := embedProgram_eq_eEmit_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.pure ans)
          let rRes : WorldResult State Answer Intent := ⟨trV, ans, stV, revInts.reverse⟩
          let rest := items.erase it
          let it' : BItem := .got rRes
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by
            have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results ++ acc).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', rRes, BranchItem.results]
            rw [hEq1]; exact (hFM.symm.append_right acc).trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hGotAtom : inst4 gotBody topChildScope (pN p) (worldOf stV revInts trV)
              (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts)) =
              it'.toAtom topChildScope := by
            simp [it', BranchItem.toAtom, worldResultToVal, worldOf, rRes]
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm items'.length),
                aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          have hStepEq : F + B - Multiset.ofList [aEv topChildScope p (mkWorld (stLit stV) (intentsToTerm revInts) (traceToTerm trV))
                (eEmit (vAns ans)) (mkQuote gotBody)] +
              Multiset.ofList [inst4 gotBody topChildScope (pN p) (mkWorld (stLit stV) (intentsToTerm revInts) (traceToTerm trV))
                (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts))] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm items'.length),
                aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            change F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [inst4 gotBody topChildScope (pN p) (worldOf stV revInts trV)
                (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts))] = _
            rw [hGotAtom]; exact hBagEq
          rw [hStepEq]
          refine ⟨AllPhase.running items' acc hPerm', ?_⟩
          rw [allMeasure_running, allMeasure_running]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @readProg s p st ints tr next k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨hst, rfl, rfl⟩ := mkWorld_inj hw
          have hstEq : st = stV := stLit_inj hst
          subst hstEq
          have hsubEq : sub = .read next := embedProgram_eq_eReadProg_iff.mp he.symm
          subst hsubEq
          let it : BItem := .eval p st revInts trV (.read next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) st revInts trV (next st)
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by
            have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results ++ acc).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', BranchItem.results]
            rw [hEq1]; exact (hFM.symm.append_right acc).trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm items'.length),
                aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          change AllPhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope]) ∧
            allMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [it'.toAtom topChildScope]) < allMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨AllPhase.running items' acc hPerm', ?_⟩
          rw [allMeasure_running, allMeasure_running]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @keep s t p w w' v l k n hLe =>
          obtain ⟨r, hHit, rfl, rfl, rfl⟩ := hGotIn _ _ _ (mem_le_add_left_head hLe)
          have hn : nSucc n = natToTerm items.length := hOpenChild _ (mem_le_add_left_second hLe)
          have hl : l = listToVal (acc.map worldResultToVal) := hAccChild _ (mem_le_add_left_third hLe)
          subst hl
          let it : BItem := .got r
          let rest := items.erase it
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items.length = rest.length + 1 := by simpa using hPermIt.length_eq
          have hn' : n = natToTerm rest.length := by
            rw [hLen] at hn
            exact (Args.cons.inj (eq_of_heq (Term.op.inj hn).2)).1
          subst hn'
          have hPerm' : (rest.flatMap BranchItem.results ++ r :: acc).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (r :: rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons, it, BranchItem.results] using flatMap_perm (f := BranchItem.results) hPermIt
            have hMid : (rest.flatMap BranchItem.results ++ r :: acc).Perm ((r :: rest.flatMap BranchItem.results) ++ acc) :=
              List.perm_middle
            exact (hMid.trans (hFM.symm.append_right acc)).trans hPerm
          let oR : GAtom := aOpen pRoot (nSucc nZero)
          let oOld : GAtom := aOpen topChildScope (nSucc (natToTerm rest.length))
          let oNew : GAtom := aOpen topChildScope (natToTerm rest.length)
          let acOld : GAtom := aAcc topChildScope (listToVal (acc.map worldResultToVal))
          let acNew : GAtom := aAcc topChildScope (vCons (worldResultToVal r) (listToVal (acc.map worldResultToVal)))
          let thA : GAtom := aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)
          let xGot : GAtom := it.toAtom topChildScope
          let Rrest : Multiset GAtom := Multiset.ofList (rest.map (BranchItem.toAtom topChildScope))
          have hB : B = Multiset.ofList [xGot] + Rrest := by
            change Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) = _
            rw [Multiset.coe_add]
            exact Multiset.coe_eq_coe.mpr (hPermIt.map (BranchItem.toAtom topChildScope))
          have hF : F = Multiset.ofList [oR, oOld, acOld, thA] := by
            simp only [F, oR, oOld, acOld, thA, hLen, natToTerm]
          have hSub : F + B - Multiset.ofList [xGot, oOld, acOld] = Multiset.ofList [oR, thA] + Rrest := by
            apply multiset_sub_eq_of_eq_add
            rw [hF, hB]
            have h1 : Multiset.ofList [oR, oOld, acOld, thA] + (Multiset.ofList [xGot] + Rrest) =
                Multiset.ofList [oR, oOld, acOld, thA, xGot] + Rrest := by
              rw [← add_assoc, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, thA] + Rrest + Multiset.ofList [xGot, oOld, acOld] =
                Multiset.ofList [oR, thA, xGot, oOld, acOld] + Rrest := by
              rw [add_right_comm, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            apply Multiset.coe_eq_coe.mpr
            exact List.Perm.cons oR ((List.perm_append_singleton oOld [acOld, thA, xGot]).symm.trans
              ((List.perm_append_singleton acOld [thA, xGot, oOld]).symm.trans
                (List.Perm.refl _)))
          have hBagEq : F + B - Multiset.ofList [xGot, oOld, acOld] + Multiset.ofList [oNew, acNew] =
              Multiset.ofList [oR, oNew, acNew, thA] + Rrest := by
            rw [hSub]
            have h1 : Multiset.ofList [oR, thA] + Rrest + Multiset.ofList [oNew, acNew] =
                Multiset.ofList [oR, thA, oNew, acNew] + Rrest := by
              rw [add_right_comm, Multiset.coe_add]; rfl
            rw [h1]; congr 1
            apply Multiset.coe_eq_coe.mpr
            exact List.Perm.cons oR (List.perm_append_singleton thA [oNew, acNew]).symm
          change AllPhase cfg prog s₀ (F + B - Multiset.ofList [xGot, oOld, acOld] + Multiset.ofList [oNew, acNew]) ∧
            allMeasure cfg prog s₀ (F + B - Multiset.ofList [xGot, oOld, acOld] + Multiset.ofList [oNew, acNew]) <
              allMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨AllPhase.running rest (r :: acc) hPerm', ?_⟩
          dsimp only [oR, oNew, acNew, thA, Rrest]
          change allMeasure cfg prog s₀ (Multiset.ofList [aOpen pRoot (nSucc nZero),
              aOpen topChildScope (natToTerm rest.length),
              aAcc topChildScope (listToVal ((r :: acc).map worldResultToVal)),
              aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
              Multiset.ofList (rest.map (BranchItem.toAtom topChildScope))) < _
          rw [allMeasure_running, allMeasure_running]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [hFuel, it, BranchItem.fuel]
          omega
      | @close s t p w l k hLe =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hThenIn _ _ _ _ _ (mem_le_third hLe)
          have hZero : nZero = natToTerm items.length := hOpenChild _ (mem_le_head hLe)
          have hl : l = listToVal (acc.map worldResultToVal) := hAccChild _ (mem_le_second hLe)
          subst hl
          have hNil : items = [] := by
            cases items with
            | nil => rfl
            | cons _ _ => cases hZero
          subst hNil
          have hPermDone : acc.Perm (runWorlds prog s₀) := by simpa using hPerm
          let oR : GAtom := aOpen pRoot (nSucc nZero)
          let oZ : GAtom := aOpen topChildScope nZero
          let acA : GAtom := aAcc topChildScope (listToVal (acc.map worldResultToVal))
          let thA : GAtom := aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)
          have hSub : F + B - Multiset.ofList [oZ, acA, thA] = Multiset.ofList [oR] := by
            apply multiset_sub_eq_of_eq_add
            have hFB : F + B = Multiset.ofList [oR, oZ, acA, thA] := by
              change Multiset.ofList [oR, oZ, acA, thA] + Multiset.ofList [] = _
              rw [Multiset.coe_nil, add_zero]
            rw [hFB, Multiset.coe_add]; rfl
          have hBagEq : F + B - Multiset.ofList [oZ, acA, thA] +
              Multiset.ofList [inst4 doneBody pRoot (pN (pN pRoot)) (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] =
              Multiset.ofList [oR, aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] := by
            rw [hSub, inst4_doneBody, Multiset.coe_add]; rfl
          change AllPhase cfg prog s₀ (F + B - Multiset.ofList [oZ, acA, thA] +
              Multiset.ofList [inst4 doneBody pRoot (pN (pN pRoot)) (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))]) ∧
            allMeasure cfg prog s₀ (F + B - Multiset.ofList [oZ, acA, thA] +
              Multiset.ofList [inst4 doneBody pRoot (pN (pN pRoot)) (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))]) <
              allMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨AllPhase.done acc hPermDone, ?_⟩
          rw [allMeasure_done, allMeasure_running]
          omega
  | done acc hPerm =>
      have hNo : ∀ a : GAtom, a ∈ (Multiset.ofList [aOpen pRoot (nSucc nZero),
            aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] : Multiset GAtom) →
          (∀ s p w e k, a ≠ aEv s p w e k) ∧ (∀ s w v, a ≠ aGot s w v) ∧
          (∀ s t p w k, a ≠ aThen s t p w k) ∧ (∀ s t p k, a ≠ aFirst s t p k) := by
        intro a ha
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          refine ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
                  (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
      cases hStep with
      | value hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | letStep hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | call hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
      | both hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | empty hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | all hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | keep hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.1 _ _ _)
      | close hLe => exact absurd rfl ((hNo _ (mem_le_third hLe)).2.2.1 _ _ _ _ _)
      | one hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | win hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).2.1 _ _ _)
      | nothing hLe => exact absurd rfl ((hNo _ (mem_le_second hLe)).2.2.2 _ _ _ _)
      | drop hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
      | late hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.1 _ _ _)
      | shutThen _ hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _ _)
      | shutFirst _ hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.2.2 _ _ _ _)
      | write _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | intent _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | emit _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
      | readProg _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)

/-- A state in `AllPhase` is terminal iff it is in the `done` phase. -/
theorem all_terminal_iff_done {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (prog : EffectProg State Answer Intent) (s₀ : State)
    {M : Multiset GAtom} (hInv : AllPhase cfg prog s₀ M) :
    (∀ M', ¬ CtrlStep cfg M M') ↔
      ∃ acc : List (WorldResult State Answer Intent), acc.Perm (runWorlds prog s₀) ∧
        M = Multiset.ofList [aOpen pRoot (nSucc nZero),
          aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))] := by
  constructor
  · intro hTerm
    cases hInv with
    | start =>
        have hLe : Multiset.ofList [aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eAll (embedProgram prog)) (mkQuote doneBody)] ≤
            Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) := by
          rw [Multiset.le_iff_exists_add]
          exact ⟨Multiset.ofList [aOpen pRoot (nSucc nZero)], by rw [add_comm, Multiset.coe_add]; rfl⟩
        exact absurd (CtrlStep.all (cfg := cfg) hLe) (hTerm _)
    | running items acc hPerm =>
        cases items with
        | nil =>
            have hLe : Multiset.ofList [aOpen topChildScope nZero,
                aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] ≤
                Multiset.ofList [aOpen pRoot (nSucc nZero),
                  aOpen topChildScope (natToTerm ([] : List BItem).length),
                  aAcc topChildScope (listToVal (acc.map worldResultToVal)),
                  aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)] +
                  Multiset.ofList (([] : List BItem).map (BranchItem.toAtom topChildScope)) := by
              rw [Multiset.le_iff_exists_add]
              refine ⟨Multiset.ofList [aOpen pRoot (nSucc nZero)], ?_⟩
              simp only [List.length_nil, List.map_nil, Multiset.coe_nil, add_zero, natToTerm]
              rw [add_comm, Multiset.coe_add]; rfl
            exact absurd (CtrlStep.close (cfg := cfg) hLe) (hTerm _)
        | cons hd tl =>
            cases hd with
            | got r =>
                let oR : GAtom := aOpen pRoot (nSucc nZero)
                let oC : GAtom := aOpen topChildScope (nSucc (natToTerm tl.length))
                let acA : GAtom := aAcc topChildScope (listToVal (acc.map worldResultToVal))
                let thA : GAtom := aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)
                let xG : GAtom := aGot topChildScope (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
                let Rtl : Multiset GAtom := Multiset.ofList (tl.map (BranchItem.toAtom topChildScope))
                have hLe : Multiset.ofList [xG, oC, acA] + Multiset.ofList [thA] ≤
                    Multiset.ofList [oR, oC, acA, thA] + Multiset.ofList (xG :: tl.map (BranchItem.toAtom topChildScope)) := by
                  rw [Multiset.le_iff_exists_add]
                  refine ⟨Multiset.ofList [oR] + Rtl, ?_⟩
                  have hL : Multiset.ofList [oR, oC, acA, thA] + Multiset.ofList (xG :: tl.map (BranchItem.toAtom topChildScope)) =
                      Multiset.ofList [oR, oC, acA, thA, xG] + Rtl := by
                    rw [← multiset_add_singleton_cons xG, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                  have hR : Multiset.ofList [xG, oC, acA] + Multiset.ofList [thA] + (Multiset.ofList [oR] + Rtl) =
                      Multiset.ofList [xG, oC, acA, thA, oR] + Rtl := by
                    rw [Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
                  rw [hL, hR]; congr 1
                  apply Multiset.coe_eq_coe.mpr
                  exact (List.perm_append_singleton xG [oR, oC, acA, thA]).trans
                    (List.Perm.cons xG (List.perm_append_singleton oR [oC, acA, thA]).symm)
                exact absurd (CtrlStep.keep (cfg := cfg) hLe) (hTerm _)
            | eval p st revInts tr sub =>
                cases sub with
                | pure a =>
                    exact absurd (CtrlStep.emit (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
                | choose l r =>
                    let oR : GAtom := aOpen pRoot (nSucc nZero)
                    let oC : GAtom := aOpen topChildScope (natToTerm (tl.length + 1))
                    let acA : GAtom := aAcc topChildScope (listToVal (acc.map worldResultToVal))
                    let thA : GAtom := aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)
                    let xE : GAtom := aEv topChildScope p (worldOf st revInts tr) (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody)
                    let Rtl : Multiset GAtom := Multiset.ofList (tl.map (BranchItem.toAtom topChildScope))
                    have hLe : Multiset.ofList [xE, oC] ≤
                        Multiset.ofList [oR, oC, acA, thA] + Multiset.ofList (xE :: tl.map (BranchItem.toAtom topChildScope)) := by
                      rw [Multiset.le_iff_exists_add]
                      refine ⟨Multiset.ofList [oR, acA, thA] + Rtl, ?_⟩
                      have hL : Multiset.ofList [oR, oC, acA, thA] + Multiset.ofList (xE :: tl.map (BranchItem.toAtom topChildScope)) =
                          Multiset.ofList [oR, oC, acA, thA, xE] + Rtl := by
                        rw [← multiset_add_singleton_cons xE, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                      have hR : Multiset.ofList [xE, oC] + (Multiset.ofList [oR, acA, thA] + Rtl) =
                          Multiset.ofList [xE, oC, oR, acA, thA] + Rtl := by
                        rw [← add_assoc, Multiset.coe_add]; rfl
                      rw [hL, hR]; congr 1
                      apply Multiset.coe_eq_coe.mpr
                      exact (List.perm_append_singleton xE [oR, oC, acA, thA]).trans
                        (List.Perm.cons xE (List.Perm.swap oC oR [acA, thA]))
                    exact absurd (CtrlStep.both (cfg := cfg) hLe) (hTerm _)
                | read next =>
                    exact absurd (CtrlStep.readProg (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
                | write st' next =>
                    exact absurd (CtrlStep.write (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
                | intent req next =>
                    exact absurd (CtrlStep.intent (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
    | done acc hPerm => exact ⟨acc, hPerm, rfl⟩
  · rintro ⟨acc, hPerm, rfl⟩ M' hStep
    have hlt := (all_step_preserves prog s₀ (AllPhase.done acc hPerm) hStep).2
    rw [allMeasure_done] at hlt
    omega

/-- **Main Theorem 1A (Termination & Exact Multiset Soundness of `all` vs `runWorlds`)**:
For EVERY `prog : ContextualEffectHandlers.Program State Answer Intent`, EVERY
initial state `s₀`, and EVERY `cfg` with `cfg.withEffects = true`:
1. Every `CtrlStep` run from `initAllAtoms s₀ prog` terminates in at most `progFuel prog s₀ + 3` steps;
2. Every terminal reachable `RuleSyntax.Transition` space delivers
   `aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))`
   with `acc.Perm (runWorlds prog s₀)`—preserving every branch's trace, answer,
   private final state, and deferred intents while leaving parent state `s₀` untouched! -/
theorem all_soundness_and_termination {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (prog : EffectProg State Answer Intent) (s₀ : State) :
    (∀ k M', StepN (CtrlStep cfg) k (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog)) M' →
        k ≤ progFuel prog s₀ + 3) ∧
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState (initAllAtoms (Fn := Fn) s₀ prog)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st' st'') →
      ∃ acc : List (WorldResult State Answer Intent), acc.Perm (runWorlds prog s₀) ∧
        CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aDone (worldOf s₀ [] []) (listToVal (acc.map worldResultToVal))])) := by
  have hBT := bounded_termination_of_measure (AllPhase (Fn := Fn) cfg prog s₀) (allMeasure (Fn := Fn) cfg prog s₀)
    (fun _ _ hI hS => all_step_preserves prog s₀ hI hS)
  refine ⟨?_, ?_⟩
  · intro k M' hRun
    have hk := (hBT.1 k _ M' .start hRun).1
    rw [allMeasure_start] at hk
    exact hk
  · intro st' hRun hTermRS
    obtain ⟨M', hCtrl, hCarry⟩ := ruleSyntax_to_ctrlRun (carriesBag_ctrlState (initAllAtoms (Fn := Fn) s₀ prog)) hRun
    have hPreserve : ∀ {M₂},
        Relation.ReflTransGen (CtrlStep cfg) (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog)) M₂ →
        AllPhase cfg prog s₀ M₂ := by
      intro M₂ hR
      induction hR with
      | refl => exact .start
      | tail _ hStep ih => exact (all_step_preserves prog s₀ ih hStep).1
    have hInv' : AllPhase cfg prog s₀ M' := hPreserve hCtrl
    have hTermCtrl : ∀ M'', ¬ CtrlStep cfg M' M'' :=
      (ruleSyntax_terminal_iff_ctrl hCarry).mp hTermRS
    obtain ⟨acc, hPerm, rfl⟩ := (all_terminal_iff_done hEff prog s₀ hInv').mp hTermCtrl
    exact ⟨acc, hPerm, hCarry⟩

/-- Shared completeness engine: expand any single `aEv s p (worldOf st revInts tr) (embedProgram prog) (mkQuote gotBody)`
against ambient bag `R` and counter `aOpen s (openBase + 1)` into all `aGot` atoms for
`runWorldsRev prog st revInts tr` (updating the counter to `openBase + |runWorldsRev ...|`). -/
theorem expand_eval_to_gots {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (s : GPath) (prog : EffectProg State Answer Intent) :
    ∀ (R : Multiset GAtom) (openBase : Nat) (p : GPath) (st : State) (revInts : List Intent) (tr : List Bool),
      Relation.ReflTransGen (CtrlStep cfg)
        (R + Multiset.ofList [aOpen s (natToTerm (openBase + 1)),
          aEv s p (worldOf st revInts tr) (embedProgram prog) (mkQuote gotBody)])
        (R + Multiset.ofList [aOpen s (natToTerm (openBase + (runWorldsRev prog st revInts tr).length))] +
          Multiset.ofList ((runWorldsRev prog st revInts tr).map (fun r => BranchItem.toAtom s (.got r)))) := by
  induction prog with
  | pure a =>
      intro R openBase p st revInts tr
      apply Relation.ReflTransGen.single
      let evA : GAtom := aEv s p (worldOf st revInts tr) (eEmit (vAns a)) (mkQuote gotBody)
      let opA : GAtom := aOpen s (natToTerm (openBase + 1))
      have hSplit : R + Multiset.ofList [opA, evA] = R + Multiset.ofList [opA] + Multiset.ofList [evA] := by
        rw [add_assoc, Multiset.coe_add]; rfl
      have hLe : Multiset.ofList [evA] ≤ R + Multiset.ofList [opA, evA] := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have hStep := CtrlStep.emit (cfg := cfg) hEff hLe
      have hSub : R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] = R + Multiset.ofList [opA] := by
        rw [hSplit, add_tsub_cancel_right]
      have hOut : inst4 gotBody s (pN p) (worldOf st revInts tr)
          (vWorld (traceToTerm tr) (vAns a) (stLit st) (intentsToTerm revInts)) =
          BranchItem.toAtom s (.got ⟨tr, a, st, revInts.reverse⟩) := by
        simp [BranchItem.toAtom, worldResultToVal, worldOf]
      change CtrlStep cfg (R + Multiset.ofList [opA, evA])
        (R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] +
          Multiset.ofList [inst4 gotBody s (pN p) (worldOf st revInts tr)
            (vWorld (traceToTerm tr) (vAns a) (stLit st) (intentsToTerm revInts))]) at hStep
      rw [hSub, hOut] at hStep
      simpa only [runWorldsRev_pure, List.length_singleton, List.map_cons, List.map_nil, opA, evA, embedProgram] using hStep
  | choose l r ihl ihr =>
      intro R openBase p st revInts tr
      let opA : GAtom := aOpen s (natToTerm (openBase + 1))
      let evB : GAtom := aEv s p (worldOf st revInts tr) (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody)
      let opNext : GAtom := aOpen s (natToTerm ((openBase + 1) + 1))
      let evL : GAtom := aEv s (pL p) (worldOf st revInts (false :: tr)) (embedProgram l) (mkQuote gotBody)
      let evR : GAtom := aEv s (pR p) (worldOf st revInts (true :: tr)) (embedProgram r) (mkQuote gotBody)
      have hLe : Multiset.ofList [evB, opA] ≤ R + Multiset.ofList [opA, evB] := by
        rw [Multiset.le_iff_exists_add]
        refine ⟨R, ?_⟩
        rw [add_comm R]; congr 1
        exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)
      have hBoth : CtrlStep cfg (R + Multiset.ofList [opA, evB])
          ((R + Multiset.ofList [evR]) + Multiset.ofList [opNext, evL]) := by
        have hS := CtrlStep.both (cfg := cfg) hLe
        have hSub : R + Multiset.ofList [opA, evB] - Multiset.ofList [evB, opA] = R := by
          apply multiset_sub_eq_of_eq_add
          congr 1
          exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)
        change CtrlStep cfg (R + Multiset.ofList [opA, evB])
          (R + Multiset.ofList [opA, evB] - Multiset.ofList [evB, opA] + Multiset.ofList [opNext, evL, evR]) at hS
        rw [hSub] at hS
        convert hS using 1
        rw [add_assoc]; congr 1
        rw [Multiset.coe_add]
        exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton evR [opNext, evL]).symm
      have hLeft := ihl (R + Multiset.ofList [evR]) (openBase + 1) (pL p) st revInts (false :: tr)
      let Lgot : Multiset GAtom := Multiset.ofList ((runWorldsRev l st revInts (false :: tr)).map (fun x => BranchItem.toAtom s (.got x)))
      have hRight := ihr (R + Lgot) (openBase + (runWorldsRev l st revInts (false :: tr)).length) (pR p) st revInts (true :: tr)
      have hMidEq : (R + Multiset.ofList [evR]) +
          Multiset.ofList [aOpen s (natToTerm ((openBase + 1) + (runWorldsRev l st revInts (false :: tr)).length))] + Lgot =
          (R + Lgot) + Multiset.ofList [aOpen s (natToTerm ((openBase + (runWorldsRev l st revInts (false :: tr)).length) + 1)), evR] := by
        have hNat : (openBase + 1) + (runWorldsRev l st revInts (false :: tr)).length =
            (openBase + (runWorldsRev l st revInts (false :: tr)).length) + 1 := by omega
        rw [hNat]
        have hPair : Multiset.ofList [aOpen s (natToTerm ((openBase + (runWorldsRev l st revInts (false :: tr)).length) + 1)), evR] =
            Multiset.ofList [aOpen s (natToTerm ((openBase + (runWorldsRev l st revInts (false :: tr)).length) + 1))] + Multiset.ofList [evR] :=
          (Multiset.coe_add [_] [evR]).symm
        rw [hPair]; ac_rfl
      have hEndEq : (R + Lgot) +
          Multiset.ofList [aOpen s (natToTerm ((openBase + (runWorldsRev l st revInts (false :: tr)).length) +
            (runWorldsRev r st revInts (true :: tr)).length))] +
          Multiset.ofList ((runWorldsRev r st revInts (true :: tr)).map (fun x => BranchItem.toAtom s (.got x))) =
          R + Multiset.ofList [aOpen s (natToTerm (openBase + (runWorldsRev (.choose l r) st revInts tr).length))] +
          Multiset.ofList ((runWorldsRev (.choose l r) st revInts tr).map (fun x => BranchItem.toAtom s (.got x))) := by
        rw [runWorldsRev_choose, List.length_append, List.map_append, ← Multiset.coe_add, Nat.add_assoc]
        dsimp only [Lgot]; ac_rfl
      exact Relation.ReflTransGen.head hBoth (hLeft.trans (hMidEq ▸ hRight) |>.trans (hEndEq ▸ .refl))
  | read next ih =>
      intro R openBase p st revInts tr
      let opA : GAtom := aOpen s (natToTerm (openBase + 1))
      let evA : GAtom := aEv s p (worldOf st revInts tr) (eReadProg next) (mkQuote gotBody)
      let evN : GAtom := aEv s (pN p) (worldOf st revInts tr) (embedProgram (next st)) (mkQuote gotBody)
      have hSplit : R + Multiset.ofList [opA, evA] = R + Multiset.ofList [opA] + Multiset.ofList [evA] := by
        rw [add_assoc, Multiset.coe_add]; rfl
      have hLe : Multiset.ofList [evA] ≤ R + Multiset.ofList [opA, evA] := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have hS : CtrlStep cfg (R + Multiset.ofList [opA, evA]) (R + Multiset.ofList [opA, evN]) := by
        have h := CtrlStep.readProg (cfg := cfg) hEff hLe
        have hSub : R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] = R + Multiset.ofList [opA] := by
          rw [hSplit, add_tsub_cancel_right]
        change CtrlStep cfg (R + Multiset.ofList [opA, evA]) (R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] + Multiset.ofList [evN]) at h
        rw [hSub, add_assoc, Multiset.coe_add] at h
        exact h
      simpa only [runWorldsRev_read, opA, evA, embedProgram] using Relation.ReflTransGen.head hS (ih st R openBase (pN p) st revInts tr)
  | write st' next ih =>
      intro R openBase p st revInts tr
      let opA : GAtom := aOpen s (natToTerm (openBase + 1))
      let evA : GAtom := aEv s p (worldOf st revInts tr) (eWrite (stLit st') (embedProgram next)) (mkQuote gotBody)
      let evN : GAtom := aEv s (pN p) (worldOf st' revInts tr) (embedProgram next) (mkQuote gotBody)
      have hSplit : R + Multiset.ofList [opA, evA] = R + Multiset.ofList [opA] + Multiset.ofList [evA] := by
        rw [add_assoc, Multiset.coe_add]; rfl
      have hLe : Multiset.ofList [evA] ≤ R + Multiset.ofList [opA, evA] := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have hS : CtrlStep cfg (R + Multiset.ofList [opA, evA]) (R + Multiset.ofList [opA, evN]) := by
        have h := CtrlStep.write (cfg := cfg) hEff hLe
        have hSub : R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] = R + Multiset.ofList [opA] := by
          rw [hSplit, add_tsub_cancel_right]
        change CtrlStep cfg (R + Multiset.ofList [opA, evA]) (R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] + Multiset.ofList [evN]) at h
        rw [hSub, add_assoc, Multiset.coe_add] at h
        exact h
      simpa only [runWorldsRev_write, opA, evA, embedProgram] using Relation.ReflTransGen.head hS (ih R openBase (pN p) st' revInts tr)
  | intent req next ih =>
      intro R openBase p st revInts tr
      let opA : GAtom := aOpen s (natToTerm (openBase + 1))
      let evA : GAtom := aEv s p (worldOf st revInts tr) (eIntent (intentLit req) (embedProgram next)) (mkQuote gotBody)
      let evN : GAtom := aEv s (pN p) (worldOf st (req :: revInts) tr) (embedProgram next) (mkQuote gotBody)
      have hSplit : R + Multiset.ofList [opA, evA] = R + Multiset.ofList [opA] + Multiset.ofList [evA] := by
        rw [add_assoc, Multiset.coe_add]; rfl
      have hLe : Multiset.ofList [evA] ≤ R + Multiset.ofList [opA, evA] := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have hS : CtrlStep cfg (R + Multiset.ofList [opA, evA]) (R + Multiset.ofList [opA, evN]) := by
        have h := CtrlStep.intent (cfg := cfg) hEff hLe
        have hSub : R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] = R + Multiset.ofList [opA] := by
          rw [hSplit, add_tsub_cancel_right]
        change CtrlStep cfg (R + Multiset.ofList [opA, evA]) (R + Multiset.ofList [opA, evA] - Multiset.ofList [evA] + Multiset.ofList [evN]) at h
        rw [hSub, add_assoc, Multiset.coe_add] at h
        exact h
      simpa only [runWorldsRev_intent, opA, evA, embedProgram] using Relation.ReflTransGen.head hS (ih R openBase (pN p) st (req :: revInts) tr)

private theorem keep_drain_in_order {cfg : RuleConfig} (s t p : GPath) (w0 : GWorld) (k : CBody)
    (R : Multiset GAtom) (xs acc : List (WorldResult State Answer Intent)) :
    Relation.ReflTransGen (CtrlStep cfg)
      (R + Multiset.ofList [aOpen s (natToTerm xs.length),
        aAcc s (listToVal (acc.map worldResultToVal)),
        aThen s t p w0 (mkQuote k)] +
        Multiset.ofList (xs.map (fun r => BranchItem.toAtom s (.got r))))
      (R + Multiset.ofList [aOpen s nZero,
        aAcc s (listToVal ((xs.reverse ++ acc).map worldResultToVal)),
        aThen s t p w0 (mkQuote k)]) := by
  induction xs generalizing acc with
  | nil =>
      change Relation.ReflTransGen (CtrlStep cfg)
        (R + Multiset.ofList [aOpen s nZero, aAcc s (listToVal (acc.map worldResultToVal)), aThen s t p w0 (mkQuote k)] + Multiset.ofList []) _
      rw [Multiset.coe_nil, add_zero]; exact .refl
  | cons x rest ih =>
      let oOld : GAtom := aOpen s (nSucc (natToTerm rest.length))
      let oNew : GAtom := aOpen s (natToTerm rest.length)
      let acOld : GAtom := aAcc s (listToVal (acc.map worldResultToVal))
      let acNew : GAtom := aAcc s (vCons (worldResultToVal x) (listToVal (acc.map worldResultToVal)))
      let thA : GAtom := aThen s t p w0 (mkQuote k)
      let xG : GAtom := aGot s (worldOf x.state x.intents.reverse x.branch) (worldResultToVal x)
      let Rrest : Multiset GAtom := Multiset.ofList (rest.map (fun r => BranchItem.toAtom s (.got r)))
      have hSplitSrc : R + Multiset.ofList [oOld, acOld, thA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) =
          (R + Rrest) + (Multiset.ofList [xG, oOld, acOld] + Multiset.ofList [thA]) := by
        rw [← multiset_add_singleton_cons xG]
        have hL : R + Multiset.ofList [oOld, acOld, thA] + (Rrest + Multiset.ofList [xG]) =
            (R + Rrest) + Multiset.ofList [oOld, acOld, thA, xG] := by
          have : R + Multiset.ofList [oOld, acOld, thA] + (Rrest + Multiset.ofList [xG]) =
              (R + Rrest) + (Multiset.ofList [oOld, acOld, thA] + Multiset.ofList [xG]) := by ac_rfl
          rw [this, Multiset.coe_add]; rfl
        have hR : (R + Rrest) + (Multiset.ofList [xG, oOld, acOld] + Multiset.ofList [thA]) =
            (R + Rrest) + Multiset.ofList [xG, oOld, acOld, thA] := by
          rw [Multiset.coe_add]; rfl
        rw [hL, hR]; congr 1
        exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton xG [oOld, acOld, thA])
      have hLe : Multiset.ofList [xG, oOld, acOld] + Multiset.ofList [thA] ≤
          R + Multiset.ofList [oOld, acOld, thA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) := by
        rw [hSplitSrc]; exact Multiset.le_add_left _ _
      have hStep : CtrlStep cfg
          (R + Multiset.ofList [oOld, acOld, thA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))))
          (R + Multiset.ofList [oNew, acNew, thA] + Rrest) := by
        have h := CtrlStep.keep (cfg := cfg) hLe
        have hSub : R + Multiset.ofList [oOld, acOld, thA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) -
            Multiset.ofList [xG, oOld, acOld] = R + Rrest + Multiset.ofList [thA] := by
          apply multiset_sub_eq_of_eq_add
          rw [hSplitSrc]; ac_rfl
        change CtrlStep cfg _ (R + Multiset.ofList [oOld, acOld, thA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) -
            Multiset.ofList [xG, oOld, acOld] + Multiset.ofList [oNew, acNew]) at h
        rw [hSub] at h
        convert h using 1
        have h1 : R + Rrest + Multiset.ofList [thA] + Multiset.ofList [oNew, acNew] =
            R + Multiset.ofList [thA, oNew, acNew] + Rrest := by
          have : R + Rrest + Multiset.ofList [thA] + Multiset.ofList [oNew, acNew] =
              R + (Multiset.ofList [thA] + Multiset.ofList [oNew, acNew]) + Rrest := by ac_rfl
          rw [this, Multiset.coe_add]; rfl
        rw [h1]; congr 2
        exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton thA [oNew, acNew])
      have hTail := ih (x :: acc)
      simpa only [List.reverse_cons, List.append_assoc, List.map_cons, List.length_cons,
        natToTerm, listToVal, BranchItem.toAtom, oOld, acOld, thA, xG, List.cons_append, List.nil_append] using
        Relation.ReflTransGen.head hStep hTail

/-- **Main Theorem 1B (Full Permutation Completeness of `all` vs `runWorlds`)**:
For EVERY `prog : ContextualEffectHandlers.Program State Answer Intent`, EVERY
initial state `s₀`, EVERY `cfg` with `cfg.withEffects = true`, and EVERY
permutation `L` of `runWorlds prog s₀`, there EXISTS a genuine admitted
`RuleSyntax.Transition` run terminating at the bag carrying
`aDone (worldOf s₀ [] []) (listToVal (L.map worldResultToVal))`! -/
theorem all_completeness_perm {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (prog : EffectProg State Answer Intent) (s₀ : State)
    (L : List (WorldResult State Answer Intent)) (hPerm : L.Perm (runWorlds prog s₀)) :
    ∃ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState (initAllAtoms (Fn := Fn) s₀ prog)) st' ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st' st'') ∧
      CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aDone (worldOf s₀ [] []) (listToVal (L.map worldResultToVal))]) := by
  let oR : GAtom := aOpen pRoot (nSucc nZero)
  let acNil : GAtom := aAcc topChildScope vNil
  let thA : GAtom := aThen topChildScope pRoot (pN pRoot) (worldOf s₀ [] []) (mkQuote doneBody)
  let R0 : Multiset GAtom := Multiset.ofList [oR, acNil, thA]
  -- 1. Open `all`
  have hStep1 : CtrlStep cfg (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog))
      (R0 + Multiset.ofList [aOpen topChildScope (natToTerm 1),
        aEv topChildScope (bodyPath cfg (pN pRoot)) (worldOf s₀ [] []) (embedProgram prog) (mkQuote gotBody)]) := by
    let evInit : GAtom := aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eAll (embedProgram prog)) (mkQuote doneBody)
    have hLe : Multiset.ofList [evInit] ≤ Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) := by
      rw [Multiset.le_iff_exists_add]
      exact ⟨Multiset.ofList [oR], by rw [add_comm, Multiset.coe_add]; rfl⟩
    have h := CtrlStep.all (cfg := cfg) hLe
    have hSub : (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) - Multiset.ofList [evInit] =
        Multiset.ofList [oR] := by
      apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]; rfl
    change CtrlStep cfg _ ((Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) - Multiset.ofList [evInit] +
        Multiset.ofList [aOpen topChildScope (natToTerm 1), acNil, thA,
          aEv topChildScope (bodyPath cfg (pN pRoot)) (worldOf s₀ [] []) (embedProgram prog) (mkQuote gotBody)]) at h
    rw [hSub] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    exact List.Perm.cons oR ((List.Perm.cons acNil (List.Perm.swap (aOpen topChildScope (natToTerm 1)) thA _)).trans
      (List.Perm.swap (aOpen topChildScope (natToTerm 1)) acNil _))
  -- 2. Expand all branches to `got` atoms
  have hStep2 := expand_eval_to_gots (cfg := cfg) hEff topChildScope prog R0 0
    (bodyPath cfg (pN pRoot)) s₀ [] []
  simp only [Nat.zero_add, runWorldsRev_root] at hStep2
  -- 3. Reorder the `got` multiset to `L.reverse` and drain via `keep`
  have hPermRev : (runWorlds prog s₀).Perm L.reverse := hPerm.symm.trans (List.reverse_perm L).symm
  have hLenRev : (runWorlds prog s₀).length = L.reverse.length := hPermRev.length_eq
  have hBagSwap : R0 + Multiset.ofList [aOpen topChildScope (natToTerm (runWorlds prog s₀).length)] +
      Multiset.ofList ((runWorlds prog s₀).map (fun r => BranchItem.toAtom topChildScope (.got r))) =
      Multiset.ofList [oR] +
        Multiset.ofList [aOpen topChildScope (natToTerm L.reverse.length),
          aAcc topChildScope (listToVal (([] : List (WorldResult State Answer Intent)).map worldResultToVal)),
          thA] +
        Multiset.ofList (L.reverse.map (fun r => BranchItem.toAtom topChildScope (.got r))) := by
    rw [hLenRev, Multiset.coe_eq_coe.mpr (hPermRev.map (fun r => BranchItem.toAtom topChildScope (.got r)))]
    congr 1
    change Multiset.ofList [oR, acNil, thA] + Multiset.ofList [aOpen topChildScope (natToTerm L.reverse.length)] =
      Multiset.ofList [oR] + Multiset.ofList [aOpen topChildScope (natToTerm L.reverse.length), acNil, thA]
    rw [Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    exact List.Perm.cons oR (List.perm_append_singleton (aOpen topChildScope (natToTerm L.reverse.length)) [acNil, thA])
  have hStep3 := keep_drain_in_order (cfg := cfg) topChildScope pRoot (pN pRoot) (worldOf s₀ [] [])
    doneBody (Multiset.ofList [oR]) L.reverse []
  simp only [List.reverse_reverse, List.append_nil] at hStep3
  -- 4. Close the scope
  have hStep4 : CtrlStep cfg
      (Multiset.ofList [oR] +
        Multiset.ofList [aOpen topChildScope nZero,
          aAcc topChildScope (listToVal (L.map worldResultToVal)),
          thA])
      (Multiset.ofList [oR,
        aDone (worldOf s₀ [] []) (listToVal (L.map worldResultToVal))]) := by
    have hLe : Multiset.ofList [aOpen topChildScope nZero,
        aAcc topChildScope (listToVal (L.map worldResultToVal)),
        thA] ≤
        Multiset.ofList [oR] +
          Multiset.ofList [aOpen topChildScope nZero,
            aAcc topChildScope (listToVal (L.map worldResultToVal)),
            thA] :=
      Multiset.le_add_left _ _
    have h := CtrlStep.close (cfg := cfg) hLe
    convert h using 1
    rw [add_tsub_cancel_right, inst4_doneBody, Multiset.coe_add]; rfl
  have hCtrlRun : Relation.ReflTransGen (CtrlStep cfg) (Multiset.ofList (initAllAtoms (Fn := Fn) s₀ prog))
      (Multiset.ofList [oR,
        aDone (worldOf s₀ [] []) (listToVal (L.map worldResultToVal))]) :=
    Relation.ReflTransGen.head hStep1
      (hStep2.trans (hBagSwap ▸ hStep3) |>.tail hStep4)
  obtain ⟨st', hRS, hCarry⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState (initAllAtoms (Fn := Fn) s₀ prog)) hCtrlRun
  have hTermCtrl : ∀ M'', ¬ CtrlStep cfg
      (Multiset.ofList [oR,
        aDone (worldOf s₀ [] []) (listToVal (L.map worldResultToVal))]) M'' :=
    (all_terminal_iff_done hEff prog s₀ (AllPhase.done L hPerm)).mpr ⟨L, hPerm, rfl⟩
  exact ⟨st', hRS, (ruleSyntax_terminal_iff_ctrl hCarry).mpr hTermCtrl, hCarry⟩

/-! ## Part V: Exact Soundness & Full Index Reachability for `one` (`first-one-wins`) and `ContextualEffectHandlers.selectCommit`

We now prove the second core correspondence:
1. For EVERY `prog : ContextualEffectHandlers.Program State Answer Intent`,
   EVERY initial state `s₀`, and EVERY `cfg` with `cfg.withEffects = true`
   (both bare and propagated `shut`):
   - Every `CtrlStep` run from `initOneAtoms s₀ prog` terminates in at most
     `progFuel prog s₀ + 5` steps;
   - Every terminal reachable `RuleSyntax.Transition` space delivers
     `aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)`
     where `selectCommit (runWorlds prog s₀) i = some r.commit` for some
     `i < (runWorlds prog s₀).length` (only the winning branch's answer, private
     state, and deferred intents cross the commit boundary; zero loser leakage!);
   - Completeness: for EVERY valid index `i < (runWorlds prog s₀).length`, there
     EXISTS a terminal admitted `RuleSyntax.Transition` run committing to
     `selectCommit (runWorlds prog s₀) i`!
2. Failure propagation (`EmptyExpr` → `nothing`): whenever an expression inside
   `one` has zero answers across all branches, `win` NEVER fires, every run
   terminates in bounded steps, and `nothing` decrements the parent scope's
   `open` counter by 1. -/

/-- Initial bag for evaluating `one (embedProgram prog)` from state `s₀`. -/
def initOneAtoms (s₀ : State) (prog : EffectProg State Answer Intent) : List GAtom :=
  [aOpen pRoot (nSucc nZero),
   aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eOne (embedProgram prog)) (mkQuote doneBody)]

/-- Any element of `runWorlds prog s₀` realizes `selectCommit (runWorlds prog s₀) i`
at its index `i`. -/
private theorem mem_runWorlds_to_selectCommit
    (prog : EffectProg State Answer Intent) (s₀ : State)
    {r : WorldResult State Answer Intent} (hr : r ∈ runWorlds prog s₀) :
    ∃ i < (runWorlds prog s₀).length, selectCommit (runWorlds prog s₀) i = some r.commit := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i, hi, ?_⟩
  simp [selectCommit, List.getElem?_eq_getElem hi]

/-- Three-phase invariant for `one (embedProgram prog)` from `s₀`. -/
inductive OnePhase (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State) :
    Multiset GAtom → Prop where
  | start : OnePhase cfg prog s₀ (Multiset.ofList (initOneAtoms s₀ prog))
  | racing (items : List BItem)
      (hPerm : (items.flatMap BranchItem.results).Perm (runWorlds prog s₀)) :
      OnePhase cfg prog s₀
        (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aOpen topChildScope (natToTerm items.length),
          aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
          Multiset.ofList (items.map (BranchItem.toAtom topChildScope)))
  | shutting (n : Nat) (r : WorldResult State Answer Intent)
      (hWin : ∃ i < (runWorlds prog s₀).length, selectCommit (runWorlds prog s₀) i = some r.commit)
      (items : List BItem) :
      OnePhase cfg prog s₀
        (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aOpen topChildScope (natToTerm n),
          aShut topChildScope,
          aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
          Multiset.ofList (items.map (BranchItem.toAtom topChildScope)))

/-- Strictly decreasing termination measure over `OnePhase` states. -/
noncomputable def oneMeasure (_cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State)
    (M : Multiset GAtom) : Nat :=
  if M = Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) then progFuel prog s₀ + 5
  else if hR : ∃ items : List BItem,
      M = Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) then
    itemsFuel (Classical.choose hR) + 2
  else if hS : ∃ (items : List BItem) (n : Nat) (r : WorldResult State Answer Intent),
      M = Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n),
        aShut topChildScope,
        aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) then
    itemsFuel (Classical.choose hS)
  else 0

private theorem racingBag_ne_start (items : List BItem) (s₀ : State) (prog : EffectProg State Answer Intent) :
    (Multiset.ofList [aOpen pRoot (nSucc nZero),
      aOpen topChildScope (natToTerm items.length),
      aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
      Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) ≠
      Multiset.ofList (initOneAtoms s₀ prog) := by
  intro hEq
  have hMem : (aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody) : GAtom) ∈
      (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) := by
    rw [← hEq]; simp
  simp only [initOneAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h <;> cases h

private theorem shuttingBag_ne_start (n : Nat) (r : WorldResult State Answer Intent)
    (items : List BItem) (s₀ : State) (prog : EffectProg State Answer Intent) :
    (Multiset.ofList [aOpen pRoot (nSucc nZero),
      aOpen topChildScope (natToTerm n),
      aShut topChildScope,
      aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
      Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) ≠
      Multiset.ofList (initOneAtoms s₀ prog) := by
  intro hEq
  have hMem : (aShut topChildScope : GAtom) ∈
      (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) := by
    rw [← hEq]; simp
  simp only [initOneAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h <;> cases h

private theorem shuttingBag_ne_racing (n : Nat) (r : WorldResult State Answer Intent)
    (items items' : List BItem) :
    (Multiset.ofList [aOpen pRoot (nSucc nZero),
      aOpen topChildScope (natToTerm n),
      aShut topChildScope,
      aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
      Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) ≠
    Multiset.ofList [aOpen pRoot (nSucc nZero),
      aOpen topChildScope (natToTerm items'.length),
      aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
      Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
  intro hEq
  have hMem : (aShut topChildScope : GAtom) ∈
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) := by
    rw [← hEq]; simp
  rcases Multiset.mem_add.mp hMem with hF | hI
  · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with h | h | h <;> cases h
  · simp only [Multiset.mem_coe, List.mem_map] at hI
    obtain ⟨it, _, hEq'⟩ := hI
    exact branchItem_toAtom_ne_aShut it hEq'

private theorem oneMeasure_start (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State) :
    oneMeasure (Fn := Fn) cfg prog s₀ (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog)) = progFuel prog s₀ + 5 := by
  simp [oneMeasure]

private theorem oneMeasure_racing (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State)
    (items : List BItem) :
    oneMeasure (Fn := Fn) cfg prog s₀
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope))) =
      itemsFuel items + 2 := by
  unfold oneMeasure
  simp only [racingBag_ne_start items s₀ prog, ↓reduceIte]
  have hEx : ∃ items' : List BItem,
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) =
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := ⟨items, rfl⟩
  simp only [hEx, ↓reduceDIte]
  generalize hci : Classical.choose hEx = items'
  have hSpec := Classical.choose_spec hEx
  rw [hci] at hSpec
  have hLenMem : aOpen topChildScope (natToTerm (Fn := Fn) items.length) ∈
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
    rw [← hSpec]; simp
  have hLenEq : (natToTerm (Fn := Fn) items.length : GNat) = natToTerm items'.length := by
    rcases Multiset.mem_add.mp hLenMem with hF | hI
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with h1 | h2 | h3
      · exact absurd (aOpen_inj h1).1.symm root_ne_childScope
      · exact (aOpen_inj h2).2
      · cases h3
    · simp only [Multiset.mem_coe, List.mem_map] at hI
      obtain ⟨it, _, hEq⟩ := hI
      exact absurd hEq (branchItem_toAtom_ne_aOpen it)
  rw [hLenEq] at hSpec
  have hMapEq : (Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) =
      Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) :=
    add_left_cancel hSpec
  have hPerm : items.Perm items' :=
    perm_of_map_perm_inj (branchItem_toAtom_inj topChildScope) (Multiset.coe_eq_coe.mp hMapEq)
  rw [itemsFuel_perm hPerm]

private theorem oneMeasure_shutting (cfg : RuleConfig) (prog : EffectProg State Answer Intent) (s₀ : State)
    (n : Nat) (r : WorldResult State Answer Intent) (items : List BItem) :
    oneMeasure (Fn := Fn) cfg prog s₀
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n),
        aShut topChildScope,
        aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope))) =
      itemsFuel items := by
  unfold oneMeasure
  have hNotR : ¬ ∃ items' : List BItem,
      (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n),
        aShut topChildScope,
        aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) =
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items'.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
    rintro ⟨items', hEq⟩
    exact shuttingBag_ne_racing n r items items' hEq
  have hEx : ∃ (items' : List BItem) (n' : Nat) (r' : WorldResult State Answer Intent),
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n),
        aShut topChildScope,
        aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
        Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) =
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n'),
        aShut topChildScope,
        aDone (worldOf r'.state r'.intents.reverse r'.branch) (worldResultToVal r')] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := ⟨items, n, r, rfl⟩
  simp only [shuttingBag_ne_start n r items s₀ prog, hNotR, hEx, ↓reduceIte, ↓reduceDIte]
  generalize hci : Classical.choose hEx = items'
  have hSpecEx := Classical.choose_spec hEx
  rw [hci] at hSpecEx
  obtain ⟨n', r', hSpec⟩ := hSpecEx
  have hLenMem : aOpen topChildScope (natToTerm (Fn := Fn) n) ∈
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n'),
        aShut topChildScope,
        aDone (worldOf r'.state r'.intents.reverse r'.branch) (worldResultToVal r')] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
    rw [← hSpec]; simp
  have hLenEq : (natToTerm (Fn := Fn) n : GNat) = natToTerm n' := by
    rcases Multiset.mem_add.mp hLenMem with hF | hI
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with h1 | h2 | h3 | h4
      · exact absurd (aOpen_inj h1).1.symm root_ne_childScope
      · exact (aOpen_inj h2).2
      · cases h3
      · cases h4
    · simp only [Multiset.mem_coe, List.mem_map] at hI
      obtain ⟨it, _, hEq⟩ := hI
      exact absurd hEq (branchItem_toAtom_ne_aOpen it)
  have hDoneMem : aDone (worldOf (Fn := Fn) r.state r.intents.reverse r.branch) (worldResultToVal r) ∈
      Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n'),
        aShut topChildScope,
        aDone (worldOf r'.state r'.intents.reverse r'.branch) (worldResultToVal r')] +
        Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
    rw [← hSpec]; simp
  have hDoneEq : (aDone (worldOf (Fn := Fn) r.state r.intents.reverse r.branch) (worldResultToVal r) : GAtom) =
      aDone (worldOf r'.state r'.intents.reverse r'.branch) (worldResultToVal r') := by
    rcases Multiset.mem_add.mp hDoneMem with hF | hI
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · exact h4
    · simp only [Multiset.mem_coe, List.mem_map] at hI
      obtain ⟨it, _, hEq⟩ := hI
      cases it <;> cases hEq
  rw [hLenEq, hDoneEq] at hSpec
  have hMapEq : (Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) : Multiset GAtom) =
      Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) :=
    add_left_cancel hSpec
  have hPerm : items.Perm items' :=
    perm_of_map_perm_inj (branchItem_toAtom_inj topChildScope) (Multiset.coe_eq_coe.mp hMapEq)
  rw [itemsFuel_perm hPerm]

/-- Every single `CtrlStep` from a `OnePhase` state preserves `OnePhase` and
strictly decreases `oneMeasure`. -/
theorem one_step_preserves {cfg : RuleConfig} (prog : EffectProg State Answer Intent) (s₀ : State)
    {M M' : Multiset GAtom} (hInv : OnePhase cfg prog s₀ M) (hStep : CtrlStep cfg M M') :
    OnePhase cfg prog s₀ M' ∧ oneMeasure cfg prog s₀ M' < oneMeasure cfg prog s₀ M := by
  cases hInv with
  | start =>
      have hOnlyOne : ∀ s p w e k,
          aEv s p w e (mkQuote k) ∈ (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) →
          s = pRoot ∧ p = pN pRoot ∧ w = worldOf s₀ [] [] ∧ e = eOne (embedProgram prog) ∧ k = doneBody := by
        intro s p w e k hMem
        simp only [initOneAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with h1 | h2
        · cases h1
        · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h2
          exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
      have hNoOther : ∀ a : GAtom, a ∈ (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) →
          (∀ s w v, a ≠ aGot s w v) ∧ (∀ s t p w k, a ≠ aThen s t p w k) ∧
          (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) := by
        intro a ha
        simp only [initOneAtoms, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          refine ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ _ _ h; cases h),
                  (by intro _ _ _ _ h; cases h), (by intro _ h; cases h)⟩
      cases hStep with
      | one hLe =>
          obtain ⟨rfl, rfl, rfl, he, rfl⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe)
          have he' : _ = embedProgram prog := eOne_inj he
          subst he'
          have hSub : (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) -
              Multiset.ofList [aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eOne (embedProgram prog)) (mkQuote doneBody)] =
              Multiset.ofList [aOpen pRoot (nSucc nZero)] := by
            apply multiset_sub_eq_of_eq_add
            rw [Multiset.coe_add]; rfl
          have hM' : (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) -
              Multiset.ofList [aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eOne (embedProgram prog)) (mkQuote doneBody)] +
              Multiset.ofList [aOpen (pC (pN pRoot)) (nSucc nZero),
                aFirst (pC (pN pRoot)) pRoot (pN pRoot) (mkQuote doneBody),
                aEv (pC (pN pRoot)) (bodyPath cfg (pN pRoot)) (worldOf s₀ [] []) (embedProgram prog) (mkQuote gotBody)] =
              Multiset.ofList [aOpen pRoot (nSucc nZero),
                aOpen topChildScope (natToTerm ([BranchItem.eval (bodyPath cfg (pN pRoot)) s₀ [] [] prog] : List BItem).length),
                aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
                Multiset.ofList (([BranchItem.eval (bodyPath cfg (pN pRoot)) s₀ [] [] prog] : List BItem).map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, Multiset.coe_add, Multiset.coe_add]; rfl
          rw [hM']
          refine ⟨OnePhase.racing [.eval (bodyPath cfg (pN pRoot)) s₀ [] [] prog] (by simp [BranchItem.results]), ?_⟩
          rw [oneMeasure_racing, oneMeasure_start]
          simp [itemsFuel, BranchItem.fuel]
      | value hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | call hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_add_left_head hLe); cases he
      | both hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | empty hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | all hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | write _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | intent _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | emit _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | readProg _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
      | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
      | close hLe => exact absurd rfl ((hNoOther _ (mem_le_third hLe)).2.1 _ _ _ _ _)
      | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _)
      | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.2.1 _ _ _ _)
      | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
      | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
      | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.1 _ _ _ _ _)
      | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _)
  | racing items hPerm =>
      let F : Multiset GAtom := Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm items.length),
        aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)]
      let B : Multiset GAtom := Multiset.ofList (items.map (BranchItem.toAtom topChildScope))
      have hEvIn : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ F + B →
          ∃ st revInts tr sub,
            BranchItem.eval p st revInts tr sub ∈ items ∧ s = topChildScope ∧
            w = worldOf st revInts tr ∧ e = embedProgram sub ∧ k = gotBody := by
        intro s p w e k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, hit, hEq⟩ := hB
          obtain ⟨st, revInts, tr, sub, rfl, rfl, rfl, rfl, hk⟩ := branchItem_toAtom_eq_aEv hEq
          exact ⟨st, revInts, tr, sub, hit, rfl, rfl, rfl, mkQuote_inj hk⟩
      have hGotIn : ∀ s w v, aGot s w v ∈ F + B →
          ∃ r, BranchItem.got r ∈ items ∧ s = topChildScope ∧
            w = worldOf r.state r.intents.reverse r.branch ∧ v = worldResultToVal r := by
        intro s w v hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, hit, hEq⟩ := hB
          obtain ⟨r, rfl, rfl, rfl, rfl⟩ := branchItem_toAtom_eq_aGot hEq
          exact ⟨r, hit, rfl, rfl, rfl⟩
      have hNoThen : ∀ s t p w k, aThen s t p w k ∉ F + B := by
        intro s t p w k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact branchItem_toAtom_ne_aThen it hEq
      have hNoShut : ∀ s, aShut s ∉ F + B := by
        intro s hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact branchItem_toAtom_ne_aShut it hEq
      have hOpenChild : ∀ n, aOpen topChildScope n ∈ F + B → n = natToTerm items.length := by
        intro n hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h1 | h2 | h3
          · exact absurd (aOpen_inj h1).1.symm root_ne_childScope
          · exact (aOpen_inj h2).2
          · cases h3
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact absurd hEq (branchItem_toAtom_ne_aOpen it)
      have hFirstIn : ∀ s t p k, aFirst s t p (mkQuote k) ∈ F + B →
          s = topChildScope ∧ t = pRoot ∧ p = pN pRoot ∧ k = doneBody := by
        intro s t p k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h1 | h2 | h3
          · cases h1
          · cases h2
          · obtain ⟨hs, ht, hp, hk⟩ := aFirst_inj h3
            exact ⟨hs, ht, hp, mkQuote_inj hk⟩
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact absurd hEq (branchItem_toAtom_ne_aFirst it)
      cases hStep with
      | value hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eVal sub _)
      | letStep hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eLet sub _ _)
      | call hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_add_left_head hLe); exact absurd he.symm (embedProgram_ne_eCall sub _ _)
      | empty hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eEmpty sub)
      | all hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eAll sub _)
      | one hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eOne sub _)
      | keep hLe => exact absurd (mem_le_add_right_head hLe) (hNoThen _ _ _ _ _)
      | close hLe => exact absurd (mem_le_third hLe) (hNoThen _ _ _ _ _)
      | drop hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | late hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | shutThen _ hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | shutFirst _ hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
      | nothing hLe =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hFirstIn _ _ _ _ (mem_le_second hLe)
          have hZero : nZero = natToTerm items.length := hOpenChild _ (mem_le_head hLe)
          have hNil : items = [] := by
            cases items with
            | nil => rfl
            | cons _ _ => cases hZero
          subst hNil
          exact absurd (List.Perm.nil_eq hPerm).symm (runWorlds_nonempty prog s₀)
      | @both s p st ints tr a b k n hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨l, r, rfl, rfl, rfl⟩ := embedProgram_eq_eBoth_iff.mp he.symm
          have hn : n = natToTerm items.length := hOpenChild n (mem_le_second hLe)
          subst hn
          let it : BItem := .eval p stV revInts trV (.choose l r)
          let rest := items.erase it
          let itL : BItem := .eval (pL p) stV revInts (false :: trV) l
          let itR : BItem := .eval (pR p) stV revInts (true :: trV) r
          let items' := itL :: itR :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length + 1 := by
            have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, itL, itR, BranchItem.results, List.append_assoc]
            rw [hEq1]; exact hFM.symm.trans hPerm
          let oR : GAtom := aOpen pRoot (nSucc nZero)
          let oOld : GAtom := aOpen topChildScope (natToTerm items.length)
          let oNew : GAtom := aOpen topChildScope (natToTerm items'.length)
          let fiA : GAtom := aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)
          let xOld : GAtom := it.toAtom topChildScope
          let xL : GAtom := itL.toAtom topChildScope
          let xR : GAtom := itR.toAtom topChildScope
          let Rrest : Multiset GAtom := Multiset.ofList (rest.map (BranchItem.toAtom topChildScope))
          have hB : B = Multiset.ofList [xOld] + Rrest := by
            change Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) = _
            rw [Multiset.coe_add]
            exact Multiset.coe_eq_coe.mpr (hPermIt.map (BranchItem.toAtom topChildScope))
          have hSub : F + B - Multiset.ofList [xOld, oOld] = Multiset.ofList [oR, fiA] + Rrest := by
            apply multiset_sub_eq_of_eq_add
            change Multiset.ofList [oR, oOld, fiA] + B = Multiset.ofList [oR, fiA] + Rrest + Multiset.ofList [xOld, oOld]
            rw [hB]
            have h1 : Multiset.ofList [oR, oOld, fiA] + (Multiset.ofList [xOld] + Rrest) =
                Multiset.ofList [oR, oOld, fiA, xOld] + Rrest := by rw [← add_assoc, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, fiA] + Rrest + Multiset.ofList [xOld, oOld] =
                Multiset.ofList [oR, fiA, xOld, oOld] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton oOld [fiA, xOld]).symm)
          have hBagEq : F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew, xL, xR] =
              Multiset.ofList [oR, oNew, fiA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub]
            have h1 : Multiset.ofList [oR, fiA] + Rrest + Multiset.ofList [oNew, xL, xR] =
                Multiset.ofList [oR, fiA, oNew, xL, xR] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, oNew, fiA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) =
                Multiset.ofList [oR, oNew, fiA, xL, xR] + Rrest := by
              change Multiset.ofList [oR, oNew, fiA] + Multiset.ofList ([xL, xR] ++ rest.map (BranchItem.toAtom topChildScope)) = _
              rw [← Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.swap oNew fiA [xL, xR]))
          have hoNew : (nSucc (natToTerm items.length) : GNat) = natToTerm items'.length := by rw [hLen]; rfl
          have hGoalEq : F + B - Multiset.ofList [aEv topChildScope p (worldOf stV revInts trV)
                (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody),
                aOpen topChildScope (natToTerm items.length)] +
              Multiset.ofList [aOpen topChildScope (nSucc (natToTerm items.length)),
                aEv topChildScope (pL p) (mkWorld (stLit stV) (intentsToTerm revInts) (trL (traceToTerm trV))) (embedProgram l) (mkQuote gotBody),
                aEv topChildScope (pR p) (mkWorld (stLit stV) (intentsToTerm revInts) (trR (traceToTerm trV))) (embedProgram r) (mkQuote gotBody)] =
              Multiset.ofList [oR, oNew, fiA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hoNew]; exact hBagEq
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [aEv topChildScope p (worldOf stV revInts trV)
                (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody),
                aOpen topChildScope (natToTerm items.length)] +
              Multiset.ofList [aOpen topChildScope (nSucc (natToTerm items.length)),
                aEv topChildScope (pL p) (mkWorld (stLit stV) (intentsToTerm revInts) (trL (traceToTerm trV))) (embedProgram l) (mkQuote gotBody),
                aEv topChildScope (pR p) (mkWorld (stLit stV) (intentsToTerm revInts) (trR (traceToTerm trV))) (embedProgram r) (mkQuote gotBody)]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [aEv topChildScope p (worldOf stV revInts trV)
                (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody),
                aOpen topChildScope (natToTerm items.length)] +
              Multiset.ofList [aOpen topChildScope (nSucc (natToTerm items.length)),
                aEv topChildScope (pL p) (mkWorld (stLit stV) (intentsToTerm revInts) (trL (traceToTerm trV))) (embedProgram l) (mkQuote gotBody),
                aEv topChildScope (pR p) (mkWorld (stLit stV) (intentsToTerm revInts) (trR (traceToTerm trV))) (embedProgram r) (mkQuote gotBody)]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hGoalEq]
          refine ⟨OnePhase.racing items' hPerm', ?_⟩
          dsimp only [oR, oNew, fiA]
          rw [oneMeasure_racing, oneMeasure_racing]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, itL, itR, BranchItem.fuel, progFuel]
          omega
      | @write s p st st' ints tr e k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨stNew, next, rfl, rfl, rfl⟩ := embedProgram_eq_eWrite_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.write stNew next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) stNew revInts trV next
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', BranchItem.results]
            rw [hEq1]; exact hFM.symm.trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm items'.length),
                aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.racing items' hPerm', ?_⟩
          rw [oneMeasure_racing, oneMeasure_racing]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @intent s p st ints tr req e k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨reqV, next, rfl, rfl, rfl⟩ := embedProgram_eq_eIntent_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.intent reqV next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) stV (reqV :: revInts) trV next
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', BranchItem.results]
            rw [hEq1]; exact hFM.symm.trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm items'.length),
                aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.racing items' hPerm', ?_⟩
          rw [oneMeasure_racing, oneMeasure_racing]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @emit s p st ints tr a k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨ans, rfl, rfl⟩ := embedProgram_eq_eEmit_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.pure ans)
          let rRes : WorldResult State Answer Intent := ⟨trV, ans, stV, revInts.reverse⟩
          let rest := items.erase it
          let it' : BItem := .got rRes
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', rRes, BranchItem.results]
            rw [hEq1]; exact hFM.symm.trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hGotAtom : inst4 gotBody topChildScope (pN p) (worldOf stV revInts trV)
              (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts)) =
              it'.toAtom topChildScope := by
            simp [it', BranchItem.toAtom, worldResultToVal, worldOf, rRes]
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm items'.length),
                aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          have hStepEq : F + B - Multiset.ofList [aEv topChildScope p (mkWorld (stLit stV) (intentsToTerm revInts) (traceToTerm trV))
                (eEmit (vAns ans)) (mkQuote gotBody)] +
              Multiset.ofList [inst4 gotBody topChildScope (pN p) (mkWorld (stLit stV) (intentsToTerm revInts) (traceToTerm trV))
                (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts))] =
              Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm items'.length),
                aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            change F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [inst4 gotBody topChildScope (pN p) (worldOf stV revInts trV)
                (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts))] = _
            rw [hGotAtom]; exact hBagEq
          rw [hStepEq]
          refine ⟨OnePhase.racing items' hPerm', ?_⟩
          rw [oneMeasure_racing, oneMeasure_racing]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @readProg s p st ints tr next k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨hst, rfl, rfl⟩ := mkWorld_inj hw
          have hstEq : st = stV := stLit_inj hst
          subst hstEq
          have hsubEq : sub = .read next := embedProgram_eq_eReadProg_iff.mp he.symm
          subst hsubEq
          let it : BItem := .eval p st revInts trV (.read next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) st revInts trV (next st)
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hLen : items'.length = items.length := by have := hPermIt.length_eq; simp [items', rest] at *; omega
          have hPerm' : (items'.flatMap BranchItem.results).Perm (runWorlds prog s₀) := by
            have hFM : (items.flatMap BranchItem.results).Perm (it.results ++ rest.flatMap BranchItem.results) := by
              simpa [List.flatMap_cons] using flatMap_perm (f := BranchItem.results) hPermIt
            have hEq1 : items'.flatMap BranchItem.results = it.results ++ rest.flatMap BranchItem.results := by
              simp [items', it, it', BranchItem.results]
            rw [hEq1]; exact hFM.symm.trans hPerm
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm items'.length),
                aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)] +
                Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.racing items' hPerm', ?_⟩
          rw [oneMeasure_racing, oneMeasure_racing]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @win s t p w' v k hLe =>
          obtain ⟨r, hHit, rfl, rfl, rfl⟩ := hGotIn _ _ _ (mem_le_head hLe)
          obtain ⟨_, rfl, rfl, rfl⟩ := hFirstIn _ _ _ _ (mem_le_second hLe)
          let it : BItem := .got r
          let rest := items.erase it
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hrMem : r ∈ runWorlds prog s₀ := by
            have hIn : r ∈ items.flatMap BranchItem.results :=
              List.mem_flatMap.mpr ⟨it, hHit, by simp [it, BranchItem.results]⟩
            exact hPerm.subset hIn
          have hWin := mem_runWorlds_to_selectCommit prog s₀ hrMem
          let oR : GAtom := aOpen pRoot (nSucc nZero)
          let oC : GAtom := aOpen topChildScope (natToTerm items.length)
          let fiA : GAtom := aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)
          let shA : GAtom := aShut topChildScope
          let dnA : GAtom := aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
          let xG : GAtom := it.toAtom topChildScope
          let Rrest : Multiset GAtom := Multiset.ofList (rest.map (BranchItem.toAtom topChildScope))
          have hB : B = Multiset.ofList [xG] + Rrest := by
            change Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) = _
            rw [Multiset.coe_add]
            exact Multiset.coe_eq_coe.mpr (hPermIt.map (BranchItem.toAtom topChildScope))
          have hSub : F + B - Multiset.ofList [xG, fiA] = Multiset.ofList [oR, oC] + Rrest := by
            apply multiset_sub_eq_of_eq_add
            change Multiset.ofList [oR, oC, fiA] + B = Multiset.ofList [oR, oC] + Rrest + Multiset.ofList [xG, fiA]
            rw [hB]
            have h1 : Multiset.ofList [oR, oC, fiA] + (Multiset.ofList [xG] + Rrest) =
                Multiset.ofList [oR, oC, fiA, xG] + Rrest := by rw [← add_assoc, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, oC] + Rrest + Multiset.ofList [xG, fiA] =
                Multiset.ofList [oR, oC, xG, fiA] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons oC (List.Perm.swap xG fiA [])))
          have hBagEq : F + B - Multiset.ofList [xG, fiA] +
              Multiset.ofList [shA, inst4 doneBody pRoot (pN (pN pRoot)) (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] =
              Multiset.ofList [oR, oC, shA, dnA] + Rrest := by
            rw [hSub, inst4_doneBody]
            rw [add_right_comm, Multiset.coe_add]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [xG, fiA] +
              Multiset.ofList [shA, inst4 doneBody pRoot (pN (pN pRoot)) (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [xG, fiA] +
              Multiset.ofList [shA, inst4 doneBody pRoot (pN (pN pRoot)) (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.shutting items.length r hWin rest, ?_⟩
          dsimp only [oR, oC, shA, dnA, Rrest]
          rw [oneMeasure_shutting, oneMeasure_racing]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [hFuel, it, BranchItem.fuel]
          omega
  | shutting n r hWin items =>
      let F : Multiset GAtom := Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm n),
        aShut topChildScope,
        aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)]
      let B : Multiset GAtom := Multiset.ofList (items.map (BranchItem.toAtom topChildScope))
      have hEvIn : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ F + B →
          ∃ st revInts tr sub,
            BranchItem.eval p st revInts tr sub ∈ items ∧ s = topChildScope ∧
            w = worldOf st revInts tr ∧ e = embedProgram sub ∧ k = gotBody := by
        intro s p w e k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, hit, hEq⟩ := hB
          obtain ⟨st, revInts, tr, sub, rfl, rfl, rfl, rfl, hk⟩ := branchItem_toAtom_eq_aEv hEq
          exact ⟨st, revInts, tr, sub, hit, rfl, rfl, rfl, mkQuote_inj hk⟩
      have hGotIn : ∀ s w v, aGot s w v ∈ F + B →
          ∃ r', BranchItem.got r' ∈ items ∧ s = topChildScope ∧
            w = worldOf r'.state r'.intents.reverse r'.branch ∧ v = worldResultToVal r' := by
        intro s w v hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, hit, hEq⟩ := hB
          obtain ⟨r', rfl, rfl, rfl, rfl⟩ := branchItem_toAtom_eq_aGot hEq
          exact ⟨r', hit, rfl, rfl, rfl⟩
      have hNoThen : ∀ s t p w k, aThen s t p w k ∉ F + B := by
        intro s t p w k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact branchItem_toAtom_ne_aThen it hEq
      have hNoFirst : ∀ s t p k, aFirst s t p k ∉ F + B := by
        intro s t p k hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h | h | h | h <;> cases h
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact branchItem_toAtom_ne_aFirst it hEq
      have hOpenChild : ∀ m, aOpen topChildScope m ∈ F + B → m = natToTerm n := by
        intro m hMem
        rcases Multiset.mem_add.mp hMem with hF | hB
        · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with h1 | h2 | h3 | h4
          · exact absurd (aOpen_inj h1).1.symm root_ne_childScope
          · exact (aOpen_inj h2).2
          · cases h3
          · cases h4
        · simp only [B, Multiset.mem_coe, List.mem_map] at hB
          obtain ⟨it, _, hEq⟩ := hB; exact absurd hEq (branchItem_toAtom_ne_aOpen it)
      cases hStep with
      | value hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eVal sub _)
      | letStep hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eLet sub _ _)
      | call hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_add_left_head hLe); exact absurd he.symm (embedProgram_ne_eCall sub _ _)
      | empty hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eEmpty sub)
      | all hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eAll sub _)
      | one hLe => obtain ⟨_, _, _, sub, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (embedProgram_ne_eOne sub _)
      | keep hLe => exact absurd (mem_le_add_right_head hLe) (hNoThen _ _ _ _ _)
      | close hLe => exact absurd (mem_le_third hLe) (hNoThen _ _ _ _ _)
      | win hLe => exact absurd (mem_le_second hLe) (hNoFirst _ _ _ _)
      | nothing hLe => exact absurd (mem_le_second hLe) (hNoFirst _ _ _ _)
      | shutThen _ hLe => exact absurd (mem_le_add_left_head hLe) (hNoThen _ _ _ _ _)
      | shutFirst _ hLe => exact absurd (mem_le_add_left_head hLe) (hNoFirst _ _ _ _)
      | @both s p st ints tr a b k m hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨l, rSub, rfl, rfl, rfl⟩ := embedProgram_eq_eBoth_iff.mp he.symm
          have hm : m = natToTerm n := hOpenChild m (mem_le_second hLe)
          subst hm
          let it : BItem := .eval p stV revInts trV (.choose l rSub)
          let rest := items.erase it
          let itL : BItem := .eval (pL p) stV revInts (false :: trV) l
          let itR : BItem := .eval (pR p) stV revInts (true :: trV) rSub
          let items' := itL :: itR :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          let oR : GAtom := aOpen pRoot (nSucc nZero)
          let oOld : GAtom := aOpen topChildScope (natToTerm n)
          let oNew : GAtom := aOpen topChildScope (natToTerm (n + 1))
          let shA : GAtom := aShut topChildScope
          let dnA : GAtom := aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
          let xOld : GAtom := it.toAtom topChildScope
          let xL : GAtom := itL.toAtom topChildScope
          let xR : GAtom := itR.toAtom topChildScope
          let Rrest : Multiset GAtom := Multiset.ofList (rest.map (BranchItem.toAtom topChildScope))
          have hB : B = Multiset.ofList [xOld] + Rrest := by
            change Multiset.ofList (items.map (BranchItem.toAtom topChildScope)) = _
            rw [Multiset.coe_add]
            exact Multiset.coe_eq_coe.mpr (hPermIt.map (BranchItem.toAtom topChildScope))
          have hSub : F + B - Multiset.ofList [xOld, oOld] = Multiset.ofList [oR, shA, dnA] + Rrest := by
            apply multiset_sub_eq_of_eq_add
            change Multiset.ofList [oR, oOld, shA, dnA] + B = Multiset.ofList [oR, shA, dnA] + Rrest + Multiset.ofList [xOld, oOld]
            rw [hB]
            have h1 : Multiset.ofList [oR, oOld, shA, dnA] + (Multiset.ofList [xOld] + Rrest) =
                Multiset.ofList [oR, oOld, shA, dnA, xOld] + Rrest := by rw [← add_assoc, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, shA, dnA] + Rrest + Multiset.ofList [xOld, oOld] =
                Multiset.ofList [oR, shA, dnA, xOld, oOld] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton oOld [shA, dnA, xOld]).symm)
          have hBagEq : F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew, xL, xR] =
              Multiset.ofList [oR, oNew, shA, dnA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub]
            have h1 : Multiset.ofList [oR, shA, dnA] + Rrest + Multiset.ofList [oNew, xL, xR] =
                Multiset.ofList [oR, shA, dnA, oNew, xL, xR] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
            have h2 : Multiset.ofList [oR, oNew, shA, dnA] + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) =
                Multiset.ofList [oR, oNew, shA, dnA, xL, xR] + Rrest := by
              change Multiset.ofList [oR, oNew, shA, dnA] + Multiset.ofList ([xL, xR] ++ rest.map (BranchItem.toAtom topChildScope)) = _
              rw [← Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
            rw [h1, h2]; congr 1
            exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR ((List.Perm.cons shA (List.Perm.swap oNew dnA [xL, xR])).trans
              (List.Perm.swap oNew shA [dnA, xL, xR])))
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew, xL, xR]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew, xL, xR]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.shutting (n + 1) r hWin items', ?_⟩
          dsimp only [oR, oNew, shA, dnA]
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, itL, itR, BranchItem.fuel, progFuel]
          omega
      | @write s p st st' ints tr e k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨stNew, next, rfl, rfl, rfl⟩ := embedProgram_eq_eWrite_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.write stNew next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) stNew revInts trV next
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              F + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.shutting n r hWin items', ?_⟩
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @intent s p st ints tr req e k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨reqV, next, rfl, rfl, rfl⟩ := embedProgram_eq_eIntent_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.intent reqV next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) stV (reqV :: revInts) trV next
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              F + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.shutting n r hWin items', ?_⟩
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @emit s p st ints tr a k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
          obtain ⟨ans, rfl, rfl⟩ := embedProgram_eq_eEmit_iff.mp he.symm
          let it : BItem := .eval p stV revInts trV (.pure ans)
          let rRes : WorldResult State Answer Intent := ⟨trV, ans, stV, revInts.reverse⟩
          let rest := items.erase it
          let it' : BItem := .got rRes
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hGotAtom : inst4 gotBody topChildScope (pN p) (worldOf stV revInts trV)
              (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts)) =
              it'.toAtom topChildScope := by
            simp [it', BranchItem.toAtom, worldResultToVal, worldOf, rRes]
          have hStepEq : F + B - Multiset.ofList [aEv topChildScope p (mkWorld (stLit stV) (intentsToTerm revInts) (traceToTerm trV))
                (eEmit (vAns ans)) (mkQuote gotBody)] +
              Multiset.ofList [inst4 gotBody topChildScope (pN p) (mkWorld (stLit stV) (intentsToTerm revInts) (traceToTerm trV))
                (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts))] =
              F + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            change F + B - Multiset.ofList [it.toAtom topChildScope] +
              Multiset.ofList [inst4 gotBody topChildScope (pN p) (worldOf stV revInts trV)
                (vWorld (traceToTerm trV) (vAns ans) (stLit stV) (intentsToTerm revInts))] = _
            rw [hGotAtom, hSub, add_assoc, multiset_add_singleton_cons]; rfl
          rw [hStepEq]
          refine ⟨OnePhase.shutting n r hWin items', ?_⟩
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @readProg s p st ints tr next k _ hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
          obtain ⟨hst, rfl, rfl⟩ := mkWorld_inj hw
          have hstEq : st = stV := stLit_inj hst
          subst hstEq
          have hsubEq : sub = .read next := embedProgram_eq_eReadProg_iff.mp he.symm
          subst hsubEq
          let it : BItem := .eval p st revInts trV (.read next)
          let rest := items.erase it
          let it' : BItem := .eval (pN p) st revInts trV (next st)
          let items' := it' :: rest
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          have hBagEq : F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope] =
              F + Multiset.ofList (items'.map (BranchItem.toAtom topChildScope)) := by
            rw [hSub, add_assoc, multiset_add_singleton_cons]; rfl
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope] + Multiset.ofList [it'.toAtom topChildScope]) <
              oneMeasure cfg prog s₀ (F + B)
          rw [hBagEq]
          refine ⟨OnePhase.shutting n r hWin items', ?_⟩
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [items', itemsFuel_cons, hFuel, it, it', BranchItem.fuel, progFuel]
          omega
      | @drop s p w e k hLe =>
          obtain ⟨stV, revInts, trV, sub, hHit, rfl, rfl, rfl, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_add_left_head hLe)
          let it : BItem := .eval p stV revInts trV sub
          let rest := items.erase it
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope]) < oneMeasure cfg prog s₀ (F + B)
          rw [hSub]
          refine ⟨OnePhase.shutting n r hWin rest, ?_⟩
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [hFuel, it, rest, BranchItem.fuel]
          omega
      | @late s w v hLe =>
          obtain ⟨r', hHit, rfl, rfl, rfl⟩ := hGotIn _ _ _ (mem_le_add_left_head hLe)
          let it : BItem := .got r'
          let rest := items.erase it
          have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
          have hSub := sub_item_from_frame (F := F) (s := topChildScope) hHit
          change OnePhase cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope]) ∧
            oneMeasure cfg prog s₀ (F + B - Multiset.ofList [it.toAtom topChildScope]) < oneMeasure cfg prog s₀ (F + B)
          rw [hSub]
          refine ⟨OnePhase.shutting n r hWin rest, ?_⟩
          rw [oneMeasure_shutting, oneMeasure_shutting]
          have hFuel : itemsFuel items = it.fuel + itemsFuel rest := itemsFuel_perm hPermIt
          simp only [hFuel, it, rest, BranchItem.fuel]
          omega

/-- A state in `OnePhase` is terminal iff it is in `shutting n r hWin []`. -/
theorem one_terminal_iff_shutDone {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (prog : EffectProg State Answer Intent) (s₀ : State)
    {M : Multiset GAtom} (hInv : OnePhase cfg prog s₀ M) :
    (∀ M', ¬ CtrlStep cfg M M') ↔
      ∃ (n : Nat) (r : WorldResult State Answer Intent) (i : Nat),
        i < (runWorlds prog s₀).length ∧
        selectCommit (runWorlds prog s₀) i = some r.commit ∧
        M = Multiset.ofList [aOpen pRoot (nSucc nZero),
          aOpen topChildScope (natToTerm n),
          aShut topChildScope,
          aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] := by
  constructor
  · intro hTerm
    cases hInv with
    | start =>
        have hLe : Multiset.ofList [aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eOne (embedProgram prog)) (mkQuote doneBody)] ≤
            Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) := by
          rw [Multiset.le_iff_exists_add]
          exact ⟨Multiset.ofList [aOpen pRoot (nSucc nZero)], by rw [add_comm, Multiset.coe_add]; rfl⟩
        exact absurd (CtrlStep.one (cfg := cfg) hLe) (hTerm _)
    | racing items hPerm =>
        cases items with
        | nil => exact absurd (List.Perm.nil_eq hPerm).symm (runWorlds_nonempty prog s₀)
        | cons hd tl =>
            cases hd with
            | got r =>
                let oR : GAtom := aOpen pRoot (nSucc nZero)
                let oC : GAtom := aOpen topChildScope (natToTerm (tl.length + 1))
                let fiA : GAtom := aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)
                let xG : GAtom := aGot topChildScope (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
                let Rtl : Multiset GAtom := Multiset.ofList (tl.map (BranchItem.toAtom topChildScope))
                have hLe : Multiset.ofList [xG, fiA] ≤
                    Multiset.ofList [oR, oC, fiA] + Multiset.ofList (xG :: tl.map (BranchItem.toAtom topChildScope)) := by
                  rw [Multiset.le_iff_exists_add]
                  refine ⟨Multiset.ofList [oR, oC] + Rtl, ?_⟩
                  have hL : Multiset.ofList [oR, oC, fiA] + Multiset.ofList (xG :: tl.map (BranchItem.toAtom topChildScope)) =
                      Multiset.ofList [oR, oC, fiA, xG] + Rtl := by
                    rw [← multiset_add_singleton_cons xG, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                  have hR : Multiset.ofList [xG, fiA] + (Multiset.ofList [oR, oC] + Rtl) =
                      Multiset.ofList [xG, fiA, oR, oC] + Rtl := by
                    rw [← add_assoc, Multiset.coe_add]; rfl
                  rw [hL, hR]; congr 1
                  apply Multiset.coe_eq_coe.mpr
                  exact (List.perm_append_singleton xG [oR, oC, fiA]).trans
                    ((List.Perm.cons xG (List.perm_append_singleton fiA [oR, oC])))
                exact absurd (CtrlStep.win (cfg := cfg) hLe) (hTerm _)
            | eval p st revInts tr sub =>
                cases sub with
                | pure a => exact absurd (CtrlStep.emit (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
                | choose l r =>
                    let oR : GAtom := aOpen pRoot (nSucc nZero)
                    let oC : GAtom := aOpen topChildScope (natToTerm (tl.length + 1))
                    let fiA : GAtom := aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)
                    let xE : GAtom := aEv topChildScope p (worldOf st revInts tr) (eBoth (embedProgram l) (embedProgram r)) (mkQuote gotBody)
                    let Rtl : Multiset GAtom := Multiset.ofList (tl.map (BranchItem.toAtom topChildScope))
                    have hLe : Multiset.ofList [xE, oC] ≤
                        Multiset.ofList [oR, oC, fiA] + Multiset.ofList (xE :: tl.map (BranchItem.toAtom topChildScope)) := by
                      rw [Multiset.le_iff_exists_add]
                      refine ⟨Multiset.ofList [oR, fiA] + Rtl, ?_⟩
                      have hL : Multiset.ofList [oR, oC, fiA] + Multiset.ofList (xE :: tl.map (BranchItem.toAtom topChildScope)) =
                          Multiset.ofList [oR, oC, fiA, xE] + Rtl := by
                        rw [← multiset_add_singleton_cons xE, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                      have hR : Multiset.ofList [xE, oC] + (Multiset.ofList [oR, fiA] + Rtl) =
                          Multiset.ofList [xE, oC, oR, fiA] + Rtl := by
                        rw [← add_assoc, Multiset.coe_add]; rfl
                      rw [hL, hR]; congr 1
                      exact Multiset.coe_eq_coe.mpr ((List.perm_append_singleton xE [oR, oC, fiA]).trans
                        (List.Perm.cons xE (List.Perm.swap oC oR [fiA])))
                    exact absurd (CtrlStep.both (cfg := cfg) hLe) (hTerm _)
                | read next => exact absurd (CtrlStep.readProg (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
                | write st' next => exact absurd (CtrlStep.write (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
                | intent req next => exact absurd (CtrlStep.intent (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTerm _)
    | shutting n r hWin items =>
        cases items with
        | nil =>
            obtain ⟨i, hi, hSel⟩ := hWin
            refine ⟨n, r, i, hi, hSel, ?_⟩
            change _ + Multiset.ofList [] = _
            rw [Multiset.coe_nil, add_zero]
        | cons hd tl =>
            let oR : GAtom := aOpen pRoot (nSucc nZero)
            let oC : GAtom := aOpen topChildScope (natToTerm n)
            let shA : GAtom := aShut topChildScope
            let dnA : GAtom := aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
            let Rtl : Multiset GAtom := Multiset.ofList (tl.map (BranchItem.toAtom topChildScope))
            cases hd with
            | got r' =>
                let xG : GAtom := aGot topChildScope (worldOf r'.state r'.intents.reverse r'.branch) (worldResultToVal r')
                have hLe : Multiset.ofList [xG] + Multiset.ofList [shA] ≤
                    Multiset.ofList [oR, oC, shA, dnA] + Multiset.ofList (xG :: tl.map (BranchItem.toAtom topChildScope)) := by
                  rw [Multiset.le_iff_exists_add]
                  refine ⟨Multiset.ofList [oR, oC, dnA] + Rtl, ?_⟩
                  have hL : Multiset.ofList [oR, oC, shA, dnA] + Multiset.ofList (xG :: tl.map (BranchItem.toAtom topChildScope)) =
                      Multiset.ofList [oR, oC, shA, dnA, xG] + Rtl := by
                    rw [← multiset_add_singleton_cons xG, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                  have hR : Multiset.ofList [xG] + Multiset.ofList [shA] + (Multiset.ofList [oR, oC, dnA] + Rtl) =
                      Multiset.ofList [xG, shA, oR, oC, dnA] + Rtl := by
                    rw [Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
                  rw [hL, hR]; congr 1
                  exact Multiset.coe_eq_coe.mpr ((List.perm_append_singleton xG [oR, oC, shA, dnA]).trans
                    (List.Perm.cons xG (List.perm_middle (l₁ := [oR, oC]) (a := shA) (l₂ := [dnA]))))
                exact absurd (CtrlStep.late (cfg := cfg) hLe) (hTerm _)
            | eval p st revInts tr sub =>
                let xE : GAtom := aEv topChildScope p (worldOf st revInts tr) (embedProgram sub) (mkQuote gotBody)
                have hLe : Multiset.ofList [xE] + Multiset.ofList [shA] ≤
                    Multiset.ofList [oR, oC, shA, dnA] + Multiset.ofList (xE :: tl.map (BranchItem.toAtom topChildScope)) := by
                  rw [Multiset.le_iff_exists_add]
                  refine ⟨Multiset.ofList [oR, oC, dnA] + Rtl, ?_⟩
                  have hL : Multiset.ofList [oR, oC, shA, dnA] + Multiset.ofList (xE :: tl.map (BranchItem.toAtom topChildScope)) =
                      Multiset.ofList [oR, oC, shA, dnA, xE] + Rtl := by
                    rw [← multiset_add_singleton_cons xE, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                  have hR : Multiset.ofList [xE] + Multiset.ofList [shA] + (Multiset.ofList [oR, oC, dnA] + Rtl) =
                      Multiset.ofList [xE, shA, oR, oC, dnA] + Rtl := by
                    rw [Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
                  rw [hL, hR]; congr 1
                  exact Multiset.coe_eq_coe.mpr ((List.perm_append_singleton xE [oR, oC, shA, dnA]).trans
                    (List.Perm.cons xE (List.perm_middle (l₁ := [oR, oC]) (a := shA) (l₂ := [dnA]))))
                exact absurd (CtrlStep.drop (cfg := cfg) hLe) (hTerm _)
  · rintro ⟨n, r, i, hi, hSel, rfl⟩ M' hStep
    have hInvDone : OnePhase cfg prog s₀
        (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm n),
          aShut topChildScope, aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
          Multiset.ofList (([] : List BItem).map (BranchItem.toAtom topChildScope))) :=
      OnePhase.shutting n r ⟨i, hi, hSel⟩ []
    have hEqZero : Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm n),
        aShut topChildScope, aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] +
        Multiset.ofList (([] : List BItem).map (BranchItem.toAtom topChildScope)) =
        Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm n),
          aShut topChildScope, aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)] := by
      change _ + Multiset.ofList [] = _; rw [Multiset.coe_nil, add_zero]
    rw [hEqZero] at hInvDone
    have hlt := (one_step_preserves prog s₀ hInvDone hStep).2
    have hZero : oneMeasure (Fn := Fn) cfg prog s₀
        (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm n),
          aShut topChildScope, aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)]) = 0 := by
      rw [← hEqZero, oneMeasure_shutting]; rfl
    rw [hZero] at hlt
    omega

/-- **Main Theorem 2A (Termination & Exact `selectCommit` Soundness of `one`)**:
For EVERY `prog : ContextualEffectHandlers.Program State Answer Intent`, EVERY
initial state `s₀`, and EVERY `cfg` with `cfg.withEffects = true` (both bare and
propagated `shut`):
1. Every `CtrlStep` run from `initOneAtoms s₀ prog` terminates in at most
   `progFuel prog s₀ + 5` steps;
2. Every terminal reachable `RuleSyntax.Transition` space delivers
   `aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)`
   where `selectCommit (runWorlds prog s₀) i = some r.commit` for some
   `i < (runWorlds prog s₀).length` — zero loser state or intent leakage! -/
theorem one_soundness_and_termination {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (prog : EffectProg State Answer Intent) (s₀ : State) :
    (∀ k M', StepN (CtrlStep cfg) k (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog)) M' →
        k ≤ progFuel prog s₀ + 5) ∧
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState (initOneAtoms (Fn := Fn) s₀ prog)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st' st'') →
      ∃ (n : Nat) (r : WorldResult State Answer Intent) (i : Nat),
        i < (runWorlds prog s₀).length ∧
        selectCommit (runWorlds prog s₀) i = some r.commit ∧
        CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aOpen topChildScope (natToTerm n),
          aShut topChildScope,
          aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)])) := by
  have hBT := bounded_termination_of_measure (OnePhase (Fn := Fn) cfg prog s₀) (oneMeasure (Fn := Fn) cfg prog s₀)
    (fun _ _ hI hS => one_step_preserves prog s₀ hI hS)
  refine ⟨?_, ?_⟩
  · intro k M' hRun
    have hk := (hBT.1 k _ M' .start hRun).1
    rw [oneMeasure_start] at hk
    exact hk
  · intro st' hRun hTermRS
    obtain ⟨M', hCtrl, hCarry⟩ := ruleSyntax_to_ctrlRun (carriesBag_ctrlState (initOneAtoms (Fn := Fn) s₀ prog)) hRun
    have hPreserve : ∀ {M₂},
        Relation.ReflTransGen (CtrlStep cfg) (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog)) M₂ →
        OnePhase cfg prog s₀ M₂ := by
      intro M₂ hR
      induction hR with
      | refl => exact .start
      | tail _ hStep ih => exact (one_step_preserves prog s₀ ih hStep).1
    have hInv' : OnePhase cfg prog s₀ M' := hPreserve hCtrl
    have hTermCtrl : ∀ M'', ¬ CtrlStep cfg M' M'' :=
      (ruleSyntax_terminal_iff_ctrl hCarry).mp hTermRS
    obtain ⟨n, r, i, hi, hSel, rfl⟩ := (one_terminal_iff_shutDone hEff prog s₀ hInv').mp hTermCtrl
    exact ⟨n, r, i, hi, hSel, hCarry⟩

private theorem late_drain_all {cfg : RuleConfig} (s : GPath)
    (R : Multiset GAtom) (xs : List (WorldResult State Answer Intent)) :
    Relation.ReflTransGen (CtrlStep cfg)
      (R + Multiset.ofList [aShut s] + Multiset.ofList (xs.map (fun r => BranchItem.toAtom s (.got r))))
      (R + Multiset.ofList [aShut s]) := by
  induction xs with
  | nil =>
      rw [List.map_nil, Multiset.coe_nil, add_zero]
  | cons x rest ih =>
      let shA : GAtom := aShut s
      let xG : GAtom := aGot s (worldOf x.state x.intents.reverse x.branch) (worldResultToVal x)
      let Rrest : Multiset GAtom := Multiset.ofList (rest.map (fun r => BranchItem.toAtom s (.got r)))
      have hSplit : R + Multiset.ofList [shA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) =
          (R + Rrest) + (Multiset.ofList [xG] + Multiset.ofList [shA]) := by
        rw [← multiset_add_singleton_cons xG]; dsimp only [Rrest]; ac_rfl
      have hLe : Multiset.ofList [xG] + Multiset.ofList [shA] ≤
          R + Multiset.ofList [shA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have hStep : CtrlStep cfg
          (R + Multiset.ofList [shA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))))
          (R + Multiset.ofList [shA] + Rrest) := by
        have h := CtrlStep.late (cfg := cfg) hLe
        have hSub : R + Multiset.ofList [shA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) -
            Multiset.ofList [xG] = R + Multiset.ofList [shA] + Rrest := by
          apply multiset_sub_eq_of_eq_add
          rw [hSplit]; ac_rfl
        change CtrlStep cfg _ (R + Multiset.ofList [shA] + Multiset.ofList (xG :: rest.map (fun r => BranchItem.toAtom s (.got r))) -
            Multiset.ofList [xG]) at h
        rwa [hSub] at h
      exact Relation.ReflTransGen.head hStep ih

/-- **Main Theorem 2B (Full Index Completeness of `one` vs `selectCommit`)**:
For EVERY `prog : ContextualEffectHandlers.Program State Answer Intent`, EVERY
initial state `s₀`, EVERY `cfg` with `cfg.withEffects = true`, and EVERY valid
index `i < (runWorlds prog s₀).length`, there EXISTS a terminal admitted
`RuleSyntax.Transition` run committing to `selectCommit (runWorlds prog s₀) i`! -/
theorem one_completeness_selectCommit {cfg : RuleConfig} (hEff : cfg.withEffects = true)
    (prog : EffectProg State Answer Intent) (s₀ : State)
    (i : Nat) (hi : i < (runWorlds prog s₀).length) :
    ∃ (st' : RuleSyntax.State (Terms Sig) Nat) (r : WorldResult State Answer Intent),
      selectCommit (runWorlds prog s₀) i = some r.commit ∧
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState (initOneAtoms (Fn := Fn) s₀ prog)) st' ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st' st'') ∧
      CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aOpen topChildScope (natToTerm (runWorlds prog s₀).length),
        aShut topChildScope,
        aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)]) := by
  classical
  let r : WorldResult State Answer Intent := (runWorlds prog s₀)[i]
  have hrMem : r ∈ runWorlds prog s₀ := List.getElem_mem hi
  have hSel : selectCommit (runWorlds prog s₀) i = some r.commit := by
    simp [selectCommit, List.getElem?_eq_getElem hi, r]
  let rest := (runWorlds prog s₀).erase r
  have hPermR : (runWorlds prog s₀).Perm (r :: rest) := List.perm_cons_erase hrMem
  let oR : GAtom := aOpen pRoot (nSucc nZero)
  let fiA : GAtom := aFirst topChildScope pRoot (pN pRoot) (mkQuote doneBody)
  let oLen : GAtom := aOpen topChildScope (natToTerm (runWorlds prog s₀).length)
  let shA : GAtom := aShut topChildScope
  let dnA : GAtom := aDone (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
  let xG : GAtom := aGot topChildScope (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)
  let R0 : Multiset GAtom := Multiset.ofList [oR, fiA]
  -- 1. Open `one`
  have hStep1 : CtrlStep cfg (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog))
      (R0 + Multiset.ofList [aOpen topChildScope (natToTerm 1),
        aEv topChildScope (bodyPath cfg (pN pRoot)) (worldOf s₀ [] []) (embedProgram prog) (mkQuote gotBody)]) := by
    let evInit : GAtom := aEv pRoot (pN pRoot) (worldOf s₀ [] []) (eOne (embedProgram prog)) (mkQuote doneBody)
    have hLe : Multiset.ofList [evInit] ≤ Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) := by
      rw [Multiset.le_iff_exists_add]
      exact ⟨Multiset.ofList [oR], by rw [add_comm, Multiset.coe_add]; rfl⟩
    have h := CtrlStep.one (cfg := cfg) hLe
    have hSub : (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) - Multiset.ofList [evInit] =
        Multiset.ofList [oR] := by
      apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]; rfl
    change CtrlStep cfg _ ((Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) - Multiset.ofList [evInit] +
        Multiset.ofList [aOpen topChildScope (natToTerm 1), fiA,
          aEv topChildScope (bodyPath cfg (pN pRoot)) (worldOf s₀ [] []) (embedProgram prog) (mkQuote gotBody)]) at h
    rw [hSub] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.swap (aOpen topChildScope (natToTerm 1)) fiA _))
  -- 2. Expand all branches to `got` atoms
  have hStep2 := expand_eval_to_gots (cfg := cfg) hEff topChildScope prog R0 0
    (bodyPath cfg (pN pRoot)) s₀ [] []
  simp only [Nat.zero_add, runWorldsRev_root] at hStep2
  -- 3. Pick `r` to win via `CtrlStep.win`
  let Rrest : Multiset GAtom := Multiset.ofList (rest.map (fun x => BranchItem.toAtom topChildScope (.got x)))
  have hSwapGots : R0 + Multiset.ofList [oLen] +
      Multiset.ofList ((runWorlds prog s₀).map (fun x => BranchItem.toAtom topChildScope (.got x))) =
      (Multiset.ofList [oR, oLen] + Rrest) + Multiset.ofList [xG, fiA] := by
    rw [Multiset.coe_eq_coe.mpr (hPermR.map (fun x => BranchItem.toAtom topChildScope (.got x)))]
    change Multiset.ofList [oR, fiA] + Multiset.ofList [oLen] +
        Multiset.ofList (xG :: rest.map (fun x => BranchItem.toAtom topChildScope (.got x))) = _
    rw [← multiset_add_singleton_cons xG]
    have hL : Multiset.ofList [oR, fiA] + Multiset.ofList [oLen] + (Rrest + Multiset.ofList [xG]) =
        Multiset.ofList [oR, fiA, oLen, xG] + Rrest := by
      have : Multiset.ofList [oR, fiA] + Multiset.ofList [oLen] + (Rrest + Multiset.ofList [xG]) =
          (Multiset.ofList [oR, fiA] + Multiset.ofList [oLen] + Multiset.ofList [xG]) + Rrest := by ac_rfl
      rw [this, Multiset.coe_add, Multiset.coe_add]; rfl
    have hR : (Multiset.ofList [oR, oLen] + Rrest) + Multiset.ofList [xG, fiA] =
        Multiset.ofList [oR, oLen, xG, fiA] + Rrest := by
      rw [add_right_comm, Multiset.coe_add]; rfl
    rw [hL, hR]; congr 1
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton fiA [oLen, xG]).symm)
  have hStep3 : CtrlStep cfg
      ((Multiset.ofList [oR, oLen] + Rrest) + Multiset.ofList [xG, fiA])
      (Multiset.ofList [oR, oLen, dnA] + Multiset.ofList [shA] + Rrest) := by
    have hLe : Multiset.ofList [xG, fiA] ≤ (Multiset.ofList [oR, oLen] + Rrest) + Multiset.ofList [xG, fiA] :=
      Multiset.le_add_left _ _
    have h := CtrlStep.win (cfg := cfg) hLe
    change CtrlStep cfg _ ((Multiset.ofList [oR, oLen] + Rrest) + Multiset.ofList [xG, fiA] -
        Multiset.ofList [xG, fiA] +
        Multiset.ofList [shA, inst4 doneBody pRoot (pN (pN pRoot)) (worldOf r.state r.intents.reverse r.branch) (worldResultToVal r)]) at h
    rw [add_tsub_cancel_right, inst4_doneBody] at h
    convert h using 1
    have hL : Multiset.ofList [oR, oLen, dnA] + Multiset.ofList [shA] + Rrest =
        Multiset.ofList [oR, oLen, dnA, shA] + Rrest := by rw [Multiset.coe_add]; rfl
    have hR : Multiset.ofList [oR, oLen] + Rrest + Multiset.ofList [shA, dnA] =
        Multiset.ofList [oR, oLen, shA, dnA] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
    rw [hL, hR]; congr 1
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons oLen (List.Perm.swap shA dnA [])))
  -- 4. Drain all remaining losing `got` atoms via `late`
  have hStep4 := late_drain_all (cfg := cfg) topChildScope (Multiset.ofList [oR, oLen, dnA]) rest
  have hFinalEq : Multiset.ofList [oR, oLen, dnA] + Multiset.ofList [shA] =
      Multiset.ofList [oR, oLen, shA, dnA] := by
    rw [Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons oLen (List.Perm.swap shA dnA [])))
  have hCtrlRun : Relation.ReflTransGen (CtrlStep cfg) (Multiset.ofList (initOneAtoms (Fn := Fn) s₀ prog))
      (Multiset.ofList [oR, oLen, shA, dnA]) :=
    Relation.ReflTransGen.head hStep1
      ((hStep2.trans (hSwapGots ▸ Relation.ReflTransGen.single hStep3)).trans (hFinalEq ▸ hStep4))
  obtain ⟨st', hRS, hCarry⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState (initOneAtoms (Fn := Fn) s₀ prog)) hCtrlRun
  have hInvDone : OnePhase cfg prog s₀ (Multiset.ofList [oR, oLen, shA, dnA]) := by
    have h0 := OnePhase.shutting (Fn := Fn) (cfg := cfg) (prog := prog) (s₀ := s₀) (runWorlds prog s₀).length r ⟨i, hi, hSel⟩ ([] : List BItem)
    simpa only [List.map_nil, Multiset.coe_nil, add_zero] using h0
  have hTermCtrl : ∀ M'', ¬ CtrlStep cfg (Multiset.ofList [oR, oLen, shA, dnA]) M'' :=
    (one_terminal_iff_shutDone hEff prog s₀ hInvDone).mpr ⟨(runWorlds prog s₀).length, r, i, hi, hSel, rfl⟩
  exact ⟨st', r, hSel, hRS, (ruleSyntax_terminal_iff_ctrl hCarry).mpr hTermCtrl, hCarry⟩

/-! ### Failure propagation for `one` on empty computations (`EmptyExpr` → `nothing`) -/

/-- Expressions whose branches all terminate in `empty` without producing any value
(allowing `write`/`intent` whenever `withEff = true`, and arbitrary `empty`/`both`
trees under every configuration). -/
inductive EmptyExpr (withEff : Bool) : GExpr → Prop where
  | empty : EmptyExpr withEff eEmpty
  | both {e1 e2} : EmptyExpr withEff e1 → EmptyExpr withEff e2 → EmptyExpr withEff (eBoth e1 e2)
  | write {st e} (h : withEff = true) : EmptyExpr withEff e → EmptyExpr withEff (eWrite st e)
  | intent {req e} (h : withEff = true) : EmptyExpr withEff e → EmptyExpr withEff (eIntent req e)

private theorem emptyExpr_ne_val {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (v : GVal) : e ≠ eVal v := by
  cases h <;> intro hEq <;> cases hEq
private theorem emptyExpr_ne_emit {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (a : GVal) : e ≠ eEmit a := by
  cases h <;> intro hEq <;> cases hEq
private theorem emptyExpr_ne_let {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (e1 : GExpr) (b : Term Sig [] .lam) : e ≠ eLet e1 b := by
  cases h <;> intro hEq <;> cases hEq
private theorem emptyExpr_ne_call {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (f : GroundFn State Answer Intent Fn) (v : GVal) : e ≠ eCall f v := by
  cases h <;> intro hEq <;> cases hEq
private theorem emptyExpr_ne_all {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (e1 : GExpr) : e ≠ eAll e1 := by
  cases h <;> intro hEq <;> cases hEq
private theorem emptyExpr_ne_one {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (e1 : GExpr) : e ≠ eOne e1 := by
  cases h <;> intro hEq <;> cases hEq
private theorem emptyExpr_ne_readProg {withEff : Bool} {e : GExpr} (h : EmptyExpr withEff e) (next : State → EffectProg State Answer Intent) :
    e ≠ eReadProg next := by
  cases h <;> intro hEq <;> cases hEq

def opBaseFuel : {s : ControlSrt} → ControlOp State Answer Intent Fn s → Nat
  | _, .eBoth => 3
  | _, _ => 1

mutual
  /-- Strictly decreasing structural fuel for `EmptyExpr` evaluation. -/
  def exprFuel {Γ : Ctx Sig} {s : ControlSrt} : Term Sig Γ s → Nat
    | .var _ => 0
    | .op op args => argsFuel args + opBaseFuel op
  def argsFuel {Γ : Ctx Sig} {ls : List (List ControlSrt × ControlSrt)} :
      Args Sig ls Γ → Nat
    | .nil => 0
    | .cons t ts => exprFuel t + argsFuel ts
end

private theorem exprFuel_eEmpty : exprFuel (eEmpty (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) (Γ := [])) = 1 := rfl
private theorem exprFuel_eBoth (e1 e2 : GExpr) :
    exprFuel (eBoth e1 e2) = exprFuel e1 + exprFuel e2 + 3 := by
  simp [eBoth, exprFuel, argsFuel, opBaseFuel]
private theorem exprFuel_eWrite (st : GroundState State Answer Intent Fn) (e : GExpr) :
    exprFuel (eWrite st e) = exprFuel st + exprFuel e + 1 := by
  simp [eWrite, exprFuel, argsFuel, opBaseFuel]
private theorem exprFuel_eIntent (req : GroundIntent State Answer Intent Fn) (e : GExpr) :
    exprFuel (eIntent req e) = exprFuel req + exprFuel e + 1 := by
  simp [eIntent, exprFuel, argsFuel, opBaseFuel]

/-- One active branch inside an `EmptyExpr`-governed `one` scope. -/
structure EmptyItem (State Answer Intent Fn : Type) (withEff : Bool) where
  p : GroundPath State Answer Intent Fn
  st : GroundState State Answer Intent Fn
  ints : GroundIntents State Answer Intent Fn
  tr : GroundTrace State Answer Intent Fn
  e : GroundExpr State Answer Intent Fn
  hEmpty : EmptyExpr withEff e

def EmptyItem.toAtom {withEff : Bool} (s : GPath) (it : EmptyItem State Answer Intent Fn withEff) : GAtom :=
  aEv s it.p (mkWorld it.st it.ints it.tr) it.e (mkQuote gotBody)

def emptyItemsFuel {withEff : Bool} : List (EmptyItem State Answer Intent Fn withEff) → Nat
  | [] => 0
  | it :: rest => (exprFuel it.e + 1) + emptyItemsFuel rest

private theorem emptyItemsFuel_perm {withEff : Bool} {xs ys : List (EmptyItem State Answer Intent Fn withEff)} (h : xs.Perm ys) :
    emptyItemsFuel xs = emptyItemsFuel ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [emptyItemsFuel, ih]
  | swap _ _ _ => simp [emptyItemsFuel]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem emptyItem_toAtom_inj {withEff : Bool} (s : GPath) :
    Function.Injective (EmptyItem.toAtom (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) (withEff := withEff) s) := by
  rintro ⟨p1, st1, i1, t1, e1, h1⟩ ⟨p2, st2, i2, t2, e2, h2⟩ hEq
  obtain ⟨_, hp, hw, he, _⟩ := aEv_inj hEq
  obtain ⟨hst, hi, ht⟩ := mkWorld_inj hw
  subst hp; subst hst; subst hi; subst ht; subst he; rfl

/-- Three-phase invariant for `one e` when `EmptyExpr cfg.withEffects e`. -/
inductive EmptyOnePhase (cfg : RuleConfig) (t p₀ : GPath)
    (st₀ : GroundState State Answer Intent Fn) (ints₀ : GIntents) (tr₀ : GTrace)
    (e₀ : GExpr) (hE₀ : EmptyExpr cfg.withEffects e₀) (k₀ : CBody) (n₀ : Nat) :
    Multiset GAtom → Prop where
  | start : EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
      (Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)])
  | running (items : List (EmptyItem State Answer Intent Fn cfg.withEffects)) : EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
      (Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))))
  | done : EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
      (Multiset.ofList [aOpen t (natToTerm n₀)])

noncomputable def emptyOneMeasure (withEff : Bool) (t p₀ : GPath)
    (st₀ : GroundState State Answer Intent Fn) (ints₀ : GIntents) (tr₀ : GTrace)
    (e₀ : GExpr) (k₀ : CBody) (n₀ : Nat) (M : Multiset GAtom) : Nat :=
  if M = Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
      aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] then
    exprFuel e₀ + 3
  else if hR : ∃ items : List (EmptyItem State Answer Intent Fn withEff),
      M = Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) then
    emptyItemsFuel (Classical.choose hR) + 1
  else 0

private theorem emptyOneMeasure_running (withEff : Bool) (t p₀ : GPath) (ht : t ≠ pC p₀)
    (st₀ : GroundState State Answer Intent Fn) (ints₀ : GIntents) (tr₀ : GTrace)
    (e₀ : GExpr) (k₀ : CBody) (n₀ : Nat) (items : List (EmptyItem State Answer Intent Fn withEff)) :
    emptyOneMeasure withEff t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀
      (Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀)))) =
      emptyItemsFuel items + 1 := by
  unfold emptyOneMeasure
  have hNeStart : (Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
      aOpen (pC p₀) (natToTerm items.length),
      aFirst (pC p₀) t p₀ (mkQuote k₀)] +
      Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) : Multiset GAtom) ≠
      Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] := by
    intro hEq
    have hMem : (aFirst (pC p₀) t p₀ (mkQuote k₀) : GAtom) ∈
        (Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
          aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] : Multiset GAtom) := by
      rw [← hEq]; simp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with h | h <;> cases h
  have hEx : ∃ items' : List (EmptyItem State Answer Intent Fn withEff),
      Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) =
      Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items'.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) := ⟨items, rfl⟩
  simp only [hNeStart, hEx, ↓reduceIte, ↓reduceDIte]
  generalize hci : Classical.choose hEx = items'
  have hSpec := Classical.choose_spec hEx
  rw [hci] at hSpec
  have hLenMem : aOpen (pC p₀) (natToTerm (Fn := Fn) items.length) ∈
      Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items'.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) := by
    rw [← hSpec]; simp
  have hLenEq : (natToTerm (Fn := Fn) items.length : GNat) = natToTerm items'.length := by
    rcases Multiset.mem_add.mp hLenMem with hF | hI
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with h1 | h2 | h3
      · exact absurd (aOpen_inj h1).1.symm ht
      · exact (aOpen_inj h2).2
      · cases h3
    · simp only [Multiset.mem_coe, List.mem_map] at hI
      obtain ⟨it, _, hEq⟩ := hI; cases hEq
  rw [hLenEq] at hSpec
  have hMapEq : (Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) : Multiset GAtom) =
      Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) :=
    add_left_cancel hSpec
  have hPerm : items.Perm items' :=
    perm_of_map_perm_inj (emptyItem_toAtom_inj (pC p₀)) (Multiset.coe_eq_coe.mp hMapEq)
  rw [emptyItemsFuel_perm hPerm]

private theorem emptyOneMeasure_done (withEff : Bool) (t p₀ : GPath)
    (st₀ : GroundState State Answer Intent Fn) (ints₀ : GIntents) (tr₀ : GTrace)
    (e₀ : GExpr) (k₀ : CBody) (n₀ : Nat) :
    emptyOneMeasure withEff t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ (Multiset.ofList [aOpen t (natToTerm n₀)]) = 0 := by
  unfold emptyOneMeasure
  have h1 : (Multiset.ofList [aOpen t (natToTerm n₀)] : Multiset GAtom) ≠
      Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] := by
    intro hEq
    have hMem : aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀) ∈
        (Multiset.ofList [aOpen t (natToTerm n₀)] : Multiset GAtom) := by rw [hEq]; simp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem; cases hMem
  have h2 : ¬ ∃ items : List (EmptyItem State Answer Intent Fn withEff),
      (Multiset.ofList [aOpen t (natToTerm n₀)] : Multiset GAtom) =
      Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
        aOpen (pC p₀) (natToTerm items.length),
        aFirst (pC p₀) t p₀ (mkQuote k₀)] +
        Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) := by
    rintro ⟨items, hEq⟩
    have hMem : aFirst (pC p₀) t p₀ (mkQuote k₀) ∈
        (Multiset.ofList [aOpen t (natToTerm n₀)] : Multiset GAtom) := by rw [hEq]; simp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem; cases hMem
  simp only [h1, h2, ↓reduceIte, ↓reduceDIte]

/-- **Main Theorem 2C (Exact `nothing` Failure Propagation on Empty Expressions)**:
When `EmptyExpr cfg.withEffects e₀` (all branches evaluate to `empty`, with
arbitrary `both`, and `write`/`intent` when `cfg.withEffects = true`) and
`t ≠ pC p₀`:
1. Every `CtrlStep` run from `[aOpen t (nSucc (natToTerm n₀)), aEv t p₀ w₀ (eOne e₀) (mkQuote k₀)]`
   terminates in at most `exprFuel e₀ + 3` steps;
2. `win` NEVER fires (zero `aGot` / `aShut` atoms are ever produced);
3. Every terminal reachable `RuleSyntax.Transition` space is EXACTLY
   `{ aOpen t (natToTerm n₀) }` — propagating failure cleanly via `nothing` to
   the parent scope's branch counter! -/
theorem one_empty_nothing_soundness {cfg : RuleConfig} (t p₀ : GPath) (ht : t ≠ pC p₀)
    (st₀ : GroundState State Answer Intent Fn) (ints₀ : GIntents) (tr₀ : GTrace)
    (e₀ : GExpr) (hE₀ : EmptyExpr cfg.withEffects e₀) (k₀ : CBody) (n₀ : Nat) :
    let init := [aOpen t (nSucc (natToTerm n₀)),
      aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)]
    (∀ k M', StepN (CtrlStep cfg) k (Multiset.ofList init) M' → k ≤ exprFuel e₀ + 3) ∧
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState init) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st' st'') →
      CarriesBag st' (Multiset.ofList [aOpen t (natToTerm n₀)])) := by
  intro init
  have hStepPres : ∀ {M M' : Multiset GAtom},
      EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀ M →
      CtrlStep cfg M M' →
      EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀ M' ∧
        emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ M' <
          emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ M := by
    intro M M' hInv hStep
    cases hInv with
    | start =>
        have hOnlyOne : ∀ s p w e k,
            aEv s p w e (mkQuote k) ∈ (Multiset.ofList init : Multiset GAtom) →
            s = t ∧ p = p₀ ∧ w = mkWorld st₀ ints₀ tr₀ ∧ e = eOne e₀ ∧ k = k₀ := by
          intro s p w e k hMem
          simp only [init, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with h1 | h2
          · cases h1
          · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h2; exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
        have hNoOther : ∀ a : GAtom, a ∈ (Multiset.ofList init : Multiset GAtom) →
            (∀ s w v, a ≠ aGot s w v) ∧ (∀ s u p w k, a ≠ aThen s u p w k) ∧
            (∀ s u p k, a ≠ aFirst s u p k) ∧ (∀ s, a ≠ aShut s) := by
          intro a ha
          simp only [init, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;>
            refine ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ _ _ h; cases h),
                    (by intro _ _ _ _ h; cases h), (by intro _ h; cases h)⟩
        cases hStep with
        | @one s p w e k hLe =>
            obtain ⟨hs, hp, hw, he, hk⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe)
            have he' : e = e₀ := eOne_inj he
            subst s; subst p; subst w; subst e; subst k
            have hSub : (Multiset.ofList init : Multiset GAtom) -
                Multiset.ofList [aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] =
                Multiset.ofList [aOpen t (nSucc (natToTerm n₀))] := by
              apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]; rfl
            let it0 : EmptyItem State Answer Intent Fn cfg.withEffects := ⟨bodyPath cfg p₀, st₀, ints₀, tr₀, e₀, hE₀⟩
            have hM' : (Multiset.ofList init : Multiset GAtom) -
                Multiset.ofList [aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] +
                Multiset.ofList [aOpen (pC p₀) (nSucc nZero), aFirst (pC p₀) t p₀ (mkQuote k₀),
                  aEv (pC p₀) (bodyPath cfg p₀) (mkWorld st₀ ints₀ tr₀) e₀ (mkQuote gotBody)] =
                Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
                  aOpen (pC p₀) (natToTerm ([it0] : List (EmptyItem State Answer Intent Fn cfg.withEffects)).length),
                  aFirst (pC p₀) t p₀ (mkQuote k₀)] +
                  Multiset.ofList (([it0] : List (EmptyItem State Answer Intent Fn cfg.withEffects)).map (EmptyItem.toAtom (pC p₀))) := by
              rw [hSub, Multiset.coe_add, Multiset.coe_add]; rfl
            rw [hM']
            refine ⟨EmptyOnePhase.running [it0], ?_⟩
            rw [emptyOneMeasure_running cfg.withEffects t p₀ ht]
            simp [emptyOneMeasure, emptyItemsFuel, it0]
        | value hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | call hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_add_left_head hLe); cases he
        | both hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | empty hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | all hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | write _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | intent _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | emit _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | readProg _ hLe => obtain ⟨_, _, _, he, _⟩ := hOnlyOne _ _ _ _ _ (mem_le_head hLe); cases he
        | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
        | close hLe => exact absurd rfl ((hNoOther _ (mem_le_third hLe)).2.1 _ _ _ _ _)
        | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _)
        | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.2.1 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
        | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.1 _ _ _ _ _)
        | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _)
    | running items =>
        let F : Multiset GAtom := Multiset.ofList [aOpen t (nSucc (natToTerm n₀)),
          aOpen (pC p₀) (natToTerm items.length), aFirst (pC p₀) t p₀ (mkQuote k₀)]
        let B : Multiset GAtom := Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀)))
        have hEvIn : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ F + B →
            ∃ it ∈ items, s = pC p₀ ∧ p = it.p ∧ w = mkWorld it.st it.ints it.tr ∧ e = it.e ∧ k = gotBody := by
          intro s p w e k hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h | h | h <;> cases h
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨it, hit, hEq⟩ := hB
            obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj hEq
            exact ⟨it, hit, hs.symm, hp.symm, hw.symm, he.symm, (mkQuote_inj hk).symm⟩
        have hNoGot : ∀ s w v, aGot s w v ∉ F + B := by
          intro s w v hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h | h | h <;> cases h
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨_, _, hEq⟩ := hB; cases hEq
        have hNoThen : ∀ s u p w k, aThen s u p w k ∉ F + B := by
          intro s u p w k hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h | h | h <;> cases h
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨_, _, hEq⟩ := hB; cases hEq
        have hNoShut : ∀ s, aShut s ∉ F + B := by
          intro s hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h | h | h <;> cases h
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨_, _, hEq⟩ := hB; cases hEq
        have hOpenChild : ∀ m, aOpen (pC p₀) m ∈ F + B → m = natToTerm items.length := by
          intro m hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h1 | h2 | h3
            · exact absurd (aOpen_inj h1).1.symm ht
            · exact (aOpen_inj h2).2
            · cases h3
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨_, _, hEq⟩ := hB; cases hEq
        have hOpenParent : ∀ m, aOpen t m ∈ F + B → m = nSucc (natToTerm n₀) := by
          intro m hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h1 | h2 | h3
            · exact (aOpen_inj h1).2
            · exact absurd (aOpen_inj h2).1 ht
            · cases h3
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨_, _, hEq⟩ := hB; cases hEq
        have hFirstIn : ∀ s u p k, aFirst s u p (mkQuote k) ∈ F + B →
            s = pC p₀ ∧ u = t ∧ p = p₀ ∧ k = k₀ := by
          intro s u p k hMem
          rcases Multiset.mem_add.mp hMem with hF | hB
          · simp only [F, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with h1 | h2 | h3
            · cases h1
            · cases h2
            · obtain ⟨hs, hu, hp, hk⟩ := aFirst_inj h3; exact ⟨hs, hu, hp, mkQuote_inj hk⟩
          · simp only [B, Multiset.mem_coe, List.mem_map] at hB
            obtain ⟨_, _, hEq⟩ := hB; cases hEq
        cases hStep with
        | value hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (emptyExpr_ne_val it.hEmpty _)
        | letStep hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (emptyExpr_ne_let it.hEmpty _ _)
        | call hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_add_left_head hLe); exact absurd he.symm (emptyExpr_ne_call it.hEmpty _ _)
        | all hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (emptyExpr_ne_all it.hEmpty _)
        | one hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (emptyExpr_ne_one it.hEmpty _)
        | emit _ hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (emptyExpr_ne_emit it.hEmpty _)
        | readProg _ hLe => obtain ⟨it, _, _, _, _, he, _⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe); exact absurd he.symm (emptyExpr_ne_readProg it.hEmpty _)
        | keep hLe => exact absurd (mem_le_add_left_head hLe) (hNoGot _ _ _)
        | close hLe => exact absurd (mem_le_third hLe) (hNoThen _ _ _ _ _)
        | win hLe => exact absurd (mem_le_head hLe) (hNoGot _ _ _)
        | drop hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
        | late hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
        | shutThen _ hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
        | shutFirst _ hLe => exact absurd (mem_le_add_right_head hLe) (hNoShut _)
        | @empty s p w k m hLe =>
            obtain ⟨it, hHit, rfl, rfl, rfl, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
            have hm : nSucc m = natToTerm items.length := hOpenChild _ (mem_le_second hLe)
            classical
            let rest := items.erase it
            have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
            have hLen : items.length = rest.length + 1 := by simpa using hPermIt.length_eq
            have hm' : m = natToTerm rest.length := by
              rw [hLen] at hm; exact (Args.cons.inj (eq_of_heq (Term.op.inj hm).2)).1
            subst hm'
            let oP : GAtom := aOpen t (nSucc (natToTerm n₀))
            let oOld : GAtom := aOpen (pC p₀) (nSucc (natToTerm rest.length))
            let oNew : GAtom := aOpen (pC p₀) (natToTerm rest.length)
            let fiA : GAtom := aFirst (pC p₀) t p₀ (mkQuote k₀)
            let xOld : GAtom := it.toAtom (pC p₀)
            let Rrest : Multiset GAtom := Multiset.ofList (rest.map (EmptyItem.toAtom (pC p₀)))
            have hB : B = Multiset.ofList [xOld] + Rrest := by
              change Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) = _
              rw [Multiset.coe_add]
              exact Multiset.coe_eq_coe.mpr (hPermIt.map (EmptyItem.toAtom (pC p₀)))
            have hF : F = Multiset.ofList [oP, oOld, fiA] := by simp only [F, oP, oOld, fiA, hLen, natToTerm]
            have hSub : F + B - Multiset.ofList [xOld, oOld] = Multiset.ofList [oP, fiA] + Rrest := by
              apply multiset_sub_eq_of_eq_add
              rw [hF, hB]
              have h1 : Multiset.ofList [oP, oOld, fiA] + (Multiset.ofList [xOld] + Rrest) =
                  Multiset.ofList [oP, oOld, fiA, xOld] + Rrest := by rw [← add_assoc, Multiset.coe_add]; rfl
              have h2 : Multiset.ofList [oP, fiA] + Rrest + Multiset.ofList [xOld, oOld] =
                  Multiset.ofList [oP, fiA, xOld, oOld] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
              rw [h1, h2]; congr 1
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oP (List.perm_append_singleton oOld [fiA, xOld]).symm)
            have hBagEq : F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew] =
                Multiset.ofList [oP, oNew, fiA] + Rrest := by
              rw [hSub, add_right_comm, Multiset.coe_add]
              congr 1; exact Multiset.coe_eq_coe.mpr (List.Perm.cons oP (List.Perm.swap oNew fiA []))
            have hStepEq : F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) eEmpty (mkQuote gotBody), oOld] +
                Multiset.ofList [oNew] = Multiset.ofList [oP, oNew, fiA] + Rrest := by
              rw [he]; exact hBagEq
            change EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) eEmpty (mkQuote gotBody), oOld] + Multiset.ofList [oNew]) ∧
              emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) eEmpty (mkQuote gotBody), oOld] + Multiset.ofList [oNew]) <
                emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ (F + B)
            rw [hStepEq]
            refine ⟨EmptyOnePhase.running rest, ?_⟩
            dsimp only [oP, oNew, fiA, Rrest]
            rw [emptyOneMeasure_running cfg.withEffects t p₀ ht, emptyOneMeasure_running cfg.withEffects t p₀ ht]
            have hFuel := emptyItemsFuel_perm hPermIt
            simp only [emptyItemsFuel] at hFuel
            omega
        | @both s p st ints tr a b k m hLe =>
            obtain ⟨it, hHit, rfl, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
            obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
            have hm : m = natToTerm items.length := hOpenChild _ (mem_le_second hLe)
            subst hm
            have hAB : EmptyExpr cfg.withEffects a ∧ EmptyExpr cfg.withEffects b := by
              have hE := it.hEmpty; rw [← he] at hE
              cases hE with
              | both ha hb => exact ⟨ha, hb⟩
            classical
            let rest := items.erase it
            let itL : EmptyItem State Answer Intent Fn cfg.withEffects := ⟨pL it.p, it.st, it.ints, trL it.tr, a, hAB.1⟩
            let itR : EmptyItem State Answer Intent Fn cfg.withEffects := ⟨pR it.p, it.st, it.ints, trR it.tr, b, hAB.2⟩
            let items' := itL :: itR :: rest
            have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
            have hLen : items'.length = items.length + 1 := by have := hPermIt.length_eq; simp [items', rest] at *; omega
            let oP : GAtom := aOpen t (nSucc (natToTerm n₀))
            let oOld : GAtom := aOpen (pC p₀) (natToTerm items.length)
            let oNew : GAtom := aOpen (pC p₀) (natToTerm items'.length)
            let fiA : GAtom := aFirst (pC p₀) t p₀ (mkQuote k₀)
            let xOld : GAtom := it.toAtom (pC p₀)
            let xL : GAtom := itL.toAtom (pC p₀)
            let xR : GAtom := itR.toAtom (pC p₀)
            let Rrest : Multiset GAtom := Multiset.ofList (rest.map (EmptyItem.toAtom (pC p₀)))
            have hB : B = Multiset.ofList [xOld] + Rrest := by
              change Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) = _
              rw [Multiset.coe_add]; exact Multiset.coe_eq_coe.mpr (hPermIt.map (EmptyItem.toAtom (pC p₀)))
            have hSub : F + B - Multiset.ofList [xOld, oOld] = Multiset.ofList [oP, fiA] + Rrest := by
              apply multiset_sub_eq_of_eq_add
              change Multiset.ofList [oP, oOld, fiA] + B = Multiset.ofList [oP, fiA] + Rrest + Multiset.ofList [xOld, oOld]
              rw [hB]
              have h1 : Multiset.ofList [oP, oOld, fiA] + (Multiset.ofList [xOld] + Rrest) =
                  Multiset.ofList [oP, oOld, fiA, xOld] + Rrest := by rw [← add_assoc, Multiset.coe_add]; rfl
              have h2 : Multiset.ofList [oP, fiA] + Rrest + Multiset.ofList [xOld, oOld] =
                  Multiset.ofList [oP, fiA, xOld, oOld] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
              rw [h1, h2]; congr 1
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oP (List.perm_append_singleton oOld [fiA, xOld]).symm)
            have hBagEq : F + B - Multiset.ofList [xOld, oOld] + Multiset.ofList [oNew, xL, xR] =
                Multiset.ofList [oP, oNew, fiA] + Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) := by
              rw [hSub]
              have h1 : Multiset.ofList [oP, fiA] + Rrest + Multiset.ofList [oNew, xL, xR] =
                  Multiset.ofList [oP, fiA, oNew, xL, xR] + Rrest := by rw [add_right_comm, Multiset.coe_add]; rfl
              have h2 : Multiset.ofList [oP, oNew, fiA] + Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) =
                  Multiset.ofList [oP, oNew, fiA, xL, xR] + Rrest := by
                change Multiset.ofList [oP, oNew, fiA] + Multiset.ofList ([xL, xR] ++ rest.map (EmptyItem.toAtom (pC p₀))) = _
                rw [← Multiset.coe_add, ← add_assoc, Multiset.coe_add]; rfl
              rw [h1, h2]; congr 1
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oP (List.Perm.swap oNew fiA [xL, xR]))
            have hoNew : (nSucc (natToTerm items.length) : GNat) = natToTerm items'.length := by rw [hLen]; rfl
            have hStepEq : F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eBoth a b) (mkQuote gotBody), oOld] +
                Multiset.ofList [aOpen (pC p₀) (nSucc (natToTerm items.length)), xL, xR] =
                Multiset.ofList [oP, oNew, fiA] + Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) := by
              rw [he, hoNew]; exact hBagEq
            change EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eBoth a b) (mkQuote gotBody), oOld] +
                  Multiset.ofList [aOpen (pC p₀) (nSucc (natToTerm items.length)), xL, xR]) ∧
              emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eBoth a b) (mkQuote gotBody), oOld] +
                  Multiset.ofList [aOpen (pC p₀) (nSucc (natToTerm items.length)), xL, xR]) <
                emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ (F + B)
            rw [hStepEq]
            refine ⟨EmptyOnePhase.running items', ?_⟩
            dsimp only [oP, oNew, fiA]
            rw [emptyOneMeasure_running cfg.withEffects t p₀ ht, emptyOneMeasure_running cfg.withEffects t p₀ ht]
            have hFuel := emptyItemsFuel_perm hPermIt
            simp only [items', emptyItemsFuel, itL, itR] at hFuel ⊢
            rw [← he, exprFuel_eBoth] at hFuel
            omega
        | @write s p st st' ints tr e k _ hLe =>
            obtain ⟨it, hHit, rfl, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
            obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
            have hEe : EmptyExpr cfg.withEffects e := by
              have hE := it.hEmpty; rw [← he] at hE; cases hE with | write _ h => exact h
            classical
            let rest := items.erase it
            let it' : EmptyItem State Answer Intent Fn cfg.withEffects := ⟨pN it.p, st', it.ints, it.tr, e, hEe⟩
            let items' := it' :: rest
            have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
            have hLen : items'.length = items.length := by have := hPermIt.length_eq; simp [items', rest] at *; omega
            have hSub : F + B - Multiset.ofList [it.toAtom (pC p₀)] = F + Multiset.ofList (rest.map (EmptyItem.toAtom (pC p₀))) := by
              apply multiset_sub_eq_of_eq_add
              have hB : B = Multiset.ofList (rest.map (EmptyItem.toAtom (pC p₀))) + Multiset.ofList [it.toAtom (pC p₀)] := by
                change Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) = _
                rw [multiset_add_singleton_cons]
                exact Multiset.coe_eq_coe.mpr (hPermIt.map (EmptyItem.toAtom (pC p₀)))
              rw [hB, add_assoc]
            have hStepEq : F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eWrite st' e) (mkQuote gotBody)] +
                Multiset.ofList [it'.toAtom (pC p₀)] =
                Multiset.ofList [aOpen t (nSucc (natToTerm n₀)), aOpen (pC p₀) (natToTerm items'.length),
                  aFirst (pC p₀) t p₀ (mkQuote k₀)] + Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) := by
              rw [he]; change F + B - Multiset.ofList [it.toAtom (pC p₀)] + Multiset.ofList [it'.toAtom (pC p₀)] = _
              rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
            change EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eWrite st' e) (mkQuote gotBody)] +
                  Multiset.ofList [it'.toAtom (pC p₀)]) ∧
              emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eWrite st' e) (mkQuote gotBody)] +
                  Multiset.ofList [it'.toAtom (pC p₀)]) <
                emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ (F + B)
            rw [hStepEq]
            refine ⟨EmptyOnePhase.running items', ?_⟩
            rw [emptyOneMeasure_running cfg.withEffects t p₀ ht, emptyOneMeasure_running cfg.withEffects t p₀ ht]
            have hFuel := emptyItemsFuel_perm hPermIt
            simp only [items', emptyItemsFuel, it'] at hFuel ⊢
            rw [← he, exprFuel_eWrite] at hFuel
            omega
        | @intent s p st ints tr req e k _ hLe =>
            obtain ⟨it, hHit, rfl, rfl, hw, he, rfl⟩ := hEvIn _ _ _ _ _ (mem_le_head hLe)
            obtain ⟨rfl, rfl, rfl⟩ := mkWorld_inj hw
            have hEe : EmptyExpr cfg.withEffects e := by
              have hE := it.hEmpty; rw [← he] at hE; cases hE with | intent _ h => exact h
            classical
            let rest := items.erase it
            let it' : EmptyItem State Answer Intent Fn cfg.withEffects := ⟨pN it.p, it.st, iCons req it.ints, it.tr, e, hEe⟩
            let items' := it' :: rest
            have hPermIt : items.Perm (it :: rest) := List.perm_cons_erase hHit
            have hLen : items'.length = items.length := by have := hPermIt.length_eq; simp [items', rest] at *; omega
            have hSub : F + B - Multiset.ofList [it.toAtom (pC p₀)] = F + Multiset.ofList (rest.map (EmptyItem.toAtom (pC p₀))) := by
              apply multiset_sub_eq_of_eq_add
              have hB : B = Multiset.ofList (rest.map (EmptyItem.toAtom (pC p₀))) + Multiset.ofList [it.toAtom (pC p₀)] := by
                change Multiset.ofList (items.map (EmptyItem.toAtom (pC p₀))) = _
                rw [multiset_add_singleton_cons]
                exact Multiset.coe_eq_coe.mpr (hPermIt.map (EmptyItem.toAtom (pC p₀)))
              rw [hB, add_assoc]
            have hStepEq : F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eIntent req e) (mkQuote gotBody)] +
                Multiset.ofList [it'.toAtom (pC p₀)] =
                Multiset.ofList [aOpen t (nSucc (natToTerm n₀)), aOpen (pC p₀) (natToTerm items'.length),
                  aFirst (pC p₀) t p₀ (mkQuote k₀)] + Multiset.ofList (items'.map (EmptyItem.toAtom (pC p₀))) := by
              rw [he]; change F + B - Multiset.ofList [it.toAtom (pC p₀)] + Multiset.ofList [it'.toAtom (pC p₀)] = _
              rw [hSub, add_assoc, multiset_add_singleton_cons, hLen]; rfl
            change EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eIntent req e) (mkQuote gotBody)] +
                  Multiset.ofList [it'.toAtom (pC p₀)]) ∧
              emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀
                (F + B - Multiset.ofList [aEv (pC p₀) it.p (mkWorld it.st it.ints it.tr) (eIntent req e) (mkQuote gotBody)] +
                  Multiset.ofList [it'.toAtom (pC p₀)]) <
                emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ (F + B)
            rw [hStepEq]
            refine ⟨EmptyOnePhase.running items', ?_⟩
            rw [emptyOneMeasure_running cfg.withEffects t p₀ ht, emptyOneMeasure_running cfg.withEffects t p₀ ht]
            have hFuel := emptyItemsFuel_perm hPermIt
            simp only [items', emptyItemsFuel, it'] at hFuel ⊢
            rw [← he, exprFuel_eIntent] at hFuel
            omega
        | @nothing s u p k m hLe =>
            obtain ⟨hs, hu, hp, hk⟩ := hFirstIn _ _ _ _ (mem_le_second hLe)
            subst s; subst u; subst p; subst k
            have hZ : nZero = natToTerm items.length := hOpenChild _ (mem_le_head hLe)
            have hP : nSucc m = nSucc (natToTerm n₀) := hOpenParent _ (mem_le_third hLe)
            have hm' : m = natToTerm n₀ := (Args.cons.inj (eq_of_heq (Term.op.inj hP).2)).1
            subst hm'
            have hNil : items = [] := by
              cases items with | nil => rfl | cons _ _ => cases hZ
            subst hNil
            let oP : GAtom := aOpen t (nSucc (natToTerm n₀))
            let oZ : GAtom := aOpen (pC p₀) nZero
            let fiA : GAtom := aFirst (pC p₀) t p₀ (mkQuote k₀)
            have hSub : F + B - Multiset.ofList [oZ, fiA, oP] = Multiset.ofList [] := by
              apply multiset_sub_eq_of_eq_add
              have hFB : F + B = Multiset.ofList [oP, oZ, fiA] := by
                change Multiset.ofList [oP, oZ, fiA] + Multiset.ofList [] = _
                rw [Multiset.coe_nil, add_zero]
              rw [hFB, Multiset.coe_nil, zero_add]
              exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton oP [oZ, fiA]).symm
            have hBagEq : F + B - Multiset.ofList [oZ, fiA, oP] + Multiset.ofList [aOpen t (natToTerm n₀)] =
                Multiset.ofList [aOpen t (natToTerm n₀)] := by
              rw [hSub, Multiset.coe_nil, zero_add]
            change EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀
                (F + B - Multiset.ofList [oZ, fiA, oP] + Multiset.ofList [aOpen t (natToTerm n₀)]) ∧
              emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀
                (F + B - Multiset.ofList [oZ, fiA, oP] + Multiset.ofList [aOpen t (natToTerm n₀)]) <
                emptyOneMeasure cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀ (F + B)
            rw [hBagEq]
            refine ⟨EmptyOnePhase.done, ?_⟩
            rw [emptyOneMeasure_done, emptyOneMeasure_running cfg.withEffects t p₀ ht]
            omega
    | done =>
        have hNo : ∀ a ∈ (Multiset.ofList [aOpen t (natToTerm n₀)] : Multiset GAtom),
            (∀ s p w e k, a ≠ aEv s p w e k) ∧ (∀ s w v, a ≠ aGot s w v) ∧
            (∀ s u p w k, a ≠ aThen s u p w k) ∧ (∀ s u p k, a ≠ aFirst s u p k) := by
          intro a ha
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha
          exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
                 (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
        cases hStep with
        | value hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | letStep hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | call hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
        | both hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | empty hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | all hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | keep hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.1 _ _ _)
        | close hLe => exact absurd rfl ((hNo _ (mem_le_third hLe)).2.2.1 _ _ _ _ _)
        | one hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | win hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).2.1 _ _ _)
        | nothing hLe => exact absurd rfl ((hNo _ (mem_le_second hLe)).2.2.2 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
        | late hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.1 _ _ _)
        | shutThen _ hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _ _)
        | shutFirst _ hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.2.2 _ _ _ _)
        | write _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | intent _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | emit _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
        | readProg _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
  have hBT := bounded_termination_of_measure
    (EmptyOnePhase (Fn := Fn) cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀)
    (emptyOneMeasure (Fn := Fn) cfg.withEffects t p₀ st₀ ints₀ tr₀ e₀ k₀ n₀)
    (fun _ _ hI hS => hStepPres hI hS)
  refine ⟨?_, ?_⟩
  · intro k M' hRun
    have hk := (hBT.1 k _ M' .start hRun).1
    simpa [emptyOneMeasure, init] using hk
  · intro st' hRun hTermRS
    obtain ⟨M', hCtrl, hCarry⟩ := ruleSyntax_to_ctrlRun (carriesBag_ctrlState init) hRun
    have hPreserve : ∀ {M₂}, Relation.ReflTransGen (CtrlStep cfg) (Multiset.ofList init) M₂ →
        EmptyOnePhase cfg t p₀ st₀ ints₀ tr₀ e₀ hE₀ k₀ n₀ M₂ := by
      intro M₂ hR
      induction hR with
      | refl => exact .start
      | tail _ hStep ih => exact (hStepPres ih hStep).1
    have hInv' := hPreserve hCtrl
    have hTermCtrl : ∀ M'', ¬ CtrlStep cfg M' M'' := (ruleSyntax_terminal_iff_ctrl hCarry).mp hTermRS
    cases hInv' with
    | start =>
        have hLe : Multiset.ofList [aEv t p₀ (mkWorld st₀ ints₀ tr₀) (eOne e₀) (mkQuote k₀)] ≤ Multiset.ofList init := by
          rw [Multiset.le_iff_exists_add]
          exact ⟨Multiset.ofList [aOpen t (nSucc (natToTerm n₀))], by rw [add_comm, Multiset.coe_add]; rfl⟩
        exact absurd (CtrlStep.one (cfg := cfg) hLe) (hTermCtrl _)
    | running items =>
        cases items with
        | nil =>
            let oP : GAtom := aOpen t (nSucc (natToTerm n₀))
            let oZ : GAtom := aOpen (pC p₀) nZero
            let fiA : GAtom := aFirst (pC p₀) t p₀ (mkQuote k₀)
            have hLe : Multiset.ofList [oZ, fiA, oP] ≤
                Multiset.ofList [oP, oZ, fiA] + Multiset.ofList ([] : List GAtom) := by
              rw [Multiset.coe_nil, add_zero]
              exact le_of_eq (Multiset.coe_eq_coe.mpr (List.perm_append_singleton oP [oZ, fiA]))
            exact absurd (CtrlStep.nothing (cfg := cfg) hLe) (hTermCtrl _)
        | cons hd tl =>
            rcases hd with ⟨p, st, ints, tr, e, hEe⟩
            cases hEe with
            | empty =>
                let oP : GAtom := aOpen t (nSucc (natToTerm n₀))
                let oC : GAtom := aOpen (pC p₀) (nSucc (natToTerm tl.length))
                let fiA : GAtom := aFirst (pC p₀) t p₀ (mkQuote k₀)
                let xE : GAtom := aEv (pC p₀) p (mkWorld st ints tr) eEmpty (mkQuote gotBody)
                let Rtl : Multiset GAtom := Multiset.ofList (tl.map (EmptyItem.toAtom (pC p₀)))
                have hLe : Multiset.ofList [xE, oC] ≤
                    Multiset.ofList [oP, oC, fiA] + Multiset.ofList (xE :: tl.map (EmptyItem.toAtom (pC p₀))) := by
                  rw [Multiset.le_iff_exists_add]
                  refine ⟨Multiset.ofList [oP, fiA] + Rtl, ?_⟩
                  have hL : Multiset.ofList [oP, oC, fiA] + Multiset.ofList (xE :: tl.map (EmptyItem.toAtom (pC p₀))) =
                      Multiset.ofList [oP, oC, fiA, xE] + Rtl := by
                    rw [← multiset_add_singleton_cons xE, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                  have hR : Multiset.ofList [xE, oC] + (Multiset.ofList [oP, fiA] + Rtl) =
                      Multiset.ofList [xE, oC, oP, fiA] + Rtl := by rw [← add_assoc, Multiset.coe_add]; rfl
                  rw [hL, hR]; congr 1
                  exact Multiset.coe_eq_coe.mpr ((List.perm_append_singleton xE [oP, oC, fiA]).trans
                    (List.Perm.cons xE (List.Perm.swap oC oP [fiA])))
                exact absurd (CtrlStep.empty (cfg := cfg) hLe) (hTermCtrl _)
            | @both a b _ _ =>
                let oP : GAtom := aOpen t (nSucc (natToTerm n₀))
                let oC : GAtom := aOpen (pC p₀) (natToTerm (tl.length + 1))
                let fiA : GAtom := aFirst (pC p₀) t p₀ (mkQuote k₀)
                let xE : GAtom := aEv (pC p₀) p (mkWorld st ints tr) (eBoth a b) (mkQuote gotBody)
                let Rtl : Multiset GAtom := Multiset.ofList (tl.map (EmptyItem.toAtom (pC p₀)))
                have hLe : Multiset.ofList [xE, oC] ≤
                    Multiset.ofList [oP, oC, fiA] + Multiset.ofList (xE :: tl.map (EmptyItem.toAtom (pC p₀))) := by
                  rw [Multiset.le_iff_exists_add]
                  refine ⟨Multiset.ofList [oP, fiA] + Rtl, ?_⟩
                  have hL : Multiset.ofList [oP, oC, fiA] + Multiset.ofList (xE :: tl.map (EmptyItem.toAtom (pC p₀))) =
                      Multiset.ofList [oP, oC, fiA, xE] + Rtl := by
                    rw [← multiset_add_singleton_cons xE, ← add_assoc, add_right_comm _ Rtl, Multiset.coe_add]; rfl
                  have hR : Multiset.ofList [xE, oC] + (Multiset.ofList [oP, fiA] + Rtl) =
                      Multiset.ofList [xE, oC, oP, fiA] + Rtl := by rw [← add_assoc, Multiset.coe_add]; rfl
                  rw [hL, hR]; congr 1
                  exact Multiset.coe_eq_coe.mpr ((List.perm_append_singleton xE [oP, oC, fiA]).trans
                    (List.Perm.cons xE (List.Perm.swap oC oP [fiA])))
                exact absurd (CtrlStep.both (cfg := cfg) hLe) (hTermCtrl _)
            | write hEff _ =>
                exact absurd (CtrlStep.write (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTermCtrl _)
            | intent hEff _ =>
                exact absurd (CtrlStep.intent (cfg := cfg) hEff (multiset_le_add_head _ _ _)) (hTermCtrl _)
    | done => exact hCarry

/-! ## Part VI: Nested Child-Scope Cancellation (`shut` Propagation)

We establish BOTH halves of the nested cancellation result:
1. **Negative Control (Bare 13 Transforms, `cfg.propagateShut = false`):**
   When `one` has a winning branch (`val v1`) AND a losing branch that has
   entered a nested child scope (`all (call loop v0)`), after `win` fires:
   - `(shut s₁)` persists forever as a residual token in the space; AND
   - Because `drop` and `late` check only `(read (shut s))` at the SAME scope `s`,
     the losing nested child scope `s₂` (`s₂ ≠ s₁`) keeps taking arbitrarily many
     `call` steps forever — NO terminal `RuleSyntax.Transition` state is reachable!
2. **Concrete Positive Refinement (`cfg.propagateShut = true`):**
   From the EXACT SAME post-`win` space, adding the two 1-line propagation
   transforms `shut-then` and `shut-first` cancels the nested loop in 2 steps
   (`shutThen`, then `drop`), reaching a TERMINAL `RuleSyntax.Transition` state
   that preserves the winning `aDone` atom untouched!
3. **General Transitive Cancellation (`bounded_descendant_cancellation`):**
   Under `cfg.propagateShut = true`, for ANY finite bag `M` containing
   `aShut t₀` (with arbitrary nesting depth of `all`/`one` scopes and arbitrary
   looping subcomputations), there exists a bounded `RuleSyntax.Transition` run
   of length `≤ linkCount M + workCount M` that shuts every descendant scope
   transitively, drains all descendant `aEv`/`aGot`/`aThen`/`aFirst` atoms, and
   preserves every non-descendant atom (such as `aDone`, `aDef`, outer scopes)
   with identical multiplicity! -/

theorem aDef_inj {f1 f2 : GroundFn State Answer Intent Fn} {b1 b2 : Term Sig [] .lam}
    (h : aDef f1 b1 = aDef f2 b2) : f1 = f2 ∧ b1 = b2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  exact ⟨h1.1, (Args.cons.inj h1.2).1⟩

theorem eCall_inj {f1 f2 : GroundFn State Answer Intent Fn} {v1 v2 : GVal}
    (h : eCall f1 v1 = eCall f2 v2) : f1 = f2 ∧ v1 = v2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  exact ⟨h1.1, (Args.cons.inj h1.2).1⟩

/-- The diverging loop body `call f0 x`. -/
def loopLamBody (f0 : Fn) : LBody :=
  eCall (fnLit f0) (.var .zero)

private theorem inst1_loopLamBody (f0 : Fn) (v : GVal) :
    inst1 (loopLamBody (State := State) (Answer := Answer) (Intent := Intent) f0) v =
      eCall (fnLit f0) v := by
  simp [loopLamBody, inst1, eCall, fnLit, OSLF.Binding.bind, OSLF.Binding.bindArgs, liftSub]; rfl

/-- Initial bag for `one (both (val v1) (all (call f0 v0)))` together with the
looping definition `(def f0 (λ x. call f0 x))`. -/
def initLoopAtoms (f0 : Fn) (st0 : GroundState State Answer Intent Fn)
    (ints0 : GIntents) (tr0 : GTrace) (v0 v1 : GVal) : List GAtom :=
  [aOpen pRoot (nSucc nZero),
   aEv pRoot (pN pRoot) (mkWorld st0 ints0 tr0)
     (eOne (eBoth (eVal v1) (eAll (eCall (fnLit f0) v0)))) (mkQuote doneBody),
   aDef (fnLit f0) (mkLam (loopLamBody f0))]

/-- Post-`win` bag where `s₁` has won with `v1` and carries `aShut s₁`, while
the losing branch has already opened child scope `s₂` evaluating `call f0 v0`
at branch path `q`. -/
def loopStuckBag (cfg : RuleConfig) (f0 : Fn) (st0 : GroundState State Answer Intent Fn)
    (ints0 : GIntents) (tr0 : GTrace) (v0 v1 : GVal) (q : GPath) : Multiset GAtom :=
  let s1 : GPath := pC (pN pRoot)
  let p1 : GPath := bodyPath cfg (pN pRoot)
  let s2 : GPath := pC (pR p1)
  let wL : GWorld := mkWorld st0 ints0 (trL tr0)
  let wR : GWorld := mkWorld st0 ints0 (trR tr0)
  Multiset.ofList
    [aOpen pRoot (nSucc nZero),
     aOpen s1 (nSucc (nSucc nZero)),
     aShut s1,
     aDone wL v1,
     aOpen s2 (nSucc nZero),
     aAcc s2 vNil,
     aThen s2 s1 (pR p1) wR (mkQuote gotBody),
     aEv s2 q wR (eCall (fnLit f0) v0) (mkQuote gotBody),
     aDef (fnLit f0) (mkLam (loopLamBody f0))]

private theorem loop_s2_ne_s1 (cfg : RuleConfig) :
    (pC (pR (bodyPath (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) cfg (pN pRoot))) : GPath) ≠
      pC (pN pRoot) := by
  intro h
  have h' := pC_inj h
  cases h'

/-- 5-step execution from `initLoopAtoms` to `loopStuckBag` (valid for EVERY `cfg`). -/
private theorem initLoop_reaches_stuck (cfg : RuleConfig) (f0 : Fn)
    (st0 : GroundState State Answer Intent Fn) (ints0 : GIntents) (tr0 : GTrace)
    (v0 v1 : GVal) :
    Relation.ReflTransGen (CtrlStep cfg)
      (Multiset.ofList (initLoopAtoms f0 st0 ints0 tr0 v0 v1))
      (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (bodyPath cfg (pR (bodyPath cfg (pN pRoot))))) := by
  let s1 : GPath := pC (pN pRoot)
  let p1 : GPath := bodyPath cfg (pN pRoot)
  let s2 : GPath := pC (pR p1)
  let q0 : GPath := bodyPath cfg (pR p1)
  let w0 : GWorld := mkWorld st0 ints0 tr0
  let wL : GWorld := mkWorld st0 ints0 (trL tr0)
  let wR : GWorld := mkWorld st0 ints0 (trR tr0)
  let oR : GAtom := aOpen pRoot (nSucc nZero)
  let dA : GAtom := aDef (fnLit f0) (mkLam (loopLamBody f0))
  let ev0 : GAtom := aEv pRoot (pN pRoot) w0 (eOne (eBoth (eVal v1) (eAll (eCall (fnLit f0) v0)))) (mkQuote doneBody)
  let o1_1 : GAtom := aOpen s1 (nSucc nZero)
  let o1_2 : GAtom := aOpen s1 (nSucc (nSucc nZero))
  let f1 : GAtom := aFirst s1 pRoot (pN pRoot) (mkQuote doneBody)
  let evB : GAtom := aEv s1 p1 w0 (eBoth (eVal v1) (eAll (eCall (fnLit f0) v0))) (mkQuote gotBody)
  let evL : GAtom := aEv s1 (pL p1) wL (eVal v1) (mkQuote gotBody)
  let evR : GAtom := aEv s1 (pR p1) wR (eAll (eCall (fnLit f0) v0)) (mkQuote gotBody)
  let o2 : GAtom := aOpen s2 (nSucc nZero)
  let ac2 : GAtom := aAcc s2 vNil
  let th2 : GAtom := aThen s2 s1 (pR p1) wR (mkQuote gotBody)
  let ev2 : GAtom := aEv s2 q0 wR (eCall (fnLit f0) v0) (mkQuote gotBody)
  let gL : GAtom := aGot s1 wL v1
  let sh1 : GAtom := aShut s1
  let dnL : GAtom := aDone wL v1
  -- Step 1: `one`
  have hInit : (Multiset.ofList (initLoopAtoms f0 st0 ints0 tr0 v0 v1) : Multiset GAtom) =
      Multiset.ofList [oR, dA] + Multiset.ofList [ev0] := by
    rw [Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.swap dA ev0 []))
  have st1 : CtrlStep cfg (Multiset.ofList [oR, dA] + Multiset.ofList [ev0])
      (Multiset.ofList [oR, dA, f1] + Multiset.ofList [evB, o1_1]) := by
    have h := CtrlStep.one (cfg := cfg) (M := Multiset.ofList [oR, dA] + Multiset.ofList [ev0]) (Multiset.le_add_left _ _)
    change CtrlStep cfg _ (Multiset.ofList [oR, dA] + Multiset.ofList [ev0] - Multiset.ofList [ev0] + Multiset.ofList [o1_1, f1, evB]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons dA
      ((List.Perm.cons f1 (List.Perm.swap o1_1 evB [])).trans (List.Perm.swap o1_1 f1 [evB]))))
  -- Step 2: `both`
  have st2 : CtrlStep cfg (Multiset.ofList [oR, dA, f1] + Multiset.ofList [evB, o1_1])
      (Multiset.ofList [oR, dA, f1, o1_2, evL] + Multiset.ofList [evR]) := by
    have h := CtrlStep.both (cfg := cfg) (M := Multiset.ofList [oR, dA, f1] + Multiset.ofList [evB, o1_1]) (Multiset.le_add_left _ _)
    change CtrlStep cfg _ (Multiset.ofList [oR, dA, f1] + Multiset.ofList [evB, o1_1] - Multiset.ofList [evB, o1_1] +
        Multiset.ofList [o1_2, evL, evR]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]; rfl
  -- Step 3: `all` on right branch
  have st3 : CtrlStep cfg (Multiset.ofList [oR, dA, f1, o1_2, evL] + Multiset.ofList [evR])
      (Multiset.ofList [oR, dA, f1, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [evL]) := by
    have h := CtrlStep.all (cfg := cfg) (M := Multiset.ofList [oR, dA, f1, o1_2, evL] + Multiset.ofList [evR]) (Multiset.le_add_left _ _)
    change CtrlStep cfg _ (Multiset.ofList [oR, dA, f1, o1_2, evL] + Multiset.ofList [evR] - Multiset.ofList [evR] +
        Multiset.ofList [o2, ac2, th2, ev2]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons dA (List.Perm.cons f1 (List.Perm.cons o1_2
      (List.perm_append_singleton evL [o2, ac2, th2, ev2])))))
  -- Step 4: `value` on left branch
  have st4 : CtrlStep cfg (Multiset.ofList [oR, dA, f1, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [evL])
      (Multiset.ofList [oR, dA, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [gL, f1]) := by
    have h := CtrlStep.value (cfg := cfg) (M := Multiset.ofList [oR, dA, f1, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [evL]) (Multiset.le_add_left _ _)
    change CtrlStep cfg _ (Multiset.ofList [oR, dA, f1, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [evL] - Multiset.ofList [evL] +
        Multiset.ofList [gL]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1
    rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons dA
      (List.perm_append_singleton f1 [o1_2, o2, ac2, th2, ev2, gL])))
  -- Step 5: `win` on left branch
  have st5 : CtrlStep cfg (Multiset.ofList [oR, dA, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [gL, f1])
      (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0) := by
    have h := CtrlStep.win (cfg := cfg) (M := Multiset.ofList [oR, dA, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [gL, f1]) (Multiset.le_add_left _ _)
    change CtrlStep cfg _ (Multiset.ofList [oR, dA, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [gL, f1] - Multiset.ofList [gL, f1] +
        Multiset.ofList [sh1, inst4 doneBody pRoot (pN (pN pRoot)) wL v1]) at h
    rw [add_tsub_cancel_right, inst4_doneBody] at h
    convert h using 1
    change Multiset.ofList [oR, o1_2, sh1, dnL, o2, ac2, th2, ev2, dA] =
      Multiset.ofList [oR, dA, o1_2, o2, ac2, th2, ev2] + Multiset.ofList [sh1, dnL]
    rw [Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    refine List.Perm.cons oR ?_
    have h1 : [o1_2, sh1, dnL, o2, ac2, th2, ev2, dA].Perm (dA :: [o1_2, sh1, dnL, o2, ac2, th2, ev2]) :=
      List.perm_append_singleton dA [o1_2, sh1, dnL, o2, ac2, th2, ev2]
    have h2 : [o1_2, sh1, dnL, o2, ac2, th2, ev2].Perm [o1_2, o2, ac2, th2, ev2, sh1, dnL] :=
      List.Perm.cons o1_2 ((List.perm_append_singleton sh1 [dnL, o2, ac2, th2, ev2]).symm.trans
        (List.perm_append_singleton dnL [o2, ac2, th2, ev2, sh1]).symm)
    exact h1.trans (List.Perm.cons dA h2)
  exact hInit ▸ Relation.ReflTransGen.tail
    (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single st1) st2) st3) st4) st5

/-- Under ANY `cfg` with `cfg.propagateShut = false`, the ONLY enabled step from
`loopStuckBag q` is `CtrlStep.call`, which advances `q ↦ pN q` while leaving
`(shut s₁)` and the looping child scope `s₂` permanently alive! -/
private theorem loopStuck_step_iff {cfg : RuleConfig} (hNoProp : cfg.propagateShut = false)
    (f0 : Fn) (st0 : GroundState State Answer Intent Fn) (ints0 : GIntents) (tr0 : GTrace)
    (v0 v1 : GVal) (q : GPath) (M' : Multiset GAtom) :
    CtrlStep cfg (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q) M' ↔
      M' = loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (pN q) := by
  let s1 : GPath := pC (pN pRoot)
  let p1 : GPath := bodyPath cfg (pN pRoot)
  let s2 : GPath := pC (pR p1)
  let wL : GWorld := mkWorld st0 ints0 (trL tr0)
  let wR : GWorld := mkWorld st0 ints0 (trR tr0)
  let oR : GAtom := aOpen pRoot (nSucc nZero)
  let o1 : GAtom := aOpen s1 (nSucc (nSucc nZero))
  let sh1 : GAtom := aShut s1
  let dnL : GAtom := aDone wL v1
  let o2 : GAtom := aOpen s2 (nSucc nZero)
  let ac2 : GAtom := aAcc s2 vNil
  let th2 : GAtom := aThen s2 s1 (pR p1) wR (mkQuote gotBody)
  let evQ : GAtom := aEv s2 q wR (eCall (fnLit f0) v0) (mkQuote gotBody)
  let evNQ : GAtom := aEv s2 (pN q) wR (eCall (fnLit f0) v0) (mkQuote gotBody)
  let dA : GAtom := aDef (fnLit f0) (mkLam (loopLamBody f0))
  constructor
  · intro hStep
    have hMemInv : ∀ a ∈ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q,
        a = oR ∨ a = o1 ∨ a = sh1 ∨ a = dnL ∨ a = o2 ∨ a = ac2 ∨ a = th2 ∨ a = evQ ∨ a = dA := by
      intro a ha
      simpa [loopStuckBag, s1, p1, s2, wL, wR, oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] using ha
    have hEvOnly : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q →
        s = s2 ∧ p = q ∧ w = wR ∧ e = eCall (fnLit f0) v0 ∧ k = gotBody := by
      intro s p w e k hM
      rcases hMemInv _ hM with h | h | h | h | h | h | h | h | h <;>
        dsimp only [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] at h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h; exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
      · cases h
    have hDefOnly : ∀ f b, aDef f (mkLam b) ∈ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q →
        f = fnLit f0 ∧ b = loopLamBody f0 := by
      intro f b hM
      rcases hMemInv _ hM with h | h | h | h | h | h | h | h | h <;>
        dsimp only [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] at h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · obtain ⟨hf, hb⟩ := aDef_inj h; exact ⟨hf, mkLam_inj hb⟩
    have hShutOnly : ∀ s, aShut s ∈ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q → s = s1 := by
      intro s hM
      rcases hMemInv _ hM with h | h | h | h | h | h | h | h | h <;>
        dsimp only [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] at h
      · cases h
      · cases h
      · exact aShut_inj h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
    have hNoGot : ∀ s w v, aGot s w v ∉ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q := by
      intro s w v hM
      rcases hMemInv _ hM with h | h | h | h | h | h | h | h | h <;>
        (dsimp only [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] at h; cases h)
    have hNoFirst : ∀ s t p k, aFirst s t p k ∉ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q := by
      intro s t p k hM
      rcases hMemInv _ hM with h | h | h | h | h | h | h | h | h <;>
        (dsimp only [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] at h; cases h)
    have hNoOpenZero : ∀ s, aOpen s nZero ∉ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q := by
      intro s hM
      rcases hMemInv _ hM with h | h | h | h | h | h | h | h | h <;>
        dsimp only [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] at h
      · cases (aOpen_inj h).2
      · cases (aOpen_inj h).2
      · cases h
      · cases h
      · cases (aOpen_inj h).2
      · cases h
      · cases h
      · cases h
      · cases h
    cases hStep with
    | @call s p w f v b k hLe =>
        obtain ⟨hs, hp, hw, he, hk⟩ := hEvOnly _ _ _ _ _ (mem_le_add_left_head hLe)
        obtain ⟨hf, hb⟩ := hDefOnly _ _ (mem_le_add_right_head hLe)
        obtain ⟨_, hv⟩ := eCall_inj he
        subst s; subst p; subst w; subst k; subst f; subst b; subst v
        have hSub : loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q - Multiset.ofList [evQ] =
            Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, dA] := by
          apply multiset_sub_eq_of_eq_add
          change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] =
            Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, dA] + Multiset.ofList [evQ]
          rw [Multiset.coe_add]
          exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
            (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2 (List.Perm.cons th2 (List.Perm.swap dA evQ []))))))))
        change loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q - Multiset.ofList [evQ] +
            Multiset.ofList [aEv s2 (pN q) wR (inst1 (loopLamBody f0) v0) (mkQuote gotBody)] = _
        rw [hSub, inst1_loopLamBody]
        change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, dA] + Multiset.ofList [evNQ] =
          Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, evNQ, dA]
        rw [Multiset.coe_add]
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
          (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2 (List.Perm.cons th2 (List.Perm.swap evNQ dA []))))))))
    | value hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | both hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | empty hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | all hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | one hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | write _ hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | intent _ hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | emit _ hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | readProg _ hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
    | keep hLe => exact absurd (mem_le_add_left_head hLe) (hNoGot _ _ _)
    | close hLe => exact absurd (mem_le_head hLe) (hNoOpenZero _)
    | win hLe => exact absurd (mem_le_head hLe) (hNoGot _ _ _)
    | nothing hLe => exact absurd (mem_le_second hLe) (hNoFirst _ _ _ _)
    | late hLe => exact absurd (mem_le_add_left_head hLe) (hNoGot _ _ _)
    | drop hLe =>
        obtain ⟨hs2, _, _, _, _⟩ := hEvOnly _ _ _ _ _ (mem_le_add_left_head hLe)
        have hs1 := hShutOnly _ (mem_le_add_right_head hLe)
        exact absurd (hs2.symm.trans hs1) (loop_s2_ne_s1 cfg)
    | shutThen hP _ => rw [hNoProp] at hP; cases hP
    | shutFirst hP _ => rw [hNoProp] at hP; cases hP
  · rintro rfl
    have hSplit : loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q =
        Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2] + (Multiset.ofList [evQ] + Multiset.ofList [dA]) := by
      change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, evQ, dA] = _
      rw [Multiset.coe_add, Multiset.coe_add]; rfl
    have hLe : Multiset.ofList [evQ] + Multiset.ofList [dA] ≤ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q := by
      rw [hSplit]; exact Multiset.le_add_left _ _
    have h := CtrlStep.call (cfg := cfg) hLe
    have hSub : loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q - Multiset.ofList [evQ] =
        Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, dA] := by
      apply multiset_sub_eq_of_eq_add
      rw [hSplit, add_comm (Multiset.ofList [evQ]), ← add_assoc, Multiset.coe_add]; rfl
    change CtrlStep cfg _ (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q - Multiset.ofList [evQ] +
        Multiset.ofList [aEv s2 (pN q) wR (inst1 (loopLamBody f0) v0) (mkQuote gotBody)]) at h
    rw [hSub, inst1_loopLamBody] at h
    convert h using 1
    change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, evNQ, dA] =
      Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, dA] + Multiset.ofList [evNQ]
    rw [Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
      (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2 (List.Perm.cons th2 (List.Perm.swap dA evNQ []))))))))

/-- **Main Theorem 3A (Negative Control: Bare 13 Transforms Allow Infinite Activity in Cancelled Child Scopes)**:
Under ANY `cfg` with `cfg.propagateShut = false` (including `bare13` and `disjoint13`):
1. `RuleSyntax.Transition` reaches a post-`win` state `st_win` carrying `loopStuckBag`,
   where `aDone (mkWorld st0 ints0 (trL tr0)) v1` has ALREADY been delivered AND
   `aShut (pC (pN pRoot))` is present;
2. From `st_win`, EVERY reachable state still carries `aShut (pC (pN pRoot))`
   (residual token never disappears);
3. For EVERY `k : Nat`, there is a `k`-step `CtrlStep` chain (and admitted
   `RuleSyntax.Transition` run) advancing the cancelled child scope's loop
   `k` times (`pN^[k] q₀`);
4. NO terminal `RuleSyntax.Transition` state is EVER reachable from `st_win`! -/
theorem bare13_child_loop_diverges {cfg : RuleConfig} (hNoProp : cfg.propagateShut = false)
    (f0 : Fn) (st0 : GroundState State Answer Intent Fn) (ints0 : GIntents) (tr0 : GTrace)
    (v0 v1 : GVal) :
    let q0 : GPath := bodyPath cfg (pR (bodyPath cfg (pN pRoot)))
    ∃ st_win,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState (initLoopAtoms f0 st0 ints0 tr0 v0 v1)) st_win ∧
      CarriesBag st_win (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0) ∧
      (∀ k : Nat, StepN (CtrlStep cfg) k
        (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0)
        (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (pN^[k] q0))) ∧
      (∀ st',
        Relation.ReflTransGen
          (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
          st_win st' →
        (∃ M', CarriesBag st' M' ∧ aShut (pC (pN pRoot)) ∈ M') ∧
        (∃ st'', RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st' st'')) := by
  intro q0
  obtain ⟨st_win, hRS, hCarryWin⟩ := ctrlRun_to_ruleSyntax
    (carriesBag_ctrlState (initLoopAtoms f0 st0 ints0 tr0 v0 v1))
    (initLoop_reaches_stuck cfg f0 st0 ints0 tr0 v0 v1)
  have hStepN : ∀ k : Nat, ∀ q : GPath,
      StepN (CtrlStep cfg) k (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q)
        (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (pN^[k] q)) := by
    intro k
    induction k with
    | zero => intro q; exact StepN.zero _
    | succ k ih =>
        intro q
        have h1 := (loopStuck_step_iff hNoProp f0 st0 ints0 tr0 v0 v1 q _).mpr rfl
        simpa only [Function.iterate_succ_apply] using StepN.succ h1 (ih (pN q))
  have hReachForm : ∀ {M'},
      Relation.ReflTransGen (CtrlStep cfg) (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0) M' →
      ∃ q : GPath, M' = loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q := by
    intro M' hR
    induction hR with
    | refl => exact ⟨q0, rfl⟩
    | tail _ hS ih =>
        obtain ⟨q, rfl⟩ := ih
        exact ⟨pN q, (loopStuck_step_iff hNoProp f0 st0 ints0 tr0 v0 v1 q _).mp hS⟩
  refine ⟨st_win, hRS, hCarryWin, (hStepN · q0), ?_⟩
  intro st' hFromWin
  obtain ⟨M', hCtrl', hCarry'⟩ := ruleSyntax_to_ctrlRun hCarryWin hFromWin
  obtain ⟨q, rfl⟩ := hReachForm hCtrl'
  refine ⟨⟨_, hCarry', by simp [loopStuckBag]⟩, ?_⟩
  have hNext : CtrlStep cfg (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q)
      (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (pN q)) :=
    (loopStuck_step_iff hNoProp f0 st0 ints0 tr0 v0 v1 q _).mpr rfl
  have hMS := (multisetStep_iff_ctrlStep cfg _ _).mpr hNext
  obtain ⟨st'', hStepRS, _⟩ := bisim_forward (P := controlProgram cfg)
    (wellFormed_controlProgram cfg) hCarry' hMS
  exact ⟨st'', hStepRS⟩

/-- **Main Theorem 3B (Concrete Positive Refinement: `shut-then` + `drop` Stops the Nested Loop in 2 Steps)**:
From the EXACT SAME `initLoopAtoms` and post-`win` `loopStuckBag`, under ANY
`cfg` with `cfg.propagateShut = true` (including `propagated15` and `fullEffects`),
2 steps (`shutThen` then `drop`) cancel the diverging child scope cleanly and
reach a **TERMINAL** `RuleSyntax.Transition` state preserving `aDone wL v1` untouched! -/
theorem propagated15_child_loop_cancels {cfg : RuleConfig} (hProp : cfg.propagateShut = true)
    (f0 : Fn) (st0 : GroundState State Answer Intent Fn) (ints0 : GIntents) (tr0 : GTrace)
    (v0 v1 : GVal) :
    let s1 : GPath := pC (pN pRoot)
    let p1 : GPath := bodyPath cfg (pN pRoot)
    let s2 : GPath := pC (pR p1)
    let wL : GWorld := mkWorld st0 ints0 (trL tr0)
    let M_done : Multiset GAtom := Multiset.ofList
      [aOpen pRoot (nSucc nZero), aOpen s1 (nSucc (nSucc nZero)), aShut s1,
       aDone wL v1, aOpen s2 (nSucc nZero), aAcc s2 vNil, aShut s2,
       aDef (fnLit f0) (mkLam (loopLamBody f0))]
    ∃ st_win st_done,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        (ctrlState (initLoopAtoms f0 st0 ints0 tr0 v0 v1)) st_win ∧
      CarriesBag st_win (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (bodyPath cfg (pR p1))) ∧
      StepN (CtrlStep cfg) 2 (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 (bodyPath cfg (pR p1))) M_done ∧
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        st_win st_done ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg) st_done st'') ∧
      CarriesBag st_done M_done ∧
      aDone wL v1 ∈ M_done := by
  intro s1 p1 s2 wL M_done
  let q0 : GPath := bodyPath cfg (pR p1)
  let wR : GWorld := mkWorld st0 ints0 (trR tr0)
  let oR : GAtom := aOpen pRoot (nSucc nZero)
  let o1 : GAtom := aOpen s1 (nSucc (nSucc nZero))
  let sh1 : GAtom := aShut s1
  let dnL : GAtom := aDone wL v1
  let o2 : GAtom := aOpen s2 (nSucc nZero)
  let ac2 : GAtom := aAcc s2 vNil
  let th2 : GAtom := aThen s2 s1 (pR p1) wR (mkQuote gotBody)
  let ev2 : GAtom := aEv s2 q0 wR (eCall (fnLit f0) v0) (mkQuote gotBody)
  let sh2 : GAtom := aShut s2
  let dA : GAtom := aDef (fnLit f0) (mkLam (loopLamBody f0))
  let M_mid : Multiset GAtom := Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, sh2, ev2, dA]
  -- Step 1: `shutThen` turns `th2` + read `sh1` into `sh2`
  have hStep1 : CtrlStep cfg (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0) M_mid := by
    have hSplit : loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0 =
        Multiset.ofList [oR, o1, dnL, o2, ac2, ev2, dA] + (Multiset.ofList [th2] + Multiset.ofList [sh1]) := by
      change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, ev2, dA] = _
      rw [Multiset.coe_add, Multiset.coe_add]
      apply Multiset.coe_eq_coe.mpr
      refine List.Perm.cons oR (List.Perm.cons o1 ?_)
      have hA : [sh1, dnL, o2, ac2, th2, ev2, dA].Perm [dnL, o2, ac2, th2, ev2, dA, sh1] :=
        (List.perm_append_singleton sh1 [dnL, o2, ac2, th2, ev2, dA]).symm
      have hB : [dnL, o2, ac2, th2, ev2, dA, sh1].Perm [dnL, o2, ac2, ev2, dA, th2, sh1] :=
        List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2
          ((List.Perm.swap ev2 th2 [dA, sh1]).trans (List.Perm.cons ev2 (List.Perm.swap dA th2 [sh1])))))
      exact hA.trans hB
    have hLe : Multiset.ofList [th2] + Multiset.ofList [sh1] ≤ loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0 := by
      rw [hSplit]; exact Multiset.le_add_left _ _
    have h := CtrlStep.shutThen (cfg := cfg) hProp hLe
    have hSub : loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0 - Multiset.ofList [th2] =
        Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, ev2, dA] := by
      apply multiset_sub_eq_of_eq_add
      change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, th2, ev2, dA] = _
      rw [Multiset.coe_add]
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
        (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2 (List.perm_append_singleton th2 [ev2, dA]).symm))))))
    change CtrlStep cfg _ (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0 - Multiset.ofList [th2] + Multiset.ofList [sh2]) at h
    rw [hSub] at h
    convert h using 1
    change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, sh2, ev2, dA] =
      Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, ev2, dA] + Multiset.ofList [sh2]
    rw [Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
      (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2 (List.perm_append_singleton sh2 [ev2, dA]).symm))))))
  -- Step 2: `drop` consumes `ev2` using `sh2`
  have hStep2 : CtrlStep cfg M_mid M_done := by
    have hSplit : M_mid = Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, dA] + (Multiset.ofList [ev2] + Multiset.ofList [sh2]) := by
      change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, sh2, ev2, dA] = _
      rw [Multiset.coe_add, Multiset.coe_add]
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
        (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2
          ((List.Perm.swap ev2 sh2 [dA]).trans
            ((List.Perm.cons ev2 (List.Perm.swap dA sh2 [])).trans (List.Perm.swap dA ev2 [sh2])))))))))
    have hLe : Multiset.ofList [ev2] + Multiset.ofList [sh2] ≤ M_mid := by
      rw [hSplit]; exact Multiset.le_add_left _ _
    have h := CtrlStep.drop (cfg := cfg) hLe
    have hSub : M_mid - Multiset.ofList [ev2] = M_done := by
      apply multiset_sub_eq_of_eq_add
      change Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, sh2, ev2, dA] =
        Multiset.ofList [oR, o1, sh1, dnL, o2, ac2, sh2, dA] + Multiset.ofList [ev2]
      rw [Multiset.coe_add]
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons sh1
        (List.Perm.cons dnL (List.Perm.cons o2 (List.Perm.cons ac2 (List.Perm.cons sh2 (List.Perm.swap dA ev2 []))))))))
    rwa [hSub] at h
  have h2Steps : StepN (CtrlStep cfg) 2 (loopStuckBag cfg f0 st0 ints0 tr0 v0 v1 q0) M_done :=
    StepN.succ hStep1 (StepN.succ hStep2 (StepN.zero _))
  have hTermDone : ∀ M'', ¬ CtrlStep cfg M_done M'' := by
    intro M'' hS
    have hNo : ∀ a ∈ M_done,
        (∀ s p w e k, a ≠ aEv s p w e k) ∧ (∀ s w v, a ≠ aGot s w v) ∧
        (∀ s t p w k, a ≠ aThen s t p w k) ∧ (∀ s t p k, a ≠ aFirst s t p k) := by
      intro a ha
      simp only [M_done, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
                (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
    cases hS with
    | value hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | letStep hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | call hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
    | both hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | empty hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | all hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | keep hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.1 _ _ _)
    | close hLe => exact absurd rfl ((hNo _ (mem_le_third hLe)).2.2.1 _ _ _ _ _)
    | one hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | win hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).2.1 _ _ _)
    | nothing hLe => exact absurd rfl ((hNo _ (mem_le_second hLe)).2.2.2 _ _ _ _)
    | drop hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
    | late hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.1 _ _ _)
    | shutThen _ hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _ _)
    | shutFirst _ hLe => exact absurd rfl ((hNo _ (mem_le_add_left_head hLe)).2.2.2 _ _ _ _)
    | write _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | intent _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | emit _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
    | readProg _ hLe => exact absurd rfl ((hNo _ (mem_le_head hLe)).1 _ _ _ _ _)
  obtain ⟨st_win, hRS1, hCarry1⟩ := ctrlRun_to_ruleSyntax
    (carriesBag_ctrlState (initLoopAtoms f0 st0 ints0 tr0 v0 v1))
    (initLoop_reaches_stuck cfg f0 st0 ints0 tr0 v0 v1)
  obtain ⟨st_done, hRS2, hCarry2⟩ := ctrlRun_to_ruleSyntax hCarry1 (stepN_to_reflTransGen h2Steps)
  exact ⟨st_win, st_done, hRS1, hCarry1, h2Steps, hRS2, (ruleSyntax_terminal_iff_ctrl hCarry2).mpr hTermDone,
    hCarry2, by simp [M_done]⟩

/-! ### General Transitive Descendant-Scope Cancellation -/

/-- Scope `s` is a descendant of `t₀` in bag `M` via any finite chain of
`aThen` / `aFirst` parent-child links carrying quoted continuations. -/
inductive Descendant (M : Multiset GAtom) (t₀ : GPath) : GPath → Prop where
  | base : Descendant M t₀ t₀
  | thenChild {s t p w k} :
      aThen s t p w (mkQuote k) ∈ M → Descendant M t₀ t → Descendant M t₀ s
  | firstChild {s t p k} :
      aFirst s t p (mkQuote k) ∈ M → Descendant M t₀ t → Descendant M t₀ s

/-- Classify an atom as a `aThen`/`aFirst` link (1) or not (0). -/
def isLinkAtom : GAtom → Nat
  | .op .aThen _ => 1
  | .op .aFirst _ => 1
  | _ => 0

/-- Classify an atom as active work `aEv`/`aGot` (1) or not (0). -/
def isWorkAtom : GAtom → Nat
  | .op .aEv _ => 1
  | .op .aGot _ => 1
  | _ => 0

/-- Total number of `aThen` and `aFirst` link atoms in a bag. -/
def linkCount (M : Multiset GAtom) : Nat := (M.map isLinkAtom).sum

/-- Total number of `aEv` and `aGot` active work atoms in a bag. -/
def workCount (M : Multiset GAtom) : Nat := (M.map isWorkAtom).sum

private theorem linkCount_add (M N : Multiset GAtom) :
    linkCount (M + N) = linkCount M + linkCount N := by
  simp [linkCount]

private theorem workCount_add (M N : Multiset GAtom) :
    workCount (M + N) = workCount M + workCount N := by
  simp [workCount]

private theorem count_ofList_singleton_eq_zero {α : Type _} [DecidableEq α] {a b : α} (hne : a ≠ b) :
    (Multiset.ofList [a]).count b = 0 := by
  simpa using hne.symm

private theorem pair_le_of_mem_ne {α : Type _} [DecidableEq α] {a b : α} {M : Multiset α}
    (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    Multiset.ofList [a] + Multiset.ofList [b] ≤ M := by
  have h1 : Multiset.ofList [a] ≤ M := Multiset.singleton_le.mpr ha
  have hb' : b ∈ M - Multiset.ofList [a] := by
    rw [Multiset.mem_sub, count_ofList_singleton_eq_zero hne]
    exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hb)
  have h2 : Multiset.ofList [b] ≤ M - Multiset.ofList [a] := Multiset.singleton_le.mpr hb'
  have h3 := add_le_add_left h2 (Multiset.ofList [a])
  rw [add_comm (Multiset.ofList [b]), tsub_add_cancel_of_le h1] at h3
  exact h3

/-- Phase A: under `cfg.propagateShut = true`, fire `shutThen` and `shutFirst`
until every link whose parent carries `aShut` has been cancelled and its child
marked `aShut`. -/
private theorem propagate_shut_links {cfg : RuleConfig} (hProp : cfg.propagateShut = true) :
    ∀ (n : Nat) (M : Multiset GAtom), linkCount M ≤ n →
      ∃ (k : Nat) (M₁ : Multiset GAtom),
        k ≤ linkCount M ∧
        StepN (CtrlStep cfg) k M M₁ ∧
        workCount M₁ = workCount M ∧
        (∀ s, aShut s ∈ M → aShut s ∈ M₁) ∧
        (∀ s t p w k, aThen s t p w (mkQuote k) ∈ M₁ → aShut t ∉ M₁) ∧
        (∀ s t p k, aFirst s t p (mkQuote k) ∈ M₁ → aShut t ∉ M₁) ∧
        (∀ s t p w k, aThen s t p w (mkQuote k) ∈ M → aThen s t p w (mkQuote k) ∉ M₁ → aShut s ∈ M₁) ∧
        (∀ s t p k, aFirst s t p (mkQuote k) ∈ M → aFirst s t p (mkQuote k) ∉ M₁ → aShut s ∈ M₁) ∧
        (∀ a : GAtom, (∀ s t p w k, a ≠ aThen s t p w (mkQuote k)) →
          (∀ s t p k, a ≠ aFirst s t p (mkQuote k)) → (∀ s, a ≠ aShut s) →
          M₁.count a = M.count a) := by
  intro n
  induction n with
  | zero =>
      intro M hle
      have hZero : linkCount M = 0 := Nat.eq_zero_of_le_zero hle
      have hNoLink : ∀ a ∈ M, isLinkAtom a = 0 := by
        intro a ha
        by_contra hne
        have hpos : 0 < isLinkAtom a := Nat.pos_of_ne_zero hne
        have hmem : isLinkAtom a ∈ M.map isLinkAtom := Multiset.mem_map_of_mem isLinkAtom ha
        have hleSum : isLinkAtom a ≤ (M.map isLinkAtom).sum := Multiset.le_sum_of_mem hmem
        change isLinkAtom a ≤ linkCount M at hleSum
        omega
      refine ⟨0, M, Nat.zero_le _, StepN.zero _, rfl, fun _ h => h, ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
      · intro s t p w k hM _; exact absurd (hNoLink _ hM) (by simp [isLinkAtom, aThen])
      · intro s t p k hM _; exact absurd (hNoLink _ hM) (by simp [isLinkAtom, aFirst])
      · intro s t p w k hM hNot; exact absurd hM hNot
      · intro s t p k hM hNot; exact absurd hM hNot
  | succ n ih =>
      intro M hle
      classical
      by_cases hTh : ∃ s t p w k, aThen s t p w (mkQuote k) ∈ M ∧ aShut t ∈ M
      · obtain ⟨s, t, p, w, k, hMemTh, hMemSh⟩ := hTh
        have hNe : aThen s t p w (mkQuote k) ≠ aShut t := by intro h; cases h
        have hLe : Multiset.ofList [aThen s t p w (mkQuote k)] + Multiset.ofList [aShut t] ≤ M :=
          pair_le_of_mem_ne hMemTh hMemSh hNe
        let M' := M - Multiset.ofList [aThen s t p w (mkQuote k)] + Multiset.ofList [aShut s]
        have hStep : CtrlStep cfg M M' := CtrlStep.shutThen hProp hLe
        have hDecomp : M = (M - Multiset.ofList [aThen s t p w (mkQuote k)]) + Multiset.ofList [aThen s t p w (mkQuote k)] :=
          (tsub_add_cancel_of_le (Multiset.singleton_le.mpr hMemTh)).symm
        have hLC : linkCount M = linkCount M' + 1 := by
          have h1 : linkCount M = linkCount (M - Multiset.ofList [aThen s t p w (mkQuote k)]) + 1 := by
            conv_lhs => rw [hDecomp]
            rw [linkCount_add]; simp [linkCount, isLinkAtom, aThen]
          have h2 : linkCount M' = linkCount (M - Multiset.ofList [aThen s t p w (mkQuote k)]) := by
            dsimp only [M']; rw [linkCount_add]; simp [linkCount, isLinkAtom, aShut]
          omega
        have hWC : workCount M' = workCount M := by
          have h1 : workCount M = workCount (M - Multiset.ofList [aThen s t p w (mkQuote k)]) := by
            conv_lhs => rw [hDecomp]
            rw [workCount_add]; simp [workCount, isWorkAtom, aThen]
          have h2 : workCount M' = workCount (M - Multiset.ofList [aThen s t p w (mkQuote k)]) := by
            dsimp only [M']; rw [workCount_add]; simp [workCount, isWorkAtom, aShut]
          omega
        obtain ⟨k', M₁, hk', hRun', hWC', hSh', hNoTh', hNoFi', hThSh', hFiSh', hCnt'⟩ :=
          ih M' (by omega)
        refine ⟨k' + 1, M₁, by omega, StepN.succ hStep hRun', hWC'.trans hWC, ?_, hNoTh', hNoFi', ?_, ?_, ?_⟩
        · intro u hu
          apply hSh'
          apply Multiset.mem_add.mpr; left
          rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (by intro h; cases h)]
          exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hu)
        · intro s' t' p' w' k0 hIn hOut
          by_cases hEq : aThen s' t' p' w' (mkQuote k0) = aThen s t p w (mkQuote k)
          · have hsEq : s' = s := (aThen_inj hEq).1; subst s'
            exact hSh' s (Multiset.mem_add.mpr (Or.inr (by simp)))
          · apply hThSh' s' t' p' w' k0 _ hOut
            apply Multiset.mem_add.mpr; left
            rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (Ne.symm hEq)]
            exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hIn)
        · intro s' t' p' k0 hIn hOut
          apply hFiSh' s' t' p' k0 _ hOut
          apply Multiset.mem_add.mpr; left
          rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (by intro h; cases h)]
          exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hIn)
        · intro a hNT hNF hNS
          rw [hCnt' a hNT hNF hNS]
          dsimp only [M']
          rw [Multiset.count_add, Multiset.count_sub,
            count_ofList_singleton_eq_zero (hNT s t p w k).symm,
            count_ofList_singleton_eq_zero (hNS s).symm]
          omega
      · by_cases hFi : ∃ s t p k, aFirst s t p (mkQuote k) ∈ M ∧ aShut t ∈ M
        · obtain ⟨s, t, p, k, hMemFi, hMemSh⟩ := hFi
          have hNe : aFirst s t p (mkQuote k) ≠ aShut t := by intro h; cases h
          have hLe : Multiset.ofList [aFirst s t p (mkQuote k)] + Multiset.ofList [aShut t] ≤ M :=
            pair_le_of_mem_ne hMemFi hMemSh hNe
          let M' := M - Multiset.ofList [aFirst s t p (mkQuote k)] + Multiset.ofList [aShut s]
          have hStep : CtrlStep cfg M M' := CtrlStep.shutFirst hProp hLe
          have hDecomp : M = (M - Multiset.ofList [aFirst s t p (mkQuote k)]) + Multiset.ofList [aFirst s t p (mkQuote k)] :=
            (tsub_add_cancel_of_le (Multiset.singleton_le.mpr hMemFi)).symm
          have hLC : linkCount M = linkCount M' + 1 := by
            have h1 : linkCount M = linkCount (M - Multiset.ofList [aFirst s t p (mkQuote k)]) + 1 := by
              conv_lhs => rw [hDecomp]
              rw [linkCount_add]; simp [linkCount, isLinkAtom, aFirst]
            have h2 : linkCount M' = linkCount (M - Multiset.ofList [aFirst s t p (mkQuote k)]) := by
              dsimp only [M']; rw [linkCount_add]; simp [linkCount, isLinkAtom, aShut]
            omega
          have hWC : workCount M' = workCount M := by
            have h1 : workCount M = workCount (M - Multiset.ofList [aFirst s t p (mkQuote k)]) := by
              conv_lhs => rw [hDecomp]
              rw [workCount_add]; simp [workCount, isWorkAtom, aFirst]
            have h2 : workCount M' = workCount (M - Multiset.ofList [aFirst s t p (mkQuote k)]) := by
              dsimp only [M']; rw [workCount_add]; simp [workCount, isWorkAtom, aShut]
            omega
          obtain ⟨k', M₁, hk', hRun', hWC', hSh', hNoTh', hNoFi', hThSh', hFiSh', hCnt'⟩ :=
            ih M' (by omega)
          refine ⟨k' + 1, M₁, by omega, StepN.succ hStep hRun', hWC'.trans hWC, ?_, hNoTh', hNoFi', ?_, ?_, ?_⟩
          · intro u hu
            apply hSh'
            apply Multiset.mem_add.mpr; left
            rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (by intro h; cases h)]
            exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hu)
          · intro s' t' p' w' k0 hIn hOut
            apply hThSh' s' t' p' w' k0 _ hOut
            apply Multiset.mem_add.mpr; left
            rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (by intro h; cases h)]
            exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hIn)
          · intro s' t' p' k0 hIn hOut
            by_cases hEq : aFirst s' t' p' (mkQuote k0) = aFirst s t p (mkQuote k)
            · have hsEq : s' = s := (aFirst_inj hEq).1; subst s'
              exact hSh' s (Multiset.mem_add.mpr (Or.inr (by simp)))
            · apply hFiSh' s' t' p' k0 _ hOut
              apply Multiset.mem_add.mpr; left
              rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (Ne.symm hEq)]
              exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hIn)
          · intro a hNT hNF hNS
            rw [hCnt' a hNT hNF hNS]
            dsimp only [M']
            rw [Multiset.count_add, Multiset.count_sub,
              count_ofList_singleton_eq_zero (hNF s t p k).symm,
              count_ofList_singleton_eq_zero (hNS s).symm]
            omega
        · refine ⟨0, M, Nat.zero_le _, StepN.zero _, rfl, fun _ h => h, ?_, ?_, fun _ _ _ _ _ h hn => absurd h hn,
            fun _ _ _ _ h hn => absurd h hn, fun _ _ _ _ => rfl⟩
          · intro s t p w k hM hS; exact hTh ⟨s, t, p, w, k, hM, hS⟩
          · intro s t p k hM hS; exact hFi ⟨s, t, p, k, hM, hS⟩

/-- Phase B: drain every `aEv` and `aGot` atom whose scope carries `aShut` via
`drop` and `late`, preserving every other atom with identical multiplicity. -/
private theorem drain_shut_work (cfg : RuleConfig) :
    ∀ (n : Nat) (M : Multiset GAtom), workCount M ≤ n →
      ∃ (k : Nat) (M₂ : Multiset GAtom),
        k ≤ workCount M ∧
        StepN (CtrlStep cfg) k M M₂ ∧
        (∀ s, aShut s ∈ M → aShut s ∈ M₂) ∧
        (∀ s p w e k, aEv s p w e (mkQuote k) ∈ M₂ → aShut s ∉ M₂) ∧
        (∀ s w v, aGot s w v ∈ M₂ → aShut s ∉ M₂) ∧
        (∀ a : GAtom, (∀ s p w e k, a ≠ aEv s p w e (mkQuote k)) →
          (∀ s w v, a ≠ aGot s w v) → M₂.count a = M.count a) := by
  intro n
  induction n with
  | zero =>
      intro M hle
      have hZero : workCount M = 0 := Nat.eq_zero_of_le_zero hle
      have hNoWork : ∀ a ∈ M, isWorkAtom a = 0 := by
        intro a ha
        by_contra hne
        have hpos : 0 < isWorkAtom a := Nat.pos_of_ne_zero hne
        have hleSum : isWorkAtom a ≤ (M.map isWorkAtom).sum :=
          Multiset.le_sum_of_mem (Multiset.mem_map_of_mem isWorkAtom ha)
        change isWorkAtom a ≤ workCount M at hleSum
        omega
      refine ⟨0, M, Nat.zero_le _, StepN.zero _, fun _ h => h, ?_, ?_, fun _ _ _ => rfl⟩
      · intro s p w e k hM _; exact absurd (hNoWork _ hM) (by simp [isWorkAtom, aEv])
      · intro s w v hM _; exact absurd (hNoWork _ hM) (by simp [isWorkAtom, aGot])
  | succ n ih =>
      intro M hle
      classical
      by_cases hEv : ∃ s p w e k, aEv s p w e (mkQuote k) ∈ M ∧ aShut s ∈ M
      · obtain ⟨s, p, w, e, k, hMemEv, hMemSh⟩ := hEv
        have hNe : aEv s p w e (mkQuote k) ≠ aShut s := by intro h; cases h
        have hLe : Multiset.ofList [aEv s p w e (mkQuote k)] + Multiset.ofList [aShut s] ≤ M :=
          pair_le_of_mem_ne hMemEv hMemSh hNe
        let M' := M - Multiset.ofList [aEv s p w e (mkQuote k)]
        have hStep : CtrlStep cfg M M' := CtrlStep.drop hLe
        have hDecomp : M = M' + Multiset.ofList [aEv s p w e (mkQuote k)] :=
          (tsub_add_cancel_of_le (Multiset.singleton_le.mpr hMemEv)).symm
        have hWC : workCount M = workCount M' + 1 := by
          conv_lhs => rw [hDecomp]
          rw [workCount_add]; simp [workCount, isWorkAtom, aEv]
        obtain ⟨k', M₂, hk', hRun', hSh', hNoEv', hNoGot', hCnt'⟩ := ih M' (by omega)
        refine ⟨k' + 1, M₂, by omega, StepN.succ hStep hRun', ?_, hNoEv', hNoGot', ?_⟩
        · intro u hu
          apply hSh'
          dsimp only [M']; rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (by intro h; cases h)]
          exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hu)
        · intro a hNE hNG
          rw [hCnt' a hNE hNG]
          dsimp only [M']; rw [Multiset.count_sub, count_ofList_singleton_eq_zero (hNE s p w e k).symm]
          omega
      · by_cases hGt : ∃ s w v, aGot s w v ∈ M ∧ aShut s ∈ M
        · obtain ⟨s, w, v, hMemGt, hMemSh⟩ := hGt
          have hNe : aGot s w v ≠ aShut s := by intro h; cases h
          have hLe : Multiset.ofList [aGot s w v] + Multiset.ofList [aShut s] ≤ M :=
            pair_le_of_mem_ne hMemGt hMemSh hNe
          let M' := M - Multiset.ofList [aGot s w v]
          have hStep : CtrlStep cfg M M' := CtrlStep.late hLe
          have hDecomp : M = M' + Multiset.ofList [aGot s w v] :=
            (tsub_add_cancel_of_le (Multiset.singleton_le.mpr hMemGt)).symm
          have hWC : workCount M = workCount M' + 1 := by
            conv_lhs => rw [hDecomp]
            rw [workCount_add]; simp [workCount, isWorkAtom, aGot]
          obtain ⟨k', M₂, hk', hRun', hSh', hNoEv', hNoGot', hCnt'⟩ := ih M' (by omega)
          refine ⟨k' + 1, M₂, by omega, StepN.succ hStep hRun', ?_, hNoEv', hNoGot', ?_⟩
          · intro u hu
            apply hSh'
            dsimp only [M']; rw [Multiset.mem_sub, count_ofList_singleton_eq_zero (by intro h; cases h)]
            exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hu)
          · intro a hNE hNG
            rw [hCnt' a hNE hNG]
            dsimp only [M']; rw [Multiset.count_sub, count_ofList_singleton_eq_zero (hNG s w v).symm]
            omega
        · refine ⟨0, M, Nat.zero_le _, StepN.zero _, fun _ h => h, ?_, ?_, fun _ _ _ => rfl⟩
          · intro s p w e k hM hS; exact hEv ⟨s, p, w, e, k, hM, hS⟩
          · intro s w v hM hS; exact hGt ⟨s, w, v, hM, hS⟩

private theorem stepN_trans {α : Type _} {R : α → α → Prop} {k1 k2 : Nat} {a b c : α}
    (h1 : StepN R k1 a b) (h2 : StepN R k2 b c) : StepN R (k1 + k2) a c := by
  induction h1 with
  | zero => simpa using h2
  | succ hStep _ ih =>
      have h := StepN.succ hStep (ih h2)
      rwa [Nat.succ_add]

/-- **Main Theorem 3C (General Bounded Transitive Child-Scope Cancellation)**:
Under ANY `cfg` with `cfg.propagateShut = true` (`propagated15`, `fullEffects`),
for ANY finite space bag `M` containing `aShut t₀` (with arbitrary nesting depth
of `all`/`one` scopes and arbitrary diverging loops in descendant scopes):
There exists a `CtrlStep` / `RuleSyntax.Transition` cancellation trace of length
`k ≤ linkCount M + workCount M` reaching `M'` such that:
1. Every descendant scope `s` (`Descendant M t₀ s`) carries `aShut s ∈ M'`;
2. Every descendant scope `s` has ZERO remaining active work (`aEv s _ _ _ (mkQuote _)`,
   `aGot s _ _`) and ZERO remaining outgoing child links (`aThen _ s _ _ (mkQuote _)`,
   `aFirst _ s _ (mkQuote _)`) in `M'`;
3. Every non-control/non-descendant witness atom (in particular every `aDone`,
   `aDef`, `aOpen`, `aAcc`) is preserved with identical multiplicity `M'.count a = M.count a`! -/
theorem bounded_descendant_cancellation {cfg : RuleConfig} (hProp : cfg.propagateShut = true)
    (M : Multiset GAtom) (t₀ : GPath) (hShut0 : aShut t₀ ∈ M)
    {st : RuleSyntax.State (Terms Sig) Nat} (hCarry : CarriesBag st M) :
    ∃ (k : Nat) (M' : Multiset GAtom) (st' : RuleSyntax.State (Terms Sig) Nat),
      k ≤ linkCount M + workCount M ∧
      StepN (CtrlStep cfg) k M M' ∧
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) (controlProgram cfg))
        st st' ∧
      CarriesBag st' M' ∧
      (∀ s, Descendant M t₀ s →
        aShut s ∈ M' ∧
        (∀ p w e k0, aEv s p w e (mkQuote k0) ∉ M') ∧
        (∀ w v, aGot s w v ∉ M') ∧
        (∀ u p w k0, aThen u s p w (mkQuote k0) ∉ M') ∧
        (∀ u p k0, aFirst u s p (mkQuote k0) ∉ M')) ∧
      (∀ w v, M'.count (aDone w v) = M.count (aDone w v)) ∧
      (∀ f l, M'.count (aDef f l) = M.count (aDef f l)) := by
  obtain ⟨k1, M₁, hk1, hRun1, hWC1, hSh1, hNoTh1, hNoFi1, hThSh1, hFiSh1, hCnt1⟩ :=
    propagate_shut_links hProp (linkCount M) M (le_refl _)
  obtain ⟨k2, M₂, hk2, hRun2, hSh2, hNoEv2, hNoGot2, hCnt2⟩ :=
    drain_shut_work cfg (workCount M₁) M₁ (le_refl _)
  have hDescShut1 : ∀ s, Descendant M t₀ s → aShut s ∈ M₁ := by
    intro s hDesc
    induction hDesc with
    | base => exact hSh1 t₀ hShut0
    | @thenChild s t p w k hMem _ ih =>
        by_cases hStill : aThen s t p w (mkQuote k) ∈ M₁
        · exact absurd ih (hNoTh1 s t p w k hStill)
        · exact hThSh1 s t p w k hMem hStill
    | @firstChild s t p k hMem _ ih =>
        by_cases hStill : aFirst s t p (mkQuote k) ∈ M₁
        · exact absurd ih (hNoFi1 s t p k hStill)
        · exact hFiSh1 s t p k hMem hStill
  have hStepAll : StepN (CtrlStep cfg) (k1 + k2) M M₂ := stepN_trans hRun1 hRun2
  obtain ⟨st', hRS, hCarry'⟩ := ctrlRun_to_ruleSyntax hCarry (stepN_to_reflTransGen hStepAll)
  refine ⟨k1 + k2, M₂, st', by omega, hStepAll, hRS, hCarry', ?_, ?_, ?_⟩
  · intro s hDesc
    have hS1 : aShut s ∈ M₁ := hDescShut1 s hDesc
    have hS2 : aShut s ∈ M₂ := hSh2 s hS1
    refine ⟨hS2, ?_, ?_, ?_, ?_⟩
    · intro p w e k0 hIn; exact hNoEv2 s p w e k0 hIn hS2
    · intro w v hIn; exact hNoGot2 s w v hIn hS2
    · intro u p w k0 hIn
      have hCntEq : M₂.count (aThen u s p w (mkQuote k0)) = M₁.count (aThen u s p w (mkQuote k0)) :=
        hCnt2 _ (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
      have hIn1 : aThen u s p w (mkQuote k0) ∈ M₁ :=
        Multiset.count_pos.mp (hCntEq ▸ Multiset.count_pos.mpr hIn)
      exact hNoTh1 u s p w k0 hIn1 hS1
    · intro u p k0 hIn
      have hCntEq : M₂.count (aFirst u s p (mkQuote k0)) = M₁.count (aFirst u s p (mkQuote k0)) :=
        hCnt2 _ (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
      have hIn1 : aFirst u s p (mkQuote k0) ∈ M₁ :=
        Multiset.count_pos.mp (hCntEq ▸ Multiset.count_pos.mpr hIn)
      exact hNoFi1 u s p k0 hIn1 hS1
  · intro w v
    rw [hCnt2 _ (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h),
        hCnt1 _ (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) (by intro _ h; cases h)]
  · intro f l
    rw [hCnt2 _ (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h),
        hCnt1 _ (by intro _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) (by intro _ h; cases h)]

/-! ## Part VII: Single-Cell Shared-State `RuleSyntax.Program` & `runWorlds` vs `runShared` Separation

We construct the genuine single-cell shared-state handler directly as a
`WellFormedRule` `RuleSyntax.Program` over the SAME `controlSig` signature
using `(cell $st)`, `(seq $pending $savedRev $revIntents)`, and
`(seq-done $savedRev $revIntents)`, connect it directly to
`Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Completion.Frame` and
`runShared`, and prove the exact space-level separation on
`ContextualEffectHandlers.Canary.twoIncrements`:
- Isolated worlds (`controlProgram .fullEffects` with `eAll`): every terminal
  run delivers answers `[0, 0]` (`List.Perm` with `[0, 0]`) and private states `[1, 1]`;
- Shared cell (`sharedProgram` with `aCell (stLit 0)`): every terminal run
  delivers answers `[0, 1]` and final `(cell 2)`, separated even as multisets
  (`¬ List.Perm [0, 0] [0, 1]`). -/

/-- Encode a list of closed expressions into `GroundExprList`. -/
def exprListToTerm : List GExpr → GroundExprList State Answer Intent Fn
  | [] => elNil
  | e :: rest => elCons e (exprListToTerm rest)

theorem elCons_inj {e1 e2 : GExpr} {l1 l2 : GroundExprList State Answer Intent Fn}
    (h : elCons e1 l1 = elCons e2 l2) : e1 = e2 ∧ l1 = l2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  exact ⟨h1.1, (Args.cons.inj h1.2).1⟩

theorem aCell_inj {s1 s2 : GroundState State Answer Intent Fn}
    (h : aCell s1 = aCell s2) : s1 = s2 :=
  (Args.cons.inj (eq_of_heq (Term.op.inj h).2)).1

theorem aSeq_inj {p1 p2 : GroundExprList State Answer Intent Fn} {v1 v2 : GVal} {i1 i2 : GIntents}
    (h : aSeq p1 v1 i1 = aSeq p2 v2 i2) : p1 = p2 ∧ v1 = v2 ∧ i1 = i2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨h1.1, h2.1, (Args.cons.inj h2.2).1⟩

theorem aSeqDone_inj {v1 v2 : GVal} {i1 i2 : GIntents}
    (h : aSeqDone v1 i1 = aSeqDone v2 i2) : v1 = v2 ∧ i1 = i2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
  exact ⟨h1.1, (Args.cons.inj h1.2).1⟩

/-! ### The 6 single-cell shared-state `RuleSyntax.Rule (Terms Sig)` rules -/

def sRuleEmit : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .val), ([], .exprList), ([], .val), ([], .intents)]
  mkRule ar
    [fASeq (fElCons (fEEmit (mv ⟨0, by simp [ar]⟩)) (mv ⟨1, by simp [ar]⟩))
      (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩)]
    []
    [fASeq (mv ⟨1, by simp [ar]⟩) (fVCons (mv ⟨0, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)) (mv ⟨3, by simp [ar]⟩)]

def sRuleBoth : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .expr), ([], .expr), ([], .exprList), ([], .val), ([], .intents)]
  mkRule ar
    [fASeq (fElCons (fEBoth (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)) (mv ⟨2, by simp [ar]⟩))
      (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]
    []
    [fASeq (fElCons (mv ⟨0, by simp [ar]⟩) (fElCons (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)))
      (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]

def sRuleWrite : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) :=
    [([], .state), ([], .state), ([], .expr), ([], .exprList), ([], .val), ([], .intents)]
  mkRule ar
    [fACell (mv ⟨0, by simp [ar]⟩),
     fASeq (fElCons (fEWrite (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)) (mv ⟨3, by simp [ar]⟩))
      (mv ⟨4, by simp [ar]⟩) (mv ⟨5, by simp [ar]⟩)]
    []
    [fACell (mv ⟨1, by simp [ar]⟩),
     fASeq (fElCons (mv ⟨2, by simp [ar]⟩) (mv ⟨3, by simp [ar]⟩))
      (mv ⟨4, by simp [ar]⟩) (mv ⟨5, by simp [ar]⟩)]

def sRuleIntent : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .intent), ([], .expr), ([], .exprList), ([], .val), ([], .intents)]
  mkRule ar
    [fASeq (fElCons (fEIntent (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)) (mv ⟨2, by simp [ar]⟩))
      (mv ⟨3, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩)]
    []
    [fASeq (fElCons (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩))
      (mv ⟨3, by simp [ar]⟩) (fICons (mv ⟨0, by simp [ar]⟩) (mv ⟨4, by simp [ar]⟩))]

def sRuleFinish : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .val), ([], .intents)]
  mkRule ar
    [fASeq fElNil (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)]
    []
    [fASeqDone (mv ⟨0, by simp [ar]⟩) (mv ⟨1, by simp [ar]⟩)]

def sRuleRead (st : State) (next : State → EffectProg State Answer Intent) : Rule (Terms Sig) :=
  let ar : List (MetaArity Sig) := [([], .exprList), ([], .val), ([], .intents)]
  mkRule ar
    [fASeq (fElCons (fEReadProg next) (mv ⟨0, by simp [ar]⟩)) (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)]
    [fACell (fStLit st)]
    [fASeq (fElCons (Rigid.includeTerm (frameOf ar).arity (embedProgram (next st))) (mv ⟨0, by simp [ar]⟩))
      (mv ⟨1, by simp [ar]⟩) (mv ⟨2, by simp [ar]⟩)]

def sharedReadProgram : RuleSyntax.Program.{1, 0, 1} (Terms Sig) where
  Site := ULift.{1} (State × (State → EffectProg State Answer Intent))
  rule p := sRuleRead p.down.1 p.down.2

/-- The single-cell shared-state `RuleSyntax.Program` over `controlSig`. -/
def sharedProgram : RuleSyntax.Program.{1, 0, 1} (Terms Sig) :=
  RuleSyntax.Program.ofList [sRuleEmit, sRuleBoth, sRuleWrite, sRuleIntent, sRuleFinish] +
    sharedReadProgram

theorem wellFormed_sharedProgram :
    ∀ r ∈ sharedProgram (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn),
      WellFormedRule (S := Sig) .atom r := by
  intro r hr
  simp only [sharedProgram, Program.mem_add, Program.mem_ofList, sharedReadProgram,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl) | ⟨⟨⟨st, next⟩⟩, rfl⟩
  · apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact rm_fop _ (.cons (rm_fop _ (.cons (rm_fop _ (.cons (rm_mv _) .nil)) (.cons (rm_mv _) .nil)))
        (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fASeq, fElCons, fEEmit, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  · apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact rm_fop _ (.cons (rm_fop _ (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil))) (.cons (rm_mv _) .nil)))
        (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fASeq, fElCons, fEBoth, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  · apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact rm_fop _ (.cons (rm_mv _) .nil)
      · exact rm_fop _ (.cons (rm_fop _ (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil))) (.cons (rm_mv _) .nil)))
          (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro _ h; cases h
    · intro v
      fin_cases v <;> first
        | (refine ⟨_, List.mem_cons_self, ?_⟩; simp [fACell, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]; done)
        | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; simp [fASeq, fElCons, fEWrite, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff])
  · apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact rm_fop _ (.cons (rm_fop _ (.cons (rm_fop _ (.cons (rm_mv _) (.cons (rm_mv _) .nil))) (.cons (rm_mv _) .nil)))
        (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fASeq, fElCons, fEIntent, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]
  · apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact rm_fop _ (.cons (rm_fop _ .nil) (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro _ h; cases h
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fASeq, fElNil, fop, MentionsMeta, MentionsMetaArgs, mv, generator]
  · apply mkRule_wf (by simp)
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact rm_fop _ (.cons (rm_fop _ (.cons (rm_fop _ .nil) (.cons (rm_mv _) .nil)))
        (.cons (rm_mv _) (.cons (rm_mv _) .nil)))
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact rm_fop _ (.cons (rm_fop _ .nil) .nil)
    · intro v; refine ⟨_, List.mem_cons_self, ?_⟩
      fin_cases v <;> simp [fASeq, fElCons, fEReadProg, fop, MentionsMeta, MentionsMetaArgs, mv, generator, Fin.ext_iff]

/-- Direct ground multiset step relation for `sharedProgram`. -/
inductive SharedStep : Multiset GAtom → Multiset GAtom → Prop where
  | emit {M a ps acc ints} :
      Multiset.ofList [aSeq (elCons (eEmit a) ps) acc ints] ≤ M →
      SharedStep M (M - Multiset.ofList [aSeq (elCons (eEmit a) ps) acc ints] +
        Multiset.ofList [aSeq ps (vCons a acc) ints])
  | both {M l r ps acc ints} :
      Multiset.ofList [aSeq (elCons (eBoth l r) ps) acc ints] ≤ M →
      SharedStep M (M - Multiset.ofList [aSeq (elCons (eBoth l r) ps) acc ints] +
        Multiset.ofList [aSeq (elCons l (elCons r ps)) acc ints])
  | write {M oldSt newSt e ps acc ints} :
      Multiset.ofList [aCell oldSt, aSeq (elCons (eWrite newSt e) ps) acc ints] ≤ M →
      SharedStep M (M - Multiset.ofList [aCell oldSt, aSeq (elCons (eWrite newSt e) ps) acc ints] +
        Multiset.ofList [aCell newSt, aSeq (elCons e ps) acc ints])
  | intent {M req e ps acc ints} :
      Multiset.ofList [aSeq (elCons (eIntent req e) ps) acc ints] ≤ M →
      SharedStep M (M - Multiset.ofList [aSeq (elCons (eIntent req e) ps) acc ints] +
        Multiset.ofList [aSeq (elCons e ps) acc (iCons req ints)])
  | finish {M acc ints} :
      Multiset.ofList [aSeq elNil acc ints] ≤ M →
      SharedStep M (M - Multiset.ofList [aSeq elNil acc ints] +
        Multiset.ofList [aSeqDone acc ints])
  | read {M st next ps acc ints} :
      Multiset.ofList [aSeq (elCons (eReadProg next) ps) acc ints] + Multiset.ofList [aCell (stLit st)] ≤ M →
      SharedStep M (M - Multiset.ofList [aSeq (elCons (eReadProg next) ps) acc ints] +
        Multiset.ofList [aSeq (elCons (embedProgram (next st)) ps) acc ints])

theorem multisetStep_iff_sharedStep (M M' : Multiset GAtom) :
    MultisetStep (S := Sig) .atom sharedProgram M M' ↔ SharedStep M M' := by
  classical
  have un_inc : ∀ {Γ : Ctx Sig} {s : ControlSrt} (t : Term Sig Γ s),
      unincludeTerm (S := Sig) (Rigid.includeTerm (ground Sig).arity t) = t :=
    fun t => unincludeTerm_includeTerm t
  constructor
  · rintro ⟨r, hr, taken, read, made, ⟨h, hT, hR, hP⟩, hLe, rfl⟩
    let g : (v : r.locals.Names) → Term Sig (r.locals.arity v).1 (r.locals.arity v).2 :=
      fun v => unincludeTerm (S := Sig) (h v)
    have hh : h = mkGroundAssign g := mkGroundAssign_surj h
    rw [hh] at hT hR hP; clear hh
    simp only [sharedProgram, Program.mem_add, Program.mem_ofList, sharedReadProgram,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl) | ⟨⟨⟨st, next⟩⟩, rfl⟩
    · simp only [sRuleEmit, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
      have hT' : taken = [aSeq (elCons (eEmit (g ⟨0, by simp⟩)) (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩) (g ⟨3, by simp⟩)] := by
        rw [← hT]; simp [fASeq, fElCons, fEEmit, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eEmit]
      have hR' : read = [] := hR.symm
      have hP' : made = [aSeq (g ⟨1, by simp⟩) (vCons (g ⟨0, by simp⟩) (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩)] := by
        rw [← hP]; simp [fASeq, fVCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, vCons]
      subst hT'; subst hR'; subst hP'
      exact SharedStep.emit (by simpa only [Multiset.coe_nil, add_zero] using hLe)
    · simp only [sRuleBoth, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
      have hT' : taken = [aSeq (elCons (eBoth (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)] := by
        rw [← hT]; simp [fASeq, fElCons, fEBoth, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eBoth]
      have hR' : read = [] := hR.symm
      have hP' : made = [aSeq (elCons (g ⟨0, by simp⟩) (elCons (g ⟨1, by simp⟩) (g ⟨2, by simp⟩))) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)] := by
        rw [← hP]; simp [fASeq, fElCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons]
      subst hT'; subst hR'; subst hP'
      exact SharedStep.both (by simpa only [Multiset.coe_nil, add_zero] using hLe)
    · simp only [sRuleWrite, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
      have hT' : taken = [aCell (g ⟨0, by simp⟩), aSeq (elCons (eWrite (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩)) (g ⟨4, by simp⟩) (g ⟨5, by simp⟩)] := by
        rw [← hT]; simp [fACell, fASeq, fElCons, fEWrite, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aCell, aSeq, elCons, eWrite]
      have hR' : read = [] := hR.symm
      have hP' : made = [aCell (g ⟨1, by simp⟩), aSeq (elCons (g ⟨2, by simp⟩) (g ⟨3, by simp⟩)) (g ⟨4, by simp⟩) (g ⟨5, by simp⟩)] := by
        rw [← hP]; simp [fACell, fASeq, fElCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aCell, aSeq, elCons]
      subst hT'; subst hR'; subst hP'
      exact SharedStep.write (by simpa only [Multiset.coe_nil, add_zero] using hLe)
    · simp only [sRuleIntent, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
      have hT' : taken = [aSeq (elCons (eIntent (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)) (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (g ⟨4, by simp⟩)] := by
        rw [← hT]; simp [fASeq, fElCons, fEIntent, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eIntent]
      have hR' : read = [] := hR.symm
      have hP' : made = [aSeq (elCons (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)) (g ⟨3, by simp⟩) (iCons (g ⟨0, by simp⟩) (g ⟨4, by simp⟩))] := by
        rw [← hP]; simp [fASeq, fElCons, fICons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, iCons]
      subst hT'; subst hR'; subst hP'
      exact SharedStep.intent (by simpa only [Multiset.coe_nil, add_zero] using hLe)
    · simp only [sRuleFinish, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
      have hT' : taken = [aSeq elNil (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)] := by
        rw [← hT]; simp [fASeq, fElNil, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elNil]
      have hR' : read = [] := hR.symm
      have hP' : made = [aSeqDone (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)] := by
        rw [← hP]; simp [fASeqDone, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeqDone]
      subst hT'; subst hR'; subst hP'
      exact SharedStep.finish (by simpa only [Multiset.coe_nil, add_zero] using hLe)
    · simp only [sRuleRead, mkRule] at h g hT hR hP; rw [mkG_list] at hT hR hP; simp only [List.map_cons, List.map_nil] at hT hR hP
      have hT' : taken = [aSeq (elCons (eReadProg next) (g ⟨0, by simp⟩)) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)] := by
        rw [← hT]; simp [fASeq, fElCons, fEReadProg, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eReadProg]
      have hR' : read = [aCell (stLit st)] := by
        rw [← hR]; simp [fACell, fStLit, fop, instantiate, instantiateArgs, unincludeTerm, unincludeArgs, aCell, stLit]
      have hP' : made = [aSeq (elCons (embedProgram (next st)) (g ⟨0, by simp⟩)) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)] := by
        rw [← hP]; simp [fASeq, fElCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, Rigid.instantiate_include, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons]
      subst hT'; subst hR'; subst hP'
      exact SharedStep.read hLe
  · intro hS
    cases hS with
    | @emit a ps acc ints hLe =>
        refine ⟨sRuleEmit, by simp [sharedProgram], _, [], _, ?_, by simpa using hLe, rfl⟩
        simp only [sRuleEmit, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => ps | ⟨2, _⟩ => acc | ⟨3, _⟩ => ints), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fASeq, fElCons, fEEmit, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eEmit]
        · rw [mkG_list]; simp [fASeq, fVCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, vCons]
    | @both l r ps acc ints hLe =>
        refine ⟨sRuleBoth, by simp [sharedProgram], _, [], _, ?_, by simpa using hLe, rfl⟩
        simp only [sRuleBoth, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => l | ⟨1, _⟩ => r | ⟨2, _⟩ => ps | ⟨3, _⟩ => acc | ⟨4, _⟩ => ints), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fASeq, fElCons, fEBoth, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eBoth]
        · rw [mkG_list]; simp [fASeq, fElCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons]
    | @write oldSt newSt e ps acc ints hLe =>
        refine ⟨sRuleWrite, by simp [sharedProgram], _, [], _, ?_, by simpa using hLe, rfl⟩
        simp only [sRuleWrite, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => oldSt | ⟨1, _⟩ => newSt | ⟨2, _⟩ => e | ⟨3, _⟩ => ps | ⟨4, _⟩ => acc | ⟨5, _⟩ => ints), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fACell, fASeq, fElCons, fEWrite, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aCell, aSeq, elCons, eWrite]
        · rw [mkG_list]; simp [fACell, fASeq, fElCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aCell, aSeq, elCons]
    | @intent req e ps acc ints hLe =>
        refine ⟨sRuleIntent, by simp [sharedProgram], _, [], _, ?_, by simpa using hLe, rfl⟩
        simp only [sRuleIntent, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => req | ⟨1, _⟩ => e | ⟨2, _⟩ => ps | ⟨3, _⟩ => acc | ⟨4, _⟩ => ints), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fASeq, fElCons, fEIntent, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eIntent]
        · rw [mkG_list]; simp [fASeq, fElCons, fICons, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, iCons]
    | @finish acc ints hLe =>
        refine ⟨sRuleFinish, by simp [sharedProgram], _, [], _, ?_, by simpa using hLe, rfl⟩
        simp only [sRuleFinish, mkRule]
        refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => acc | ⟨1, _⟩ => ints), ?_, rfl, ?_⟩
        · rw [mkG_list]; simp [fASeq, fElNil, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elNil]
        · rw [mkG_list]; simp [fASeqDone, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeqDone]
    | @read st next ps acc ints hLe =>
        refine ⟨sRuleRead st next, ?_, _, _, _, ?_, hLe, rfl⟩
        · simp only [sharedProgram, Program.mem_add, sharedReadProgram]
          exact Or.inr ⟨⟨⟨st, next⟩⟩, rfl⟩
        · simp only [sRuleRead, mkRule]
          refine ⟨mkGroundAssign (F := frameOf _) (fun | ⟨0, _⟩ => ps | ⟨1, _⟩ => acc | ⟨2, _⟩ => ints), ?_, ?_, ?_⟩
          · rw [mkG_list]; simp [fASeq, fElCons, fEReadProg, fop, mv, instantiate, instantiateArgs, instantiate_generator, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons, eReadProg]
          · rw [mkG_list]; simp [fACell, fStLit, fop, instantiate, instantiateArgs, unincludeTerm, unincludeArgs, aCell, stLit]
          · rw [mkG_list]; simp [fASeq, fElCons, fop, mv, instantiate, instantiateArgs, instantiate_generator, Rigid.instantiate_include, mkGroundAssign, unincludeTerm, unincludeArgs, un_inc, aSeq, elCons]

theorem sharedRun_to_ruleSyntax {st : RuleSyntax.State (Terms Sig) Nat} {M M' : Multiset GAtom}
    (hCarry : CarriesBag st M) (hRun : Relation.ReflTransGen SharedStep M M') :
    ∃ st', Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram) st st' ∧
      CarriesBag st' M' :=
  bisim_runs_forward (P := sharedProgram) wellFormed_sharedProgram hCarry
    (Relation.ReflTransGen.mono (fun _ _ h => (multisetStep_iff_sharedStep _ _).mpr h) M M' hRun)

theorem ruleSyntax_to_sharedRun {st st' : RuleSyntax.State (Terms Sig) Nat} {M : Multiset GAtom}
    (hCarry : CarriesBag st M)
    (hRun : Relation.ReflTransGen
      (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram) st st') :
    ∃ M', Relation.ReflTransGen SharedStep M M' ∧ CarriesBag st' M' := by
  obtain ⟨M', hMS, hCarry'⟩ := bisim_runs_backward (P := sharedProgram) wellFormed_sharedProgram hCarry hRun
  exact ⟨M', Relation.ReflTransGen.mono (fun _ _ h => (multisetStep_iff_sharedStep _ _).mp h) M M' hMS, hCarry'⟩

theorem ruleSyntax_terminal_iff_shared {st : RuleSyntax.State (Terms Sig) Nat} {M : Multiset GAtom}
    (hCarry : CarriesBag st M) :
    (∀ st', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram st st') ↔
      ∀ M', ¬ SharedStep M M' := by
  rw [bisim_terminal_iff (P := sharedProgram) wellFormed_sharedProgram hCarry]
  constructor
  · intro h M' hS; exact h M' ((multisetStep_iff_sharedStep M M').mpr hS)
  · intro h M' hMS; exact h M' ((multisetStep_iff_sharedStep M M').mp hMS)

/-- Initial single-cell shared-state bag for `prog` at state `s₀`. -/
def initSharedAtoms (s₀ : State) (prog : EffectProg State Answer Intent) : List GAtom :=
  [aCell (stLit s₀), aSeq (exprListToTerm [embedProgram prog]) vNil iNil]

/-- Encode a `ContextualEffectHandlers.Completion.Frame` into its 2-atom space bag. -/
def sharedFrameBag (frame : Completion.Frame State Answer Intent) :
    Multiset GAtom :=
  Multiset.ofList
    [aCell (stLit frame.state),
     aSeq (exprListToTerm (frame.pending.map embedProgram))
       (listToVal (frame.savedRev.map vAns))
       (intentsToTerm frame.intents.reverse)]

/-- Exact fuel for a single `Program` under shared state (follows the live state). -/
def sharedProgFuel : EffectProg State Answer Intent → State → Nat × State
  | .pure _, s => (1, s)
  | .choose l r, s =>
      let (fl, sl) := sharedProgFuel l s
      let (fr, sr) := sharedProgFuel r sl
      (fl + fr + 1, sr)
  | .read next, s =>
      let (fn, sn) := sharedProgFuel (next s) s
      (fn + 1, sn)
  | .write s' next, _ =>
      let (fn, sn) := sharedProgFuel next s'
      (fn + 1, sn)
  | .intent _ next, s =>
      let (fn, sn) := sharedProgFuel next s
      (fn + 1, sn)

/-- Total remaining step fuel for a `Completion.Frame` pending stack. -/
def sharedStackFuel : List (EffectProg State Answer Intent) → State → Nat
  | [], _ => 1
  | p :: ps, s =>
      let (fp, sp) := sharedProgFuel p s
      fp + sharedStackFuel ps sp

/-- Exact single-step determinism of `SharedStep` on `sharedFrameBag frame`:
every step matches `Completion.Frame.step frame` (or `sRuleFinish` when `pending = []`). -/
private theorem sharedFrame_step_iff
    (frame : Completion.Frame State Answer Intent) (M' : Multiset GAtom) :
    SharedStep (sharedFrameBag frame) M' ↔
      match frame.step with
      | some next => M' = sharedFrameBag next
      | none =>
          M' = Multiset.ofList
            [aCell (stLit frame.state),
             aSeqDone (listToVal (frame.savedRev.map (fun a => (vAns a : GVal))))
               (intentsToTerm frame.intents.reverse)] := by
  rcases frame with ⟨pending, savedRev, st, ints⟩
  let cA : GAtom := aCell (stLit st)
  let sA : GAtom := aSeq (exprListToTerm (pending.map embedProgram)) (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)
  constructor
  · intro hS
    have hSeqOnly : ∀ (p : GroundTerm State Answer Intent Fn .exprList) (v : GVal) (i : GIntents),
        aSeq p v i ∈ sharedFrameBag (Fn := Fn) ⟨pending, savedRev, st, ints⟩ →
        p = exprListToTerm (pending.map embedProgram) ∧ v = listToVal (savedRev.map vAns) ∧ i = intentsToTerm ints.reverse := by
      intro p v i hM
      simp only [sharedFrameBag, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with h1 | h2
      · cases h1
      · exact aSeq_inj h2
    have hCellOnly : ∀ (s : GroundState State Answer Intent Fn),
        aCell s ∈ sharedFrameBag (Fn := Fn) ⟨pending, savedRev, st, ints⟩ → s = stLit st := by
      intro s hM
      simp only [sharedFrameBag, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with h1 | h2
      · exact aCell_inj h1
      · cases h2
    have hSubSeq : sharedFrameBag ⟨pending, savedRev, st, ints⟩ - Multiset.ofList [sA] = Multiset.ofList [cA] := by
      apply multiset_sub_eq_of_eq_add
      change Multiset.ofList [cA, sA] = Multiset.ofList [cA] + Multiset.ofList [sA]
      rw [Multiset.coe_add]; rfl
    cases hS with
    | @emit a ps acc i0 hLe =>
        obtain ⟨hp, hv, hi⟩ := hSeqOnly _ _ _ (mem_le_head hLe)
        subst hv; subst hi
        cases pending with
        | nil => cases hp
        | cons hd tl =>
            obtain ⟨he, hps⟩ := elCons_inj hp
            obtain ⟨ans, rfl, rfl⟩ := embedProgram_eq_eEmit_iff.mp he.symm
            subst hps
            change sharedFrameBag ⟨.pure ans :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (exprListToTerm (tl.map embedProgram)) (vCons (vAns ans) (listToVal (savedRev.map vAns))) (intentsToTerm ints.reverse)] = _
            rw [hSubSeq, Multiset.coe_add]; rfl
    | @both l r ps acc i0 hLe =>
        obtain ⟨hp, hv, hi⟩ := hSeqOnly _ _ _ (mem_le_head hLe)
        subst hv; subst hi
        cases pending with
        | nil => cases hp
        | cons hd tl =>
            obtain ⟨he, hps⟩ := elCons_inj hp
            obtain ⟨lP, rP, rfl, rfl, rfl⟩ := embedProgram_eq_eBoth_iff.mp he.symm
            subst hps
            change sharedFrameBag ⟨.choose lP rP :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (elCons (embedProgram lP) (elCons (embedProgram rP) (exprListToTerm (tl.map embedProgram))))
                  (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)] = _
            rw [hSubSeq, Multiset.coe_add]; rfl
    | @write oldSt newSt e ps acc i0 hLe =>
        have hC := hCellOnly _ (mem_le_head hLe); subst hC
        obtain ⟨hp, hv, hi⟩ := hSeqOnly _ _ _ (mem_le_second hLe)
        subst hv; subst hi
        cases pending with
        | nil => cases hp
        | cons hd tl =>
            obtain ⟨he, hps⟩ := elCons_inj hp
            obtain ⟨stNew, nextP, rfl, rfl, rfl⟩ := embedProgram_eq_eWrite_iff.mp he.symm
            subst hps
            have hSub2 : sharedFrameBag ⟨.write stNew nextP :: tl, savedRev, st, ints⟩ - Multiset.ofList [cA, sA] = 0 := by
              change Multiset.ofList [cA, sA] - Multiset.ofList [cA, sA] = 0
              exact tsub_self _
            change sharedFrameBag ⟨.write stNew nextP :: tl, savedRev, st, ints⟩ - Multiset.ofList [cA, sA] +
                Multiset.ofList [aCell (stLit stNew), aSeq (elCons (embedProgram nextP) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)] = _
            rw [hSub2, zero_add]; rfl
    | @intent req e ps acc i0 hLe =>
        obtain ⟨hp, hv, hi⟩ := hSeqOnly _ _ _ (mem_le_head hLe)
        subst hv; subst hi
        cases pending with
        | nil => cases hp
        | cons hd tl =>
            obtain ⟨he, hps⟩ := elCons_inj hp
            obtain ⟨reqV, nextP, rfl, rfl, rfl⟩ := embedProgram_eq_eIntent_iff.mp he.symm
            subst hps
            change sharedFrameBag ⟨.intent reqV nextP :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (elCons (embedProgram nextP) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (iCons (intentLit reqV) (intentsToTerm ints.reverse))] = _
            rw [hSubSeq, Multiset.coe_add]
            simp [sharedFrameBag, exprListToTerm, intentsToTerm, List.reverse_append, cA]
    | @finish acc i0 hLe =>
        obtain ⟨hp, hv, hi⟩ := hSeqOnly _ _ _ (mem_le_head hLe)
        subst hv; subst hi
        cases pending with
        | cons _ _ => cases hp
        | nil =>
            change sharedFrameBag ⟨[], savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeqDone (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)] = _
            rw [hSubSeq, Multiset.coe_add]; rfl
    | @read st' next ps acc i0 hLe =>
        obtain ⟨hp, hv, hi⟩ := hSeqOnly _ _ _ (mem_le_add_left_head hLe)
        subst hv; subst hi
        have hSt : st' = st := stLit_inj (hCellOnly _ (mem_le_add_right_head hLe))
        subst st'
        cases pending with
        | nil => cases hp
        | cons hd tl =>
            obtain ⟨he, hps⟩ := elCons_inj hp
            have hhd : hd = .read next := embedProgram_eq_eReadProg_iff.mp he.symm
            subst hhd; subst hps
            change sharedFrameBag ⟨.read next :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (elCons (embedProgram (next st)) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)] = _
            rw [hSubSeq, Multiset.coe_add]; rfl
  · intro hEq
    have hSplit : sharedFrameBag ⟨pending, savedRev, st, ints⟩ = Multiset.ofList [cA] + Multiset.ofList [sA] := by
      change Multiset.ofList [cA, sA] = _; rw [Multiset.coe_add]; rfl
    cases pending with
    | nil =>
        subst hEq
        have hLe : Multiset.ofList [sA] ≤ sharedFrameBag ⟨[], savedRev, st, ints⟩ := by
          rw [hSplit]; exact Multiset.le_add_left _ _
        have h := SharedStep.finish hLe
        change SharedStep _ (sharedFrameBag ⟨[], savedRev, st, ints⟩ - Multiset.ofList [sA] +
            Multiset.ofList [aSeqDone (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)]) at h
        rw [hSplit, add_tsub_cancel_right, Multiset.coe_add] at h
        exact h
    | cons hd tl =>
        cases hd with
        | pure a =>
            subst hEq
            have hLe : Multiset.ofList [sA] ≤ sharedFrameBag ⟨.pure a :: tl, savedRev, st, ints⟩ := by
              rw [hSplit]; exact Multiset.le_add_left _ _
            have h := SharedStep.emit hLe
            change SharedStep _ (sharedFrameBag ⟨.pure a :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (exprListToTerm (tl.map embedProgram)) (vCons (vAns a) (listToVal (savedRev.map vAns))) (intentsToTerm ints.reverse)]) at h
            rw [hSplit, add_tsub_cancel_right, Multiset.coe_add] at h
            exact h
        | choose l r =>
            subst hEq
            have hLe : Multiset.ofList [sA] ≤ sharedFrameBag ⟨.choose l r :: tl, savedRev, st, ints⟩ := by
              rw [hSplit]; exact Multiset.le_add_left _ _
            have h := SharedStep.both hLe
            change SharedStep _ (sharedFrameBag ⟨.choose l r :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (elCons (embedProgram l) (elCons (embedProgram r) (exprListToTerm (tl.map embedProgram))))
                  (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)]) at h
            rw [hSplit, add_tsub_cancel_right, Multiset.coe_add] at h
            exact h
        | read next =>
            subst hEq
            have hLe : Multiset.ofList [sA] + Multiset.ofList [cA] ≤ sharedFrameBag ⟨.read next :: tl, savedRev, st, ints⟩ := by
              rw [hSplit, add_comm]
            have h := SharedStep.read hLe
            change SharedStep _ (sharedFrameBag ⟨.read next :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (elCons (embedProgram (next st)) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)]) at h
            rw [hSplit, add_tsub_cancel_right, Multiset.coe_add] at h
            exact h
        | write stNew next =>
            subst hEq
            have hLe : Multiset.ofList [cA, sA] ≤ sharedFrameBag ⟨.write stNew next :: tl, savedRev, st, ints⟩ := le_refl _
            have h := SharedStep.write hLe
            change SharedStep _ (Multiset.ofList [cA, sA] - Multiset.ofList [cA, sA] +
                Multiset.ofList [aCell (stLit stNew), aSeq (elCons (embedProgram next) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (intentsToTerm ints.reverse)]) at h
            rw [tsub_self, zero_add] at h
            exact h
        | intent req next =>
            subst hEq
            have hLe : Multiset.ofList [sA] ≤ sharedFrameBag ⟨.intent req next :: tl, savedRev, st, ints⟩ := by
              rw [hSplit]; exact Multiset.le_add_left _ _
            have h := SharedStep.intent hLe
            change SharedStep _ (sharedFrameBag ⟨.intent req next :: tl, savedRev, st, ints⟩ - Multiset.ofList [sA] +
                Multiset.ofList [aSeq (elCons (embedProgram next) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (iCons (intentLit req) (intentsToTerm ints.reverse))]) at h
            rw [hSplit, add_tsub_cancel_right] at h
            have hEq2 : Multiset.ofList [cA] +
                Multiset.ofList [aSeq (elCons (embedProgram next) (exprListToTerm (tl.map embedProgram)))
                  (listToVal (savedRev.map vAns)) (iCons (intentLit req) (intentsToTerm ints.reverse))] =
                sharedFrameBag ⟨next :: tl, savedRev, st, ints ++ [req]⟩ := by
              rw [Multiset.coe_add]
              simp only [sharedFrameBag, exprListToTerm, intentsToTerm, List.map_cons,
                List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.singleton_append, cA]
            exact hEq2 ▸ h

private theorem sharedDone_terminal (st : State) (ans : List Answer) (ints : List Intent) :
    ∀ M' : Multiset GAtom, ¬ SharedStep (Multiset.ofList [aCell (stLit st), aSeqDone (listToVal (ans.map vAns)) (intentsToTerm ints)]) M' := by
  intro M' hS
  have hNoSeq : ∀ p v i, aSeq p v i ∉
      (Multiset.ofList [aCell (stLit st), aSeqDone (listToVal (ans.map vAns)) (intentsToTerm ints)] : Multiset GAtom) := by
    intro p v i hM
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with h | h <;> cases h
  cases hS with
  | emit hLe => exact hNoSeq _ _ _ (mem_le_head hLe)
  | both hLe => exact hNoSeq _ _ _ (mem_le_head hLe)
  | write hLe => exact hNoSeq _ _ _ (mem_le_second hLe)
  | intent hLe => exact hNoSeq _ _ _ (mem_le_head hLe)
  | finish hLe => exact hNoSeq _ _ _ (mem_le_head hLe)
  | read hLe => exact hNoSeq _ _ _ (mem_le_add_left_head hLe)

private theorem sharedFrame_reaches_done :
    ∀ (n : Nat) (frame : Completion.Frame State Answer Intent),
      sharedStackFuel frame.pending frame.state ≤ n →
      let res := frame.owed
      StepN (SharedStep (Fn := Fn)) (sharedStackFuel frame.pending frame.state)
        (sharedFrameBag (Fn := Fn) frame)
        (Multiset.ofList [aCell (stLit res.state),
          aSeqDone (listToVal (res.answers.reverse.map (fun a => (vAns a : GVal))))
            (intentsToTerm res.intents.reverse)] : Multiset GAtom) := by
  intro n
  induction n with
  | zero =>
      intro frame hle
      cases hp : frame.pending with
      | nil => simp [sharedStackFuel, hp] at hle
      | cons p ps =>
          have hpos : ∀ (q : EffectProg State Answer Intent) (s : State), 0 < (sharedProgFuel q s).1 := by
            intro q; induction q with
            | pure _ => intro _; simp [sharedProgFuel]
            | choose _ _ _ _ => intro _; simp [sharedProgFuel]
            | read _ _ => intro _; simp [sharedProgFuel]
            | write _ _ _ => intro _; simp [sharedProgFuel]
            | intent _ _ _ => intro _; simp [sharedProgFuel]
          have := hpos p frame.state
          simp only [sharedStackFuel, hp] at hle
          omega
  | succ n ih =>
      intro frame hle
      rcases frame with ⟨pending, savedRev, st, ints⟩
      cases pending with
      | nil =>
          have hPub : (⟨[], savedRev, st, ints⟩ : Completion.Frame State Answer Intent).owed =
              ⟨savedRev.reverse, st, ints⟩ :=
            (Completion.Frame.publish_eq_owed ⟨[], savedRev, st, ints⟩ _ rfl).symm
          have hStep : SharedStep (sharedFrameBag (Fn := Fn) ⟨[], savedRev, st, ints⟩)
              (Multiset.ofList [aCell (stLit st),
                aSeqDone (listToVal (savedRev.map (fun a => (vAns a : GVal))))
                  (intentsToTerm ints.reverse)] : Multiset GAtom) :=
            (sharedFrame_step_iff ⟨[], savedRev, st, ints⟩ _).mpr rfl
          simpa only [sharedStackFuel, hPub, List.reverse_reverse] using StepN.succ hStep (StepN.zero _)
      | cons hd tl =>
          cases hd with
          | pure a =>
              let nextF : Completion.Frame State Answer Intent := ⟨tl, a :: savedRev, st, ints⟩
              have hStep : SharedStep (sharedFrameBag (Fn := Fn) ⟨.pure a :: tl, savedRev, st, ints⟩) (sharedFrameBag (Fn := Fn) nextF) :=
                (sharedFrame_step_iff ⟨.pure a :: tl, savedRev, st, ints⟩ _).mpr rfl
              have hOwed := Completion.Frame.step_preserves_owed ⟨.pure a :: tl, savedRev, st, ints⟩ nextF rfl
              have hFuelEq : sharedStackFuel (.pure a :: tl) st = sharedStackFuel tl st + 1 := by
                simp [sharedStackFuel, sharedProgFuel]; omega
              rw [hFuelEq, ← hOwed]
              exact StepN.succ hStep (ih nextF (by dsimp only [nextF] at hle ⊢; omega))
          | choose l r =>
              let nextF : Completion.Frame State Answer Intent := ⟨l :: r :: tl, savedRev, st, ints⟩
              have hStep : SharedStep (sharedFrameBag (Fn := Fn) ⟨.choose l r :: tl, savedRev, st, ints⟩) (sharedFrameBag (Fn := Fn) nextF) :=
                (sharedFrame_step_iff ⟨.choose l r :: tl, savedRev, st, ints⟩ _).mpr rfl
              have hOwed := Completion.Frame.step_preserves_owed ⟨.choose l r :: tl, savedRev, st, ints⟩ nextF rfl
              have hFuelEq : sharedStackFuel (.choose l r :: tl) st = sharedStackFuel (l :: r :: tl) st + 1 := by
                simp only [sharedStackFuel, sharedProgFuel]; omega
              rw [hFuelEq, ← hOwed]
              exact StepN.succ hStep (ih nextF (by dsimp only [nextF] at hle ⊢; omega))
          | read next =>
              let nextF : Completion.Frame State Answer Intent := ⟨next st :: tl, savedRev, st, ints⟩
              have hStep : SharedStep (sharedFrameBag (Fn := Fn) ⟨.read next :: tl, savedRev, st, ints⟩) (sharedFrameBag (Fn := Fn) nextF) :=
                (sharedFrame_step_iff ⟨.read next :: tl, savedRev, st, ints⟩ _).mpr rfl
              have hOwed := Completion.Frame.step_preserves_owed ⟨.read next :: tl, savedRev, st, ints⟩ nextF rfl
              have hFuelEq : sharedStackFuel (.read next :: tl) st = sharedStackFuel (next st :: tl) st + 1 := by
                simp only [sharedStackFuel, sharedProgFuel]; omega
              rw [hFuelEq, ← hOwed]
              exact StepN.succ hStep (ih nextF (by dsimp only [nextF] at hle ⊢; omega))
          | write stNew next =>
              let nextF : Completion.Frame State Answer Intent := ⟨next :: tl, savedRev, stNew, ints⟩
              have hStep : SharedStep (sharedFrameBag (Fn := Fn) ⟨.write stNew next :: tl, savedRev, st, ints⟩) (sharedFrameBag (Fn := Fn) nextF) :=
                (sharedFrame_step_iff ⟨.write stNew next :: tl, savedRev, st, ints⟩ _).mpr rfl
              have hOwed := Completion.Frame.step_preserves_owed ⟨.write stNew next :: tl, savedRev, st, ints⟩ nextF rfl
              have hFuelEq : sharedStackFuel (.write stNew next :: tl) st = sharedStackFuel (next :: tl) stNew + 1 := by
                simp only [sharedStackFuel, sharedProgFuel]; omega
              rw [hFuelEq, ← hOwed]
              exact StepN.succ hStep (ih nextF (by dsimp only [nextF] at hle ⊢; omega))
          | intent req next =>
              let nextF : Completion.Frame State Answer Intent := ⟨next :: tl, savedRev, st, ints ++ [req]⟩
              have hStep : SharedStep (sharedFrameBag (Fn := Fn) ⟨.intent req next :: tl, savedRev, st, ints⟩) (sharedFrameBag (Fn := Fn) nextF) :=
                (sharedFrame_step_iff ⟨.intent req next :: tl, savedRev, st, ints⟩ _).mpr rfl
              have hOwed := Completion.Frame.step_preserves_owed ⟨.intent req next :: tl, savedRev, st, ints⟩ nextF rfl
              have hFuelEq : sharedStackFuel (.intent req next :: tl) st = sharedStackFuel (next :: tl) st + 1 := by
                simp only [sharedStackFuel, sharedProgFuel]; omega
              rw [hFuelEq, ← hOwed]
              exact StepN.succ hStep (ih nextF (by dsimp only [nextF] at hle ⊢; omega))

/-- **Main Theorem 4A (Exact Single-Cell Shared-State Space Execution vs `runShared`)**:
For EVERY `prog : ContextualEffectHandlers.Program State Answer Intent` and EVERY
initial state `s₀`, let `res := runShared prog s₀`. Under the single-cell
`sharedProgram` in `RuleSyntax.Transition`:
1. There EXISTS a terminal admitted `RuleSyntax.Transition` run from
   `initSharedAtoms s₀ prog` (of exact length `sharedStackFuel [prog] s₀`)
   delivering `{ aCell (stLit res.state), aSeqDone (listToVal (res.answers.reverse.map vAns)) (intentsToTerm res.intents.reverse) }`;
2. EVERY terminal reachable `RuleSyntax.Transition` space from `initSharedAtoms s₀ prog`
   carries that EXACT unique bag! -/
theorem shared_space_exact_runShared (prog : EffectProg State Answer Intent) (s₀ : State) :
    let res := runShared prog s₀
    let target : Multiset GAtom := Multiset.ofList
      [aCell (stLit res.state),
       aSeqDone (listToVal (res.answers.reverse.map vAns)) (intentsToTerm res.intents.reverse)]
    (∃ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram)
        (ctrlState (initSharedAtoms (Fn := Fn) s₀ prog)) st' ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram st' st'') ∧
      CarriesBag st' target) ∧
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram)
        (ctrlState (initSharedAtoms (Fn := Fn) s₀ prog)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual Sig) Nat (declarations Sig) sharedProgram st' st'') →
      CarriesBag st' target) := by
  intro res target
  let f0 : Completion.Frame State Answer Intent := ⟨[prog], [], s₀, []⟩
  have hOwed0 : f0.owed = res := by
    simp [f0, res, Completion.Frame.owed, Completion.consumeList]
  have hInitEq : (Multiset.ofList (initSharedAtoms (Fn := Fn) s₀ prog) : Multiset GAtom) = sharedFrameBag f0 := rfl
  have hReach := sharedFrame_reaches_done (Fn := Fn) (sharedStackFuel [prog] s₀) f0 (le_refl _)
  rw [hOwed0, ← hInitEq] at hReach
  have hTermT : ∀ M', ¬ SharedStep target M' :=
    sharedDone_terminal res.state res.answers.reverse res.intents.reverse
  have hUnique : ∀ (n : Nat) (frame : Completion.Frame State Answer Intent),
      sharedStackFuel frame.pending frame.state ≤ n →
      ∀ M' : Multiset GAtom, Relation.ReflTransGen SharedStep (sharedFrameBag (Fn := Fn) frame) M' →
        (∀ x : Multiset GAtom, ¬ SharedStep M' x) →
        M' = Multiset.ofList [aCell (stLit frame.owed.state),
          aSeqDone (listToVal (frame.owed.answers.reverse.map (fun a => (vAns a : GVal))))
            (intentsToTerm frame.owed.intents.reverse)] := by
    intro n
    induction n with
    | zero =>
        intro frame hle
        cases hp : frame.pending with
        | nil => simp [sharedStackFuel, hp] at hle
        | cons p ps =>
            have hpos : ∀ (q : EffectProg State Answer Intent) (s : State), 0 < (sharedProgFuel q s).1 := by
              intro q; induction q with
              | pure _ => intro _; simp [sharedProgFuel]
              | choose _ _ _ _ => intro _; simp [sharedProgFuel]
              | read _ _ => intro _; simp [sharedProgFuel]
              | write _ _ _ => intro _; simp [sharedProgFuel]
              | intent _ _ _ => intro _; simp [sharedProgFuel]
            have := hpos p frame.state
            simp only [sharedStackFuel, hp] at hle; omega
    | succ n ih =>
        intro frame hle M' hRun hTermM'
        cases hStepOpt : frame.step with
        | none =>
            have hNil : frame.pending = [] := by
              rcases frame with ⟨pending, _, _, _⟩
              cases pending with
              | nil => rfl
              | cons hd tl => cases hd <;> simp [Completion.Frame.step] at hStepOpt
            have hDone1 : SharedStep (sharedFrameBag (Fn := Fn) frame)
                (Multiset.ofList [aCell (stLit frame.state),
                  aSeqDone (listToVal (frame.savedRev.map (fun a => (vAns a : GVal))))
                    (intentsToTerm frame.intents.reverse)] : Multiset GAtom) := by
              rw [sharedFrame_step_iff, hStepOpt]
            have hOwedNil : frame.owed = ⟨frame.savedRev.reverse, frame.state, frame.intents⟩ := by
              rcases frame with ⟨pending, savedRev, st, ints⟩
              simp only at hNil; subst hNil
              exact (Completion.Frame.publish_eq_owed ⟨[], savedRev, st, ints⟩ _ rfl).symm
            cases hHead : hRun.cases_head with
            | inl hEq => subst hEq; exact absurd hDone1 (hTermM' _)
            | inr hEx =>
                obtain ⟨mid, hFirst, hTail⟩ := hEx
                have hMidEq : mid = Multiset.ofList [aCell (stLit frame.state),
                    aSeqDone (listToVal (frame.savedRev.map vAns)) (intentsToTerm frame.intents.reverse)] := by
                  have := (sharedFrame_step_iff frame mid).mp hFirst
                  rwa [hStepOpt] at this
                subst hMidEq
                cases hTail2 : hTail.cases_head with
                | inl hEq2 =>
                    subst hEq2; simp only [hOwedNil, List.reverse_reverse]
                | inr hEx2 =>
                    obtain ⟨z, hz, _⟩ := hEx2
                    exact absurd hz (sharedDone_terminal frame.state frame.savedRev frame.intents.reverse z)
        | some nextF =>
            have hStep1 : SharedStep (sharedFrameBag (Fn := Fn) frame) (sharedFrameBag (Fn := Fn) nextF) := by
              rw [sharedFrame_step_iff, hStepOpt]
            have hOwedEq := Completion.Frame.step_preserves_owed frame nextF hStepOpt
            have hFuelLt : sharedStackFuel nextF.pending nextF.state < sharedStackFuel frame.pending frame.state := by
              rcases frame with ⟨pending, savedRev, st, ints⟩
              cases pending with
              | nil => simp [Completion.Frame.step] at hStepOpt
              | cons hd tl =>
                  cases hd <;> simp only [Completion.Frame.step, Option.some.injEq] at hStepOpt <;>
                    subst nextF <;> simp only [sharedStackFuel, sharedProgFuel] <;> omega
            cases hHead : hRun.cases_head with
            | inl hEq => subst hEq; exact absurd hStep1 (hTermM' _)
            | inr hEx =>
                obtain ⟨mid, hFirst, hTail⟩ := hEx
                have hMidEq : mid = sharedFrameBag nextF := by
                  have := (sharedFrame_step_iff frame mid).mp hFirst
                  rwa [hStepOpt] at this
                subst hMidEq
                rw [← hOwedEq]
                exact ih nextF (by omega) M' hTail hTermM'
  constructor
  · obtain ⟨st', hRS, hCarry⟩ := sharedRun_to_ruleSyntax (carriesBag_ctrlState (initSharedAtoms (Fn := Fn) s₀ prog))
      (stepN_to_reflTransGen hReach)
    exact ⟨st', hRS, (ruleSyntax_terminal_iff_shared hCarry).mpr hTermT, hCarry⟩
  · intro st' hRun hTermRS
    obtain ⟨M', hShared, hCarry⟩ := ruleSyntax_to_sharedRun (carriesBag_ctrlState (initSharedAtoms (Fn := Fn) s₀ prog)) hRun
    have hTermCtrl : ∀ x, ¬ SharedStep M' x := (ruleSyntax_terminal_iff_shared hCarry).mp hTermRS
    have hEq := hUnique (sharedStackFuel [prog] s₀) f0 (le_refl _) M' (hInitEq ▸ hShared) hTermCtrl
    rw [hOwed0] at hEq
    rw [hEq] at hCarry
    exact hCarry

/-- **Main Theorem 4B (Space-Level Separation: `runWorlds` vs `runShared` on `Canary.twoIncrements`)**:
Executing `Canary.twoIncrements` from state `0`:
1. Under the isolated-world CPS handler (`controlProgram .fullEffects`, `eAll`),
   EVERY terminal `RuleSyntax.Transition` run delivers answers `[0, 0]` (and private
   states `[1, 1]`), matching `runWorlds Canary.twoIncrements 0`;
2. Under the single-cell shared-state handler (`sharedProgram`, `aCell (stLit 0)`),
   EVERY terminal `RuleSyntax.Transition` run delivers answers `[0, 1]` and final
   shared cell `(cell 2)`, matching `runShared Canary.twoIncrements 0`;
3. The two multiset outcomes are PROVABLY DISTINCT even modulo permutation
   (`¬ List.Perm [0, 0] [0, 1]`)! -/
theorem twoIncrements_worlds_vs_shared_separation :
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
          (declarations (controlSig Nat Nat Unit Unit)) (controlProgram .fullEffects))
        (ctrlState (initAllAtoms (Fn := Unit) 0 Canary.twoIncrements)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
        (declarations (controlSig Nat Nat Unit Unit)) (controlProgram .fullEffects) st' st'') →
      ∃ acc : List (WorldResult Nat Nat Unit),
        acc.map WorldResult.answer = [0, 0] ∧
        acc.map WorldResult.state = [1, 1] ∧
        CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero),
          aDone (worldOf (Fn := Unit) 0 [] []) (listToVal (acc.map worldResultToVal))])) ∧
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
          (declarations (controlSig Nat Nat Unit Unit)) sharedProgram)
        (ctrlState (initSharedAtoms (Fn := Unit) 0 Canary.twoIncrements)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
        (declarations (controlSig Nat Nat Unit Unit)) sharedProgram st' st'') →
      CarriesBag st' (Multiset.ofList
        [aCell (stLit 2),
         aSeqDone (listToVal ([1, 0].map (vAns (State := Nat) (Answer := Nat) (Intent := Unit) (Fn := Unit)))) iNil])) ∧
    (¬ ([0, 0] : List Nat).Perm [0, 1]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st' hRun hTerm
    obtain ⟨acc, hPerm, hCarry⟩ := (all_soundness_and_termination (Fn := Unit) (cfg := .fullEffects) rfl
      Canary.twoIncrements 0).2 st' hRun hTerm
    have hAnsPerm : (acc.map WorldResult.answer).Perm [0, 0] := by
      simpa [Canary.isolated_increments] using hPerm.map WorldResult.answer
    have hStPerm : (acc.map WorldResult.state).Perm [1, 1] := by
      simpa [Canary.isolated_increments] using hPerm.map WorldResult.state
    have hAnsEq : acc.map WorldResult.answer = [0, 0] := by
      have hLen := hAnsPerm.length_eq
      cases h1 : acc.map WorldResult.answer with
      | nil => simp [h1] at hLen
      | cons a l1 =>
          cases l1 with
          | nil => simp [h1] at hLen
          | cons b l2 =>
              cases l2 with
              | cons _ _ => simp [h1] at hLen
              | nil =>
                  rw [h1] at hAnsPerm
                  have ha : a ∈ ([0, 0] : List Nat) := hAnsPerm.subset (by simp)
                  have hb : b ∈ ([0, 0] : List Nat) := hAnsPerm.subset (by simp)
                  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hb
                  subst ha; subst hb; rfl
    have hStEq : acc.map WorldResult.state = [1, 1] := by
      have hLen := hStPerm.length_eq
      cases h1 : acc.map WorldResult.state with
      | nil => simp [h1] at hLen
      | cons a l1 =>
          cases l1 with
          | nil => simp [h1] at hLen
          | cons b l2 =>
              cases l2 with
              | cons _ _ => simp [h1] at hLen
              | nil =>
                  rw [h1] at hStPerm
                  have ha : a ∈ ([1, 1] : List Nat) := hStPerm.subset (by simp)
                  have hb : b ∈ ([1, 1] : List Nat) := hStPerm.subset (by simp)
                  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hb
                  subst ha; subst hb; rfl
    exact ⟨acc, hAnsEq, hStEq, hCarry⟩
  · intro st' hRun hTerm
    have h := (shared_space_exact_runShared (Fn := Unit)
      Canary.twoIncrements 0).2 st' hRun hTerm
    simpa [Canary.shared_increments, intentsToTerm] using h
  · intro hPerm
    have hMem : (1 : Nat) ∈ ([0, 0] : List Nat) := hPerm.symm.subset (by simp)
    simp at hMem

/-! ## Part VIII: Concrete Positive and Negative Controls (Verified in `RuleSyntax.Transition`)

Every control below executes through genuine admitted `RuleSyntax.Transition`
steps of `controlProgram` / `sharedProgram` (not an auxiliary toy system) and is
checked by the Lean kernel. -/

/-- Helper: terminal test for a bag containing only `aOpen`, `aDone`, `aShut`, `aDef`
atoms (no `aEv`, `aGot`, `aThen`, `aFirst`). -/
private theorem ctrl_terminal_of_inert {cfg : RuleConfig} {M : Multiset GAtom}
    (hInert : ∀ a ∈ M,
      (∀ s p w e k, a ≠ aEv s p w e k) ∧ (∀ s w v, a ≠ aGot s w v) ∧
      (∀ s t p w k, a ≠ aThen s t p w k) ∧ (∀ s t p k, a ≠ aFirst s t p k)) :
    ∀ M', ¬ CtrlStep cfg M M' := by
  intro M' hS
  cases hS with
  | value hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | letStep hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | call hLe => exact absurd rfl ((hInert _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
  | both hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | empty hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | all hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | keep hLe => exact absurd rfl ((hInert _ (mem_le_add_left_head hLe)).2.1 _ _ _)
  | close hLe => exact absurd rfl ((hInert _ (mem_le_third hLe)).2.2.1 _ _ _ _ _)
  | one hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | win hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).2.1 _ _ _)
  | nothing hLe => exact absurd rfl ((hInert _ (mem_le_second hLe)).2.2.2 _ _ _ _)
  | drop hLe => exact absurd rfl ((hInert _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
  | late hLe => exact absurd rfl ((hInert _ (mem_le_add_left_head hLe)).2.1 _ _ _)
  | shutThen _ hLe => exact absurd rfl ((hInert _ (mem_le_add_left_head hLe)).2.2.1 _ _ _ _ _)
  | shutFirst _ hLe => exact absurd rfl ((hInert _ (mem_le_add_left_head hLe)).2.2.2 _ _ _ _)
  | write _ hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | intent _ hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | emit _ hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)
  | readProg _ hLe => exact absurd rfl ((hInert _ (mem_le_head hLe)).1 _ _ _ _ _)

/-- Helper: `inst4 (letBody (eVal (.var .zero)) k) s p w v = aEv s p w (eVal v) (mkQuote k)`. -/
private theorem inst4_letBody_valId (k : CBody) (s p : GPath) (w : GWorld) (v : GVal) :
    inst4 (letBody (eVal (.var .zero)) k) s p w v = aEv s p w (eVal v) (mkQuote k) := by
  simp [inst4_letBody, inst1, eVal, OSLF.Binding.bind, OSLF.Binding.bindArgs, liftSub]; rfl

/-- Helper: `inst4 (letBody (eBoth (eVal (.var .zero)) eEmpty) k) s p w v`. -/
private theorem inst4_letBody_bothEmpty (k : CBody) (s p : GPath) (w : GWorld) (v : GVal) :
    inst4 (letBody (eBoth (eVal (.var .zero)) eEmpty) k) s p w v =
      aEv s p w (eBoth (eVal v) eEmpty) (mkQuote k) := by
  simp [inst4_letBody, inst1, eBoth, eVal, eEmpty, OSLF.Binding.bind, OSLF.Binding.bindArgs, liftSub]; rfl

/-- **Positive Control 1A (`all` + `let` + `both` + `empty` matching `runWorlds` up to `List.Perm`)**:
Evaluating `all (let (both (val 1) (both empty (val 2))) (x. val x))` under
`controlProgram .propagated15`:
- Reaches a terminal `RuleSyntax.Transition` state carrying `aDone w0 [vAns 2, vAns 1]`,
  cleanly dropping the `empty` branch and matching `(runWorlds (.choose (.pure 1) (.pure 2)) 0).map WorldResult.answer = [1, 2]`
  up to `List.Perm` (`[2, 1].Perm [1, 2]`);
- Preserves `PathDisjointInv` throughout the entire execution! -/
theorem posControl_all_both_empty_let :
    let w0 : GroundWorld Nat Nat Nat Nat := worldOf 0 [] []
    let v1 : GroundVal Nat Nat Nat Nat := vAns 1
    let v2 : GroundVal Nat Nat Nat Nat := vAns 2
    let eProg : GroundExpr Nat Nat Nat Nat :=
      eAll (eLet (eBoth (eVal v1) (eBoth eEmpty (eVal v2))) (mkLam (eVal (.var .zero))))
    let initAtoms : List (GroundAtom Nat Nat Nat Nat) :=
      [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w0 eProg (mkQuote doneBody)]
    ∃ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState initAtoms) st' ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st' st'') ∧
      CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero), aDone w0 (vCons v2 (vCons v1 vNil))]) ∧
      (∃ U', ({pRoot} : Set (GroundPath Nat Nat Nat Nat)) ⊆ U' ∧
        PathDisjointInv U' (Multiset.ofList [aOpen pRoot (nSucc nZero), aDone w0 (vCons v2 (vCons v1 vNil))])) ∧
      ([2, 1] : List Nat).Perm ((runWorlds (State := Nat) (Answer := Nat) (Intent := Nat)
        (.choose (.pure 1) (.pure 2)) 0).map WorldResult.answer) := by
  intro w0 v1 v2 eProg initAtoms
  let p1 : GroundPath Nat Nat Nat Nat := pN pRoot
  let s1 : GroundPath Nat Nat Nat Nat := pC p1
  let q0 : GroundPath Nat Nat Nat Nat := pL p1
  let q1 : GroundPath Nat Nat Nat Nat := pN q0
  let wL : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trL trNil)
  let wR : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trR trNil)
  let wRL : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trL (trR trNil))
  let wRR : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trR (trR trNil))
  let kLet : ContBody Nat Nat Nat Nat := letBody (eVal (.var .zero)) gotBody
  let oR : GroundAtom Nat Nat Nat Nat := aOpen pRoot (nSucc nZero)
  let o1_0 : GroundAtom Nat Nat Nat Nat := aOpen s1 nZero
  let o1_1 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc nZero)
  let o1_2 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc (nSucc nZero))
  let o1_3 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc (nSucc (nSucc nZero)))
  let ac0 : GroundAtom Nat Nat Nat Nat := aAcc s1 vNil
  let ac1 : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v1 vNil)
  let ac2 : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v2 (vCons v1 vNil))
  let th1 : GroundAtom Nat Nat Nat Nat := aThen s1 pRoot p1 w0 (mkQuote doneBody)
  let ev0 : GroundAtom Nat Nat Nat Nat := aEv pRoot p1 w0 eProg (mkQuote doneBody)
  let ev1 : GroundAtom Nat Nat Nat Nat := aEv s1 q0 w0 (eLet (eBoth (eVal v1) (eBoth eEmpty (eVal v2))) (mkLam (eVal (.var .zero)))) (mkQuote gotBody)
  let ev2 : GroundAtom Nat Nat Nat Nat := aEv s1 q1 w0 (eBoth (eVal v1) (eBoth eEmpty (eVal v2))) (mkQuote kLet)
  let evL : GroundAtom Nat Nat Nat Nat := aEv s1 (pL q1) wL (eVal v1) (mkQuote kLet)
  let evR : GroundAtom Nat Nat Nat Nat := aEv s1 (pR q1) wR (eBoth eEmpty (eVal v2)) (mkQuote kLet)
  let evRL : GroundAtom Nat Nat Nat Nat := aEv s1 (pL (pR q1)) wRL eEmpty (mkQuote kLet)
  let evRR : GroundAtom Nat Nat Nat Nat := aEv s1 (pR (pR q1)) wRR (eVal v2) (mkQuote kLet)
  let evL' : GroundAtom Nat Nat Nat Nat := aEv s1 (pN (pL q1)) wL (eVal v1) (mkQuote gotBody)
  let evRR' : GroundAtom Nat Nat Nat Nat := aEv s1 (pN (pR (pR q1))) wRR (eVal v2) (mkQuote gotBody)
  let g1 : GroundAtom Nat Nat Nat Nat := aGot s1 wL v1
  let g2 : GroundAtom Nat Nat Nat Nat := aGot s1 wRR v2
  have hInit : (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) =
      Multiset.ofList [oR] + Multiset.ofList [ev0] := by
    change Multiset.ofList [oR, ev0] = _; rw [Multiset.coe_add]; rfl
  -- 1. `all`
  have s_1 : CtrlStep .propagated15 (Multiset.ofList [oR] + Multiset.ofList [ev0])
      (Multiset.ofList [oR, o1_1, ac0, th1] + Multiset.ofList [ev1]) := by
    have h := CtrlStep.all (cfg := .propagated15) (M := Multiset.ofList [oR] + Multiset.ofList [ev0]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR] + Multiset.ofList [ev0] - Multiset.ofList [ev0] +
      Multiset.ofList [o1_1, ac0, th1, ev1]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]; rfl
  -- 2. `let`
  have s_2 : CtrlStep .propagated15 (Multiset.ofList [oR, o1_1, ac0, th1] + Multiset.ofList [ev1])
      (Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev2, o1_1]) := by
    have h := CtrlStep.letStep (cfg := .propagated15) (M := Multiset.ofList [oR, o1_1, ac0, th1] + Multiset.ofList [ev1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1_1, ac0, th1] + Multiset.ofList [ev1] - Multiset.ofList [ev1] +
      Multiset.ofList [ev2]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton o1_1 [ac0, th1, ev2]))
  -- 3. outer `both`
  have s_3 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev2, o1_1])
      (Multiset.ofList [oR, ac0, th1, evL] + Multiset.ofList [evR, o1_2]) := by
    have h := CtrlStep.both (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev2, o1_1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev2, o1_1] - Multiset.ofList [ev2, o1_1] +
      Multiset.ofList [o1_2, evL, evR]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.perm_append_singleton o1_2 [evL, evR]))))
  -- 4. inner `both`
  have s_4 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, evL] + Multiset.ofList [evR, o1_2])
      (Multiset.ofList [oR, ac0, th1, evL, evRR] + Multiset.ofList [evRL, o1_3]) := by
    have h := CtrlStep.both (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, evL] + Multiset.ofList [evR, o1_2]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, evL] + Multiset.ofList [evR, o1_2] - Multiset.ofList [evR, o1_2] +
      Multiset.ofList [o1_3, evRL, evRR]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1 (List.Perm.cons evL
      ((List.Perm.swap evRL evRR [o1_3]).trans (List.perm_append_singleton o1_3 [evRL, evRR]))))))
  -- 5. `empty`
  have s_5 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, evL, evRR] + Multiset.ofList [evRL, o1_3])
      (Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL]) := by
    have h := CtrlStep.empty (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, evL, evRR] + Multiset.ofList [evRL, o1_3]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, evL, evRR] + Multiset.ofList [evRL, o1_3] - Multiset.ofList [evRL, o1_3] +
      Multiset.ofList [o1_2]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.perm_append_singleton evL [evRR, o1_2]))))
  -- 6. `value` on `evL` (fires `letBody`)
  have s_6 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL])
      (Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL']) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL] - Multiset.ofList [evL] +
      Multiset.ofList [inst4 kLet s1 (pN (pL q1)) wL v1]) at h
    rw [add_tsub_cancel_right, inst4_letBody_valId] at h; exact h
  -- 7. `value` on `evL'` (fires `gotBody`)
  have s_7 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL'])
      (Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR]) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL']) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, evRR, o1_2] + Multiset.ofList [evL'] - Multiset.ofList [evL'] +
      Multiset.ofList [g1]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.perm_append_singleton evRR [o1_2, g1]))))
  -- 8. `value` on `evRR` (fires `letBody`)
  have s_8 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR])
      (Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR']) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR] - Multiset.ofList [evRR] +
      Multiset.ofList [inst4 kLet s1 (pN (pR (pR q1))) wRR v2]) at h
    rw [add_tsub_cancel_right, inst4_letBody_valId] at h; exact h
  -- 9. `value` on `evRR'` (fires `gotBody`)
  have s_9 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR'])
      (Multiset.ofList [oR, g2] + (Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [th1])) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR']) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, g1] + Multiset.ofList [evRR'] - Multiset.ofList [evRR'] +
      Multiset.ofList [g2]) at h
    rw [add_tsub_cancel_right] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    refine List.Perm.cons oR ?_
    have h1 : ([g2, g1, o1_2] ++ [ac0, th1]).Perm ([ac0, th1] ++ [g2, g1, o1_2]) := List.perm_append_comm
    have h2 : [g2, g1, o1_2].Perm [o1_2, g1, g2] :=
      (List.perm_append_singleton o1_2 [g2, g1]).trans (List.Perm.cons o1_2 (List.Perm.swap g1 g2 []))
    exact h1.trans (List.Perm.cons ac0 (List.Perm.cons th1 h2))
  -- 10. `keep` on `g1`
  have s_10 : CtrlStep .propagated15 (Multiset.ofList [oR, g2] + (Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [th1]))
      (Multiset.ofList [oR] + (Multiset.ofList [g2, o1_1, ac1] + Multiset.ofList [th1])) := by
    have h := CtrlStep.keep (cfg := .propagated15)
      (M := Multiset.ofList [oR, g2] + (Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [th1])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR, g2] + (Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [th1]) - Multiset.ofList [g1, o1_2, ac0] =
        Multiset.ofList [oR, g2, th1] := by
      apply multiset_sub_eq_of_eq_add
      have h1 : Multiset.ofList [oR, g2] + (Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [th1]) =
          Multiset.ofList [oR, g2, th1] + Multiset.ofList [g1, o1_2, ac0] := by
        rw [add_comm (Multiset.ofList [g1, o1_2, ac0]), ← add_assoc, Multiset.coe_add]; rfl
      exact h1
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, g2] + (Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [th1]) -
      Multiset.ofList [g1, o1_2, ac0] + Multiset.ofList [o1_1, ac1]) at h
    rw [hSub] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons g2 (List.perm_append_singleton th1 [o1_1, ac1])))
  -- 11. `keep` on `g2`
  have s_11 : CtrlStep .propagated15 (Multiset.ofList [oR] + (Multiset.ofList [g2, o1_1, ac1] + Multiset.ofList [th1]))
      (Multiset.ofList [oR] + Multiset.ofList [o1_0, ac2, th1]) := by
    have h := CtrlStep.keep (cfg := .propagated15)
      (M := Multiset.ofList [oR] + (Multiset.ofList [g2, o1_1, ac1] + Multiset.ofList [th1])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR] + (Multiset.ofList [g2, o1_1, ac1] + Multiset.ofList [th1]) - Multiset.ofList [g2, o1_1, ac1] =
        Multiset.ofList [oR, th1] := by
      apply multiset_sub_eq_of_eq_add
      rw [add_comm (Multiset.ofList [g2, o1_1, ac1]), ← add_assoc, Multiset.coe_add]; rfl
    change CtrlStep .propagated15 _ (Multiset.ofList [oR] + (Multiset.ofList [g2, o1_1, ac1] + Multiset.ofList [th1]) -
      Multiset.ofList [g2, o1_1, ac1] + Multiset.ofList [o1_0, ac2]) at h
    rw [hSub] at h
    convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton th1 [o1_0, ac2]))
  -- 12. `close`
  have s_12 : CtrlStep .propagated15 (Multiset.ofList [oR] + Multiset.ofList [o1_0, ac2, th1])
      (Multiset.ofList [oR, aDone w0 (vCons v2 (vCons v1 vNil))]) := by
    have h := CtrlStep.close (cfg := .propagated15) (M := Multiset.ofList [oR] + Multiset.ofList [o1_0, ac2, th1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR] + Multiset.ofList [o1_0, ac2, th1] - Multiset.ofList [o1_0, ac2, th1] +
      Multiset.ofList [inst4 doneBody pRoot (pN p1) w0 (vCons v2 (vCons v1 vNil))]) at h
    rw [add_tsub_cancel_right, inst4_doneBody, Multiset.coe_add] at h; exact h
  have hCtrlRun : Relation.ReflTransGen (CtrlStep .propagated15) (Multiset.ofList initAtoms)
      (Multiset.ofList [oR, aDone w0 (vCons v2 (vCons v1 vNil))]) :=
    hInit ▸ Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single s_1) s_2) s_3) s_4) s_5) s_6) s_7) s_8) s_9) s_10) s_11) s_12
  obtain ⟨st', hRS, hCarry⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState initAtoms) hCtrlRun
  have hTerm : ∀ M', ¬ CtrlStep .propagated15 (Multiset.ofList [oR, aDone w0 (vCons v2 (vCons v1 vNil))]) M' := by
    apply ctrl_terminal_of_inert
    intro a ha
    simp only [oR, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
             (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
  have hPD : ∃ U', ({pRoot} : Set (GroundPath Nat Nat Nat Nat)) ⊆ U' ∧
      PathDisjointInv U' (Multiset.ofList [oR, aDone w0 (vCons v2 (vCons v1 vNil))]) :=
    pathDisjointInv_run (cfg := .propagated15) rfl (pathDisjointInv_init w0 eProg) hCtrlRun
  exact ⟨st', hRS, (ruleSyntax_terminal_iff_ctrl hCarry).mpr hTerm, hCarry, hPD,
    by simpa [runWorlds, runWorldsAt] using List.Perm.swap 1 2 []⟩

/-- **Positive Control 2A (Nested `all` inside `one` with `PathDisjointInv`)**:
`one (all (both (val 1) (val 2)))` reaches a terminal `RuleSyntax.Transition` state
delivering `[vAns 2, vAns 1]` (a permutation of `[1, 2]`), preserving
`PathDisjointInv` at every step! -/
theorem posControl_nested_all_in_one :
    let w0 : GroundWorld Nat Nat Nat Nat := worldOf 0 [] []
    let v1 : GroundVal Nat Nat Nat Nat := vAns 1
    let v2 : GroundVal Nat Nat Nat Nat := vAns 2
    let eProg : GroundExpr Nat Nat Nat Nat := eOne (eAll (eBoth (eVal v1) (eVal v2)))
    let initAtoms : List (GroundAtom Nat Nat Nat Nat) :=
      [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w0 eProg (mkQuote doneBody)]
    let s1 : GroundPath Nat Nat Nat Nat := pC (pN pRoot)
    ∃ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState initAtoms) st' ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st' st'') ∧
      CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen s1 (nSucc nZero),
        aShut s1, aDone w0 (vCons v2 (vCons v1 vNil))]) ∧
      (∃ U', ({pRoot} : Set (GroundPath Nat Nat Nat Nat)) ⊆ U' ∧
        PathDisjointInv U' (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen s1 (nSucc nZero),
          aShut s1, aDone w0 (vCons v2 (vCons v1 vNil))])) := by
  intro w0 v1 v2 eProg initAtoms s1
  let p1 : GroundPath Nat Nat Nat Nat := pN pRoot
  let q1 : GroundPath Nat Nat Nat Nat := pL p1
  let s2 : GroundPath Nat Nat Nat Nat := pC q1
  let q2 : GroundPath Nat Nat Nat Nat := pL q1
  let wL : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trL trNil)
  let wR : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trR trNil)
  let oR : GroundAtom Nat Nat Nat Nat := aOpen pRoot (nSucc nZero)
  let o1 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc nZero)
  let f1 : GroundAtom Nat Nat Nat Nat := aFirst s1 pRoot p1 (mkQuote doneBody)
  let sh1 : GroundAtom Nat Nat Nat Nat := aShut s1
  let o2_0 : GroundAtom Nat Nat Nat Nat := aOpen s2 nZero
  let o2_1 : GroundAtom Nat Nat Nat Nat := aOpen s2 (nSucc nZero)
  let o2_2 : GroundAtom Nat Nat Nat Nat := aOpen s2 (nSucc (nSucc nZero))
  let ac0 : GroundAtom Nat Nat Nat Nat := aAcc s2 vNil
  let ac1 : GroundAtom Nat Nat Nat Nat := aAcc s2 (vCons v1 vNil)
  let ac2 : GroundAtom Nat Nat Nat Nat := aAcc s2 (vCons v2 (vCons v1 vNil))
  let th2 : GroundAtom Nat Nat Nat Nat := aThen s2 s1 q1 w0 (mkQuote gotBody)
  let ev0 : GroundAtom Nat Nat Nat Nat := aEv pRoot p1 w0 eProg (mkQuote doneBody)
  let ev1 : GroundAtom Nat Nat Nat Nat := aEv s1 q1 w0 (eAll (eBoth (eVal v1) (eVal v2))) (mkQuote gotBody)
  let ev2 : GroundAtom Nat Nat Nat Nat := aEv s2 q2 w0 (eBoth (eVal v1) (eVal v2)) (mkQuote gotBody)
  let evL : GroundAtom Nat Nat Nat Nat := aEv s2 (pL q2) wL (eVal v1) (mkQuote gotBody)
  let evR : GroundAtom Nat Nat Nat Nat := aEv s2 (pR q2) wR (eVal v2) (mkQuote gotBody)
  let g2L : GroundAtom Nat Nat Nat Nat := aGot s2 wL v1
  let g2R : GroundAtom Nat Nat Nat Nat := aGot s2 wR v2
  let g1 : GroundAtom Nat Nat Nat Nat := aGot s1 w0 (vCons v2 (vCons v1 vNil))
  let dn : GroundAtom Nat Nat Nat Nat := aDone w0 (vCons v2 (vCons v1 vNil))
  have hInit : (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) =
      Multiset.ofList [oR] + Multiset.ofList [ev0] := by
    change Multiset.ofList [oR, ev0] = _; rw [Multiset.coe_add]; rfl
  -- 1. `one`
  have s_1 : CtrlStep .propagated15 (Multiset.ofList [oR] + Multiset.ofList [ev0])
      (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev1]) := by
    have h := CtrlStep.one (cfg := .propagated15) (M := Multiset.ofList [oR] + Multiset.ofList [ev0]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR] + Multiset.ofList [ev0] - Multiset.ofList [ev0] +
      Multiset.ofList [o1, f1, ev1]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]; rfl
  -- 2. `all`
  have s_2 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev1])
      (Multiset.ofList [oR, o1, f1, ac0, th2] + Multiset.ofList [ev2, o2_1]) := by
    have h := CtrlStep.all (cfg := .propagated15) (M := Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1] + Multiset.ofList [ev1] - Multiset.ofList [ev1] +
      Multiset.ofList [o2_1, ac0, th2, ev2]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1
      (List.perm_append_singleton o2_1 [ac0, th2, ev2]))))
  -- 3. `both`
  have s_3 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1, ac0, th2] + Multiset.ofList [ev2, o2_1])
      (Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, evR] + Multiset.ofList [evL]) := by
    have h := CtrlStep.both (cfg := .propagated15) (M := Multiset.ofList [oR, o1, f1, ac0, th2] + Multiset.ofList [ev2, o2_1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1, ac0, th2] + Multiset.ofList [ev2, o2_1] - Multiset.ofList [ev2, o2_1] +
      Multiset.ofList [o2_2, evL, evR]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1
      (List.Perm.cons ac0 (List.Perm.cons th2 (List.Perm.cons o2_2 (List.Perm.swap evL evR [])))))))
  -- 4. `value` on `evL`
  have s_4 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, evR] + Multiset.ofList [evL])
      (Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, g2L] + Multiset.ofList [evR]) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, evR] + Multiset.ofList [evL]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, evR] + Multiset.ofList [evL] - Multiset.ofList [evL] +
      Multiset.ofList [g2L]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1
      (List.Perm.cons ac0 (List.Perm.cons th2 (List.Perm.cons o2_2 (List.Perm.swap evR g2L [])))))))
  -- 5. `value` on `evR`
  have s_5 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, g2L] + Multiset.ofList [evR])
      (Multiset.ofList [oR, o1, f1, g2R] + (Multiset.ofList [g2L, o2_2, ac0] + Multiset.ofList [th2])) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, g2L] + Multiset.ofList [evR]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1, ac0, th2, o2_2, g2L] + Multiset.ofList [evR] - Multiset.ofList [evR] +
      Multiset.ofList [g2R]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    refine List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1 ?_))
    have h1 : ([g2R, g2L, o2_2] ++ [ac0, th2]).Perm ([ac0, th2] ++ [g2R, g2L, o2_2]) := List.perm_append_comm
    have h2 : [g2R, g2L, o2_2].Perm [o2_2, g2L, g2R] :=
      (List.perm_append_singleton o2_2 [g2R, g2L]).trans (List.Perm.cons o2_2 (List.Perm.swap g2L g2R []))
    exact h1.trans (List.Perm.cons ac0 (List.Perm.cons th2 h2))
  -- 6. `keep` on `g2L`
  have s_6 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1, g2R] + (Multiset.ofList [g2L, o2_2, ac0] + Multiset.ofList [th2]))
      (Multiset.ofList [oR, o1, f1] + (Multiset.ofList [g2R, o2_1, ac1] + Multiset.ofList [th2])) := by
    have h := CtrlStep.keep (cfg := .propagated15)
      (M := Multiset.ofList [oR, o1, f1, g2R] + (Multiset.ofList [g2L, o2_2, ac0] + Multiset.ofList [th2])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR, o1, f1, g2R] + (Multiset.ofList [g2L, o2_2, ac0] + Multiset.ofList [th2]) - Multiset.ofList [g2L, o2_2, ac0] =
        Multiset.ofList [oR, o1, f1, g2R, th2] := by
      apply multiset_sub_eq_of_eq_add
      rw [add_comm (Multiset.ofList [g2L, o2_2, ac0]), ← add_assoc, Multiset.coe_add]; rfl
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1, g2R] + (Multiset.ofList [g2L, o2_2, ac0] + Multiset.ofList [th2]) -
      Multiset.ofList [g2L, o2_2, ac0] + Multiset.ofList [o2_1, ac1]) at h
    rw [hSub] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1 (List.Perm.cons g2R
      (List.perm_append_singleton th2 [o2_1, ac1])))))
  -- 7. `keep` on `g2R`
  have s_7 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1] + (Multiset.ofList [g2R, o2_1, ac1] + Multiset.ofList [th2]))
      (Multiset.ofList [oR, o1, f1] + Multiset.ofList [o2_0, ac2, th2]) := by
    have h := CtrlStep.keep (cfg := .propagated15)
      (M := Multiset.ofList [oR, o1, f1] + (Multiset.ofList [g2R, o2_1, ac1] + Multiset.ofList [th2])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR, o1, f1] + (Multiset.ofList [g2R, o2_1, ac1] + Multiset.ofList [th2]) - Multiset.ofList [g2R, o2_1, ac1] =
        Multiset.ofList [oR, o1, f1, th2] := by
      apply multiset_sub_eq_of_eq_add
      rw [add_comm (Multiset.ofList [g2R, o2_1, ac1]), ← add_assoc, Multiset.coe_add]; rfl
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1] + (Multiset.ofList [g2R, o2_1, ac1] + Multiset.ofList [th2]) -
      Multiset.ofList [g2R, o2_1, ac1] + Multiset.ofList [o2_0, ac2]) at h
    rw [hSub] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.cons f1
      (List.perm_append_singleton th2 [o2_0, ac2]))))
  -- 8. `close` inner `all` → delivers `g1` to outer `one`
  have s_8 : CtrlStep .propagated15 (Multiset.ofList [oR, o1, f1] + Multiset.ofList [o2_0, ac2, th2])
      (Multiset.ofList [oR, o1] + Multiset.ofList [g1, f1]) := by
    have h := CtrlStep.close (cfg := .propagated15) (M := Multiset.ofList [oR, o1, f1] + Multiset.ofList [o2_0, ac2, th2]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1, f1] + Multiset.ofList [o2_0, ac2, th2] - Multiset.ofList [o2_0, ac2, th2] +
      Multiset.ofList [g1]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1 (List.Perm.swap f1 g1 [])))
  -- 9. `win` outer `one`
  have s_9 : CtrlStep .propagated15 (Multiset.ofList [oR, o1] + Multiset.ofList [g1, f1])
      (Multiset.ofList [oR, o1, sh1, dn]) := by
    have h := CtrlStep.win (cfg := .propagated15) (M := Multiset.ofList [oR, o1] + Multiset.ofList [g1, f1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o1] + Multiset.ofList [g1, f1] - Multiset.ofList [g1, f1] +
      Multiset.ofList [sh1, inst4 doneBody pRoot (pN p1) w0 (vCons v2 (vCons v1 vNil))]) at h
    rw [add_tsub_cancel_right, inst4_doneBody, Multiset.coe_add] at h; exact h
  have hCtrlRun : Relation.ReflTransGen (CtrlStep .propagated15) (Multiset.ofList initAtoms)
      (Multiset.ofList [oR, o1, sh1, dn]) :=
    hInit ▸ Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single s_1) s_2) s_3) s_4) s_5) s_6) s_7) s_8) s_9
  obtain ⟨st', hRS, hCarry⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState initAtoms) hCtrlRun
  have hTerm : ∀ M', ¬ CtrlStep .propagated15 (Multiset.ofList [oR, o1, sh1, dn]) M' := by
    apply ctrl_terminal_of_inert
    intro a ha
    simp only [oR, o1, sh1, dn, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
             (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
  have hPD : ∃ U', ({pRoot} : Set (GroundPath Nat Nat Nat Nat)) ⊆ U' ∧
      PathDisjointInv U' (Multiset.ofList [oR, o1, sh1, dn]) :=
    pathDisjointInv_run (cfg := .propagated15) rfl (pathDisjointInv_init w0 eProg) hCtrlRun
  exact ⟨st', hRS, (ruleSyntax_terminal_iff_ctrl hCarry).mpr hTerm, hCarry, hPD⟩

/-- **Positive Control 2B (Nested `one` inside `all` with `PathDisjointInv`)**:
`all (both (one (both (val 1) (val 2))) (val 3))` reaches a terminal
`RuleSyntax.Transition` state delivering `[vAns 3, vAns 1]` (with inner `one`
committing `1` and dropping `2` via `aShut`), preserving `PathDisjointInv`! -/
theorem posControl_nested_one_in_all :
    let w0 : GroundWorld Nat Nat Nat Nat := worldOf 0 [] []
    let v1 : GroundVal Nat Nat Nat Nat := vAns 1
    let v2 : GroundVal Nat Nat Nat Nat := vAns 2
    let v3 : GroundVal Nat Nat Nat Nat := vAns 3
    let eProg : GroundExpr Nat Nat Nat Nat := eAll (eBoth (eOne (eBoth (eVal v1) (eVal v2))) (eVal v3))
    let initAtoms : List (GroundAtom Nat Nat Nat Nat) :=
      [aOpen pRoot (nSucc nZero), aEv pRoot (pN pRoot) w0 eProg (mkQuote doneBody)]
    let s2 : GroundPath Nat Nat Nat Nat := pC (pL (pL (pN pRoot)))
    ∃ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState initAtoms) st' ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st' st'') ∧
      CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen s2 (nSucc (nSucc nZero)),
        aShut s2, aDone w0 (vCons v3 (vCons v1 vNil))]) ∧
      (∃ U', ({pRoot} : Set (GroundPath Nat Nat Nat Nat)) ⊆ U' ∧
        PathDisjointInv U' (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen s2 (nSucc (nSucc nZero)),
          aShut s2, aDone w0 (vCons v3 (vCons v1 vNil))])) := by
  intro w0 v1 v2 v3 eProg initAtoms s2
  let p1 : GroundPath Nat Nat Nat Nat := pN pRoot
  let s1 : GroundPath Nat Nat Nat Nat := pC p1
  let q1 : GroundPath Nat Nat Nat Nat := pL p1
  let qL : GroundPath Nat Nat Nat Nat := pL q1
  let qR : GroundPath Nat Nat Nat Nat := pR q1
  let q2 : GroundPath Nat Nat Nat Nat := pL qL
  let wL : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trL trNil)
  let wR : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trR trNil)
  let wLL : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trL (trL trNil))
  let wLR : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trR (trL trNil))
  let oR : GroundAtom Nat Nat Nat Nat := aOpen pRoot (nSucc nZero)
  let o1_0 : GroundAtom Nat Nat Nat Nat := aOpen s1 nZero
  let o1_1 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc nZero)
  let o1_2 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc (nSucc nZero))
  let ac0 : GroundAtom Nat Nat Nat Nat := aAcc s1 vNil
  let ac1 : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v1 vNil)
  let ac2 : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v3 (vCons v1 vNil))
  let th1 : GroundAtom Nat Nat Nat Nat := aThen s1 pRoot p1 w0 (mkQuote doneBody)
  let o2_1 : GroundAtom Nat Nat Nat Nat := aOpen s2 (nSucc nZero)
  let o2_2 : GroundAtom Nat Nat Nat Nat := aOpen s2 (nSucc (nSucc nZero))
  let f2 : GroundAtom Nat Nat Nat Nat := aFirst s2 s1 qL (mkQuote gotBody)
  let sh2 : GroundAtom Nat Nat Nat Nat := aShut s2
  let ev0 : GroundAtom Nat Nat Nat Nat := aEv pRoot p1 w0 eProg (mkQuote doneBody)
  let ev1 : GroundAtom Nat Nat Nat Nat := aEv s1 q1 w0 (eBoth (eOne (eBoth (eVal v1) (eVal v2))) (eVal v3)) (mkQuote gotBody)
  let evL : GroundAtom Nat Nat Nat Nat := aEv s1 qL wL (eOne (eBoth (eVal v1) (eVal v2))) (mkQuote gotBody)
  let evR : GroundAtom Nat Nat Nat Nat := aEv s1 qR wR (eVal v3) (mkQuote gotBody)
  let ev2 : GroundAtom Nat Nat Nat Nat := aEv s2 q2 wL (eBoth (eVal v1) (eVal v2)) (mkQuote gotBody)
  let evLL : GroundAtom Nat Nat Nat Nat := aEv s2 (pL q2) wLL (eVal v1) (mkQuote gotBody)
  let evLR : GroundAtom Nat Nat Nat Nat := aEv s2 (pR q2) wLR (eVal v2) (mkQuote gotBody)
  let g2L : GroundAtom Nat Nat Nat Nat := aGot s2 wLL v1
  let g1L : GroundAtom Nat Nat Nat Nat := aGot s1 wLL v1
  let g1R : GroundAtom Nat Nat Nat Nat := aGot s1 wR v3
  let dn : GroundAtom Nat Nat Nat Nat := aDone w0 (vCons v3 (vCons v1 vNil))
  have hInit : (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) =
      Multiset.ofList [oR] + Multiset.ofList [ev0] := by
    change Multiset.ofList [oR, ev0] = _; rw [Multiset.coe_add]; rfl
  -- 1. `all`
  have s_1 : CtrlStep .propagated15 (Multiset.ofList [oR] + Multiset.ofList [ev0])
      (Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev1, o1_1]) := by
    have h := CtrlStep.all (cfg := .propagated15) (M := Multiset.ofList [oR] + Multiset.ofList [ev0]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR] + Multiset.ofList [ev0] - Multiset.ofList [ev0] +
      Multiset.ofList [o1_1, ac0, th1, ev1]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton o1_1 [ac0, th1, ev1]))
  -- 2. outer `both`
  have s_2 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev1, o1_1])
      (Multiset.ofList [oR, ac0, th1, o1_2, evR] + Multiset.ofList [evL]) := by
    have h := CtrlStep.both (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev1, o1_1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1] + Multiset.ofList [ev1, o1_1] - Multiset.ofList [ev1, o1_1] +
      Multiset.ofList [o1_2, evL, evR]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.Perm.cons o1_2 (List.Perm.swap evL evR [])))))
  -- 3. inner `one`
  have s_3 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, evR] + Multiset.ofList [evL])
      (Multiset.ofList [oR, ac0, th1, o1_2, evR, f2] + Multiset.ofList [ev2, o2_1]) := by
    have h := CtrlStep.one (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, evR] + Multiset.ofList [evL]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, evR] + Multiset.ofList [evL] - Multiset.ofList [evL] +
      Multiset.ofList [o2_1, f2, ev2]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.Perm.cons o1_2 (List.Perm.cons evR (List.perm_append_singleton o2_1 [f2, ev2]))))))
  -- 4. inner `both`
  have s_4 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, evR, f2] + Multiset.ofList [ev2, o2_1])
      (Multiset.ofList [oR, ac0, th1, o1_2, evR, f2, o2_2, evLR] + Multiset.ofList [evLL]) := by
    have h := CtrlStep.both (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, evR, f2] + Multiset.ofList [ev2, o2_1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, evR, f2] + Multiset.ofList [ev2, o2_1] - Multiset.ofList [ev2, o2_1] +
      Multiset.ofList [o2_2, evLL, evLR]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.Perm.cons o1_2 (List.Perm.cons evR (List.Perm.cons f2 (List.Perm.cons o2_2 (List.Perm.swap evLL evLR []))))))))
  -- 5. `value` on `evLL`
  have s_5 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, evR, f2, o2_2, evLR] + Multiset.ofList [evLL])
      (Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, evLR] + Multiset.ofList [g2L, f2]) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, evR, f2, o2_2, evLR] + Multiset.ofList [evLL]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, evR, f2, o2_2, evLR] + Multiset.ofList [evLL] - Multiset.ofList [evLL] +
      Multiset.ofList [g2L]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.Perm.cons o1_2 (List.Perm.cons evR (List.perm_append_singleton f2 [o2_2, evLR, g2L]))))))
  -- 6. `win` inner `one` with `v1` → posts `sh2` + `g1L`
  have s_6 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, evLR] + Multiset.ofList [g2L, f2])
      (Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, g1L] + (Multiset.ofList [evLR] + Multiset.ofList [sh2])) := by
    have h := CtrlStep.win (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, evLR] + Multiset.ofList [g2L, f2]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, evLR] + Multiset.ofList [g2L, f2] - Multiset.ofList [g2L, f2] +
      Multiset.ofList [sh2, g1L]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1
      (List.Perm.cons o1_2 (List.Perm.cons evR (List.Perm.cons o2_2
        ((List.Perm.swap evLR g1L [sh2]).trans (List.Perm.cons evLR (List.Perm.swap sh2 g1L [])))))))))
  -- 7. `drop` losing inner branch `evLR` via `sh2`
  have s_7 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, g1L] + (Multiset.ofList [evLR] + Multiset.ofList [sh2]))
      (Multiset.ofList [oR, ac0, th1, o1_2, o2_2, sh2, g1L] + Multiset.ofList [evR]) := by
    have h := CtrlStep.drop (cfg := .propagated15)
      (M := Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, g1L] + (Multiset.ofList [evLR] + Multiset.ofList [sh2])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, g1L] + (Multiset.ofList [evLR] + Multiset.ofList [sh2]) - Multiset.ofList [evLR] =
        Multiset.ofList [oR, ac0, th1, o1_2, evR, o2_2, g1L, sh2] := by
      apply multiset_sub_eq_of_eq_add
      rw [add_comm (Multiset.ofList [evLR]), ← add_assoc, Multiset.coe_add]; rfl
    rw [hSub] at h; convert h using 1; rw [Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons ac0 (List.Perm.cons th1 (List.Perm.cons o1_2
      ((List.perm_append_singleton evR [o2_2, sh2, g1L]).trans
        (List.Perm.cons evR (List.Perm.cons o2_2 (List.Perm.swap g1L sh2 []))))))))
  -- 8. `value` on `evR`
  have s_8 : CtrlStep .propagated15 (Multiset.ofList [oR, ac0, th1, o1_2, o2_2, sh2, g1L] + Multiset.ofList [evR])
      (Multiset.ofList [oR, o2_2, sh2, g1R] + (Multiset.ofList [g1L, o1_2, ac0] + Multiset.ofList [th1])) := by
    have h := CtrlStep.value (cfg := .propagated15) (M := Multiset.ofList [oR, ac0, th1, o1_2, o2_2, sh2, g1L] + Multiset.ofList [evR]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, ac0, th1, o1_2, o2_2, sh2, g1L] + Multiset.ofList [evR] - Multiset.ofList [evR] +
      Multiset.ofList [g1R]) at h
    rw [add_tsub_cancel_right] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    refine List.Perm.cons oR ?_
    have hA : [o2_2, sh2, g1R, g1L, o1_2, ac0, th1].Perm [ac0, th1, o1_2, o2_2, sh2, g1L, g1R] := by
      have p1 : [o2_2, sh2, g1R, g1L, o1_2, ac0, th1].Perm ([o2_2, sh2, g1R, g1L, o1_2] ++ [ac0, th1]) := List.Perm.refl _
      have p2 : ([o2_2, sh2, g1R, g1L, o1_2] ++ [ac0, th1]).Perm ([ac0, th1] ++ [o2_2, sh2, g1R, g1L, o1_2]) :=
        List.perm_append_comm
      have p3 : [o2_2, sh2, g1R, g1L, o1_2].Perm [o1_2, o2_2, sh2, g1L, g1R] :=
        (List.perm_append_singleton o1_2 [o2_2, sh2, g1R, g1L]).trans
          (List.Perm.cons o1_2 (List.Perm.cons o2_2 (List.Perm.cons sh2 (List.Perm.swap g1L g1R []))))
      exact p1.trans (p2.trans (List.Perm.cons ac0 (List.Perm.cons th1 p3)))
    exact hA
  -- 9. `keep` on `g1L`
  have s_9 : CtrlStep .propagated15 (Multiset.ofList [oR, o2_2, sh2, g1R] + (Multiset.ofList [g1L, o1_2, ac0] + Multiset.ofList [th1]))
      (Multiset.ofList [oR, o2_2, sh2] + (Multiset.ofList [g1R, o1_1, ac1] + Multiset.ofList [th1])) := by
    have h := CtrlStep.keep (cfg := .propagated15)
      (M := Multiset.ofList [oR, o2_2, sh2, g1R] + (Multiset.ofList [g1L, o1_2, ac0] + Multiset.ofList [th1])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR, o2_2, sh2, g1R] + (Multiset.ofList [g1L, o1_2, ac0] + Multiset.ofList [th1]) - Multiset.ofList [g1L, o1_2, ac0] =
        Multiset.ofList [oR, o2_2, sh2, g1R, th1] := by
      apply multiset_sub_eq_of_eq_add
      rw [add_comm (Multiset.ofList [g1L, o1_2, ac0]), ← add_assoc, Multiset.coe_add]; rfl
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o2_2, sh2, g1R] + (Multiset.ofList [g1L, o1_2, ac0] + Multiset.ofList [th1]) -
      Multiset.ofList [g1L, o1_2, ac0] + Multiset.ofList [o1_1, ac1]) at h
    rw [hSub] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o2_2 (List.Perm.cons sh2 (List.Perm.cons g1R
      (List.perm_append_singleton th1 [o1_1, ac1])))))
  -- 10. `keep` on `g1R`
  have s_10 : CtrlStep .propagated15 (Multiset.ofList [oR, o2_2, sh2] + (Multiset.ofList [g1R, o1_1, ac1] + Multiset.ofList [th1]))
      (Multiset.ofList [oR, o2_2, sh2] + Multiset.ofList [o1_0, ac2, th1]) := by
    have h := CtrlStep.keep (cfg := .propagated15)
      (M := Multiset.ofList [oR, o2_2, sh2] + (Multiset.ofList [g1R, o1_1, ac1] + Multiset.ofList [th1])) (Multiset.le_add_left _ _)
    have hSub : Multiset.ofList [oR, o2_2, sh2] + (Multiset.ofList [g1R, o1_1, ac1] + Multiset.ofList [th1]) - Multiset.ofList [g1R, o1_1, ac1] =
        Multiset.ofList [oR, o2_2, sh2, th1] := by
      apply multiset_sub_eq_of_eq_add
      rw [add_comm (Multiset.ofList [g1R, o1_1, ac1]), ← add_assoc, Multiset.coe_add]; rfl
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o2_2, sh2] + (Multiset.ofList [g1R, o1_1, ac1] + Multiset.ofList [th1]) -
      Multiset.ofList [g1R, o1_1, ac1] + Multiset.ofList [o1_0, ac2]) at h
    rw [hSub] at h; convert h using 1; rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o2_2 (List.Perm.cons sh2
      (List.perm_append_singleton th1 [o1_0, ac2]))))
  -- 11. `close` outer `all`
  have s_11 : CtrlStep .propagated15 (Multiset.ofList [oR, o2_2, sh2] + Multiset.ofList [o1_0, ac2, th1])
      (Multiset.ofList [oR, o2_2, sh2, dn]) := by
    have h := CtrlStep.close (cfg := .propagated15) (M := Multiset.ofList [oR, o2_2, sh2] + Multiset.ofList [o1_0, ac2, th1]) (Multiset.le_add_left _ _)
    change CtrlStep .propagated15 _ (Multiset.ofList [oR, o2_2, sh2] + Multiset.ofList [o1_0, ac2, th1] - Multiset.ofList [o1_0, ac2, th1] +
      Multiset.ofList [inst4 doneBody pRoot (pN p1) w0 (vCons v3 (vCons v1 vNil))]) at h
    rw [add_tsub_cancel_right, inst4_doneBody, Multiset.coe_add] at h; exact h
  have hCtrlRun : Relation.ReflTransGen (CtrlStep .propagated15) (Multiset.ofList initAtoms)
      (Multiset.ofList [oR, o2_2, sh2, dn]) :=
    hInit ▸ Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s_1) s_2) s_3) s_4) s_5) s_6) s_7) s_8) s_9) s_10) s_11
  obtain ⟨st', hRS, hCarry⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState initAtoms) hCtrlRun
  have hTerm : ∀ M', ¬ CtrlStep .propagated15 (Multiset.ofList [oR, o2_2, sh2, dn]) M' := by
    apply ctrl_terminal_of_inert
    intro a ha
    simp only [oR, o2_2, sh2, dn, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
             (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
  have hPD : ∃ U', ({pRoot} : Set (GroundPath Nat Nat Nat Nat)) ⊆ U' ∧
      PathDisjointInv U' (Multiset.ofList [oR, o2_2, sh2, dn]) :=
    pathDisjointInv_run (cfg := .propagated15) rfl (pathDisjointInv_init w0 eProg) hCtrlRun
  exact ⟨st', hRS, (ruleSyntax_terminal_iff_ctrl hCarry).mpr hTerm, hCarry, hPD⟩

/-- **Positive Control 2C (`Canary.twoDeferredIntents` under `one`: Zero Loser-Intent Leakage)**:
Under `controlProgram .fullEffects` on `Canary.twoDeferredIntents` from state `0`:
1. Every terminal `RuleSyntax.Transition` run delivers EITHER the left world
   `(answer=10, state=1, intents=[false])` OR the right world
   `(answer=20, state=2, intents=[true])` — NEVER combining intents from both branches;
2. BOTH worlds (indices `0` and `1`) are reachable as terminal `RuleSyntax.Transition` runs! -/
theorem posControl_twoDeferredIntents_no_leakage :
    let wL : WorldResult Nat Nat Bool := ⟨[false], 10, 1, [false]⟩
    let wR : WorldResult Nat Nat Bool := ⟨[true], 20, 2, [true]⟩
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Bool Unit)) Nat
          (declarations (controlSig Nat Nat Bool Unit)) (controlProgram .fullEffects))
        (ctrlState (initOneAtoms (Fn := Unit) 0 Canary.twoDeferredIntents)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Bool Unit)) Nat
        (declarations (controlSig Nat Nat Bool Unit)) (controlProgram .fullEffects) st' st'') →
      ∃ n : Nat,
        CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm n),
          aShut topChildScope, aDone (worldOf (Fn := Unit) 1 [false] [false]) (worldResultToVal wL)]) ∨
        CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm n),
          aShut topChildScope, aDone (worldOf (Fn := Unit) 2 [true] [true]) (worldResultToVal wR)])) ∧
    (∃ st0 st1,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Bool Unit)) Nat
          (declarations (controlSig Nat Nat Bool Unit)) (controlProgram .fullEffects))
        (ctrlState (initOneAtoms (Fn := Unit) 0 Canary.twoDeferredIntents)) st0 ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Bool Unit)) Nat
        (declarations (controlSig Nat Nat Bool Unit)) (controlProgram .fullEffects) st0 st'') ∧
      CarriesBag st0 (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm 2),
        aShut topChildScope, aDone (worldOf (Fn := Unit) 1 [false] [false]) (worldResultToVal wL)]) ∧
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Bool Unit)) Nat
          (declarations (controlSig Nat Nat Bool Unit)) (controlProgram .fullEffects))
        (ctrlState (initOneAtoms (Fn := Unit) 0 Canary.twoDeferredIntents)) st1 ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Bool Unit)) Nat
        (declarations (controlSig Nat Nat Bool Unit)) (controlProgram .fullEffects) st1 st'') ∧
      CarriesBag st1 (Multiset.ofList [aOpen pRoot (nSucc nZero), aOpen topChildScope (natToTerm 2),
        aShut topChildScope, aDone (worldOf (Fn := Unit) 2 [true] [true]) (worldResultToVal wR)])) := by
  intro wL wR
  constructor
  · intro st' hRun hTerm
    obtain ⟨n, r, i, hi, hSel, hCarry⟩ := (one_soundness_and_termination (Fn := Unit) (cfg := .fullEffects) rfl
      Canary.twoDeferredIntents 0).2 st' hRun hTerm
    rw [Canary.both_intents_are_retained] at hi hSel
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · simp only [selectCommit_zero, Option.some.injEq] at hSel
      have hrEq : r = wL := by cases r; cases hSel; rfl
      subst hrEq; exact ⟨n, Or.inl hCarry⟩
    · simp only [selectCommit_succ, selectCommit_zero, Option.some.injEq] at hSel
      have hrEq : r = wR := by cases r; cases hSel; rfl
      subst hrEq; exact ⟨n, Or.inr hCarry⟩
  · obtain ⟨st0, r0, hSel0, hRS0, hTerm0, hCarry0⟩ := one_completeness_selectCommit (Fn := Unit) (cfg := .fullEffects) rfl
      Canary.twoDeferredIntents 0 0 (by simp [Canary.both_intents_are_retained])
    obtain ⟨st1, r1, hSel1, hRS1, hTerm1, hCarry1⟩ := one_completeness_selectCommit (Fn := Unit) (cfg := .fullEffects) rfl
      Canary.twoDeferredIntents 0 1 (by simp [Canary.both_intents_are_retained])
    rw [Canary.both_intents_are_retained] at hSel0 hSel1 hCarry0 hCarry1
    have hr0 : r0 = wL := by simp only [selectCommit_zero, Option.some.injEq] at hSel0; cases r0; cases hSel0; rfl
    have hr1 : r1 = wR := by simp only [selectCommit_succ, selectCommit_zero, Option.some.injEq] at hSel1; cases r1; cases hSel1; rfl
    subst hr0; subst hr1
    exact ⟨st0, st1, hRS0, hTerm0, hCarry0, hRS1, hTerm1, hCarry1⟩

/-- **Negative Control 1 (Order Sensitivity / Necessity of `List.Perm` Quotient)**:
From the EXACT SAME initial space for `all (choose (pure 1) (pure 2))` under
`controlProgram .fullEffects`, two distinct terminal `RuleSyntax.Transition` runs
produce `[1, 2]` and `[2, 1]` respectively:
- `[1, 2] ≠ [2, 1]` as lists AND their collected `GVal` terms are unequal;
- Yet `([1, 2] : List Nat).Perm [2, 1]` (exact multiset equality)! -/
theorem negControl_order_sensitivity :
    let prog : EffectProg Nat Nat Unit := .choose (.pure 1) (.pure 2)
    let w1 : WorldResult Nat Nat Unit := ⟨[false], 1, 0, []⟩
    let w2 : WorldResult Nat Nat Unit := ⟨[true], 2, 0, []⟩
    ∃ st1 st2,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
          (declarations (controlSig Nat Nat Unit Unit)) (controlProgram .fullEffects))
        (ctrlState (initAllAtoms (Fn := Unit) 0 prog)) st1 ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
        (declarations (controlSig Nat Nat Unit Unit)) (controlProgram .fullEffects) st1 st'') ∧
      CarriesBag st1 (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aDone (worldOf (Fn := Unit) 0 [] []) (listToVal ([w1, w2].map worldResultToVal))]) ∧
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
          (declarations (controlSig Nat Nat Unit Unit)) (controlProgram .fullEffects))
        (ctrlState (initAllAtoms (Fn := Unit) 0 prog)) st2 ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Unit Unit)) Nat
        (declarations (controlSig Nat Nat Unit Unit)) (controlProgram .fullEffects) st2 st'') ∧
      CarriesBag st2 (Multiset.ofList [aOpen pRoot (nSucc nZero),
        aDone (worldOf (Fn := Unit) 0 [] []) (listToVal ([w2, w1].map worldResultToVal))]) ∧
      ([1, 2] : List Nat) ≠ [2, 1] ∧
      (listToVal (Fn := Unit) ([w1, w2].map worldResultToVal) ≠
        listToVal (Fn := Unit) ([w2, w1].map worldResultToVal)) ∧
      ([1, 2] : List Nat).Perm [2, 1] := by
  intro prog w1 w2
  have hRW : runWorlds prog 0 = [w1, w2] := rfl
  obtain ⟨st1, hRS1, hTerm1, hCarry1⟩ := all_completeness_perm (Fn := Unit) (cfg := .fullEffects) rfl
    prog 0 [w1, w2] (by rw [hRW])
  obtain ⟨st2, hRS2, hTerm2, hCarry2⟩ := all_completeness_perm (Fn := Unit) (cfg := .fullEffects) rfl
    prog 0 [w2, w1] (by rw [hRW]; exact List.Perm.swap w1 w2 [])
  refine ⟨st1, st2, hRS1, hTerm1, hCarry1, hRS2, hTerm2, hCarry2, by decide, ?_, List.Perm.swap 2 1 []⟩
  intro hEq
  have hL := listToVal_injective hEq
  have hHd : worldResultToVal (Fn := Unit) w1 = worldResultToVal (Fn := Unit) w2 := by
    simpa using congrArg List.head? hL
  have hW := worldResultToVal_injective hHd
  have : (1 : Nat) = 2 := congrArg WorldResult.answer hW
  omega

/-- **Negative Control 2 (Bare-13 Child-Scope Loop Divergence vs Propagated-15 Cancellation)**:
Concrete instantiation on `Nat` showing that the exact same `one (both (val 1) (all (call 0 0)))`
space diverges forever inside the cancelled child scope under `bare13`, whereas
under `propagated15` it cancels cleanly in 2 steps to a terminal `RuleSyntax.Transition` state. -/
theorem negControl_bare13_vs_propagated15_loop :
    let init := initLoopAtoms (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat)
      0 (stLit 0) iNil trNil (vAns 0) (vAns 1)
    let wL : GroundWorld Nat Nat Nat Nat := mkWorld (stLit 0) iNil (trL trNil)
    (∃ st_win,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .bare13))
        (ctrlState init) st_win ∧
      ∀ st',
        Relation.ReflTransGen
          (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
            (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .bare13))
          st_win st' →
        ∃ st'', RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .bare13) st' st'') ∧
    (∃ st_done M_done,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState init) st_done ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st_done st'') ∧
      CarriesBag st_done M_done ∧
      aDone wL (vAns 1) ∈ M_done) := by
  intro init wL
  constructor
  · obtain ⟨st_win, hRS, _, _, hNoTerm⟩ := bare13_child_loop_diverges (cfg := .bare13) rfl
      (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat)
      0 (stLit 0) iNil trNil (vAns 0) (vAns 1)
    exact ⟨st_win, hRS, fun st' h => (hNoTerm st' h).2⟩
  · obtain ⟨st_win, st_done, hRS1, _, _, hRS2, hTerm, hCarry, hDoneIn⟩ :=
      propagated15_child_loop_cancels (cfg := .propagated15) rfl
        (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat)
        0 (stLit 0) iNil trNil (vAns 0) (vAns 1)
    exact ⟨st_done, _, hRS1.trans hRS2, hTerm, hCarry, hDoneIn⟩

/-- Phase invariant for Negative Control 3 (multi-equation `call` single-choice trap). -/
private inductive MultiEqPhase : Multiset (GroundAtom Nat Nat Nat Nat) → Prop where
  | start : MultiEqPhase (Multiset.ofList
      [aOpen pRoot (nSucc nZero),
       aEv pRoot (pN pRoot) (worldOf 0 [] []) (eAll (eCall (fnLit 0) (vAns 0))) (mkQuote doneBody),
       aDef (fnLit 0) (mkLam (eVal (vAns 1))),
       aDef (fnLit 0) (mkLam (eVal (vAns 2)))])
  | opened : MultiEqPhase (Multiset.ofList
      [aOpen pRoot (nSucc nZero),
       aOpen (pC (pN pRoot)) (nSucc nZero),
       aAcc (pC (pN pRoot)) vNil,
       aThen (pC (pN pRoot)) pRoot (pN pRoot) (worldOf 0 [] []) (mkQuote doneBody),
       aEv (pC (pN pRoot)) (pL (pN pRoot)) (worldOf 0 [] []) (eCall (fnLit 0) (vAns 0)) (mkQuote gotBody),
       aDef (fnLit 0) (mkLam (eVal (vAns 1))),
       aDef (fnLit 0) (mkLam (eVal (vAns 2)))])
  | called (v : GroundVal Nat Nat Nat Nat) (hv : v = vAns 1 ∨ v = vAns 2) : MultiEqPhase (Multiset.ofList
      [aOpen pRoot (nSucc nZero),
       aOpen (pC (pN pRoot)) (nSucc nZero),
       aAcc (pC (pN pRoot)) vNil,
       aThen (pC (pN pRoot)) pRoot (pN pRoot) (worldOf 0 [] []) (mkQuote doneBody),
       aEv (pC (pN pRoot)) (pN (pL (pN pRoot))) (worldOf 0 [] []) (eVal v) (mkQuote gotBody),
       aDef (fnLit 0) (mkLam (eVal (vAns 1))),
       aDef (fnLit 0) (mkLam (eVal (vAns 2)))])
  | got (v : GroundVal Nat Nat Nat Nat) (hv : v = vAns 1 ∨ v = vAns 2) : MultiEqPhase (Multiset.ofList
      [aOpen pRoot (nSucc nZero),
       aOpen (pC (pN pRoot)) (nSucc nZero),
       aAcc (pC (pN pRoot)) vNil,
       aThen (pC (pN pRoot)) pRoot (pN pRoot) (worldOf 0 [] []) (mkQuote doneBody),
       aGot (pC (pN pRoot)) (worldOf 0 [] []) v,
       aDef (fnLit 0) (mkLam (eVal (vAns 1))),
       aDef (fnLit 0) (mkLam (eVal (vAns 2)))])
  | kept (v : GroundVal Nat Nat Nat Nat) (hv : v = vAns 1 ∨ v = vAns 2) : MultiEqPhase (Multiset.ofList
      [aOpen pRoot (nSucc nZero),
       aOpen (pC (pN pRoot)) nZero,
       aAcc (pC (pN pRoot)) (vCons v vNil),
       aThen (pC (pN pRoot)) pRoot (pN pRoot) (worldOf 0 [] []) (mkQuote doneBody),
       aDef (fnLit 0) (mkLam (eVal (vAns 1))),
       aDef (fnLit 0) (mkLam (eVal (vAns 2)))])
  | done (v : GroundVal Nat Nat Nat Nat) (hv : v = vAns 1 ∨ v = vAns 2) : MultiEqPhase (Multiset.ofList
      [aOpen pRoot (nSucc nZero),
       aDone (worldOf 0 [] []) (vCons v vNil),
       aDef (fnLit 0) (mkLam (eVal (vAns 1))),
       aDef (fnLit 0) (mkLam (eVal (vAns 2)))])

/-- **Negative Control 3 (Multi-Equation `call` Single-Choice Trap)**:
When the space holds TWO separate function-equation atoms `(def 0 (λ x. val 1))`
and `(def 0 (λ x. val 2))`, evaluating `all (call 0 0)` with the single-read
`call` rule (`ruleCall`):
1. EVERY terminal `RuleSyntax.Transition` run delivers a **1-element** list
   `[v]` with `v = vAns 1 ∨ v = vAns 2` — NEVER a 2-element collection
   `vCons a (vCons b vNil)` (never `[1, 2]` and never `[2, 1]`);
2. BOTH 1-element outcomes `[vAns 1]` and `[vAns 2]` ARE reachable!
Multi-equation collection therefore requires either combining clauses with `both`
or using `RuleSyntax`'s `collect` binder. -/
theorem negControl_multi_equation_call_single_choice :
    let w0 : GroundWorld Nat Nat Nat Nat := worldOf 0 [] []
    let d1 : GroundAtom Nat Nat Nat Nat := aDef (fnLit 0) (mkLam (eVal (vAns 1)))
    let d2 : GroundAtom Nat Nat Nat Nat := aDef (fnLit 0) (mkLam (eVal (vAns 2)))
    let initAtoms : List (GroundAtom Nat Nat Nat Nat) :=
      [aOpen pRoot (nSucc nZero),
       aEv pRoot (pN pRoot) w0 (eAll (eCall (fnLit 0) (vAns 0))) (mkQuote doneBody),
       d1, d2]
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState initAtoms) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st' st'') →
      ∃ v : GroundVal Nat Nat Nat Nat,
        (v = vAns 1 ∨ v = vAns 2) ∧
        CarriesBag st' (Multiset.ofList [aOpen pRoot (nSucc nZero), aDone w0 (vCons v vNil), d1, d2]) ∧
        (∀ a b : GroundVal Nat Nat Nat Nat, vCons v vNil ≠ vCons a (vCons b vNil))) ∧
    (∃ st1 st2,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState initAtoms) st1 ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st1 st'') ∧
      CarriesBag st1 (Multiset.ofList [aOpen pRoot (nSucc nZero), aDone w0 (vCons (vAns 1) vNil), d1, d2]) ∧
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
          (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15))
        (ctrlState initAtoms) st2 ∧
      (∀ st'', ¬ RuleSyntax.Transition (contextual (controlSig Nat Nat Nat Nat)) Nat
        (declarations (controlSig Nat Nat Nat Nat)) (controlProgram .propagated15) st2 st'') ∧
      CarriesBag st2 (Multiset.ofList [aOpen pRoot (nSucc nZero), aDone w0 (vCons (vAns 2) vNil), d1, d2])) := by
  intro w0 d1 d2 initAtoms
  let p1 : GroundPath Nat Nat Nat Nat := pN pRoot
  let s1 : GroundPath Nat Nat Nat Nat := pC p1
  let oR : GroundAtom Nat Nat Nat Nat := aOpen pRoot (nSucc nZero)
  let o1_0 : GroundAtom Nat Nat Nat Nat := aOpen s1 nZero
  let o1_1 : GroundAtom Nat Nat Nat Nat := aOpen s1 (nSucc nZero)
  let ac0 : GroundAtom Nat Nat Nat Nat := aAcc s1 vNil
  let th1 : GroundAtom Nat Nat Nat Nat := aThen s1 pRoot p1 w0 (mkQuote doneBody)
  have hStepPres : ∀ {M M'}, MultiEqPhase M → CtrlStep .propagated15 M M' → MultiEqPhase M' := by
    intro M M' hP hS
    cases hP with
    | start =>
        have hEvOnly : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) →
            s = pRoot ∧ p = p1 ∧ w = w0 ∧ e = eAll (eCall (fnLit 0) (vAns 0)) ∧ k = doneBody := by
          intro s p w e k hM
          simp only [initAtoms, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h
          · cases h
          · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h; exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
          · cases h
          · cases h
        have hNoOther : ∀ a : GroundAtom Nat Nat Nat Nat, a ∈ (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) →
            (∀ s w v, a ≠ aGot s w v) ∧ (∀ s t p w k, a ≠ aThen s t p w k) ∧
            (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) := by
          intro a ha
          simp only [initAtoms, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;>
            exact ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ _ _ h; cases h),
                   (by intro _ _ _ _ h; cases h), (by intro _ h; cases h)⟩
        cases hS with
        | all hLe =>
            obtain ⟨rfl, rfl, rfl, he, rfl⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe)
            have he' : _ = eCall (fnLit 0) (vAns 0) := eAll_inj he; subst he'
            let ev0 : GroundAtom Nat Nat Nat Nat := aEv pRoot p1 w0 (eAll (eCall (fnLit 0) (vAns 0))) (mkQuote doneBody)
            let ev1 : GroundAtom Nat Nat Nat Nat := aEv s1 (pL p1) w0 (eCall (fnLit 0) (vAns 0)) (mkQuote gotBody)
            have hSub : (Multiset.ofList [oR, ev0, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev0] =
                Multiset.ofList [oR, d1, d2] := by
              apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton ev0 [d1, d2]).symm)
            change MultiEqPhase ((Multiset.ofList [oR, ev0, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev0] +
              Multiset.ofList [o1_1, ac0, th1, ev1])
            rw [hSub, Multiset.coe_add]
            have hPerm : ([oR, d1, d2] ++ [o1_1, ac0, th1, ev1]).Perm [oR, o1_1, ac0, th1, ev1, d1, d2] :=
              List.Perm.cons oR (List.perm_append_comm (l₁ := [d1, d2]) (l₂ := [o1_1, ac0, th1, ev1]))
            rw [Multiset.coe_eq_coe.mpr hPerm]
            exact .opened
        | value hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | call hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_add_left_head hLe); cases he
        | both hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | empty hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | one hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
        | close hLe => exact absurd rfl ((hNoOther _ (mem_le_third hLe)).2.1 _ _ _ _ _)
        | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _)
        | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.2.1 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | write hE _ => cases hE
        | intent hE _ => cases hE
        | emit hE _ => cases hE
        | readProg hE _ => cases hE
    | opened =>
        let ev1 : GroundAtom Nat Nat Nat Nat := aEv s1 (pL p1) w0 (eCall (fnLit 0) (vAns 0)) (mkQuote gotBody)
        have hEvOnly : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            s = s1 ∧ p = pL p1 ∧ w = w0 ∧ e = eCall (fnLit 0) (vAns 0) ∧ k = gotBody := by
          intro s p w e k hM
          simp only [oR, o1_1, ac0, th1, ev1, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h | h
          · cases h
          · cases h
          · cases h
          · cases h
          · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h; exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
          · cases h
          · cases h
        have hDefOnly : ∀ f b, aDef f (mkLam b) ∈ (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            f = fnLit 0 ∧ (b = eVal (vAns 1) ∨ b = eVal (vAns 2)) := by
          intro f b hM
          simp only [oR, o1_1, ac0, th1, ev1, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h | h
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · obtain ⟨hf, hb⟩ := aDef_inj h; exact ⟨hf, Or.inl (mkLam_inj hb)⟩
          · obtain ⟨hf, hb⟩ := aDef_inj h; exact ⟨hf, Or.inr (mkLam_inj hb)⟩
        have hNoOther : ∀ a : GroundAtom Nat Nat Nat Nat, a ∈ (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            (∀ s w v, a ≠ aGot s w v) ∧ (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) ∧ (∀ s, a ≠ aOpen s nZero) := by
          intro a ha
          simp only [oR, o1_1, ac0, th1, ev1, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ _ h; cases h),
                   (by intro _ h; cases h), (by intro _ h; cases h)⟩
        cases hS with
        | call hLe =>
            obtain ⟨rfl, rfl, rfl, he, rfl⟩ := hEvOnly _ _ _ _ _ (mem_le_add_left_head hLe)
            obtain ⟨hf, hb⟩ := hDefOnly _ _ (mem_le_add_right_head hLe)
            obtain ⟨_, hv⟩ := eCall_inj he; subst hf; subst hv
            have hSub : (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev1] =
                Multiset.ofList [oR, o1_1, ac0, th1, d1, d2] := by
              apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
                (List.perm_append_singleton ev1 [d1, d2]).symm))))
            rcases hb with rfl | rfl
            · have hInst : inst1 (eVal (vAns (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat) 1)) (vAns 0) = eVal (vAns 1) := rfl
              change MultiEqPhase ((Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev1] +
                Multiset.ofList [aEv s1 (pN (pL p1)) w0 (inst1 (eVal (vAns 1)) (vAns 0)) (mkQuote gotBody)])
              rw [hSub, hInst, Multiset.coe_add]
              let evC : GroundAtom Nat Nat Nat Nat := aEv s1 (pN (pL p1)) w0 (eVal (vAns 1)) (mkQuote gotBody)
              have hPerm : ([oR, o1_1, ac0, th1, d1, d2] ++ [evC]).Perm [oR, o1_1, ac0, th1, evC, d1, d2] :=
                List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
                  (List.perm_append_singleton evC [d1, d2]))))
              rw [Multiset.coe_eq_coe.mpr hPerm]
              exact .called (vAns 1) (Or.inl rfl)
            · have hInst : inst1 (eVal (vAns (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat) 2)) (vAns 0) = eVal (vAns 2) := rfl
              change MultiEqPhase ((Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev1] +
                Multiset.ofList [aEv s1 (pN (pL p1)) w0 (inst1 (eVal (vAns 2)) (vAns 0)) (mkQuote gotBody)])
              rw [hSub, hInst, Multiset.coe_add]
              let evC : GroundAtom Nat Nat Nat Nat := aEv s1 (pN (pL p1)) w0 (eVal (vAns 2)) (mkQuote gotBody)
              have hPerm : ([oR, o1_1, ac0, th1, d1, d2] ++ [evC]).Perm [oR, o1_1, ac0, th1, evC, d1, d2] :=
                List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
                  (List.perm_append_singleton evC [d1, d2]))))
              rw [Multiset.coe_eq_coe.mpr hPerm]
              exact .called (vAns 2) (Or.inr rfl)
        | value hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | both hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | empty hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | all hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | one hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
        | close hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).2.2.2 _)
        | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _)
        | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.1 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | write hE _ => cases hE
        | intent hE _ => cases hE
        | emit hE _ => cases hE
        | readProg hE _ => cases hE
    | called v hv =>
        let evC : GroundAtom Nat Nat Nat Nat := aEv s1 (pN (pL p1)) w0 (eVal v) (mkQuote gotBody)
        have hEvOnly : ∀ s p w e k, aEv s p w e (mkQuote k) ∈ (Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            s = s1 ∧ p = pN (pL p1) ∧ w = w0 ∧ e = eVal v ∧ k = gotBody := by
          intro s p w e k hM
          simp only [oR, o1_1, ac0, th1, evC, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h | h
          · cases h
          · cases h
          · cases h
          · cases h
          · obtain ⟨hs, hp, hw, he, hk⟩ := aEv_inj h; exact ⟨hs, hp, hw, he, mkQuote_inj hk⟩
          · cases h
          · cases h
        have hNoOther : ∀ a : GroundAtom Nat Nat Nat Nat, a ∈ (Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            (∀ s w u, a ≠ aGot s w u) ∧ (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) ∧ (∀ s, a ≠ aOpen s nZero) := by
          intro a ha
          simp only [oR, o1_1, ac0, th1, evC, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ _ h; cases h),
                   (by intro _ h; cases h), (by intro _ h; cases h)⟩
        cases hS with
        | @value _ _ _ v' _ hLe =>
            obtain ⟨rfl, rfl, rfl, he, rfl⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe)
            have hvEq : v' = v := (Args.cons.inj (eq_of_heq (Term.op.inj he).2)).1; subst v'
            have hSub : (Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [evC] =
                Multiset.ofList [oR, o1_1, ac0, th1, d1, d2] := by
              apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
                (List.perm_append_singleton evC [d1, d2]).symm))))
            change MultiEqPhase ((Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [evC] +
              Multiset.ofList [aGot s1 w0 v])
            rw [hSub, Multiset.coe_add]
            have hPerm : ([oR, o1_1, ac0, th1, d1, d2] ++ [aGot s1 w0 v]).Perm
                [oR, o1_1, ac0, th1, aGot s1 w0 v, d1, d2] :=
              List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
                (List.perm_append_singleton (aGot s1 w0 v) [d1, d2]))))
            rw [Multiset.coe_eq_coe.mpr hPerm]
            exact .got v hv
        | letStep hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | call hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_add_left_head hLe); cases he
        | both hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | empty hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | all hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | one hLe => obtain ⟨_, _, _, he, _⟩ := hEvOnly _ _ _ _ _ (mem_le_head hLe); cases he
        | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _)
        | close hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).2.2.2 _)
        | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _)
        | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.1 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | write hE _ => cases hE
        | intent hE _ => cases hE
        | emit hE _ => cases hE
        | readProg hE _ => cases hE
    | got v hv =>
        let gA : GroundAtom Nat Nat Nat Nat := aGot s1 w0 v
        have hGotOnly : ∀ s w u, aGot s w u ∈ (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            s = s1 ∧ w = w0 ∧ u = v := by
          intro s w u hM
          simp only [oR, o1_1, ac0, th1, gA, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h | h
          · cases h
          · cases h
          · cases h
          · cases h
          · exact aGot_inj h
          · cases h
          · cases h
        have hOpenS1 : ∀ n, aOpen s1 n ∈ (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            n = nSucc nZero := by
          intro n hM
          simp only [oR, o1_1, ac0, th1, gA, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h | h
          · exact absurd (aOpen_inj h).1.symm root_ne_childScope
          · exact (aOpen_inj h).2
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
        have hAccS1 : ∀ l, aAcc s1 l ∈ (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            l = vNil := by
          intro l hM
          simp only [oR, o1_1, ac0, th1, gA, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h | h
          · cases h
          · cases h
          · exact (aAcc_inj h).2
          · cases h
          · cases h
          · cases h
          · cases h
        have hNoOther : ∀ a : GroundAtom Nat Nat Nat Nat, a ∈ (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            (∀ s p w e k, a ≠ aEv s p w e k) ∧ (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) ∧ (∀ s, a ≠ aOpen s nZero) := by
          intro a ha
          simp only [oR, o1_1, ac0, th1, gA, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h),
                   (by intro _ h; cases h), (by intro _ h; cases h)⟩
        cases hS with
        | @keep s t p w w' u l k n hLe =>
            obtain ⟨hs, hw', hu⟩ := hGotOnly _ _ _ (mem_le_add_left_head hLe)
            subst s; subst w'; subst u
            have hn := hOpenS1 _ (mem_le_add_left_second hLe)
            have hn0 : n = nZero := (Args.cons.inj (eq_of_heq (Term.op.inj hn).2)).1; subst n
            have hl := hAccS1 _ (mem_le_add_left_third hLe); subst l
            have hSub : (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
                Multiset.ofList [gA, o1_1, ac0] = Multiset.ofList [oR, th1, d1, d2] := by
              apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
              apply Multiset.coe_eq_coe.mpr
              refine List.Perm.cons oR ?_
              have h1 : ([o1_1, ac0, th1, gA] ++ [d1, d2]).Perm ([th1, gA, o1_1, ac0] ++ [d1, d2]) :=
                List.Perm.append_right [d1, d2]
                  ((List.perm_append_singleton o1_1 [ac0, th1, gA]).symm.trans
                    (List.perm_append_singleton ac0 [th1, gA, o1_1]).symm)
              have h2 : [th1, gA, o1_1, ac0, d1, d2].Perm [th1, d1, d2, gA, o1_1, ac0] :=
                List.Perm.cons th1 (List.perm_append_comm (l₁ := [gA, o1_1, ac0]) (l₂ := [d1, d2]))
              exact h1.trans h2
            change MultiEqPhase ((Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
              Multiset.ofList [gA, o1_1, ac0] + Multiset.ofList [o1_0, aAcc s1 (vCons v vNil)])
            rw [hSub, Multiset.coe_add]
            have hPerm : ([oR, th1, d1, d2] ++ [o1_0, aAcc s1 (vCons v vNil)]).Perm
                [oR, o1_0, aAcc s1 (vCons v vNil), th1, d1, d2] :=
              List.Perm.cons oR (List.perm_append_comm (l₁ := [th1, d1, d2]) (l₂ := [o1_0, aAcc s1 (vCons v vNil)]))
            rw [Multiset.coe_eq_coe.mpr hPerm]
            exact .kept v hv
        | value hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | letStep hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | call hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
        | both hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | empty hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | all hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | one hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | close hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).2.2.2 _)
        | win hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.1 _ _ _ _)
        | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.1 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.1 _)
        | write hE _ => cases hE
        | intent hE _ => cases hE
        | emit hE _ => cases hE
        | readProg hE _ => cases hE
    | kept v hv =>
        let acV : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v vNil)
        have hThenOnly : ∀ s t p w k, aThen s t p w (mkQuote k) ∈ (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            s = s1 ∧ t = pRoot ∧ p = p1 ∧ w = w0 ∧ k = doneBody := by
          intro s t p w k hM
          simp only [oR, o1_0, acV, th1, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h
          · cases h
          · cases h
          · cases h
          · obtain ⟨hs, ht, hp, hw, hk⟩ := aThen_inj h; exact ⟨hs, ht, hp, hw, mkQuote_inj hk⟩
          · cases h
          · cases h
        have hAccS1 : ∀ l, aAcc s1 l ∈ (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            l = vCons v vNil := by
          intro l hM
          simp only [oR, o1_0, acV, th1, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h | h | h | h | h
          · cases h
          · cases h
          · exact (aAcc_inj h).2
          · cases h
          · cases h
          · cases h
        have hNoOther : ∀ a : GroundAtom Nat Nat Nat Nat, a ∈ (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) →
            (∀ s p w e k, a ≠ aEv s p w e k) ∧ (∀ s w u, a ≠ aGot s w u) ∧ (∀ s t p k, a ≠ aFirst s t p k) ∧ (∀ s, a ≠ aShut s) := by
          intro a ha
          simp only [oR, o1_0, acV, th1, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
                   (by intro _ _ _ _ h; cases h), (by intro _ h; cases h)⟩
        cases hS with
        | @close s t p w l k hLe =>
            obtain ⟨hs, ht, hp, hw, hk⟩ := hThenOnly _ _ _ _ _ (mem_le_third hLe)
            subst s; subst t; subst p; subst w; subst k
            have hl := hAccS1 _ (mem_le_second hLe); subst l
            have hSub : (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
                Multiset.ofList [o1_0, acV, th1] = Multiset.ofList [oR, d1, d2] := by
              apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
              exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_comm (l₁ := [o1_0, acV, th1]) (l₂ := [d1, d2])))
            change MultiEqPhase ((Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
              Multiset.ofList [o1_0, acV, th1] + Multiset.ofList [inst4 doneBody pRoot (pN p1) w0 (vCons v vNil)])
            rw [hSub, inst4_doneBody, Multiset.coe_add]
            have hPerm : ([oR, d1, d2] ++ [aDone w0 (vCons v vNil)]).Perm
                [oR, aDone w0 (vCons v vNil), d1, d2] :=
              List.Perm.cons oR (List.perm_append_singleton (aDone w0 (vCons v vNil)) [d1, d2])
            rw [Multiset.coe_eq_coe.mpr hPerm]
            exact .done v hv
        | value hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | letStep hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | call hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).1 _ _ _ _ _)
        | both hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | empty hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | all hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | one hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).1 _ _ _ _ _)
        | keep hLe => exact absurd rfl ((hNoOther _ (mem_le_add_left_head hLe)).2.1 _ _ _)
        | win hLe => exact absurd rfl ((hNoOther _ (mem_le_head hLe)).2.1 _ _ _)
        | nothing hLe => exact absurd rfl ((hNoOther _ (mem_le_second hLe)).2.2.1 _ _ _ _)
        | drop hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | late hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | shutThen _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | shutFirst _ hLe => exact absurd rfl ((hNoOther _ (mem_le_add_right_head hLe)).2.2.2 _)
        | write hE _ => cases hE
        | intent hE _ => cases hE
        | emit hE _ => cases hE
        | readProg hE _ => cases hE
    | done v _ =>
        have hTerm : ∀ M', ¬ CtrlStep .propagated15 (Multiset.ofList [oR, aDone w0 (vCons v vNil), d1, d2]) M' := by
          apply ctrl_terminal_of_inert
          intro a ha
          simp only [oR, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;>
            exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
                   (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
        exact absurd hS (hTerm M')
  -- Helper: build a 5-step run for either equation `v ∈ {vAns 1, vAns 2}`
  have hBuildRun : ∀ v : GroundVal Nat Nat Nat Nat, (v = vAns 1 ∨ v = vAns 2) →
      Relation.ReflTransGen (CtrlStep .propagated15) (Multiset.ofList initAtoms)
        (Multiset.ofList [oR, aDone w0 (vCons v vNil), d1, d2]) := by
    intro v hv
    let ev0 : GroundAtom Nat Nat Nat Nat := aEv pRoot p1 w0 (eAll (eCall (fnLit 0) (vAns 0))) (mkQuote doneBody)
    let ev1 : GroundAtom Nat Nat Nat Nat := aEv s1 (pL p1) w0 (eCall (fnLit 0) (vAns 0)) (mkQuote gotBody)
    let evC : GroundAtom Nat Nat Nat Nat := aEv s1 (pN (pL p1)) w0 (eVal v) (mkQuote gotBody)
    let gA : GroundAtom Nat Nat Nat Nat := aGot s1 w0 v
    let acV : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v vNil)
    -- Step 1: `all`
    have h1 : CtrlStep .propagated15 (Multiset.ofList initAtoms)
        (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2]) := by
      have hLe : Multiset.ofList [ev0] ≤ Multiset.ofList initAtoms :=
        Multiset.singleton_le.mpr (by simp [initAtoms, ev0, p1])
      have h := CtrlStep.all (cfg := .propagated15) hLe
      have hSub : (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev0] =
          Multiset.ofList [oR, d1, d2] := by
        apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton ev0 [d1, d2]).symm)
      change CtrlStep .propagated15 _ ((Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev0] +
        Multiset.ofList [o1_1, ac0, th1, ev1]) at h
      rw [hSub, Multiset.coe_add] at h
      convert h using 1
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_comm (l₁ := [o1_1, ac0, th1, ev1]) (l₂ := [d1, d2])))
    -- Step 2: `call` picking `d1` (if `v = vAns 1`) or `d2` (if `v = vAns 2`)
    have h2 : CtrlStep .propagated15 (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2])
        (Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2]) := by
      have hSub : (Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [ev1] =
          Multiset.ofList [oR, o1_1, ac0, th1, d1, d2] := by
        apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
          (List.perm_append_singleton ev1 [d1, d2]).symm))))
      rcases hv with rfl | rfl
      · have hLe : Multiset.ofList [ev1] + Multiset.ofList [d1] ≤
            Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] :=
          pair_le_of_mem_ne (by simp) (by simp) (by intro h; dsimp only [ev1, d1] at h; cases h)
        have h := CtrlStep.call (cfg := .propagated15) hLe
        have hInst : inst1 (eVal (vAns (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat) 1)) (vAns 0) = eVal (vAns 1) := rfl
        change CtrlStep .propagated15 _ ((Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
          Multiset.ofList [ev1] + Multiset.ofList [aEv s1 (pN (pL p1)) w0 (inst1 (eVal (vAns 1)) (vAns 0)) (mkQuote gotBody)]) at h
        rw [hSub, hInst, Multiset.coe_add] at h
        convert h using 1
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
          (List.perm_append_singleton evC [d1, d2]).symm))))
      · have hLe : Multiset.ofList [ev1] + Multiset.ofList [d2] ≤
            Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] :=
          pair_le_of_mem_ne (by simp) (by simp) (by intro h; dsimp only [ev1, d2] at h; cases h)
        have h := CtrlStep.call (cfg := .propagated15) hLe
        have hInst : inst1 (eVal (vAns (State := Nat) (Answer := Nat) (Intent := Nat) (Fn := Nat) 2)) (vAns 0) = eVal (vAns 2) := rfl
        change CtrlStep .propagated15 _ ((Multiset.ofList [oR, o1_1, ac0, th1, ev1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
          Multiset.ofList [ev1] + Multiset.ofList [aEv s1 (pN (pL p1)) w0 (inst1 (eVal (vAns 2)) (vAns 0)) (mkQuote gotBody)]) at h
        rw [hSub, hInst, Multiset.coe_add] at h
        convert h using 1
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
          (List.perm_append_singleton evC [d1, d2]).symm))))
    -- Step 3: `value`
    have h3 : CtrlStep .propagated15 (Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2])
        (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2]) := by
      have hLe : Multiset.ofList [evC] ≤ Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] :=
        Multiset.singleton_le.mpr (by simp)
      have h := CtrlStep.value (cfg := .propagated15) hLe
      have hSub : (Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) - Multiset.ofList [evC] =
          Multiset.ofList [oR, o1_1, ac0, th1, d1, d2] := by
        apply multiset_sub_eq_of_eq_add; rw [Multiset.coe_add]
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
          (List.perm_append_singleton evC [d1, d2]).symm))))
      change CtrlStep .propagated15 _ ((Multiset.ofList [oR, o1_1, ac0, th1, evC, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
        Multiset.ofList [evC] + Multiset.ofList [gA]) at h
      rw [hSub, Multiset.coe_add] at h
      convert h using 1
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.Perm.cons o1_1 (List.Perm.cons ac0 (List.Perm.cons th1
        (List.perm_append_singleton gA [d1, d2]).symm))))
    -- Step 4: `keep`
    have h4 : CtrlStep .propagated15 (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2])
        (Multiset.ofList [oR, o1_0, acV, th1, d1, d2]) := by
      have hSplit : (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) =
          Multiset.ofList [oR, d1, d2] + (Multiset.ofList [gA, o1_1, ac0] + Multiset.ofList [th1]) := by
        rw [Multiset.coe_add, Multiset.coe_add]
        apply Multiset.coe_eq_coe.mpr
        refine List.Perm.cons oR ?_
        have p1 : ([o1_1, ac0, th1, gA] ++ [d1, d2]).Perm ([d1, d2] ++ [o1_1, ac0, th1, gA]) := List.perm_append_comm
        have p2 : [o1_1, ac0, th1, gA].Perm [gA, o1_1, ac0, th1] := List.perm_append_singleton gA [o1_1, ac0, th1]
        exact p1.trans (List.Perm.cons d1 (List.Perm.cons d2 p2))
      have hLe : Multiset.ofList [gA, o1_1, ac0] + Multiset.ofList [th1] ≤ Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have h := CtrlStep.keep (cfg := .propagated15) hLe
      have hSub : (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
          Multiset.ofList [gA, o1_1, ac0] = Multiset.ofList [oR, th1, d1, d2] := by
        apply multiset_sub_eq_of_eq_add
        rw [hSplit, add_comm (Multiset.ofList [gA, o1_1, ac0]), ← add_assoc, Multiset.coe_add]
        congr 1; exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton th1 [d1, d2]))
      change CtrlStep .propagated15 _ ((Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
        Multiset.ofList [gA, o1_1, ac0] + Multiset.ofList [o1_0, acV]) at h
      rw [hSub, Multiset.coe_add] at h
      convert h using 1
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_comm (l₁ := [o1_0, acV]) (l₂ := [th1, d1, d2])))
    -- Step 5: `close`
    have h5 : CtrlStep .propagated15 (Multiset.ofList [oR, o1_0, acV, th1, d1, d2])
        (Multiset.ofList [oR, aDone w0 (vCons v vNil), d1, d2]) := by
      have hSplit : (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) =
          Multiset.ofList [oR, d1, d2] + Multiset.ofList [o1_0, acV, th1] := by
        rw [Multiset.coe_add]
        exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_comm (l₁ := [o1_0, acV, th1]) (l₂ := [d1, d2])))
      have hLe : Multiset.ofList [o1_0, acV, th1] ≤ Multiset.ofList [oR, o1_0, acV, th1, d1, d2] := by
        rw [hSplit]; exact Multiset.le_add_left _ _
      have h := CtrlStep.close (cfg := .propagated15) hLe
      have hSub : (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
          Multiset.ofList [o1_0, acV, th1] = Multiset.ofList [oR, d1, d2] :=
        multiset_sub_eq_of_eq_add hSplit
      change CtrlStep .propagated15 _ ((Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) -
        Multiset.ofList [o1_0, acV, th1] + Multiset.ofList [inst4 doneBody pRoot (pN p1) w0 (vCons v vNil)]) at h
      rw [hSub, inst4_doneBody, Multiset.coe_add] at h
      convert h using 1
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_singleton (aDone w0 (vCons v vNil)) [d1, d2]).symm)
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h1) h2) h3) h4) h5
  constructor
  · intro st' hRun hTermRS
    obtain ⟨M', hCtrl, hCarry⟩ := ruleSyntax_to_ctrlRun (carriesBag_ctrlState initAtoms) hRun
    have hInv : ∀ {M₂}, Relation.ReflTransGen (CtrlStep .propagated15) (Multiset.ofList initAtoms) M₂ → MultiEqPhase M₂ := by
      intro M₂ hR; induction hR with | refl => exact .start | tail _ hS ih => exact hStepPres ih hS
    have hP := hInv hCtrl
    have hTermCtrl := (ruleSyntax_terminal_iff_ctrl hCarry).mp hTermRS
    cases hP with
    | start =>
        have h1 := hBuildRun (vAns 1) (Or.inl rfl)
        cases h1.cases_head with
        | inl hEq =>
            have hMem : aDone w0 (vCons (vAns 1) vNil) ∈ (Multiset.ofList initAtoms : Multiset (GroundAtom Nat Nat Nat Nat)) := by
              rw [hEq]; simp
            simp only [initAtoms, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with h | h | h | h <;> cases h
        | inr hEx => obtain ⟨_, hS, _⟩ := hEx; exact absurd hS (hTermCtrl _)
    | opened =>
        have hLe : Multiset.ofList [aEv s1 (pL p1) w0 (eCall (fnLit 0) (vAns 0)) (mkQuote gotBody)] + Multiset.ofList [d1] ≤
            Multiset.ofList [oR, o1_1, ac0, th1, aEv s1 (pL p1) w0 (eCall (fnLit 0) (vAns 0)) (mkQuote gotBody), d1, d2] :=
          pair_le_of_mem_ne (by simp) (by simp) (by intro h; dsimp only [d1] at h; cases h)
        exact absurd (CtrlStep.call (cfg := .propagated15) hLe) (hTermCtrl _)
    | called v _ =>
        have hLe : Multiset.ofList [aEv s1 (pN (pL p1)) w0 (eVal v) (mkQuote gotBody)] ≤
            Multiset.ofList [oR, o1_1, ac0, th1, aEv s1 (pN (pL p1)) w0 (eVal v) (mkQuote gotBody), d1, d2] :=
          Multiset.singleton_le.mpr (by simp)
        exact absurd (CtrlStep.value (cfg := .propagated15) hLe) (hTermCtrl _)
    | got v _ =>
        let gA : GroundAtom Nat Nat Nat Nat := aGot s1 w0 v
        have hSplit : (Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) =
            Multiset.ofList [oR, d1, d2] + (Multiset.ofList [gA, o1_1, ac0] + Multiset.ofList [th1]) := by
          rw [Multiset.coe_add, Multiset.coe_add]
          exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR
            ((List.perm_append_comm (l₁ := [o1_1, ac0, th1, gA]) (l₂ := [d1, d2])).trans
              (List.Perm.cons d1 (List.Perm.cons d2 (List.perm_append_singleton gA [o1_1, ac0, th1])))))
        have hLe : Multiset.ofList [gA, o1_1, ac0] + Multiset.ofList [th1] ≤ Multiset.ofList [oR, o1_1, ac0, th1, gA, d1, d2] := by
          rw [hSplit]; exact Multiset.le_add_left _ _
        exact absurd (CtrlStep.keep (cfg := .propagated15) hLe) (hTermCtrl _)
    | kept v _ =>
        let acV : GroundAtom Nat Nat Nat Nat := aAcc s1 (vCons v vNil)
        have hSplit : (Multiset.ofList [oR, o1_0, acV, th1, d1, d2] : Multiset (GroundAtom Nat Nat Nat Nat)) =
            Multiset.ofList [oR, d1, d2] + Multiset.ofList [o1_0, acV, th1] := by
          rw [Multiset.coe_add]
          exact Multiset.coe_eq_coe.mpr (List.Perm.cons oR (List.perm_append_comm (l₁ := [o1_0, acV, th1]) (l₂ := [d1, d2])))
        have hLe : Multiset.ofList [o1_0, acV, th1] ≤ Multiset.ofList [oR, o1_0, acV, th1, d1, d2] := by
          rw [hSplit]; exact Multiset.le_add_left _ _
        exact absurd (CtrlStep.close (cfg := .propagated15) hLe) (hTermCtrl _)
    | done v hv =>
        refine ⟨v, hv, hCarry, ?_⟩
        intro a b hEq
        have h2 : vNil = vCons b vNil := (Args.cons.inj (Args.cons.inj (eq_of_heq (Term.op.inj hEq).2)).2).1
        cases h2
  · obtain ⟨st1, hRS1, hCarry1⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState initAtoms) (hBuildRun (vAns 1) (Or.inl rfl))
    obtain ⟨st2, hRS2, hCarry2⟩ := ctrlRun_to_ruleSyntax (carriesBag_ctrlState initAtoms) (hBuildRun (vAns 2) (Or.inr rfl))
    have hTerm : ∀ v : GroundVal Nat Nat Nat Nat, ∀ M',
        ¬ CtrlStep .propagated15 (Multiset.ofList [oR, aDone w0 (vCons v vNil), d1, d2]) M' := by
      intro v; apply ctrl_terminal_of_inert; intro a ha
      simp only [oR, d1, d2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        exact ⟨(by intro _ _ _ _ _ h; cases h), (by intro _ _ _ h; cases h),
               (by intro _ _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
    exact ⟨st1, st2, hRS1, (ruleSyntax_terminal_iff_ctrl hCarry1).mpr (hTerm (vAns 1)), hCarry1,
      hRS2, (ruleSyntax_terminal_iff_ctrl hCarry2).mpr (hTerm (vAns 2)), hCarry2⟩

end ControlAdequacy

end SyntaxAndRules

end ControlCalculus

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.DelimitedControl
