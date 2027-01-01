module

public import Mettapedia.Logic.TierZero.Adequacy.LeanCertificate
public import Mettapedia.Languages.Lean.Spec.DeclarationFinality

/-!
# Recovering the claims of the checked declaration

The Boolean checker computes the missing sort levels and the two lists of
inductive obligations. Recover these from its actual searches. Preserve
the declaration data through this translation, including order and the
safety of mutual definitions. The owner represents a single unsafe
definition as a one-member mutual block. That the parameters of a block are written in the type of
its first type former (`Decl.parametersB`) is no part of the check of a single declaration, so it is
a hypothesis here.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean
open LeanCore (levels nilT)

open Check Block
open NatLitArith (NatOp)
open _root_.Lean (Name DefinitionSafety)

def annotate (sortOfType : Expr → Option VLevel) (d : Name × Expr × Expr) :
    Option MutualDef :=
  (sortOfType d.2.1).map fun l => ⟨d.1, d.2.1, d.2.2, l⟩

/-- Determine the owner's request. This is a translation, not an admission test. -/
def prepare (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env)
    (eqL : List Equation) (ops : List NatOp) (f : ℕ) : Decl → Option LeanDecl
  | .axiomDecl n u t x =>
    (sortChecked ext pg E eqL ops u (safetyOf x) f t).map (.axiomD n u t x)
  | .defnDecl n u t v .unsafe =>
    (sortChecked ext pg E eqL ops u .unsafe f t).map fun l =>
      .mutualD u .unsafe [⟨n, t, v, l⟩]
  | .defnDecl n u t v s =>
    (sortChecked ext pg E eqL ops u .safe f t).map (.defD n u t v s)
  | .thmDecl n u t v =>
    (sortChecked ext pg E eqL ops u .safe f t).map (.thmD n u t v)
  | .opaqueDecl n u t v x =>
    (sortChecked ext pg E eqL ops u .safe f t).map (.opaqueD n u t v x)
  | .quotDecl => some .quotD
  | .inductDecl x d =>
    let et := (Block.typeInfos d x).foldl extendN E
    (blockClaims (sortOf ext pg E eqL (safetyOf x) f)
      (fieldOracle ext pg et eqL (safetyOf x) f) d x).toOption.map fun p => .inductD x d p.1 p.2
  | .mutualDecl u s ds =>
    (ds.mapM (annotate (sortChecked ext pg E eqL ops u s f))).map (.mutualD u s)

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
  {E : Spec.Env} {eqs : Equation → Prop} {eqL : List Equation}
  {ops : List NatOp} {f : ℕ} {fr : Frame}

/-- Given the precise source request and both environments, record its
computed elaboration and the evidence required in each scope. -/
def Prepared (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame)
    (E : Spec.Env) (eqs : Equation → Prop) (eqL : List Equation) (ops : List NatOp)
    (f : ℕ) (d : Decl) (p : LeanDecl) : Prop :=
  prepare ext pg E eqL ops f d = some p ∧ p.install E eqs = (d.env E, d.eqs eqs) ∧
  Admits ext pg policy fr p (E, eqs)

private theorem annotate_all (sortOfType : Expr → Option VLevel)
    (ds : List (Name × Expr × Expr)) (hs : ∀ d ∈ ds, (sortOfType d.2.1).isSome = true) :
    ds.mapM (annotate sortOfType) = some (ds.map fun d =>
      ⟨d.1, d.2.1, d.2.2, (sortOfType d.2.1).getD .zero⟩) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hs d List.mem_cons_self)
    simp [List.mapM_cons, annotate, hl, ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))]

private theorem mutual_admits (closed : Spec.EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (U : ℕ) (s : DefinitionSafety) (ds : List (Name × Expr × Expr))
    (ok : checkDecl ext pg policy E eqL ops f (.mutualDecl U s ds) = true) :
    ∃ p, Prepared ext pg policy fr E eqs eqL ops f (.mutualDecl U s ds) p := by
  simp only [checkDecl, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hne, hs⟩, hpol⟩, hm⟩, hnd⟩, hv⟩ := ok
  let sortOfType := sortChecked ext pg E eqL ops U s f
  let member := fun d : Name × Expr × Expr =>
    MutualDef.mk d.1 d.2.1 d.2.2 ((sortOfType d.2.1).getD .zero)
  let defs := ds.map member
  have infos : mutualInfos U s defs = mutualRecords U s ds := by
    simp only [mutualInfos, mutualRecords, defs, List.map_map]; rfl
  have fresh : ∀ ci ∈ mutualInfos U s defs, E.lookup ci.name = none := by
    simp only [infos, mutualRecords, List.forall_mem_map]
    exact fun d hd => (hm d hd).1.1.1.1.2
  have nd : ((mutualInfos U s defs).map ConstInfo.name).Nodup := by
    rw [infos, mutualRecords, List.map_map]
    exact nodup_of_namesNodupB hnd
  have cl : ∀ d ∈ defs, d.value.ClosedN 0 := by
    simp only [defs, List.forall_mem_map]
    exact fun d hd => (hm d hd).1.2
  have ty : ∀ d ∈ defs, TypedDefEq ext pg E eqs U s [] d.type d.type (.sort d.level) := by
    simp only [defs, List.forall_mem_map, member]
    intro d hd
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hm d hd).2
    unfold sortOfType
    rw [hl]
    exact sortChecked_sound hL (hA _ _) hl
  have extClosed := mutualEnv_closed closed ty cl
  have le := Spec.Env.LE.foldl_extend fresh nd
  have introduced : ∀ m ∈ defs, IntroducedAt ext pg
      ((mutualInfos U s defs).foldl Spec.Env.extend E) eqs U s [] m.value m.type := by
    intro m mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    have chk := hv d hd
    rw [extendN_eq, ← infos] at chk
    exact BodySearch.checked hL
      (fun op hop Γ a b => (hA _ _ op hop Γ a b).envMono le.lookup (fun _ h => h)) chk
  refine ⟨.mutualD U s defs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prepare, annotate_all _ _ (fun d hd => (hm d hd).2)]
    rfl
  · simp only [LeanDecl.install, Decl.env, Decl.eqs, infos]
  · refine ⟨?_, hs, safetyAllowed_of_B hpol, ?_, fresh, nd, ?_, ?_, cl,
      (bodyClaims_iff extClosed).mpr introduced⟩
    · simpa [defs] using hne
    · simp only [infos, mutualRecords, List.forall_mem_map]
      exact fun d hd => (isQuotFamily_eq _).trans (hm d hd).1.1.1.1.1
    · simp only [defs, List.forall_mem_map]
      exact fun d hd => levelWF_of_B (hm d hd).1.1.1.2
    · simp only [defs, List.forall_mem_map]
      exact fun d hd => levelWF_of_B (hm d hd).1.1.2
  · simp only [LeanDecl.claims, List.forall_mem_map]
    exact fun d hd => (accepted_iff closed _).mpr (ty d hd)
  · simp only [LeanDecl.typeClaims, List.forall_mem_map, LeanDecl.typesEnv]
    exact fun m hm => (accepted_iff extClosed _).mpr (IntroducedAt.typed (introduced m hm))

/-- A proposition holds once any procedure has decided it. -/
private theorem of_decided {p : Prop} {procedure : Decidable p} (yes : decide p = true) : p := of_decide_eq_true yes

/-- Recover the specific owner declaration, not just some declaration with
the same effect on the environment. The two claim lists in the block case
are obtained from the very computation checked by `checkB`. -/
theorem prepare_checked (closed : Spec.EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s)
    {d : Decl} (ok : checkDecl ext pg policy E eqL ops f d = true)
    (written : d.parametersB = true) :
    ∃ p, Prepared ext pg policy fr E eqs eqL ops f d p := by
  have two {U : ℕ} {ty v : Expr} {l : VLevel}
      (ht : sortChecked ext pg E eqL ops U .safe f ty = some l)
      (hv : Check.check ext pg E eqL ops U .safe f [] v v ty = true) :
      ∀ c ∈ [DeclClaim.mk U .safe [] ty ty (.sort l), ⟨U, .safe, [], v, v, ty⟩],
        Accepted ext pg E eqs fr c := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro c (rfl | rfl)
    · exact (accepted_iff closed _).mpr (sortChecked_sound hL (hA _ _) ht)
    · exact (accepted_iff closed _).mpr (Check.check_sound hL (hA _ _) hv)
  cases d with
  | axiomDecl n U t u =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
      Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨⟨hf, hp⟩, hc⟩, hl⟩, l, ht⟩ := ok
    refine ⟨.axiomD n U t u l, ?_, rfl, ⟨hf, axiomAllowed_of_B hp, ?_, levelWF_of_B hl⟩,
      ?_, fun _ h => nomatch h⟩
    · simp [prepare, safetyOf, ht]
    · intro h
      rcases hc with h' | h'
      · rw [h'] at h; cases h
      · exact stdCanonical_of_B h'
    · intro c hm
      obtain rfl := List.mem_singleton.mp hm
      exact (accepted_iff closed _).mpr (sortChecked_sound hL (hA _ _) ht)
  | defnDecl n U t v s =>
    by_cases hs : s = .unsafe
    · subst s
      have hm : checkDecl ext pg policy E eqL ops f
          (.mutualDecl U .unsafe [(n,t,v)]) = true := by
        simpa [checkDecl, mutualRecords, namesNodupB, and_assoc, and_left_comm, and_comm] using ok
      obtain ⟨p,hp,hi,ad⟩ := mutual_admits (fr := fr) closed hL hA U .unsafe [(n,t,v)] hm
      refine ⟨p, ?_, hi, ad⟩
      simp only [prepare, List.mapM_cons, List.mapM_nil, annotate] at hp ⊢
      cases h : sortChecked ext pg E eqL ops U .unsafe f t <;> simp [h] at hp ⊢
      exact hp
    · simp only [checkDecl, hs, ite_false, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_true', Option.isSome_iff_exists] at ok
      obtain ⟨⟨⟨⟨⟨hf,hq⟩,hp⟩,ht⟩,hv⟩,⟨l,hl⟩,hc⟩ := ok
      refine ⟨.defD n U t v s l, ?_, rfl,
        ⟨hf, (isQuotFamily_eq n).trans hq, hs, (safetyAllowed_of_B hp).2,
          levelWF_of_B ht, levelWF_of_B hv⟩, two hl hc, fun _ h => nomatch h⟩
      cases s <;> simp_all only [prepare, Option.map_some, not_true_eq_false]
  | thmDecl n U t v =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨hf, hq⟩, ht⟩, hv⟩, hs⟩, hc⟩ := ok
    split at hs
    · next l hl =>
      exact ⟨.thmD n U t v l, by simp [prepare, hl], rfl,
        ⟨hf, (isQuotFamily_eq n).trans hq, levelWF_of_B ht, levelWF_of_B hv, of_decided hs⟩,
        two hl hc, fun _ h => nomatch h⟩
    · cases hs
  | opaqueDecl n U t v u =>
    simp only [checkDecl, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      Bool.or_eq_true, Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨⟨⟨hf, hq⟩, hu⟩, ht⟩, l, hl⟩, hc⟩ := ok
    exact ⟨.opaqueD n U t v u l, by simp [prepare, hl], rfl,
      ⟨hf, (isQuotFamily_eq n).trans hq, fun h => hu.resolve_left (by simp [h]), levelWF_of_B ht⟩,
      two hl hc, fun _ h => nomatch h⟩
  | quotDecl =>
    simp only [checkDecl, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      Option.isNone_iff_eq_none] at ok
    exact ⟨.quotD, rfl, rfl, ⟨ok.1.1, eqInstalled_of_B ok.1.2, ok.2⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | inductDecl u b =>
    simp only [checkDecl, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none, Bool.or_eq_true] at ok
    obtain ⟨⟨⟨hu, hn⟩, hnd⟩, hb⟩ := ok
    rw [extendN_eq] at hb
    have hw := checkB_wf hL hb (InEnvOf E eqs (safetyOf u))
    have mark : decide ((if u then Lean.DefinitionSafety.unsafe else .safe) = .unsafe) = u := by
      cases u <;> rfl
    rw [mark] at hw
    have closedT := typesEnv_closed (isUnsafe := u) closed hw
    unfold Check.checkB at hb
    split at hb
    · next cs ct h =>
      rw [mark] at h
      rw [Bool.and_eq_true] at hb
      refine ⟨.inductD u b cs ct, ?_, rfl,
        ⟨fun h => hu.resolve_left (by simp [h]),
          fun ci hc => (isQuotFamily_eq _).trans (hn ci hc).1, fun ci hc => (hn ci hc).2,
          nodup_of_namesNodupB hnd, blockClaims_wf_ofList h _,
          .ordinary (blockClaims_ordinary h) written (blockClaims_uniform h)⟩,
        (accepted_block_iff closed (safetyOf u) cs).mpr (allAt_of_check hL hb.1),
        (accepted_block_iff closedT (safetyOf u) ct).mpr (allAt_of_check hL hb.2)⟩
      simp only [prepare, extendN_eq, safetyOf, h]; rfl
    · cases hb
  | mutualDecl U s ds => exact mutual_admits closed hL hA U s ds ok

#print axioms prepare_checked

end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner
