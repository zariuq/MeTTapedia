module

public import Mettapedia.GSLT.Core.InferenceQuotient
public import Mettapedia.Languages.MM0.GSLTCompleteness
public import Mettapedia.Languages.MM0.BindingArguments
public import Mettapedia.Languages.MM0.Kernel.ContextPermutation

/-!
# Named MM0 inferences and their image under binder renaming

The judgment carries its context so that introduction of a temporary variable
is itself an inference. Theorem instantiation, including disjointness, is
checked on the named expressions. Quotienting whole instances permits new
compositions of these same rules. No conversion is added to the MM0 kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTQuotient

open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.OSLF.Binding (Ctx Term)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Kernel GSLTPresentation GSLTCompleteness

variable {T : Theory} {ctx : Context} {hyps : List Preterm} {e : Preterm}

/-- The two kinds of named inference in a definition-free table. -/
inductive Step (T : Theory) (c : Context) : Preterm → List (Context × Preterm) → Prop
  | apply {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance} :
      T.theoremSignature index = some decl →
      TheoremDecl.Instantiates T.termSignature c decl args inst →
      Step T c inst.conclusion (inst.hypotheses.map (Prod.mk c))
  | dummy {s : Nat} {a : Preterm} : DummyAllowedVal T s → Preterm.VarsBelow c.length a →
      Step T c a [(c ++ [.bound s], a)]

abbrev named (T : Theory) : InferenceTheory where
  Judgment := Context × Preterm
  rule x := Step T x.1 x.2

/-- Only bound names may vary. Context extension is handled by the dummy rule. -/
def renameBinder (T : Theory) (x y : Context × Preterm) : Prop :=
  x.1 = y.1 ∧ AlphaEq T x.1 x.2 y.2

abbrev read (T : Theory) := Quot.mk (renameBinder T)

abbrev hypotheses (hs : List Preterm) (x : Context × Preterm) := x.2 ∈ hs

abbrev Literal (T : Theory) (c : Context) (hs : List Preterm) (a : Preterm) :=
  (named T).Derives (hypotheses hs) (c, a)

abbrev Modulo (T : Theory) (c : Context) (hs : List Preterm) (a : Preterm) :=
  ((named T).pushforward (read T)).Derives
    (fun z => ∃ x, hypotheses hs x ∧ read T x = z) (read T (c, a))

/-- Extend a one-step invariant to the quotient. Intermediate preterms
need no independent typing assumption. -/
theorem invariant {P : Context → Preterm → Prop}
    (stable : ∀ {c a b}, AlphaEq T c a b → P c a → P c b)
    {x y : Context × Preterm} (h : read T x = read T y) :
    P x.1 x.2 ↔ P y.1 y.2 := by
  replace h := Quot.eq.mp h
  induction h with
  | rel x y r =>
      rcases x with ⟨c, a⟩
      rcases y with ⟨d, b⟩
      obtain ⟨hc, he⟩ := r
      change c = d at hc
      subst d
      exact ⟨stable he, stable (alphaEqUnder_symm he)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

/-- The existing syntactic alpha calculus is precisely saturation of
named inference at all intermediate judgments. -/
theorem saturation_iff :
    ((named T).saturate (read T)).Derives (hypotheses hyps) (ctx, e) ↔
      DerivesAlpha T ctx hyps e := by
  constructor
  · suffices go : ∀ x : ((named T).saturate (read T)).Judgment,
        ((named T).saturate (read T)).Derives (hypotheses hyps) x →
        DerivesAlpha T x.1 hyps x.2 from go _
    intro x h
    induction h with
    | hyp h => exact .hypothesis h
    | @infer x ps r _ ih =>
        rcases r with r | ⟨a, rfl, he⟩
        · rcases x with ⟨c, a⟩
          change Step T c a ps at r
          cases r with
          | apply hf hi =>
              exact .theoremApp hf hi (derivesAlphaList_iff.mpr fun p hp =>
                ih (c, p) (List.mem_map_of_mem hp))
          | dummy hd hv => exact .dummy hd hv (ih _ List.mem_cons_self)
        · exact (invariant (P := fun c a => DerivesAlpha T c hyps a)
            (fun he => .alphaConv he) he).mp (ih a List.mem_cons_self)
  · intro h
    induction h using DerivesAlpha.rec
        (motive_2 := fun c hs es _ => ∀ a ∈ es,
          ((named T).saturate (read T)).Derives (hypotheses hs) (c, a)) with
    | hypothesis h => exact .hyp h
    | @theoremApp c hs i decl args inst hf hi _ ih =>
        refine .infer (.inl (.apply hf hi)) ?_
        intro p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        exact ih a ha
    | @alphaConv c hs a b he _ ih =>
        exact (named T).convert (read T)
          (Quot.sound (show renameBinder T (c, a) (c, b) from ⟨rfl, he⟩)) ih
    | dummy hd hv _ ih =>
        refine .infer (.inl (.dummy hd hv)) ?_
        intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact ih
    | nil => rename_i h; cases h
    | cons _ _ ih it =>
        rename_i p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact ih
        · exact it p h

theorem modulo_iff : Modulo T ctx hyps e ↔ DerivesAlpha T ctx hyps e :=
  ((named T).pushforward_iff (read T) (Γ := hypotheses hyps)
    (Δ := fun z => ∃ x, hypotheses hyps x ∧ read T x = z)
    (fun _ => Iff.rfl) (ctx, e)).trans saturation_iff

/-- A single trailing block of allowed temporary variables. -/
def WithDummies (T : Theory) (c : Context) (hs : List Preterm) (a : Preterm) : Prop :=
  ∃ ds : List Nat, (∀ d ∈ ds, DummyAllowedVal T d) ∧
    Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
      (c ++ ds.map Binder.bound) hs a

/-- Independently chosen suffixes for the premises combine into one.
Shift only the temporary variables of the second proof. -/
private theorem combine (hwf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    (hh : ∀ a ∈ hyps, Preterm.VarsBelow ctx.length a) {ps : List Preterm}
    (below : ∀ a ∈ ps, Preterm.VarsBelow ctx.length a)
    (proofs : ∀ a ∈ ps, WithDummies T ctx hyps a) :
    ∃ ds : List Nat, (∀ d ∈ ds, DummyAllowedVal T d) ∧
      Kernel.DerivesList T.termSignature T.definitionSignature T.theoremSignature
        (ctx ++ ds.map Binder.bound) hyps ps := by
  induction ps with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons p ps ih =>
      obtain ⟨ds, ok, d⟩ := proofs p List.mem_cons_self
      obtain ⟨es, ok', rest⟩ := ih (fun a h => below a (List.mem_cons_of_mem _ h))
        (fun a h => proofs a (List.mem_cons_of_mem _ h))
      refine ⟨ds ++ es, fun i h => (List.mem_append.mp h).elim (ok i) (ok' i), .cons ?_ ?_⟩
      · simpa only [List.map_append, List.append_assoc] using
          derives_weakenContext hwf d (es.map Binder.bound)
      · refine (derivesList_iff _ _ _ _ _ _).mpr fun a ha => ?_
        have h := derives_shiftDummies hwf hc ds es hh
          ((derivesList_iff _ _ _ _ _ _).mp rest a ha)
        rwa [shiftAbove_varsBelow (below a (List.mem_cons_of_mem _ ha))] at h

theorem literal_sound (hwf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    (hh : ∀ a ∈ hyps, Preterm.VarsBelow ctx.length a)
    (h : Literal T ctx hyps e) : WithDummies T ctx hyps e := by
  suffices go : ∀ x : (named T).Judgment, (named T).Derives (hypotheses hyps) x →
      Context.WellFormed T.sortSignature x.1 →
      (∀ a ∈ hyps, Preterm.VarsBelow x.1.length a) → WithDummies T x.1 hyps x.2 from
    go _ h hc hh
  intro x d
  induction d with
  | hyp h =>
      intro _ _
      exact ⟨[], by simp, by simpa using Kernel.Derives.hypothesis h⟩
  | @infer x ps r _ ih =>
      rcases x with ⟨c, a⟩
      change Step T c a ps at r
      cases r with
      | @apply idx decl args inst hf hi =>
          intro hc hh
          have bound : ∀ p ∈ inst.hypotheses, Preterm.VarsBelow c.length p := by
            intro p hp
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
            have hk' := hi.hypotheses.length_eq ▸ hk
            have sub := (List.forall₂_iff_get.mp hi.hypotheses).2 k hk' hk
            have stmt := (tableWF_thm hwf hf).hypotheses _ (List.getElem_mem hk')
            obtain ⟨_, _, ht, _, _⟩ := stmt.substitute hi.admissible sub
            exact ht.varsBelow
          obtain ⟨ds, ok, all⟩ := combine hwf hc hh bound
            (fun p hp => ih (c, p) (List.mem_map_of_mem hp) hc hh)
          exact ⟨ds, ok, .theoremApp hf (hi.weakenContext _) all⟩
      | @dummy s a ok hv =>
          intro hc hh
          obtain ⟨info, found, ns, _⟩ := ok
          have hw := context_wf_append_bound hc found ns
          obtain ⟨ds, hd, d⟩ := ih _ List.mem_cons_self hw (fun p hp =>
            varsBelow_mono (by simp) (hh p hp))
          refine ⟨s :: ds, ?_, by simpa only [List.map_cons, List.append_assoc,
            List.singleton_append] using d⟩
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨info, found, ns, by assumption⟩
          · exact hd i hi

theorem of_kernel (hwf : tableWF T = true)
    (d : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature ctx hyps e) :
    Literal T ctx hyps e := by
  induction d using Kernel.Derives.rec
      (motive_2 := fun es _ => ∀ a ∈ es, Literal T ctx hyps a) with
  | hypothesis h => exact .hyp h
  | theoremApp hf hi _ ih =>
      refine .infer (.apply hf hi) ?_
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact ih a ha
  | conversion he _ ih =>
      rwa [← he.eq_of_no_definitions (tableWF_defFree hwf)]
  | nil => rename_i h; cases h
  | cons _ _ ih it =>
      rename_i a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact ih
      · exact it a h

/-- Literal named inference coincides with the existing kernel up to
allocation of temporary variables, including for tables with binders. -/
theorem literal_iff (hwf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    (hh : ∀ a ∈ hyps, Preterm.VarsBelow ctx.length a)
    (he : Preterm.VarsBelow ctx.length e) :
    Literal T ctx hyps e ↔ WithDummies T ctx hyps e := by
  refine ⟨literal_sound hwf hc hh, ?_⟩
  rintro ⟨ds, ok, d⟩
  clear hc hh
  induction ds generalizing ctx with
  | nil => exact of_kernel hwf (by simpa using d)
  | cons s ds ih =>
      refine .infer (.dummy (ok s List.mem_cons_self) he) ?_
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ih (ctx := ctx ++ [.bound s]) (varsBelow_mono (by simp) he)
        (fun i h => ok i (List.mem_cons_of_mem _ h)) (by simpa using d)

/-- Literal inference is equivariant under automorphisms of its context
that fix the positions reserved for future dummy variables. All hypotheses
and the entire conclusion move together. -/
theorem literal_permute_iff (hwf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    {π : Equiv.Perm Nat} (p : ContextPermutation ctx π)
    (fix : ∀ i, ctx.length ≤ i → π i = i)
    (hh : ∀ a ∈ hyps, Preterm.VarsBelow ctx.length a) (he : Preterm.VarsBelow ctx.length e) :
    Literal T ctx (hyps.map (ContextPermutation.act π)) (ContextPermutation.act π e) ↔
      Literal T ctx hyps e := by
  have hh' : ∀ a ∈ hyps.map (ContextPermutation.act π), Preterm.VarsBelow ctx.length a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact p.below (hh x hx)
  rw [literal_iff hwf hc hh' (p.below he), literal_iff hwf hc hh he]
  exact exists_congr fun ds => and_congr_right fun _ =>
    (p.append_dummies fix ds).derives_iff
      (fun a ha => varsBelow_mono (by simp) (hh a ha)) (varsBelow_mono (by simp) he)

/-- At each well-typed sort, equality in the quotient coincides with
having a common reading in the original intrinsically scoped syntax. -/
theorem read_eq_iff (hwf : tableWF T = true)
    (hc : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap) (hbij : RegBijective T B regMap)
    {a b : Preterm} {s : Nat}
    (ha : Preterm.HasType T.termSignature ctx a [] s)
    (hb : Preterm.HasType T.termSignature ctx b [] s) :
    read T (ctx, a) = read T (ctx, b) ↔
      ∃ (ms : MM0Sort T) (t : Term (signature (mm0Sig T) B.arity) Γ ms),
        ReadsTerm regMap env a ms t ∧ ReadsTerm regMap env b ms t := by
  constructor
  · intro h
    obtain ⟨ms, t, _, hr⟩ := ReadsTerm.of_hasType hwf hc hcr ha
    refine ⟨ms, t, hr, ?_⟩
    have stable : ∀ {c x y}, AlphaEq T c x y →
        (c = ctx → ReadsTerm regMap env x ms t) → c = ctx → ReadsTerm regMap env y ms t := by
      intro c x y he hx eq
      subst c
      exact AlphaEqUnder.readsTerm_left hcr.reg_some_ctx (alphaEqUnder_symm he)
        (fun _ _ _ _ => rfl) (envRel_refl hcr) (hx rfl)
    exact (invariant (P := fun c x => c = ctx → ReadsTerm regMap env x ms t)
      stable h).mp (fun _ => hr) rfl
  · intro h
    exact Quot.sound (show renameBinder T (ctx, a) (ctx, b) from
      ⟨rfl, (alphaEq_iff_readTerm_eq hwf hc hcr hbij ha hb).mpr h⟩)

/-- The image of named inference agrees with the native MM0 presentation
on well-typed judgments in the indicated context and frame. -/
theorem modulo_iff_holds {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {concl : Preterm} {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hconclTyped : Preterm.HasType T.termSignature ctx concl [] hd.val.val)
    (hreadConcl : ReadsTerm regMap env concl hd.val t) :
    Modulo T ctx hyps concl ↔
      (withHypotheses (mm0Presentation T) B hypsJ).Holds
        (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) := by
  exact modulo_iff.trans (derivesAlpha_iff_holds hwf hbnf hctxWf hground hcr hbij
    hhypsBelow hhypsTyped hhypsFA hconclTyped hreadConcl)

/-- A well-formed open MM0 question has a reading in the native
presentation. The list pairs each hypothesis occurrence with its
judgment, before any use of weakening or contraction. -/
theorem read_declaration {T : Theory} (wf : tableWF T = true)
    (nonfree : binderSortsNonFree T = true) {d : TheoremDecl}
    (checked : TheoremDecl.check T.sortSignature T.termSignature d = true)
    (ground : GroundRegular d.arguments) :
    ∃ (Δ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Δ)
      (B : Frame (mm0Sig T)) (reg : RegMap T B)
      (js : List (Judgment (mm0JudgeArity T) B))
      (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Δ hd.val),
      ctxBoundData T d.arguments = some ⟨Δ,env⟩ ∧ ctxRegularFrame T d.arguments = some ⟨B,reg⟩ ∧
      List.Forall₂ (fun h j => ∃ u, j = ⟨j.head, Δ, .cons u .nil⟩ ∧
        ReadsTerm reg env h j.head.val u) d.hypotheses js ∧
      ReadsTerm reg env d.conclusion hd.val t ∧
      ((withHypotheses (mm0Presentation T) B js).Holds
        (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd,Δ,.cons t .nil⟩) ↔
        Modulo T d.arguments d.hypotheses d.conclusion) := by
  obtain ⟨hc,hyps,conclusion⟩ := (TheoremDecl.check_iff ..).mp checked
  obtain ⟨Δ,env,B,reg,hb,hr,readCtx⟩ := ctxReading_of_wf (T := T) hc
  have scan (es : List Preterm)
      (typed : ∀ h ∈ es, Preterm.IsStatement T.sortSignature T.termSignature d.arguments h) :
      ∃ js : List (Judgment (mm0JudgeArity T) B),
        List.Forall₂ (fun h j => ∃ u, j = ⟨j.head, Δ, .cons u .nil⟩ ∧
          ReadsTerm reg env h j.head.val u) es js := by
    induction es with
    | nil => exact ⟨[],.nil⟩
    | cons h hs ih =>
      obtain ⟨js,read⟩ := ih (fun e he => typed e (List.mem_cons_of_mem _ he))
      obtain ⟨hd,t,reads,_⟩ := readJudgment_of_isStatement wf hc readCtx
        (typed h List.mem_cons_self)
      exact ⟨⟨hd,Δ,.cons t .nil⟩ :: js,.cons ⟨t,rfl,reads⟩ read⟩
  obtain ⟨js,read⟩ := scan _ hyps
  obtain ⟨_,info,typed,found,prov⟩ := conclusion
  obtain ⟨ms,t,rfl,reads⟩ := ReadsTerm.of_hasType wf hc readCtx typed
  let hd : MM0Head T := ⟨ms,info,found,prov⟩
  refine ⟨Δ,env,B,reg,js,hd,t,hb,hr,read,reads,?_⟩
  apply Iff.symm
  refine modulo_iff_holds wf nonfree hc ground readCtx
    (regBijective_of_ctxRegularFrame hr) (hd := hd) ?_ ?_ read typed reads
  · intro e he
    obtain ⟨_,_,ht,_⟩ := hyps e he
    exact ht.varsBelow
  · intro e he
    obtain ⟨s,_,ht,_⟩ := hyps e he
    exact ⟨s,ht⟩

open BindingArguments.Vacuous in
/-- No predicate on alpha classes implements even this one disjoint-variable
test on all well-typed inputs. It must be checked before passing to classes. -/
theorem hasVar_does_not_descend :
    ¬ ∃ test : Quot (renameBinder table) → Prop, ∀ a,
      Preterm.HasType table.termSignature context a [] 0 →
      (test (read table (context, a)) ↔ Preterm.HasVar context 0 a) := by
  rintro ⟨test, correct⟩
  obtain ⟨ht, ht', ha, yes, no⟩ := distinguishes
  have eq : read table (context, app 0) = read table (context, app 1) :=
    Quot.sound (show renameBinder table (context, app 0) (context, app 1) from ⟨rfl, ha⟩)
  have h := (correct _ ht).mpr yes
  rw [eq] at h
  exact no ((correct _ ht').mp h)

end Mettapedia.Languages.MM0.GSLTQuotient
