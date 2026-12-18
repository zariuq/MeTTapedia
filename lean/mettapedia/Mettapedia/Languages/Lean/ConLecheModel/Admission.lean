module

public import Mettapedia.Languages.Lean.ConLecheModel.StandardBasis
public import Mettapedia.Languages.Lean.ConLecheModel.TypedSpecSoundness

/-!
# Preserving a set model through core admission

The axiom policy is fixed to the three statements used by Lean. The default
unrestricted policy also admits an axiom of falsehood. Every step uses the
records and equations actually installed by the specification.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Lean4Lean Mettapedia.Languages.Lean.Spec
open VModel

universe u
variable {V : Type u} [SetTheory V]

variable {E : Env} {eqs : Equation → Prop} {v : VEnv} {M : VModel V}
  {pg : ProjGuardPolicy} {U : Nat}

abbrev CoreHistory (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) :=
  TypedEnvExt false pg .standard (Env.empty, fun _ => False) (E, eqs)

namespace Realization

/-- Use a semantic inhabitant of an actual declared type to extend a
model. Typing supplies all the freshness needed by `update_fresh`. -/
private theorem install {n : Lean.Name} {ty : VExpr} {v' : VEnv}
    (r : Realization E eqs v M)
    (wf : v.IsType U [] ty) (fresh : v.constants n = none)
    (add : v.addConst n ⟨U,ty⟩ = some v') (value : List Nat → V)
    (mem : ∀ ns : List Nat, ns.length = U → value ns ∈ˢ M.eval ns [] ty) :
    ∃ M' : VModel V, M'.Models v' ∧ ∀ c ls, v.contains c → M'.const c ls = M.const c ls := by
  obtain ⟨_,typed⟩ := wf
  have hc := Ordered.constClosed r.erasure.1
  have mentioned := (allConsts_of_isDefEq_aux hc.const_closed hc.defeq_closed typed (by simp)).1
  refine ⟨M.update n value,r.models.update_fresh r.erasure.1 add value mem mentioned,?_⟩
  rintro c ls ⟨a,ha⟩
  apply update_ne
  rintro rfl
  rw [fresh] at ha
  cases ha

theorem standardAxiom (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    {n : Lean.Name} {ty : Expr} {u : VLevel} (fresh : E.lookup n = none)
    (allowed : axiomAllowed .standard n false) (std : StdAxiomCanonical E n U ty)
    (typed : TypedHasType false pg E eqs U .safe [] ty (.sort u)) :
    ∃ v', ∃ M' : VModel V, Realization (E.extend (.axiomInfo n U ty false)) eqs v' M' ∧
      ∀ c ls, v.contains c → M'.const c ls = M.const c ls := by
  have safe := hist.noUnsafe (by rfl) Env.NoUnsafe.empty
  obtain ⟨t,A,ht,hA,hd⟩ := typed_erase r.erasure.2.1 typed
  simp only [toV, Option.some.injEq] at hA
  subst A
  have wf : v.IsType U [] t := ⟨_,hd⟩
  obtain ⟨v',hadd,er⟩ := r.erasure.extend_const (ci := .axiomInfo n U ty false)
    fresh ⟨by nofun,by nofun⟩ rfl ht wf
  change v.addConst n ⟨U,t⟩ = some v' at hadd
  have semantic : ∃ M' : VModel V, M'.Models v' ∧
      ∀ c ls, v.contains c → M'.const c ls = M.const c ls := by
    have mem : n ∈ [propextName, quotSoundName, choiceName] := allowed.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · obtain ⟨rfl,rfl,eq,iff⟩ := std.1 rfl
      have tEq := Option.some.inj (ht.symm.trans propext_read)
      subst t
      apply r.install wf (r.erasure.constants_none fresh) hadd (fun _ => pt)
      intro ns hn
      obtain rfl := List.length_eq_zero_iff.mp hn
      exact propext_mem M (r.basis.eq eq 1) (r.basis.iff iff)
    · obtain ⟨rfl,rfl,hq⟩ := std.2.2 rfl
      have tEq := Option.some.inj (ht.symm.trans quotSound_read)
      subst t
      have hQ : v.constants quotName = some quotConst :=
        r.erasure.2.1.const_eq (hq.2.2 _ (List.mem_cons_self ..))
          ⟨by nofun,by nofun⟩ toV_quotInfos.1 rfl
      have hMk : v.constants quotMkName = some quotMkConst :=
        r.erasure.2.1.const_eq (hq.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          ⟨by nofun,by nofun⟩ toV_quotInfos.2.2.1 rfl
      obtain ⟨q,mk⟩ := r.basis.quot hq.1
      obtain ⟨N,hn,_,keep⟩ := r.models.extend_quot_sound r.erasure.1
        (r.equality safe hq.2.1) hQ hMk q mk hadd
      exact ⟨N,hn,keep⟩
    · obtain ⟨rfl,rfl,ne⟩ := std.2.1 rfl
      have tEq := Option.some.inj (ht.symm.trans choice_read)
      subst t
      apply r.install wf (r.erasure.constants_none fresh) hadd (fun ns => choiceVal (ns.getD 0 0))
      rintro (_ | ⟨i, _ | _⟩) hn <;> simp at hn
      exact choice_mem M i (r.basis.nonempty ne i)
  obtain ⟨N,models,keep⟩ := semantic
  exact ⟨v',N,⟨er,models,r.extendBasis safe hist.ctorsPresent_of_empty fresh
    (by nofun) keep hist.quotInstalled_iff.mpr⟩,keep⟩

/-- Safe definitions and theorems both install a delta equation in the
typed specification. Use the same denotation for both. -/
theorem delta (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    {ci : ConstInfo} {value : Expr} {u : VLevel}
    (fresh : E.lookup ci.name = none) (ordinary : ¬isInductiveBlockMember ci)
    (allowed : constAllowed .safe ci) (unfolds : ci.deltaValue? = some value)
    (ty : TypedHasType false pg E eqs ci.uvars .safe [] ci.type (.sort u))
    (valT : TypedHasType false pg E eqs ci.uvars .safe [] value ci.type) :
    ∃ v', ∃ M' : VModel V, Realization (E.extend ci) eqs v' M' ∧
      ∀ c ls, v.contains c → M'.const c ls = M.const c ls := by
  obtain ⟨t,A,ht,hA,hd⟩ := typed_erase r.erasure.2.1 ty
  simp only [toV, Option.some.injEq] at hA
  subst A
  obtain ⟨b,t',hb,ht',hv⟩ := typed_erase r.erasure.2.1 valT
  rw [ht] at ht'; cases ht'
  obtain ⟨v',add,er⟩ := r.erasure.extend_delta fresh allowed unfolds ht hb ⟨u,hd⟩ hv
  let d : VDefVal := {name := ci.name, uvars := ci.uvars, type := t, value := b}
  obtain ⟨N,models,keep⟩ := r.models.extend_def (ci := d) r.erasure.1 hv add
  exact ⟨_,N,⟨er,models,r.extendBasis (hist.noUnsafe rfl Env.NoUnsafe.empty)
    hist.ctorsPresent_of_empty fresh ordinary keep hist.quotInstalled_iff.mpr⟩,keep⟩

theorem opaqueValue (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    {n : Lean.Name} {ty val : Expr} {u : VLevel} (fresh : E.lookup n = none)
    (hty : TypedHasType false pg E eqs U .safe [] ty (.sort u))
    (hval : TypedHasType false pg E eqs U .safe [] val ty) :
    ∃ v', ∃ M' : VModel V, Realization (E.extend (.opaqueInfo n U ty val false)) eqs v' M' ∧
      ∀ c ls, v.contains c → M'.const c ls = M.const c ls := by
  obtain ⟨t,A,ht,hA,hd⟩ := typed_erase r.erasure.2.1 hty
  simp only [toV, Option.some.injEq] at hA
  subst A
  obtain ⟨b,t',hb,ht',hv⟩ := typed_erase r.erasure.2.1 hval
  rw [ht] at ht'; cases ht'
  obtain ⟨v',add,er⟩ := r.erasure.extend_const (ci := .opaqueInfo n U ty val false)
    fresh ⟨by nofun,by nofun⟩ rfl ht ⟨u,hd⟩
  let d : VDefVal := {name := n, uvars := U, type := t, value := b}
  obtain ⟨N,models,keep⟩ := r.models.extend_opaque (ci := d) r.erasure.1 hv add
  exact ⟨_,N,⟨er,models,r.extendBasis (hist.noUnsafe rfl Env.NoUnsafe.empty)
    hist.ctorsPresent_of_empty fresh (by nofun) keep hist.quotInstalled_iff.mpr⟩,keep⟩

theorem quotient (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    (eq : EqInstalled E) (fresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none) :
    ∃ v', ∃ M' : VModel V, Realization E.addQuot (fun df => eqs df ∨ df = quotEqn) v' M' ∧
      ∀ c ls, v.contains c → M'.const c ls = M.const c ls := by
  have safe := hist.noUnsafe (by rfl) Env.NoUnsafe.empty
  obtain ⟨v',add,er⟩ := r.erasure.addQuot safe eq fresh
  obtain ⟨N,hn,_,q,mk,keep⟩ := r.models.extend_quot r.erasure.1 (r.equality safe eq) add
  refine ⟨_,N,⟨er,hn,r.transport safe hist.ctorsPresent_of_empty (.addQuot fresh) ?_
    keep (fun _ => ⟨q,mk⟩)⟩,keep⟩
  intro n ci h member
  rcases Env.addQuot_lookup_cases h with ⟨mem,_⟩ | old
  · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> cases member
  exact old

/-- A block encountered in a core admission history. These are the data of
the actual ordered installation, with no semantic hypothesis about the block. -/
structure Installation (E : Env) (eqs : Equation → Prop) (v : VEnv)
    (E' : Env) (eqs' : Equation → Prop) (v' : VEnv) (d : VInductDecl) : Prop where
  wf : d.WF v
  fresh : ∀ ci ∈ Block.blockInfos (InductDecl.ofV d) false, E.lookup ci.name = none
  records : E' = (Block.blockInfos (InductDecl.ofV d) false).foldl Env.extend E
  equations : eqs' = fun df => eqs df ∨ df ∈ Block.blockEqns (InductDecl.ofV d) false
  added : v.addInduct d = some v'
  erasure : IsErasure E' eqs' .safe v'

open Block

/-- All cases of standard admission other than the introduction of a block
preserve the model. In the block case recover the exact well-formed block
in the erasure, its data, equations and resulting ordered environment. -/
theorem step (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    {st : Env × (Equation → Prop)}
    (added : TypedDeclStep false pg .standard (E, eqs) st) :
    (∃ v', ∃ N : VModel V, Realization st.1 st.2 v' N ∧
        ∀ c ls, v.contains c → N.const c ls = M.const c ls) ∨
      ∃ v' d, Installation E eqs v st.1 st.2 v' d := by
  cases added with
  | addAxiom n U ty x u fresh pol std _ typed =>
    have : x = false := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (pol.2.1 h))
    subst x
    exact .inl (r.standardAxiom hist fresh pol (std rfl) typed)
  | addDef n U ty val s u fresh _ hs pol _ _ ht hv =>
    cases s with
    | «partial» => cases pol rfl
    | «unsafe» => exact absurd rfl hs
    | safe => exact .inl (r.delta (ci := .defnInfo n U ty val .safe) (u := u) hist fresh
        (by nofun) ⟨by nofun,by nofun⟩ rfl ht hv)
  | addThm n U ty val u fresh _ _ _ ht _ hv =>
    exact .inl (r.delta (ci := .thmInfo n U ty val) (u := u) hist fresh
      (by nofun) ⟨by nofun,by nofun⟩ rfl ht hv)
  | addOpaque n U ty val x u fresh _ pol _ ht hv =>
    have : x = false := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (pol h))
    subst x
    exact .inl (r.opaqueValue hist fresh ht hv)
  | addQuot _ eq fresh => exact .inl (r.quotient hist eq fresh)
  | addMutual _ s _ _ hs pol =>
    cases s with
    | safe => exact absurd rfl hs
    | «unsafe» => cases pol.1 rfl
    | «partial» => cases pol.2 rfl
  | addInductive x decl pol _ fresh nd wf =>
    have : x = false := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (pol h))
    subst x
    obtain ⟨d,hd,good⟩ := (blockWF_core_iff (isUnsafe := false) r.erasure
      (fun ci hci => fresh ci (typeInfos_sublist _ _ ci hci)) (typeInfos_nodup nd)).mp wf
    have same : blockInfos decl false = blockInfos (InductDecl.ofV d) false := by
      rw [← blockInfos_strip decl false, hd]
    have eq : blockEqns decl false = blockEqns (InductDecl.ofV d) false := by
      rw [← blockEqns_strip decl false, hd]
    rw [same] at fresh nd
    simp only [same,eq]
    obtain ⟨v',hadd⟩ := addInduct_isSome (venv := v) (decl := d)
      (by rw [← blockInfos_names_ofV _ false]; exact nd) (fun c hc => by
        obtain ⟨ci,hci,hn,-⟩ := blockInfos_cover_ofV d false c hc
        rw [← hn]
        exact r.erasure.constants_none (fresh ci hci))
    exact .inr ⟨v',d,good,fresh,rfl,rfl,hadd,
      IsErasure.addInductive (isUnsafe := false) r.erasure fresh good hadd⟩

/-- An installation with concrete denotations for the new constants and
equations extends the model. Earlier terms retain their evaluations. -/
theorem extendBlock (r : Realization E eqs v M)
    {E' : Env} {eqs' : Equation → Prop} {v' : VEnv} {d : VInductDecl}
    (i : Installation E eqs v E' eqs' v' d) (N : VModel V)
    (keep : ∀ c ls, v.contains c → N.const c ls = M.const c ls)
    (basis : Basis E' N)
    (constants : ∀ c ∈ allConsts d, ∀ ls : List Nat, ls.length = c.2.uvars →
      N.const c.1 ls ∈ˢ N.eval ls [] c.2.type)
    (equations : ∀ df ∈ d.iotaRules ++ d.etaRules, ∀ ls : List Nat, ls.length = df.uvars →
      N.eval ls [] df.lhs = N.eval ls [] df.rhs) :
    Realization E' eqs' v' N := by
  have hc := Ordered.constClosed r.erasure.1
  have unchanged {e : VExpr} (he : AllConsts v.contains e) (ls : List Nat) :
      N.eval ls [] e = M.eval ls [] e := by
    exact eval_congr_const (allConsts_mono (fun c h ls => keep c ls h) he) []
  obtain ⟨consts,eqns⟩ := addInduct_exact i.added
  refine ⟨i.erasure,⟨?_,?_⟩,basis⟩
  · intro c ci found ls len
    rcases consts found with old | new
    · rw [keep _ _ ⟨_,old⟩, unchanged (hc.const_closed old) ls]
      exact r.models.const_mem old ls len
    · exact constants (c,ci) new ls len
  · intro df found ls len
    rcases eqns found with old | new
    · obtain ⟨a,b,_⟩ := hc.defeq_closed old
      rw [unchanged a ls,unchanged b ls]
      exact r.models.defeq_eq old ls len
    · exact equations df new ls len

/-- Local checking of new constants and equations suffices for the whole
environment. The interpretation may change only at the installed names.
Basis obligations arise only at a newly installed standard block. -/
theorem installValues (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    {E' : Env} {eqs' : Equation → Prop} {v' : VEnv} {d : VInductDecl}
    (i : Installation E eqs v E' eqs' v' d) (N : VModel V)
    (unchanged : ∀ c ∉ (allConsts d).map Prod.fst, ∀ ls, N.const c ls = M.const c ls)
    (eq : eqName ∈ (allConsts d).map Prod.fst → EqInstalled E' →
      ∀ u, N.const eqName [u] = eqVal [u])
    (iff : iffName ∈ (allConsts d).map Prod.fst → IffInstalled E' → N.const iffName [] = iffVal)
    (ne : nonemptyName ∈ (allConsts d).map Prod.fst → NonemptyInstalled E' →
      ∀ u, N.const nonemptyName [u] = nonemptyVal u)
    (constants : ∀ c ∈ allConsts d, ∀ ls : List Nat, ls.length = c.2.uvars →
      N.const c.1 ls ∈ˢ N.eval ls [] c.2.type)
    (equations : ∀ df ∈ d.iotaRules ++ d.etaRules, ∀ ls : List Nat, ls.length = df.uvars →
      N.eval ls [] df.lhs = N.eval ls [] df.rhs) :
    Realization E' eqs' v' N ∧ ∀ c ls, v.contains c → N.const c ls = M.const c ls := by
  have keep : ∀ c ls, v.contains c → N.const c ls = M.const c ls := by
    rintro c ls ⟨ci,hc⟩
    refine unchanged c ?_ ls
    rintro mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,hk,hname,-⟩ := blockInfos_cover_ofV d false p hp
    have old := r.erasure.constants_none (i.fresh k hk)
    rw [hname,hc] at old
    contradiction
  have le : E.LE E' := by
    rw [i.records]
    exact .foldl_extend i.fresh (blockInfos_nodup false i.added)
  have inserted {n ci} (fresh : E.lookup n = none) (look : E'.lookup n = some ci) :
      n ∈ (allConsts d).map Prod.fst := by
    rw [i.records] at look
    rw [← blockInfos_names_ofV _ false]
    rcases Env.lookup_foldl_extend look with ⟨h,rfl⟩ | h
    · exact List.mem_map_of_mem h
    · rw [fresh] at h; contradiction
  refine ⟨r.extendBlock i N keep ?_ constants equations,keep⟩
  apply r.enlarge (hist.noUnsafe rfl Env.NoUnsafe.empty) hist.ctorsPresent_of_empty le keep
  · intro hn he
    apply eq _ he
    obtain ⟨_,_,_,_,_,_,_,_,ht,_⟩ := he
    exact inserted hn ht
  · exact fun hn hi => iff (inserted hn hi.1) hi
  · exact fun hn hi => ne (inserted hn hi.1) hi
  · intro hi
    rw [i.records, Env.quotInit_foldl_extend] at hi
    exact r.keepQuot keep hist.quotInstalled_iff.mpr hi

/-- Assemble the installation from a fresh well-formed block in the erasure. -/
theorem installImage (r : Realization E eqs v M) {d : VInductDecl}
    (wf : d.WF v) (nd : ((blockInfos (InductDecl.ofV d) false).map ConstInfo.name).Nodup)
    (fresh : ∀ ci ∈ blockInfos (InductDecl.ofV d) false, E.lookup ci.name = none) :
    ∃ v', Installation E eqs v ((blockInfos (InductDecl.ofV d) false).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV d) false) v' d := by
  obtain ⟨v',hadd⟩ := addInduct_isSome (venv := v) (decl := d)
    (by rw [← blockInfos_names_ofV _ false]; exact nd) (fun c hc => by
      obtain ⟨ci,hci,hn,-⟩ := blockInfos_cover_ofV d false c hc
      rw [← hn]
      exact r.erasure.constants_none (fresh ci hci))
  exact ⟨v',wf,fresh,rfl,rfl,hadd,
    IsErasure.addInductive (isUnsafe := false) r.erasure fresh wf hadd⟩

#print axioms step
#print axioms extendBlock

#print axioms standardAxiom
#print axioms delta
#print axioms opaqueValue
#print axioms quotient
end Realization

end Mettapedia.Languages.Lean.ConLecheModel
