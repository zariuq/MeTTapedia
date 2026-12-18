module

public import Mettapedia.GSLT.Compilation.Correctness.DependentReplay
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstantRenamingTransport

/-!
# Interpreting dependent judgments by contextual calls

An interpretation gives a target call in the open argument telescope
of each source judgment. Its later fields can use every earlier field.
Substitution therefore interprets a call at any ambient context, and
composition substitutes one open call into another. A checked constant
renaming transports the underlying object theory at the same time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality (RulesRenaming)
open FormationSensitive (ContextFormation)
open DependentFormation (Answers)

variable {ds ts us vs : Signature} {n m k : Nat} {L K J : Language}

structure Templates (ds ts : Signature) where
  names : DeclName → DeclName
  body : (i : Fin ds.length) → Call ts (ds.get i).count

namespace Templates

variable (f : Templates ds ts)

def arguments (σ : Assignment n m) : Assignment n m :=
  fun i => (σ i).mapConst f.names

def call (q : Call ds n) : Call ts n :=
  (f.body q.index).atSub (f.arguments q.values)

def request (q : Request ds) : Request ts :=
  ⟨q.depth,q.context.mapConst f.names,q.assumptions.map f.call,f.call q.goal⟩

theorem atSub (σ : Assignment n m) (q : Call ds n) :
    f.call (q.atSub σ) = (f.call q).atSub (f.arguments σ) := by
  unfold call Call.atSub arguments
  simp only [Tm.mapConst_subst,subst_comp]

theorem weaken (q : Call ds n) : f.call q.weaken = (f.call q).weaken := by
  unfold call Call.atSub Call.weaken arguments
  simp only [Tm.mapConst_rename,rename_subst]

theorem lift (σ : Assignment n m) :
    f.arguments (liftSub σ) = liftSub (f.arguments σ) :=
  Tm.mapConst_liftSub f.names σ

def identity (ds : Signature) : Templates ds ds := ⟨fun x => x,fun i => ⟨i,ids⟩⟩

def thenMap (g : Templates ts us) : Templates ds us :=
  ⟨fun x => g.names (f.names x),fun i => g.call (f.body i)⟩

theorem identity_call (q : Call ds n) : (identity ds).call q = q := by
  cases q
  simp [call,identity,Call.atSub,arguments,ids]

theorem identity_request (q : Request ds) : (identity ds).request q = q := by
  have h : (identity ds).call (n := q.depth) = id := funext identity_call
  simp only [request,h,id_eq,List.map_id_fun]
  simp [identity]

theorem composite (g : Templates ts us) (q : Call ds n) :
    (f.thenMap g).call q = g.call (f.call q) := by
  change (g.call (f.body q.index)).atSub ((f.thenMap g).arguments q.values) =
    g.call ((f.body q.index).atSub (f.arguments q.values))
  rw [g.atSub]
  unfold thenMap arguments
  simp only [Tm.mapConst_mapConst]

theorem composite_request (g : Templates ts us) (q : Request ds) :
    (f.thenMap g).request q = g.request (f.request q) := by
  simp only [request,thenMap, List.map_map,Function.comp_def,Ctx.mapConst_mapConst]
  exact congrArg₂ (Request.mk q.depth _) (List.map_congr_left (fun x _ => f.composite g x))
    (f.composite g q.goal)

theorem generic_call (i : Fin ds.length) :
    f.call (⟨i,ids⟩ : Call ds (ds.get i).count) = f.body i := by
  have h : f.arguments (ids (n := (ds.get i).count)) = ids := rfl
  simp only [call,h,Call.atSub,subst_ids]

theorem ext {g : Templates ds ts} (symbols : f.names = g.names)
    (calls : ∀ {k} (q : Call ds k), f.call q = g.call q) : f = g := by
  have bodies : f.body = g.body := by
    funext i
    exact (f.generic_call i).symm.trans ((calls _).trans (g.generic_call i))
  cases f; cases g
  cases symbols; cases bodies
  rfl

theorem identity_left : (identity ds).thenMap f = f := by
  apply ext
  · rfl
  intro k q
  rw [composite,identity_call]

theorem identity_right : f.thenMap (identity ts) = f := by
  apply ext
  · rfl
  intro k q
  rw [composite,identity_call]

theorem associative (g : Templates ts us) (h : Templates us vs) :
    (f.thenMap g).thenMap h = f.thenMap (g.thenMap h) := by
  apply ext
  · rfl
  intro k q
  simp only [composite]

end Templates

/-- All input and output slots are checked at the same substitution.
In particular swapping a vector and its length generally changes
the type required of the second field. -/
structure Typed (f : Templates L.judgments K.judgments) : Prop where
  constants : RulesRenaming (rules L.entry) (rules K.entry) f.names
  fields : ∀ i, FormationSensitive.CtxMor (rules K.entry)
    (K.judgments.get (f.body i).index).telescope
    ((L.judgments.get i).telescope.mapConst f.names) (f.body i).values

theorem typedSubstitution {e : Entry} {Γ : Context n} {Δ : Context m} {Ξ : Context k}
    {σ : Assignment n m} {τ : Assignment m k}
    (before : FormationSensitive.CtxMor (rules e) Γ Δ σ)
    (after : FormationSensitive.CtxMor (rules e) Δ Ξ τ) :
    FormationSensitive.CtxMor (rules e) Γ Ξ (fun i => subst τ (σ i)) := by
  intro i
  simpa only [subst_comp] using (before i).substitute after

namespace Typed

variable {f : Templates L.judgments K.judgments}

theorem fields_at (h : Typed (L := L) (K := K) f)
    {q : Call L.judgments n} {Γ : Context n}
    (seen : FormationSensitive.CtxMor (rules L.entry) (L.judgments.get q.index).telescope Γ q.values) :
    FormationSensitive.CtxMor (rules K.entry) (K.judgments.get (f.call q).index).telescope
      (Γ.mapConst f.names) (f.call q).values :=
  typedSubstitution (h.fields q.index) (seen.mapConst h.constants)

theorem requirements (h : Typed (L := L) (K := K) f)
    {q : Call L.judgments n} {Γ : Context n}
    (seen : Valid L.entry (q.requirements Γ)) :
    Valid K.entry ((f.call q).requirements (Γ.mapConst f.names)) := by
  obtain ⟨valid,typed⟩ := (slots_iff _ _ _ _).mp seen
  exact (slots_iff _ _ _ _).mpr ⟨valid.mapConst h.constants,h.fields_at typed⟩

theorem guards (h : Typed (L := L) (K := K) f) {q : Request L.judgments}
    (seen : Valid L.entry q.guards) : Valid K.entry (f.request q).guards := by
  have fields : Valid L.entry (q.goal.requirements q.context) :=
    fun z mem => seen z (List.mem_append_right _ mem)
  intro x mem
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨_,mapped,xmem⟩ := List.mem_flatMap.mp left
    obtain ⟨j,old,rfl⟩ := List.mem_map.mp mapped
    have localCheck : Valid L.entry (j.requirements q.context) :=
      fun z p => seen z (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,old,p⟩))
    exact h.requirements localCheck _ xmem
  · exact h.requirements fields _ right

theorem identity (L : Language) :
    Typed (L := L) (K := L) (Templates.identity L.judgments) := by
  constructor
  · exact ⟨fun p => p,fun p => p,fun p => p,fun p => p,fun p => p,
      fun known => by simpa [Templates.identity] using known,
      fun step => by simpa [Templates.identity] using step⟩
  · intro i j
    simpa [Templates.identity,ids] using
      (FormationSensitive.Typing.var (R := rules L.entry) (Γ := (L.judgments.get i).telescope) j)

theorem compose {g : Templates K.judgments J.judgments}
    (first : Typed (L := L) (K := K) f) (second : Typed (L := K) (K := J) g) :
    Typed (L := L) (K := J) (f.thenMap g) := by
  constructor
  · refine ⟨fun h => second.constants.headTyping (first.constants.headTyping h),
      fun h => second.constants.isUniverse (first.constants.isUniverse h),
      fun h => second.constants.join (first.constants.join h),
      fun h => second.constants.cumulative (first.constants.cumulative h),
      fun h => second.constants.headEq (first.constants.headEq h),?_,?_⟩
    · intro a t h
      simpa only [Templates.thenMap,Tm.mapConst_mapConst] using
        second.constants.constantType (first.constants.constantType h)
    · intro n a b h
      simpa only [Templates.thenMap,Tm.mapConst_mapConst] using
        second.constants.computation (first.constants.computation h)
  · intro i
    simpa only [Templates.thenMap,Ctx.mapConst_mapConst] using
      second.fields_at (q := f.body i) (first.fields i)

end Typed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Templates.associative
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Typed.requirements
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Typed.compose
