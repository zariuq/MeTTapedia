module

public import Mettapedia.Languages.Lean.Spec.Versions.MajorFamily
public import Mettapedia.Languages.Lean.Spec.Versions.PhaseFormation
public import Mettapedia.Languages.Lean.Spec.Versions.Opacity

/-!
# Checked signatures of reconstructed inductive blocks

A block supplies reconstructed type and constructor records and the
exported recursor records. Check the common formation and positivity
judgments, then check every record against the selected layout and
type the recursor signatures before any recursor has been installed.
The explicit feature list includes the types introduced by nesting.

The installed result here is a signature. It grants no computation or
eta equations to later declarations. On the earlier profile a separate
theorem derives the full declaration step with its equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Layout

open Block Recursors Check
open _root_.Lean (DefinitionSafety Name)

/-- The records available when checking the type of the recursor. -/
def data (d : InductDecl) (u : Bool) :=
  typeInfos d u ++
  (d.ctors.filter (·.1 < d.norig)).map fun p => ctorInfo d u p.1 p.2

def same : List ConstInfo → List ConstInfo → Bool
  | [],[] => true
  | x :: xs,y :: ys => Check.ConstInfo.eqB x y && same xs ys
  | _,_ => false

theorem same_iff {xs ys : List ConstInfo} : same xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [same]
  | cons _ xs ih => cases ys <;> simp [same,Check.ConstInfo.eqB_iff,ih]

structure Request where
  d : InductDecl
  isUnsafe : Bool
  explicit : Option (List Features)
  base : List ConstInfo
  recs : List ConstInfo

abbrev Permissions := Name → Option Features

def Request.lookup (r : Request) (n : Name) : Option Features :=
  let named := (r.d.types.take r.d.norig).zip (r.explicit.getD [])
  (named.find? fun p => nameEqB p.1.name n).map Prod.snd

def Request.extend (r : Request) (previous : Permissions) : Permissions :=
  fun n => (r.lookup n).orElse fun _ => previous n

namespace Request

def records (r : Request) := r.base ++ r.recs
def safety (r : Request) : DefinitionSafety := if r.isUnsafe then .unsafe else .safe

theorem marked (r : Request) : decide (r.safety = .unsafe) = r.isUnsafe := by
  unfold safety
  cases r.isUnsafe <;> rfl

def before (r : Request) (E : Env) := r.base.foldl Env.extend E
def after (r : Request) (E : Env) := r.records.foldl Env.extend E

/-- The expected list of records stated directly in terms of the two
policies. A missing or extraneous feature list changes the result. -/
def Matches (v : Revision) (r : Request) : Prop :=
  r.base = data r.d r.isUnsafe ∧
  match v with
  | .v436 =>
    r.explicit = none ∧ r.d.types ≠ [] ∧
    r.recs = (List.range r.d.ntypes).map (recInfo r.d r.isUnsafe)
  | .v438 =>
    ∃ a more, r.explicit = some (a::more) ∧ Features.Declared r.d (a::more) ∧
      r.recs = (List.range r.d.ntypes).map ((declared a).record r.d r.isUnsafe)

def tagged (r : Request) : List (Name × Equation) :=
  match r.explicit with
  | some (a::_) => (declared a).tagged r.d r.isUnsafe
  | _ => []

/-- A missing permission cannot authorize reduction. -/
def usable (index : Permissions) (p : Name × Equation) :=
  (index p.1).any Features.large

def active (r : Request) (index : Permissions) :=
  r.tagged.filter (usable index)

def published (r : Request) (index : Permissions) :=
  (r.active index).map Prod.snd

def known (r : Request) (index : Permissions) : Bool :=
  r.tagged.all fun p => (index p.1).isSome

/-- All generated rules, including those inactive at this signature. -/
def computations (r : Request) : List Equation :=
  match r.explicit with
  | some (a::_) => (declared a).equations r.d r.isUnsafe
  | _ => []

theorem all_tagged (r : Request) : r.tagged.map Prod.snd = r.computations := by
  unfold tagged computations
  split
  · exact erase_tags ..
  · rfl

theorem member {r : Request} {index : Permissions} {p : Name × Equation}
    (m : p ∈ r.active index) : p.2 ∈ r.computations := by
  rw [← all_tagged]
  exact List.mem_map_of_mem (List.mem_filter.mp m).1

theorem stable {r : Request} {index later : Permissions}
    (yes : r.known index)
    (keep : ∀ ⦃n f⦄, index n = some f → later n = some f) :
    r.known later ∧ r.active later = r.active index := by
  have same (p) (m : p ∈ r.tagged) : later p.1 = index p.1 := by
    obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp yes p m)
    exact (keep found).trans found.symm
  exact ⟨List.all_eq_true.mpr fun p m => by rw [same p m]; exact List.all_eq_true.mp yes p m,
    List.filter_congr fun p m => by simp only [usable,same p m]⟩

theorem no_small {r : Request} {a : Features} {tail : List Features}
    (explicit : r.explicit = some (a::tail)) (small : a.large = false) : r.computations = [] := by
  rw [computations,explicit]
  exact small_empty _ small _

def agrees (v : Revision) (r : Request) : Bool :=
  same r.base (data r.d r.isUnsafe) &&
  (generate r.d v r.explicit r.isUnsafe).any (same r.recs)

theorem agrees_iff {v : Revision} {r : Request} : agrees v r = true ↔ Matches v r := by
  rw [agrees,Matches.eq_def,Bool.and_eq_true,same_iff]
  apply and_congr_right
  intro _
  cases v with
  | v436 =>
    cases ex : r.explicit with
    | none =>
      by_cases empty : r.d.types = []
      · simp [generate,Features.select,empty]
      · simp [generate_legacy _ empty,same_iff,empty]
    | some => simp [generate,Features.select]
  | v438 =>
    cases ex : r.explicit with
    | none => simp [generate,Features.select]
    | some flags =>
      cases flags with
      | nil => simp [generate,Features.select,Features.decideBlock]
      | cons a more =>
        by_cases ok : Features.Declared r.d (a::more)
        · simp [generate_declared _ _ _ _ ok,same_iff,and_assoc,ok]
        · simp [generate,Features.select,Features.decideBlock_iff,and_assoc,ok]

theorem legacy_records {r : Request} (ok : Matches .v436 r) :
    r.records = blockInfos r.d r.isUnsafe := by
  rw [records,ok.1,ok.2.2.2]
  rfl

end Request

open Request

variable {v : Revision} {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Env}
    {eqs : Equation → Prop} {eqL : List Equation} {fuel : Nat} {r : Request}

/-- An earlier container must supply the actual signatures and the
equations of the requested elimination policy. A small revised
recursor has no iota rule to look up. -/
def Resident (index : Permissions) (v : Revision) (E : Env) (eqs : Equation → Prop) (s : DefinitionSafety)
    (d : InductDecl) : Prop :=
  match v with
  | .v436 => Block.InEnvOf E eqs s d
  | .v438 => ∃ r : Request, r.d = d ∧ Matches .v438 r ∧
      (∀ ci ∈ r.records, E.lookup ci.name = some ci ∧ constAllowed s ci) ∧
      r.known index ∧ ∀ df ∈ r.published index, eqs df ∧ eqAllowed s df

theorem Resident.monotone {index : Permissions} {s : DefinitionSafety} {d : InductDecl} {F : Env} {es : Equation → Prop}
    (h : Resident index v E eqs s d) (growth : E.LE F) (laws : ∀ df, eqs df → es df) :
    Resident index v F es s d := by
  cases v with
  | v436 => exact Block.InEnvOf.mono growth laws h
  | v438 =>
    obtain ⟨entry,same,shape,records,known,registered⟩ := h
    exact ⟨entry,same,shape,fun ci m =>
      ⟨growth.lookup (records ci m).1,(records ci m).2⟩,
      known,fun df m => ⟨laws df (registered df m).1,(registered df m).2⟩⟩

/-- Formation uses the original type formers. A recursor's type may
use the constructors, but no recursor from this declaration. The
block is laid out as the kernel lays it out: the parameters written in
the first type, auxiliary type formers in whole groups. -/
structure Verified (v : Revision) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (E : Env)
    (eqs : Equation → Prop) (r : Request) (index : Permissions := fun _ => none) : Prop where
  matchesProfile : Matches v r
  permitted : r.isUnsafe = true → policy.allowUnsafe = true
  fresh : ∀ ci ∈ r.records, E.lookup ci.name = none
  distinct : (r.records.map ConstInfo.name).Nodup
  reserved : ∀ ci ∈ r.records, isQuotFamily ci.name = false
  formed : Formation v (typedJ true pg (v.visible E) eqs r.safety)
    (Resident index v (v.visible E) eqs r.safety)
    (typedJ true pg ((typeInfos r.d r.isUnsafe).foldl Env.extend (v.visible E)) eqs r.safety) r.d r.isUnsafe
  laid : LaidOut (Resident index v (v.visible E) eqs r.safety) r.d
  recursors : ∀ ci ∈ r.recs, ci.type.LevelWF ci.uvars ∧
    ∃ level, TypedHasType true pg (r.before (v.visible E)) eqs ci.uvars r.safety [] ci.type (.sort level)

/-- Failure may represent insufficient fuel. Only success is used. -/
def verify (v : Revision) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (E : Env)
    (eqL : List Equation) (fuel : Nat) (r : Request) : Bool :=
  let earlier := v.visible E
  let withTypes := (typeInfos r.d r.isUnsafe).foldl extendN earlier
  let withData := r.base.foldl extendN earlier
  agrees v r && (!r.isUnsafe || policy.allowUnsafe) &&
  r.records.all (fun ci => !quotNameB ci.name && (E.lookup ci.name).isNone) &&
  namesNodupB (r.records.map ConstInfo.name) && parametersB r.d &&
  Check.checkB true pg earlier withTypes eqL r.safety fuel r.d &&
  r.recs.all fun ci => levelWFB ci.uvars ci.type &&
    (sortChecked true pg withData eqL [] ci.uvars r.safety fuel ci.type).isSome

theorem verify_sound (laws : ∀ df ∈ eqL, eqs df)
    (ok : verify v pg policy E eqL fuel r = true) : Verified v pg policy E eqs r := by
  simp only [verify,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,Option.isNone_iff_eq_none,
    agrees_iff,List.all_eq_true,Option.isSome_iff_exists,extendN_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨agree,allowed⟩,names⟩,distinct⟩,written⟩,formation⟩,recs⟩ := ok
  refine ⟨agree,fun unsafeMode => allowed.resolve_left (by simp [unsafeMode]),
    fun ci h => (names ci h).2,nodup_of_namesNodupB distinct,
    fun ci h => (isQuotFamily_eq ci.name).trans (names ci h).1,
    (Formation.ordinary v (ordinary_of_check formation)).mpr
      (by
        simpa only [r.marked] using
          Check.checkB_wf laws formation (Resident (fun _ => none) v (v.visible E) eqs r.safety)),
    .ordinary (ordinary_of_check formation) written (Check.checkB_uniform formation),?_⟩
  intro ci h
  obtain ⟨scope,u,checked⟩ := recs ci h
  exact ⟨levelWF_of_B scope,u,sortChecked_sound (arithL := []) laws (fun _ m => nomatch m) checked⟩

namespace Verified

variable {index : Permissions}

theorem grows (h : Verified v pg policy E eqs r index) : E.LE (r.after E) :=
  Env.LE.foldl_extend h.fresh h.distinct

theorem present (h : Verified v pg policy E eqs r index) {ci : ConstInfo} (mem : ci ∈ r.records) :
    (r.after E).lookup ci.name = some ci :=
  Env.lookup_foldl_extend_of_mem h.distinct mem

theorem legacy (h : Verified .v436 pg policy E eqs r index) :
    TypedDeclStep true pg policy (E,eqs)
      (r.after E,fun df => eqs df ∨ df ∈ blockEqns r.d r.isUnsafe) := by
  have shape := legacy_records h.matchesProfile
  have fresh := h.fresh
  have names := h.distinct
  have allowed := h.reserved
  rw [shape] at fresh names allowed
  rw [after,shape]
  exact .addInductive _ _ h.permitted allowed fresh names h.formed h.laid

private theorem base_member (h : Verified v pg policy E eqs r index) {ci : ConstInfo} (mem : ci ∈ r.base) :
    ci ∈ blockInfos r.d r.isUnsafe := by
  rw [h.matchesProfile.1] at mem
  exact List.mem_append_left _ mem

private theorem recursor_no_value (h : Verified v pg policy E eqs r index) (ci : ConstInfo)
    (mem : ci ∈ r.recs) : ci.deltaValue? = none := by
  have shape := h.matchesProfile.2
  cases v with
  | v436 =>
    rw [shape.2.2] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  | v438 =>
    obtain ⟨_,_,_,_,eq⟩ := shape
    rw [eq] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl

private theorem visible_closed (v : Revision) (previous : EnvClosed E eqs) :
    EnvClosed (v.visible E) eqs := by
  cases v with
  | v436 => exact previous
  | v438 => exact previous.hideProofs

/-- All indices, fields and family applications are in scope before
the recursor declarations are made available. -/
theorem scope (h : Verified v pg policy E eqs r index) (previous : EnvClosed E eqs) :
    r.d.Scoped := by
  have visible := visible_closed v previous
  have wf := h.formed
  have heads := visible.foldl_extend (wf.typeInfos_closed (typedJ_closed visible) r.isUnsafe)
    (fun ci m => blockInfos_noDelta _ _ ci (typeInfos_sublist _ _ ci m))
  have sub : (typeInfos r.d r.isUnsafe).Sublist r.records := by
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    rw [h.matchesProfile.1]
    exact List.sublist_append_left _ _
  have growth : (v.visible E).LE ((typeInfos r.d r.isUnsafe).foldl Env.extend (v.visible E)) := by
    apply Env.LE.foldl_extend _ (h.distinct.sublist (sub.map ConstInfo.name))
    intro ci m
    have old := h.fresh ci (sub.subset m)
    cases v with
    | v436 => exact old
    | v438 => simp [Revision.visible,Env.hideProofs,old]
  have joint := wf.together (fun _ _ _ _ _ h => TypedDefEq.ofView (Env.View.of_le growth) (fun _ => id) h)
  exact joint.scoped (typedJ_closed heads) (typedJ_closed heads)

/-- Closure of every stored signature follows from formation, prior
to adding any of the new computation rules to the equation set. -/
theorem closed (h : Verified v pg policy E eqs r index) (previous : EnvClosed E eqs) :
    EnvClosed (r.after E) eqs := by
  have visible := visible_closed v previous
  have scope := h.scope previous
  have domain (ci) (m : ci ∈ r.base) :=
    scope.blockInfos_closed r.isUnsafe ci (h.base_member m)
  have inert (ci) (m : ci ∈ r.base) :=
    blockInfos_noDelta r.d r.isUnsafe ci (h.base_member m)
  have withData := visible.foldl_extend domain inert
  rw [after,records,List.foldl_append]
  apply (previous.foldl_extend domain inert).foldl_extend _ h.recursor_no_value
  intro ci m
  obtain ⟨_,_,typed⟩ := h.recursors ci m
  exact (closed_of_typed withData typed).1

end Verified

end Mettapedia.Languages.Lean.Spec.Revision.Layout
