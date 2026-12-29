module

public import Mettapedia.Languages.Lean.Spec.RecursorFormation
public import Mettapedia.Languages.Lean.Spec.Versions.MinorSelection

/-!
# Applying a recursor at dependent indices

A result indexed by the major argument is kept abstract until that
argument is supplied. The index variables and the major variable are
distinct even when all of their types agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorApplication

open Expr Lean4Lean Revision
open Recursors (Policy)
open RecursorProducts (applied fresh)
open MotiveTyping (base indices variableAt major)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {r : Layout.Request} {s : DefinitionSafety}
    {d : InductDecl} {p : Policy} {Γ Δ xs ys args : List Expr}
    {i j k n U : Nat} {x f g q : Expr}

def dependent (xs : List Expr) (f g : Expr) :=
  forallTel xs (.forallE (applied xs.length f) (fresh (applied xs.length g)))

theorem shift (xs : List Expr) (f g : Expr) (n : Nat) :
    (dependent xs f g).liftN n = dependent (liftTel n 0 xs) (f.liftN n) (g.liftN n) := by
  rw [dependent,dependent,length_liftTel,TelescopeMovement.lift_products,Nat.zero_add,
    liftN,MotiveTyping.move,fresh,fresh,liftN,liftN_bvar_lt (Nat.succ_pos _),
    liftN_liftN_comm _ 1 n 0 _ (Nat.zero_le _),MotiveTyping.move]

theorem put (args : List Expr) (A M : Expr) :
    (Expr.forallE A (fresh M)).substArgs args =
      .forallE (A.substArgs args) (fresh (M.substArgs args)) := by
  induction args generalizing A M with
  | nil => rfl
  | cons x args ih =>
    rw [substArgs_cons,inst,fresh,inst,inst_bvar_lt (Nat.succ_pos _),
      ← liftN_inst_lo M x 1 0 _ (Nat.zero_le _),substArgs_cons,substArgs_cons]
    exact ih _ _

/-- After supplying the index telescope, the function still expects
one argument. Substitution of this argument gives the same motive
applied to the same indices and element. -/
theorem apply (fn : familyJ t s U Γ q q (dependent xs f g))
    (ok : (familyJ t s).ArgsWF U Γ args xs)
    (value : familyJ t s U Γ x x (f.appN args)) :
    familyJ t s U Γ ((q.appN args).app x) ((q.appN args).app x) ((g.appN args).app x) := by
  have filled := TelescopeMovement.apply_arguments fn ok
  have size := TelescopeMovement.count ok
  rw [← size,put,MotiveTyping.replace,MotiveTyping.replace] at filled
  have atPoint := Derives.appDF filled value
  rw [fresh,inst,inst_lift_self,inst_bvar_self,liftN_zero] at atPoint
  exact atPoint

theorem form (d : InductDecl) (p : Policy) (i : Nat) :
    major d p i =
      dependent (liftTel (d.ntypes+d.nminors) 0 (indices d p i))
        ((base d p i).liftN (d.ntypes+d.nminors)) (variableAt d i d.nminors) := by
  rw [major,dependent,length_liftTel,← MotiveTyping.at_binders,variableAt,
    RecursorProducts.final_application,← Nat.add_assoc,
    show d.ntypes+d.nminors+(indices d p i).length =
      (indices d p i).length+d.nminors+d.ntypes by omega]

theorem opened (d : InductDecl) (p : Policy) (i n : Nat) :
    (major d p i).liftN n =
      dependent (liftTel (n+(d.ntypes+d.nminors)) 0 (indices d p i))
        ((base d p i).liftN (n+(d.ntypes+d.nminors))) (variableAt d i (n+d.nminors)) := by
  rw [form,shift,TelescopeSegments.merge _ _ _ _ _ (by omega) (by omega),
    liftN_liftN_merge _ _ _ _ _ (by omega) (by omega),Nat.add_comm (d.ntypes+d.nminors) n,
    variableAt,variableAt,liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
    show d.nminors+(d.ntypes-1-i)+n=n+d.nminors+(d.ntypes-1-i) by omega]

theorem parameters (d : InductDecl) (p : Policy) (i : Nat) :
    p.signature d i = forallTel (p.prefixTel d) (major d p i) := by
  rw [Policy.signature,forallTel_append]
  rfl

theorem consecutive (start n m : Nat) :
    bvarsFrom start (n+m) = bvarsFrom (start+m) n ++ bvarsFrom start m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,bvarsFrom_succ,ih,bvarsFrom_succ,List.cons_append,
      show start + (n+m) = start+m+n by omega]

def name (d : InductDecl) (p : Policy) (i : Nat) :=
  Expr.const (d.recNameOf i) (VLevel.params (p.arity d))

theorem head (d : InductDecl) (p : Policy) (i n : Nat) :
    ((applied (p.prefixTel d).length (name d p i)).liftN n) = p.head d i n := by
  rw [applied,liftN_appN,RecursorProducts.shifted,Policy.prefix_length,consecutive,
    consecutive,List.append_assoc]
  simp only [Policy.head,name,liftN,List.append_assoc]


open ConstructorStage (Data)
open Block (recInfo blockInfos blockInfos_noDelta)
open Revision.Layout (Request Permissions Verified Resident)

structure Installed (t : Theory) (r : Request) (p : Policy) : Prop extends Data t r where
  read : ∀ i, i < r.d.ntypes →
    t.visible.lookup (r.d.recNameOf i) = some (p.record r.d r.isUnsafe i)

theorem Installed.at_name (stage : Installed t r p) (inside : i < r.d.ntypes) :
    Derives t (p.arity r.d) r.safety [] (name r.d p i) (name r.d p i) (p.signature r.d i) := by
  let ci := p.record r.d r.isUnsafe i
  have allowed : constAllowed r.safety ci := by
    unfold ci Policy.record Request.safety
    cases r.isUnsafe <;> simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  have atPos := List.getElem?_eq_getElem (show i < r.d.types.length from inside)
  have wf := MethodConclusion.levels stage.toData atPos p
  have ls : ∀ u ∈ VLevel.params (p.arity r.d), u.WF (p.arity r.d) := fun _ h => VLevel.params_wf h
  have result : Derives t (p.arity r.d) r.safety [] (name r.d p i) (name r.d p i)
      ((p.signature r.d i).instL (VLevel.params (p.arity r.d))) :=
    .constDF (stage.read i inside) allowed wf ls ls VLevel.params_length (forall₂_equiv_refl _)
  rwa [wf.instL_params] at result

def locals (d : InductDecl) (p : Policy) (Γ : List Expr) :=
  Γ ++ (p.prefixTel d).reverse

theorem Installed.at_head (stage : Installed t r p) (inside : i < r.d.ntypes)
    (Γ : List Expr) :
    familyJ t r.safety (p.arity r.d) (locals r.d p Γ)
      (p.head r.d i Γ.length) (p.head r.d i Γ.length)
      ((major r.d p i).liftN Γ.length) := by
  have fn := stage.at_name inside
  rw [parameters] at fn
  have supplied := fn.openTel stage.closed
  rw [List.append_nil] at supplied
  have raised := Derives.weakN stage.closed supplied (TelescopeMovement.insert _ Γ)
  rw [← head]
  exact raised

theorem Installed.cite (stage : Installed t r p) (inside : i < r.d.ntypes)
    (typed : (familyJ t r.safety).ArgsWF (p.arity r.d) (locals r.d p Γ) args
      (liftTel (Γ.length+(r.d.ntypes+r.d.nminors)) 0 (indices r.d p i)))
    (obj : familyJ t r.safety (p.arity r.d) (locals r.d p Γ) x x
      (((base r.d p i).liftN (Γ.length+(r.d.ntypes+r.d.nminors))).appN args)) :
    let call := ((p.head r.d i Γ.length).appN args).app x
    let motive := ((variableAt r.d i (Γ.length+r.d.nminors)).appN args).app x
    familyJ t r.safety (p.arity r.d) (locals r.d p Γ) call call motive := by
  have fn := stage.at_head inside Γ
  rw [opened] at fn
  exact apply fn typed obj

variable {α : AxiomPolicy}

theorem revised (ok : t.Valid) (block : Family α t r)
    (records : r.recs = (List.range r.d.ntypes).map (p.record r.d r.isUnsafe)) :
    Installed (signature t r) r p := by
  have first := RecursorFormation.stage ok.hidden ok.active block.shape block.fresh
    block.distinct block.formed
  have sub := ConstructorStage.subtheory (cs := r.base) (List.sublist_append_left _ _)
    block.fresh block.distinct
  have growth : Grows (t.append r.base) (signature t r) :=
    ⟨rfl,rfl,sub.names,(block.grows ok).features,fun _ _ h => h⟩
  have valid := block.valid ok
  refine ⟨first.grow growth valid.hidden,?_⟩
  intro i hit
  have member : p.record r.d r.isUnsafe i ∈ r.records :=
    List.mem_append_right _ (by rw [records]; exact List.mem_map_of_mem (List.mem_range.mpr hit))
  have read := (block.verified ok).present member
  rw [Theory.visible,valid.revision]
  exact Env.lookup_hideProofs read


variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {index : Permissions}

/-- Installation here stops at the signatures. The equations of this
group are absent from the source of the typing derivations. -/
theorem earlier (closed : EnvClosed E eqs) (block : Verified .v436 pg α E eqs r index) :
    Installed (.legacy pg (r.after E) eqs) r (Recursors.inferred r.d) := by
  let t := Theory.legacy pg E eqs
  have ctx : EnvClosed t.visible t.equations := by rw [Theory.legacy_equations]; exact closed
  have active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o := by
    intro o df m
    cases m.1
    rfl
  have original := block.formed.mono (J' := familyJ t r.safety)
    (JT' := familyJ (t.append (Block.typeInfos r.d r.isUnsafe)) r.safety)
    (newer := Resident index .v436 E eqs r.safety)
    (fun _ _ _ _ _ h => Derives.ofEarlier h) (fun _ => id)
    (fun _ _ _ _ _ h => Derives.ofEarlier h)
  have first := RecursorFormation.stage ctx active block.matchesProfile block.fresh
    block.distinct original
  have sub := ConstructorStage.subtheory (t := t) (cs := r.base) (List.sublist_append_left _ _)
    block.fresh block.distinct
  have names := Request.legacy_records block.matchesProfile
  have publicRows {ci : ConstInfo} (mem : ci ∈ r.records) :
      ci ∈ blockInfos r.d r.isUnsafe := names ▸ mem
  have all : EnvClosed (r.after E) eqs := closed.foldl_extend
    (fun ci m => first.scope.blockInfos_closed _ _ (publicRows m))
    (fun ci m => blockInfos_noDelta _ _ _ (publicRows m))
  have complete : EnvClosed (t.append r.records).visible (t.append r.records).equations := by
    change EnvClosed (r.after E) (Theory.legacy pg (r.after E) eqs).equations
    rw [Theory.legacy_equations]
    exact all
  refine ⟨first.grow sub complete,?_⟩
  intro i hit
  rw [Recursors.record_eq]
  have entry : recInfo r.d r.isUnsafe i ∈ r.records := by
    rw [names]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hit))
  exact block.present entry

end Mettapedia.Languages.Lean.Spec.RecursorApplication
