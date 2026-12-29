module

public import Mettapedia.Languages.Lean.Spec.RecursivePremise

/-!
# The conclusion of an induction method

The application of the constructor and its result indices are
reindexed together. Motives come before the fields and induction
hypotheses after them. In the computation equation methods also come
before the fields and no induction hypotheses are locally bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.MethodConclusion

open Expr Lean4Lean Revision Block
open ConstructorStage (Data)
open TelescopeMovement (reindex reindex_arguments)
open RecursivePremise (fields types fields_length types_length hypotheses)
open MotiveTyping (indices base params context)
open Recursors (Policy)

variable {t : Theory} {r : Layout.Request}
    {d : InductDecl} {p : Policy} {Γ Δ xs ys args : List Expr}
    {i j k n : Nat} {c : Constructor} {ty : InductiveType}

def result (d : InductDecl) (p : Policy) (n k : Nat) (c : Constructor) :=
  (c.ret.map (p.liftLevels d)).map fun e => (e.liftN n c.fields.length).liftN k

def object (d : InductDecl) (p : Policy) (n k i : Nat) (c : Constructor) :=
  p.liftLevels d (d.ctorApp i c (k+c.fields.length+n) (bvarsFrom k c.fields.length))

theorem move_result (d : InductDecl) (p : Policy) (i n k : Nat) (c : Constructor) :
    ((p.liftLevels d (d.typeApp i c.fields.length c.ret)).liftN n c.fields.length).liftN k =
      ((base d p i).liftN (k+c.fields.length+n)).appN (result d p n k c) := by
  rw [MotiveTyping.at_indices,liftN_appN,liftN_appN,
    liftN_liftN_merge _ c.fields.length n 0 c.fields.length (by omega) (by omega),
    liftN_liftN_merge _ _ k 0 0 (by omega) (by omega),
    show c.fields.length+n+k = k+c.fields.length+n by omega,List.map_map]
  rfl

theorem move_object (d : InductDecl) (p : Policy) (i n k : Nat) (c : Constructor) :
    ((p.liftLevels d (d.ctorApp i c c.fields.length (bvarsFrom 0 c.fields.length))).liftN n
      c.fields.length).liftN k = object d p n k i c := by
  unfold object Policy.liftLevels
  rw [← instL_liftN,← instL_liftN,ConstructorStage.enter d i c c.fields.length,
    ConstructorStage.enter d i c (k+c.fields.length+n),liftN_appN,liftN_appN,
    liftN_liftN_merge _ c.fields.length n 0 c.fields.length (by omega) (by omega),
    liftN_liftN_merge _ _ k 0 0 (by omega) (by omega),
    show c.fields.length+n+k = k+c.fields.length+n by omega,
    MotiveTyping.protected_vars,RecursorProducts.shifted]

def locals (d : InductDecl) (p : Policy) (Δ Γ : List Expr) (c : Constructor) :=
  Γ ++ ((fields d p Δ.length c.fields).reverse ++ (Δ ++ params d p))

theorem across (d : InductDecl) (p : Policy) (Δ : List Expr) (c : Constructor) :
    LiftCtx Δ.length c.fields.length
      (((types d p c.fields).reverse ++ params d p).map .cdecl)
      (((fields d p Δ.length c.fields).reverse ++ (Δ ++ params d p)).map .cdecl) := by
  have move := TelescopeMovement.below (TelescopeMovement.insert (params d p) Δ) (types d p c.fields)
  rw [Nat.zero_add,types_length] at move
  exact move

theorem return_indices (stage : Data t r) (entry : (i,c) ∈ r.d.ctors)
    (p : Policy) (Δ Γ : List Expr) :
    (familyJ t r.safety).ArgsWF (p.arity r.d) (locals r.d p Δ Γ c)
      (result r.d p Δ.length Γ.length c)
      (liftTel (Γ.length+c.fields.length+Δ.length) 0 (indices r.d p i)) := by
  have original := (stage.constructor entry).2.1
  have moved := reindex_arguments (d := r.d) p original
  rw [List.map_append,List.map_reverse,List.map_reverse,List.map_map] at moved
  change (familyJ t r.safety).ArgsWF (p.arity r.d)
    ((types r.d p c.fields).reverse ++ params r.d p) (c.ret.map (p.liftLevels r.d))
    (liftTel c.fields.length 0 (r.d.indicesOf i) |>.map (p.liftLevels r.d)) at moved
  have pushed : (liftTel c.fields.length 0 (r.d.indicesOf i)).map (p.liftLevels r.d) =
      liftTel c.fields.length 0 (indices r.d p i) := MotiveSpecialization.liftTel_map ..
  rw [pushed] at moved
  have after := TelescopeMovement.shift_arguments stage.closed (across r.d p Δ c) moved
  have all := TelescopeMovement.shift_arguments stage.closed (TelescopeMovement.insert _ Γ) after
  rw [TelescopeSegments.merge _ _ _ 0 _ (by omega) (by omega),
    TelescopeSegments.merge _ _ _ 0 _ (by omega) (by omega),List.map_map,
    show c.fields.length+Δ.length+Γ.length = Γ.length+c.fields.length+Δ.length by omega] at all
  exact all

theorem constructor (stage : Data t r) (entry : (i,c) ∈ r.d.ctors)
    (p : Policy) (Δ Γ : List Expr) :
    let obj := object r.d p Δ.length Γ.length i c
    familyJ t r.safety (p.arity r.d) (locals r.d p Δ Γ c) obj obj
      (((base r.d p i).liftN (Γ.length+c.fields.length+Δ.length)).appN
        (result r.d p Δ.length Γ.length c)) := by
  obtain ⟨_,atType,here⟩ := InductDecl.mem_ctors.mp entry
  have moved := reindex (d := r.d) p (stage.at_fields atType here)
  rw [List.map_append,List.map_reverse,List.map_reverse,List.map_map] at moved
  have after := Derives.weakN stage.closed moved (across r.d p Δ c)
  have all := Derives.weakN stage.closed after (TelescopeMovement.insert _ Γ)
  rw [move_object,move_result] at all
  exact all


def body (d : InductDecl) (p : Policy) (i k : Nat) (c : Constructor) :=
  let motive := MotiveTyping.variableAt d i (k+c.fields.length)
  (motive.appN (result d p d.ntypes k c)).app (object d p d.ntypes k i c)

def ihs (d : InductDecl) (p : Policy) (c : Constructor) :=
  indepTel 0 (hypotheses d p c.fields)

def afterFields (d : InductDecl) (p : Policy) (c : Constructor) :=
  (fields d p d.ntypes c.fields).reverse ++ ((p.motives d).reverse ++ params d p)

/-- The method's conclusion holds under all the induction hypotheses.
Only their number enters the shift of the indices. -/
theorem conclusion (stage : Data t r) (entry : (i,c) ∈ r.d.ctors)
    (p : Policy) (Γ : List Expr) :
    (familyJ t r.safety).IsType (p.arity r.d) (Γ ++ afterFields r.d p c)
      (body r.d p i Γ.length c) := by
  let d := r.d
  have args := return_indices stage entry p (p.motives d).reverse Γ
  have value := constructor stage entry p (p.motives d).reverse Γ
  unfold locals at args value
  rw [List.length_reverse,MotiveTyping.amount] at args value
  let prior := Γ ++ (fields d p d.ntypes c.fields).reverse
  have width : prior.length = Γ.length + c.fields.length := by
    simp [prior,fields_length]
  have yes := MotiveTyping.use (p := p) (d := d) (Γ := prior)
    (U := p.arity d) (s := r.safety) (t := t) (args := result d p d.ntypes Γ.length c)
    (x := object d p d.ntypes Γ.length i c) (InductDecl.lt_ntypes_of_mem_ctors entry)
  rw [width] at yes
  have actual := yes (by simpa only [context,prior,List.append_assoc] using args)
    (by simpa only [context,prior,List.append_assoc] using value)
  rw [MotiveTyping.target] at actual
  exact ⟨_,by simpa only [Judgment.HasType,body,afterFields,context,prior,List.append_assoc] using actual⟩

theorem form (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :
    p.minor d i c =
      forallTel (fields d p d.ntypes c.fields)
        (forallTel (ihs d p c) (body d p i (ihs d p c).length c)) := by
  unfold ihs hypotheses
  rw [← forallTel_append,length_indepTel,List.length_map]
  rfl

theorem minor (stage : Data t r) (entry : (i,c) ∈ r.d.ctors) (p : Policy) :
    (familyJ t r.safety).IsType (p.arity r.d) ((p.motives r.d).reverse ++ params r.d p)
      (p.minor r.d i c) := by
  have tel := RecursivePremise.at_fields stage entry p (p.motives r.d).reverse
  rw [List.length_reverse,MotiveTyping.amount] at tel
  have more := RecursivePremise.all stage.closed (stage.constructor entry).1 p
  rw [form]
  apply FamilyDomains.close tel
  apply FamilyDomains.close
  · simpa only [ihs,context,List.append_assoc] using more
  · simpa only [afterFields,List.length_reverse] using conclusion stage entry p (ihs r.d p c).reverse

def methods (d : InductDecl) (p : Policy) :=
  indepTel 0 (d.ctors.map (fun (i,c) => p.minor d i c))

theorem all_methods (stage : Data t r) (p : Policy) :
    (familyJ t r.safety).TelWF (p.arity r.d) ((p.motives r.d).reverse ++ params r.d p)
      (methods r.d p) := by
  refine TelescopeMovement.independent (Γ := (p.motives r.d).reverse ++ params r.d p)
    (xs := r.d.ctors.map (fun (i,c) => p.minor r.d i c)) stage.closed ?_ []
  intro X member
  obtain ⟨⟨j,c⟩,atPos,rfl⟩ := List.mem_map.mp member
  exact minor stage atPos p

theorem amount (d : InductDecl) (p : Policy) : (methods d p).length = d.nminors :=
  (length_indepTel ..).trans (List.length_map ..)

theorem binders (stage : Data t r) (p : Policy) :
    (familyJ t r.safety).TelWF (p.arity r.d) [] (p.prefixTel r.d) := by
  obtain ⟨_,formed⟩ := stage.formed
  have parameters := TelescopeMovement.reindex_domains (d := r.d) p formed.2.2.1
  unfold Policy.prefixTel
  rw [List.append_assoc,FamilyDomains.split,List.append_nil,FamilyDomains.split]
  exact ⟨parameters,MotiveTyping.motives stage.toHeaderStage p,all_methods stage p⟩

/-- An arbitrary choice of target motive universe produces a well-typed
signature. Which choice a declaration may publish, and which equations
may compute, are separate permissions. -/
theorem typed (stage : Data t r) (member : r.d.types[i]? = some ty) (p : Policy) :
    (familyJ t r.safety).IsType (p.arity r.d) [] (p.signature r.d i) := by
  rw [Policy.signature,forallTel_append]
  apply FamilyDomains.close (binders stage p)
  rw [List.append_nil,Policy.prefixTel,List.reverse_append,List.reverse_append,← List.append_assoc]
  exact MotiveTyping.major_type stage.toHeaderStage member p (methods r.d p).reverse
    ((List.length_reverse ..).trans (amount ..))

theorem levels (stage : Data t r) (member : r.d.types[i]? = some ty) (p : Policy) :
    (p.signature r.d i).LevelWF (p.arity r.d) := by
  obtain ⟨_,valid⟩ := typed stage member p
  exact ((Derives.forget (fun _ => stage.closed) valid).closedLevels).1

end Mettapedia.Languages.Lean.Spec.MethodConclusion
