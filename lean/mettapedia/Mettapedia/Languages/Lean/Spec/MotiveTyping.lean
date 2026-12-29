module

public import Mettapedia.Languages.Lean.Spec.TelescopeMovement
public import Mettapedia.Languages.Lean.Spec.FamilyAssignment
public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorTelescopes
public import Mettapedia.Languages.Lean.Spec.RecursorProducts

/-!
# Typing and using the motives of a recursor

A motive abstracts over the indices of a type former and one element
at those indices. Applying the motive to the indices must recover the
very same family instance as the supplied element. The argument
applies both to a local family with a fresh name and to a previously
introduced container at its fixed arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.MotiveTyping

open Expr Lean4Lean Revision
open Block (Judgment)
open Recursors (Policy)
open RecursorProducts (applied)
open TelescopeMovement (apply_arguments count reindex reindex_domains)
open ProductFormation (family_shift family_appended)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {s : DefinitionSafety} {U i j k n : Nat}
    {Γ xs ys args : List Expr} {x y T : Expr} {d : InductDecl}
    {r : Layout.Request} {ty : InductiveType} {p : Policy}

theorem position (h : i < n) :
    (bvarsFrom 0 n)[i]'(by simpa using h) = .bvar (n-1-i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [bvarsFrom_succ,List.getElem_cons_succ]
      rw [ih (Nat.lt_of_succ_lt_succ h)]
      congr 1
      omega

theorem supply (args : List Expr) :
    (bvarsFrom 0 args.length).map (fun a => a.substAll args.reverse 0) = args := by
  apply List.ext_getElem
  · simp
  intro i left right
  rw [List.getElem_map,position right,substAll_bvar,ite_eq_right (Nat.not_lt_zero _),
    Nat.sub_zero,List.getElem?_reverse (by omega),show args.length-1-(args.length-1-i) = i by omega,
    List.getElem?_eq_getElem right,Option.map_some,Option.getD_some,liftN_zero]

theorem replace (f : Expr) (args : List Expr) :
    (applied args.length f).substArgs args = f.appN args := by
  have plug := substAll_eq_substArgs args 0 (applied args.length f)
  rw [liftN_zero] at plug
  rw [← plug,applied,FamilyAssignment.substAll_appN,supply]
  have drop := ProductFormation.fillGap f args.reverse 0
  rw [List.length_reverse] at drop
  rw [drop]

theorem protected_vars (n m : Nat) :
    (bvarsFrom 0 n).map (fun a => a.liftN m n) = bvarsFrom 0 n := by
  apply List.ext_getElem
  · simp
  intro i left right
  have lt : i < n := by simpa using right
  rw [List.getElem_map,position lt,liftN_bvar_lt (by omega)]

theorem move (f : Expr) (n k : Nat) :
    (applied n f).liftN k n = applied n (f.liftN k) := by
  rw [applied,applied,liftN_appN,protected_vars,liftN_liftN_merge f n k 0 n
    (Nat.zero_le _) (by omega),liftN_liftN_merge f k n 0 0 (Nat.le_refl _) (by omega),Nat.add_comm n k]

def base (d : InductDecl) (p : Policy) (i : Nat) := p.liftLevels d (d.typeApp i 0 [])

theorem at_indices (d : InductDecl) (p : Policy) (i k : Nat) (args : List Expr) :
    p.liftLevels d (d.typeApp i k args) =
      appN ((base d p i).liftN k) (args.map (p.liftLevels d)) := by
  unfold base Policy.liftLevels
  rw [← instL_liftN,family_shift,← instL_appN,family_appended]

theorem at_binders (d : InductDecl) (p : Policy) (i k n : Nat) :
    p.liftLevels d (d.typeApp i (k+n) (bvarsFrom 0 n)) =
      applied n ((base d p i).liftN k) := by
  rw [at_indices,applied,liftN_liftN_merge _ k n 0 0 (Nat.le_refl _) (by omega)]
  exact congrArg (appN _) (map_instL_bvarsFrom (p.levels d) 0 n)

def params (d : InductDecl) (p : Policy) := (d.params.map (p.liftLevels d)).reverse

def indices (d : InductDecl) (p : Policy) (i : Nat) := (d.indicesOf i).map (p.liftLevels d)

def level (p : Policy) : VLevel := if p.large then .param 0 else .zero

theorem target (p : Policy) : p.target = .sort (level p) := by
  unfold Policy.target level
  split <;> rfl

theorem form (d : InductDecl) (p : Policy) (j : Nat) :
    p.motive d j = forallTel (indices d p j)
      (.forallE (applied (indices d p j).length (base d p j)) (.sort (level p))) := by
  have eq := at_binders d p j 0 (indices d p j).length
  rw [Nat.zero_add,liftN_zero] at eq
  rw [← eq,← target]
  rfl

theorem type_at_parameters (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (p : Policy) :
    familyJ t r.safety (p.arity r.d) (params r.d p)
      (base r.d p i) (base r.d p i)
      (forallTel (indices r.d p i) (.sort (ty.level.inst (p.levels r.d)))) := by
  have h := reindex (d := r.d) p (stage.at_parameters member)
  rw [List.map_reverse] at h
  unfold indices
  rw [InductDecl.indicesOf,member]
  unfold Policy.liftLevels at h ⊢
  rw [instL_forallTel] at h
  exact h

theorem domains (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (p : Policy) :
    (familyJ t r.safety).TelWF (p.arity r.d) (params r.d p) (indices r.d p i) := by
  obtain ⟨_,wf⟩ := stage.formed
  have tel := (wf.2.2.2.1 ty (List.mem_of_getElem? member)).2.2.1
  have moved := reindex_domains (d := r.d) p tel
  rw [List.map_reverse] at moved
  unfold indices
  rw [InductDecl.indicesOf,member]
  exact moved

theorem motive (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (p : Policy) :
    (familyJ t r.safety).IsType (p.arity r.d) (params r.d p) (p.motive r.d i) := by
  rw [form]
  apply FamilyDomains.close (domains stage member p)
  have sort := type_at_parameters stage member p
  have point := Derives.openTel stage.closed sort
  rw [← List.map_append] at point
  have ok : (level p).WF (p.arity r.d) := by
    unfold level Policy.arity
    split
    · exact Nat.zero_lt_succ _
    · trivial
  exact ⟨_,Derives.forallEDF point (Derives.sortDF ok ok rfl)⟩

theorem motives (stage : HeaderStage t r) (p : Policy) :
    (familyJ t r.safety).TelWF (p.arity r.d) (params r.d p) (p.motives r.d) := by
  refine TelescopeMovement.independent (Γ := params r.d p)
    (xs := (List.range r.d.ntypes).map (p.motive r.d)) stage.closed ?_ []
  intro X present
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp present
  have hit := List.getElem?_eq_getElem (show i < r.d.types.length from List.mem_range.mp m)
  exact motive stage hit p


theorem shifted (d : InductDecl) (p : Policy) (i k : Nat) :
    (p.motive d i).liftN k =
      forallTel (liftTel k 0 (indices d p i))
        (.forallE (applied (indices d p i).length ((base d p i).liftN k)) (.sort (level p))) := by
  rw [form,TelescopeMovement.lift_products,Nat.zero_add,liftN,move]
  rfl

theorem substitute (x : Expr) (u : VLevel) (args : List Expr) :
    (Expr.forallE x (.sort u)).substArgs args = .forallE (x.substArgs args) (.sort u) := by
  induction args generalizing x with
  | nil => rfl
  | cons a args ih => rw [substArgs_cons,inst,inst,ih,substArgs_cons]

/-- Supply actual indices, possibly open in all the preceding fields. -/
theorem at_value {fn : Expr}
    (motiveAt : familyJ t s U Γ fn fn ((p.motive d i).liftN k))
    (ok : (familyJ t s).ArgsWF U Γ args (liftTel k 0 (indices d p i)))
    (element : familyJ t s U Γ x x (((base d p i).liftN k).appN args)) :
    familyJ t s U Γ (.app (fn.appN args) x) (.app (fn.appN args) x) p.target := by
  rw [shifted] at motiveAt
  have filled := apply_arguments motiveAt ok
  have len := count ok
  rw [length_liftTel] at len
  rw [substitute,← len,replace] at filled
  rw [target]
  exact Derives.appDF filled element

def context (d : InductDecl) (p : Policy) (above : List Expr) :=
  above ++ (p.motives d).reverse ++ params d p

def variableAt (d : InductDecl) (i n : Nat) : Expr := .bvar (n+(d.ntypes-1-i))

theorem amount (d : InductDecl) (p : Policy) : (p.motives d).length = d.ntypes := by
  simp [Policy.motives]

theorem lookup (d : InductDecl) (p : Policy) (above : List Expr) (bound : i < d.ntypes) :
    LocalTyLookup ((context d p above).map .cdecl)
      (above.length + (d.ntypes-1-i)) ((p.motive d i).liftN (above.length + d.ntypes)) := by
  have atPos : ((List.range d.ntypes).map (p.motive d))[i]? = some (p.motive d i) := by
    simp [bound]
  have result := TelescopeMovement.member above (params d p) atPos
  rw [List.length_map,List.length_range] at result
  exact result

theorem use (bound : i < d.ntypes)
    (ok : (familyJ t s).ArgsWF U (context d p Γ) args (liftTel (Γ.length+d.ntypes) 0 (indices d p i)))
    (element : familyJ t s U (context d p Γ) x x
      (((base d p i).liftN (Γ.length + d.ntypes)).appN args)) :
    let call := ((variableAt d i Γ.length).appN args).app x
    familyJ t s U (context d p Γ) call call p.target :=
  at_value (fn := variableAt d i Γ.length) (Derives.bvar (lookup d p Γ bound)) ok element

/-- The final segment of a recursor. Its major argument is fresh,
so opening the motive under precisely those binders suffices. -/
def major (d : InductDecl) (p : Policy) (i : Nat) : Expr :=
  let n := (indices d p i).length
  let obj := p.liftLevels d (d.typeApp i (n + d.nminors + d.ntypes) (bvarsFrom 0 n))
  let m := Expr.bvar (1 + n + d.nminors + (d.ntypes - 1 - i))
  forallTel (liftTel (d.ntypes+d.nminors) 0 (indices d p i))
    (.forallE obj ((m.appN (bvarsFrom 1 n)).app (.bvar 0)))

theorem major_type (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (p : Policy) (ms : List Expr) (size : ms.length = r.d.nminors) :
    (familyJ t r.safety).IsType (p.arity r.d) (context r.d p ms) (major r.d p i) := by
  let d := r.d
  let ix := indices d p i
  let Γ := context d p ms
  let n := d.ntypes + d.nminors
  have shift : LiftCtx n 0 ((params d p).map .cdecl) (Γ.map .cdecl) := by
    have length : (ms ++ (p.motives d).reverse).length = n := by
      rw [List.length_append,List.length_reverse,amount,size,Nat.add_comm]
    rw [← length]
    exact TelescopeMovement.insert _ _
  have tel := TelescopeMovement.shift_domains stage.closed shift (domains stage member p)
  unfold major
  apply FamilyDomains.close tel
  have family := Derives.weakN stage.closed (type_at_parameters stage member p) shift
  rw [ProductFormation.shift_telescope] at family
  have obj := Derives.openTel stage.closed family
  rw [← List.map_append,length_liftTel] at obj
  have bound : i < d.ntypes := (List.getElem?_eq_some_iff.mp member).choose
  have mot := Derives.bvar (t := t) (U := p.arity d) (safety := r.safety) (lookup d p ms bound)
  rw [size,Nat.add_comm d.nminors d.ntypes,shifted] at mot
  have supplied := Derives.openTel stage.closed mot
  rw [← List.map_append,length_liftTel] at supplied
  have final := Derives.atFresh stage.closed supplied
  change Derives _ _ _ _ (RecursorProducts.fresh (applied ix.length (.bvar _)))
    (RecursorProducts.fresh (applied ix.length (.bvar _))) _ at final
  rw [RecursorProducts.final_application,← Nat.add_assoc] at final
  rw [show (indices r.d p i).length + r.d.nminors + r.d.ntypes =
    n + (indices r.d p i).length by unfold n d; omega,at_binders]
  exact ⟨_,Derives.forallEDF obj final⟩

end Mettapedia.Languages.Lean.Spec.MotiveTyping
