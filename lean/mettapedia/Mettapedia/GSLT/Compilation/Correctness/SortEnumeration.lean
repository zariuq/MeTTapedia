module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
public import Mathlib.Data.List.Sections

/-!
# Finite stages of the formation of sort expressions

A stage includes all declarations of the finite signature, including
the nullary ones. Arguments of a sort constructor come from the previous
stage. Parameters range over their own declaration's telescope.

A solution only needs the stage containing its finitely many sorts.
Actual admission checks every assignment in its own declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortEnumeration

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations heads Family)

variable {A : Type}

/-- An ordered choice at each occurrence. Choices can repeat. -/
def tuples (choices : List A) (n : Nat) : List (List A) :=
  List.sections (List.replicate n choices)

theorem mem_tuples {xs choices : List A} {n : Nat} :
    xs ∈ tuples choices n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ choices := by
  rw [tuples,List.mem_sections]
  induction n generalizing xs with
  | zero => cases xs <;> simp
  | succ n ih =>
    cases xs with
    | nil => simp [List.replicate_succ]
    | cons x xs =>
      simp only [List.replicate_succ,List.forall₂_cons,ih,List.length_cons,Nat.succ.injEq,
        List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem together {P : A → Nat → Prop} {xs : List A}
    (eventually : ∀ x ∈ xs, ∃ n, ∀ m ≥ n, P x m) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ xs, P x m := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ mem => nomatch mem⟩
  | cons x xs ih =>
    obtain ⟨i,u⟩ := eventually x (by simp)
    obtain ⟨j,v⟩ := ih (fun y hy => eventually y (List.mem_cons_of_mem _ hy))
    refine ⟨max i j,fun m le y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | rest
    · exact u m (Nat.le_trans (Nat.le_max_left ..) le)
    · exact v m (Nat.le_trans (Nat.le_max_right ..) le) y rest

def kinds : List CollType := [.vec,.hashBag,.hashSet]

theorem kind_mem (k : CollType) : k ∈ kinds := by cases k <;> simp [kinds]

variable (fs : List Family) (names : List String)

abbrev Term := SortExpr (Parameter names)

/-- Every way to form a head over the selected vocabulary. -/
def layer (xs : List (Term names)) : List (Term names) :=
  names.attach.map SortExpr.param ++
  (fs.flatMap (fun f => (tuples xs f.names.length).map (SortExpr.con f.head.name))) ++
  (xs.flatMap fun a => xs.map (SortExpr.arrow a)) ++
  xs.map SortExpr.multiBinder ++
  (kinds.flatMap (fun k => xs.map (SortExpr.collection k)))

def expressions : Nat → List (Term names)
  | 0 => layer fs names []
  | n+1 => layer fs names (expressions n)

theorem parameter_mem (x : Parameter names) (n : Nat) :
    .param x ∈ expressions fs names n := by
  cases n <;> simp [expressions,layer]

theorem head_mem {s k} (h : heads fs s = some k) :
    ∃ f ∈ fs, f.head.name = s ∧ f.names.length = k := by
  obtain ⟨f,found,size⟩ := Option.map_eq_some_iff.mp h
  have same := List.find?_some found
  exact ⟨f,List.mem_of_find?_eq_some found,beq_iff_eq.mp same,size⟩

theorem expressions_eventually (x : Term names)
    (ok : x.formed (heads fs) (fun _ => true)) :
    ∃ n, ∀ m ≥ n, x ∈ expressions fs names m := by
  induction x using SortExpr.structuralCases with
  | variableCase x => exact ⟨0,fun m _ => parameter_mem fs names x m⟩
  | constructorCase c args ih =>
    simp only [SortExpr.formed,SortExpr.formedArgs_all,Bool.and_eq_true,beq_iff_eq,
      List.all_eq_true] at ok
    obtain ⟨f,hf,rfl,size⟩ := head_mem fs ok.1
    obtain ⟨n,whole⟩ := together
      (P := fun a m => a ∈ expressions fs names m) (xs := args)
      (fun a ha => ih a ha (ok.2 a ha))
    refine ⟨n+1,fun m le => ?_⟩
    have build : ∀ ys, (∀ a ∈ args, a ∈ ys) →
        SortExpr.con f.head.name args ∈ layer fs names ys := by
      intro ys ysArgs
      unfold layer
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,
          List.mem_map.mpr ⟨args,mem_tuples.mpr ⟨size.symm,ysArgs⟩,rfl⟩⟩))))
    cases m with
    | zero => omega
    | succ m => exact build _ (whole m (by omega))
  | arrowCase a b ha hb =>
    rw [SortExpr.formed,Bool.and_eq_true] at ok
    obtain ⟨i,u⟩ := ha ok.1
    obtain ⟨j,v⟩ := hb ok.2
    refine ⟨max i j + 1,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,u m (by omega),
          List.mem_map.mpr ⟨b,v m (by omega),rfl⟩⟩)))
  | binderCase a h =>
    obtain ⟨i,u⟩ := h ok
    refine ⟨i+1,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      exact List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨a,u m (by omega),rfl⟩))
  | collectionCase k a h =>
    obtain ⟨i,u⟩ := h ok
    refine ⟨i+1,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,kind_mem k,
        List.mem_map.mpr ⟨a,u m (by omega),rfl⟩⟩)

def validate (s : Term names) : Option (Ty (heads fs) (Parameter names)) :=
  if h : s.formed (heads fs) (fun _ => true) then some ⟨s,h⟩ else none

def sorts (n : Nat) := (expressions fs names n).filterMap (validate fs names)

theorem sorts_eventually (t : Ty (heads fs) (Parameter names)) :
    ∃ n, ∀ m ≥ n, t ∈ sorts fs names m := by
  obtain ⟨n,seen⟩ := expressions_eventually fs names t.expr t.valid
  exact ⟨n,fun m le => List.mem_filterMap.mpr ⟨t.expr,seen m le,by simp [validate,t.valid]⟩⟩

/-- The ordinary signature has only nullary base constructors. The
higher-order operations and collection formers are still available. -/
def ordinaryFamilies (labels : List String) : List Family :=
  labels.map fun name => ⟨.plain name,[]⟩

theorem ordinary_head {labels : List String} {c : String} (ok : c ∈ labels) :
    heads (ordinaryFamilies labels) c = some 0 := by
  induction labels with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = c
    · simp [heads,ordinaryFamilies,TypeDecl.plain,h]
    · have more := ih ((List.mem_cons.mp ok).resolve_left (Ne.symm h))
      have ne : (x == c) = false := by simp [h]
      simpa only [heads,ordinaryFamilies,List.map_cons,List.find?_cons,TypeDecl.plain,ne] using more

theorem ordinary_valid {labels : List String} (s : TypeExpr)
    (ok : ∀ c ∈ s.baseNames, c ∈ labels) :
    (SortExpr.ofTypeExpr (V := Parameter []) s).formed
      (heads (ordinaryFamilies labels)) (fun _ => true) := by
  induction s with
  | base c =>
    have h := ordinary_head (ok c (by simp [TypeExpr.baseNames]))
    simp [SortExpr.ofTypeExpr,SortExpr.formed,h]
  | arrow a b ih jh =>
    simp only [TypeExpr.baseNames,List.forall_mem_append] at ok
    simp [SortExpr.ofTypeExpr,SortExpr.formed,ih ok.1,jh ok.2]
  | multiBinder _ ih | collection _ _ ih =>
    simpa only [SortExpr.ofTypeExpr,SortExpr.formed] using ih ok

def ordinary (labels : List String) (n : Nat) : List TypeExpr :=
  (sorts (ordinaryFamilies labels) [] n).filterMap fun t => t.expr.toTypeExpr?

theorem ordinary_eventually {labels : List String} (s : TypeExpr)
    (ok : ∀ c ∈ s.baseNames, c ∈ labels) :
    ∃ n, ∀ m ≥ n, s ∈ ordinary labels m := by
  let t : Ty (heads (ordinaryFamilies labels)) (Parameter []) :=
    ⟨SortExpr.ofTypeExpr s,ordinary_valid s ok⟩
  obtain ⟨n,h⟩ := sorts_eventually _ _ t
  exact ⟨n,fun m le =>
    List.mem_filterMap.mpr ⟨t,h m le,(SortExpr.toTypeExpr?_iff _ _).mpr rfl⟩⟩

end Mettapedia.GSLT.Compilation.Correctness.SortEnumeration
