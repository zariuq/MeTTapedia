module

public import Mettapedia.Languages.MM0.RelationalControls

/-!
# Two set interpretations of the path theory

Strict inclusion for edges and inclusion for paths validates the two
declarations. The resulting implication is the public set theorem in
the Micromath example. Inclusion alone also validates every empty path.

For an exact interpretation, give each vertex its incoming edges and a
region of possible predecessors. An edge adds its source and propagates
the source's region. This represents every closed set of judgments,
including cycles, isolated vertices and additional path hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RelationalPresentation.PathModels

open Controls

variable {A : Type}

theorem atom_cases (a : Atom binary A) :
    a = edge (a.args 0) (a.args 1) ∨ a = path (a.args 0) (a.args 1) := by
  obtain ⟨i, f⟩ := a
  fin_cases i
  · left
    refine congrArg (Atom.mk (ar := binary) 0) (funext fun k => ?_)
    fin_cases k <;> rfl
  · right
    refine congrArg (Atom.mk (ar := binary) 1) (funext fun k => ?_)
    fin_cases k <;> rfl

theorem closed_iff (M : Atom binary A → Prop) :
    (theory reach A).Closed M ↔
      (∀ a b, M (edge a b) → M (path a b)) ∧
      (∀ a b c, M (path a b) → M (edge b c) → M (path a c)) := by
  constructor
  · intro h
    constructor
    · intro a b hab
      apply h (ps := [edge a b]) ⟨0, (![a,b] : Fin 2 → A),map_path _ _ _,?_⟩
      · simpa only [List.mem_singleton, forall_eq]
      · exact congrArg (fun x => [x]) (map_edge _ _ _)
    · intro a b c hab hbc
      apply h (ps := [path a b,edge b c]) ⟨1, (![a,b,c] : Fin 3 → A),map_path _ _ _,?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl) <;> assumption
      · exact congrArg₂ List.cons (map_path _ _ _) (congrArg (fun x => [x]) (map_edge _ _ _))
  · rintro ⟨oneEdge,more⟩ _ _ ⟨i,σ,rfl,rfl⟩ children
    fin_cases i
    · change Fin 2 → A at σ
      change M ((path (0 : Fin 2) 1).map σ)
      rw [map_path]
      apply oneEdge
      rw [← map_edge]
      exact children _ List.mem_cons_self
    · change Fin 3 → A at σ
      change M ((path (0 : Fin 3) 2).map σ)
      rw [map_path]
      apply more _ (σ 1)
      · rw [← map_path]
        exact children _ List.mem_cons_self
      · rw [← map_edge]
        exact children _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The inexpensive interpretation used in the stock proof example. -/
def inclusion {U : Type*} (v : A → Set U) (x : Atom binary A) : Prop :=
  if x.head = 0 then v (x.args 0) ⊂ v (x.args 1) else v (x.args 0) ⊆ v (x.args 1)

theorem inclusion_closed {U : Type*} (v : A → Set U) :
    (theory reach A).Closed (inclusion v) := by
  refine (closed_iff (inclusion v)).mpr ?_
  constructor
  · intro a b h
    exact (show v a ⊂ v b from h).1
  · intro a b c h k
    exact Set.Subset.trans (show v a ⊆ v b from h) (show v b ⊂ v c from k).1

/-- A proof accepted with the two public hypotheses, including one using
extra MM0 bound variables, validates the independently stated implication. -/
theorem subset_of_checked {U : Type*} (a b c : Fin 3) (v : Fin 3 → Set U)
    (accepted : (V.encoding reach (V.publicParameters 2)).Checkable [edge a b,edge b c] (path a c))
    (ab : v a ⊂ v b) (bc : v b ⊂ v c) : v a ⊆ v c := by
  rw [V.checkable_iff reach _ (V.formals_wf _)] at accepted
  have closed : (theory reach (Fin 3)).Closed (inclusion v) := inclusion_closed v
  refine closed.contains ?_ accepted
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact ab
  · exact bc

theorem transported_subset {U : Type*} (v : Fin 3 → Set U)
    (ab : v (code first) ⊂ v (code middle)) (bc : v (code middle) ⊂ v (code last)) :
    v (code first) ⊆ v (code last) := by
  refine subset_of_checked _ _ _ v ?_ ab bc
  rw [← map_edge Controls.code first middle, ← map_edge Controls.code middle last, ← map_path Controls.code first last]
  exact ⟨[], proof, by simp, transported⟩

/-- With no hypotheses, inclusion proves a path that MM0 cannot certify. -/
theorem extra_diagonal (a : Fin 3) :
    (∀ v : Fin 3 → Set (Fin 3), inclusion v (path a a)) ∧
    ¬ (V.encoding reach (V.publicParameters 2)).Checkable [] (path a a) := by
  refine ⟨fun _ => Set.Subset.rfl, ?_⟩
  rw [V.checkable_iff reach _ (V.formals_wf _)]
  have closed : (theory reach (Fin 3)).Closed (fun _ => False) :=
    (closed_iff _).mpr ⟨fun _ _ h => h, fun _ _ _ h _ => h⟩
  exact closed.contains (by simp)

structure Regions (A : Type) (U : Type*) where
  point : A → U
  incoming : A → Set U
  predecessors : A → Set U

variable {U : Type*}

def Regions.holds (m : Regions A U) (a : Atom binary A) : Prop :=
  let x := a.args 0
  let y := a.args 1
  if a.head = 0 then
    m.point x ∈ m.incoming y ∧ m.point x ∈ m.predecessors y ∧ m.predecessors x ⊆ m.predecessors y
  else m.point x ∈ m.predecessors y

theorem Regions.closed (m : Regions A U) : (theory reach A).Closed m.holds :=
  (closed_iff _).mpr ⟨fun _ _ h => h.2.1, fun _ _ _ h k => k.2.2 h⟩

theorem transported_membership (m : Regions (Fin 3) U)
    (ab : m.holds (edge (code first) (code middle)))
    (bc : m.holds (edge (code middle) (code last))) :
    m.point (code first) ∈ m.predecessors (code last) := by
  have accepted : (V.encoding reach (V.publicParameters 2)).Checkable
      (given.map (Atom.map Controls.code)) ((path first last).map Controls.code) :=
    ⟨[], proof, by simp, transported⟩
  rw [V.checkable_iff reach _ (V.formals_wf _)] at accepted
  have closed : (theory reach _).Closed m.holds := m.closed
  refine closed.contains ?_ accepted
  simp only [given, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, map_edge]
  rintro _ (rfl | rfl) <;> assumption

def regions (M : Atom binary A → Prop) : Regions A A where
  point := id
  incoming y := {x | M (edge x y)}
  predecessors y := {x | M (path x y)}

theorem exact_regions {M : Atom binary A → Prop} (closed : (theory reach A).Closed M) :
    (regions M).holds = M := by
  obtain ⟨oneEdge, more⟩ := (closed_iff _).mp closed
  funext a
  obtain e | e := atom_cases a <;> rw [e]
  · exact propext ⟨fun h => h.1, fun h => ⟨h,oneEdge _ _ h,fun _ k => more _ _ _ k h⟩⟩
  · rfl

theorem derives_iff_regions (hs : List (Atom binary A)) (a : Atom binary A) :
    (theory reach A).Derives (· ∈ hs) a ↔
      ∀ m : Regions A A, (∀ h ∈ hs, m.holds h) → m.holds a := by
  constructor
  · intro d m base
    have closed : (theory reach _).Closed m.holds := m.closed
    exact closed.contains base d
  · intro valid
    specialize valid (regions ((theory reach _).Derives (· ∈ hs)))
    rw [exact_regions ((theory reach _).closed_derives _)] at valid
    exact valid fun _ h => .hyp h

theorem checkable_iff_regions {n : Nat} (hs : List (Atom binary (Fin (n+1))))
    (a : Atom binary (Fin (n+1))) :
    (V.encoding reach (V.publicParameters n)).Checkable hs a ↔
      ∀ m : Regions (Fin (n+1)) (Fin (n+1)), (∀ h ∈ hs, m.holds h) → m.holds a :=
  (V.checkable_iff reach _ (V.formals_wf _) hs a).trans (derives_iff_regions hs a)

open Mettapedia.OSLF.Binding (Signature Ctx Term)
open Kernel

/-- The domain of the model can be the scoped objects themselves.
The mathematical statement refers to no finite numbering of those objects. -/
theorem scoped_iff_regions {S : Signature} [DecidableEq S.Srt]
    (N : GSLTCompilation.Numbering S) {Γ : Ctx S} {d : S.Srt}
    [DecidableEq (Term S Γ d)] (witness : Term S Γ d)
    (hs : List (Atom binary (Term S Γ d))) (a : Atom binary (Term S Γ d)) :
    let T := (ScopedParameters.vocabulary binary N d).compile reach
    let q := ScopedParameters.statement binary N d witness hs a
    (∃ (ds : List Nat) (pf : ProofWitness),
      (∀ i ∈ ds, GSLTCompleteness.DummyAllowedVal T i) ∧
      pf.check T.termSignature T.definitionSignature T.theoremSignature
        (q.arguments ++ ds.map Binder.bound) q.hypotheses q.conclusion = true) ↔
      ∀ m : Regions (Term S Γ d) (Term S Γ d), (∀ h ∈ hs, m.holds h) → m.holds a := by
  have h := (ScopedParameters.checkable_iff binary N d witness reach hs a).trans
    (derives_iff_regions hs a)
  simp only [GSLTPresentability.Encoding.Checkable, List.map_map] at h
  exact h

end Mettapedia.Languages.MM0.RelationalPresentation.PathModels
