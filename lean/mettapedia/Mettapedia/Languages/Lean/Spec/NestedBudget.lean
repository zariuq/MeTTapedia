module

public import Mettapedia.Languages.Lean.Spec.NestedAdmission

/-!
# Independent bounds for nested admission

The name search and queue closure have different costs. Realizing
one row and replaying the complete declaration are separate again.
A profile with equal bounds recovers the original operational result
for every input, including exhausted and rejected computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

structure Budget where
  probes : Nat
  visits : Nat
  fields : Nat
  replay : Nat

namespace Budget

variable {E : Env} {src : InductDecl} {ext : Bool} {pg : ProjGuardPolicy}
    {eqL : List Equation} {prior : List InductDecl} {a b : Budget}
    {p : Expansion} {x y : Except Error (Check.Res Expansion)}
    {eqs : Equation → Prop}

def shared (n : Nat) : Budget := ⟨n,n,n,n⟩

def maximum (a : Budget) : Nat := max (max a.probes a.visits) (max a.fields a.replay)

structure Covers (b a : Budget) : Prop where
  probes : a.probes ≤ b.probes
  visits : a.visits ≤ b.visits
  fields : a.fields ≤ b.fields
  replay : a.replay ≤ b.replay

theorem sufficient (a : Budget) : Covers (shared a.maximum) a := by
  constructor <;> simp only [shared,maximum] <;> omega

def requests (a : Budget) (E : Env) (src : InductDecl) : Except Error (List Request) := do
  let q ← scan E src a.probes ((src.types.map (sourceRow src)).flatMap Row.ctors) {}
  close E src a.probes a.visits 0 q

def generate (a : Budget) (E : Env) (src : InductDecl) (ext : Bool)
    (eqL : List Equation) (pg : ProjGuardPolicy) : Except Error Expansion :=
  if SourceOK src then do
    let rs ← a.requests E src
    let ds ← rs.mapM (load E src)
    let rows := inputs src ds
    let ts ← rows.mapM (readRow E src rs (rows.map Row.name)
      (fieldSorts E a.fields src ext .safe eqL pg ds)
      (fieldWhnf E a.fields src ext .safe eqL pg ds) false a.fields)
    return ⟨⟨src.uvars,src.params,ts⟩,ds.map Loaded.copy⟩
  else .error .source

def run (a : Budget) (E : Env) (eqL : List Equation) (prior : List InductDecl)
    (src : InductDecl) (ext : Bool) (pg : ProjGuardPolicy) : Except Error (Check.Res Expansion) :=
  (a.generate E src ext eqL pg).map fun p =>
    (checkExpansion E eqL prior p a.replay ext pg).map fun _ => p

theorem original (n : Nat) :
    (shared n).run E eqL prior src ext pg = check E eqL prior src n ext pg := by
  rfl

theorem requests_refine (more : Covers b a) :
    Fuel.Refines (a.requests E src) (b.requests E src) :=
  Fuel.Refines.bind (Fuel.scan_le more.probes _ _)
    (fun q => Fuel.close_le more.probes more.visits 0 q)

theorem generate_refine (more : Covers b a) :
    Fuel.Refines (a.generate E src ext eqL pg) (b.generate E src ext eqL pg) := by
  unfold generate
  split
  · apply Fuel.Refines.bind (requests_refine more)
    intro rs
    apply Fuel.Refines.bind (.refl _)
    intro ds
    exact (Fuel.Refines.mapM (Fuel.row_le (Fuel.sorts_le more.fields)
      (Fuel.whnf_le more.fields) more.fields) _).bind fun _ => .refl _
  · exact .refl _

theorem run_refine (more : Covers b a) :
    a.run E eqL prior src ext pg = .ok .out ∨
    Fuel.Refines (a.run E eqL prior src ext pg) (b.run E eqL prior src ext pg) := by
  unfold run
  rcases generate_refine (E := E) (src := src) (ext := ext)
      (eqL := eqL) (pg := pg) more with stop | partialRow | unchanged
  · rw [stop]
    exact .inr (.inl rfl)
  · rw [partialRow]
    exact .inr (.inr (.inl rfl))
  · rw [← unchanged]
    cases a.generate E src ext eqL pg with
    | error => exact .inr (.refl _)
    | ok q =>
      simp only [Except.map]
      rcases checkExpansion_mono (E := E) (eqL := eqL) (prior := prior)
          (p := q) (ext := ext) (pg := pg) more.replay with out | same
      · rw [out]
        exact .inl rfl
      · rw [same]
        exact .inr (.refl _)

theorem preserve (more : Covers b a) (answer : a.run E eqL prior src ext pg = x)
    (final : Settled x) : b.run E eqL prior src ext pg = x := by
  have relation := run_refine (E := E) (eqL := eqL) (prior := prior)
    (src := src) (ext := ext) (pg := pg) more
  rw [answer] at relation
  exact (((relation.resolve_left final.1).resolve_left final.2.1).resolve_left final.2.2).symm

theorem recovery (answer : a.run E eqL prior src ext pg = x) (final : Settled x) :
    check E eqL prior src a.maximum ext pg = x := by
  rw [← original]
  exact preserve (sufficient a) answer final

theorem unique (first : a.run E eqL prior src ext pg = x)
    (second : b.run E eqL prior src ext pg = y)
    (left : Settled x) (right : Settled y) : x = y :=
  check_unique (recovery first left) (recovery second right) left right

theorem sound (licensed : ∀ q ∈ eqL, eqs q)
    (answer : a.run E eqL prior src ext pg = .ok (.ok p)) :
    Checked ext pg E eqs a.maximum src p :=
  check_sound licensed (recovery answer (by simp [Settled]))

theorem previous {n : Nat} (fits : a.maximum ≤ n)
    (answer : a.run E eqL prior src ext pg = .ok (.ok p)) :
    check E eqL prior src n ext pg = .ok (.ok p) :=
  check_ok_mono fits (recovery answer (by simp [Settled]))

end Budget

end Mettapedia.Languages.Lean.Spec.Nested
