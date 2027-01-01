module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRepresentative

/-!
# First representatives through the actual traversal

The retained spelling survives the same openings, local-parameter
tests and application order as its comparison key. In particular a
repeated lookup can share a temporary type without replacing the
earlier spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

variable {E : Env} {src : InductDecl} {v : Revision} {fuel k : Nat}

namespace Term

theorem compare_lift (v : Revision) (n i : Nat) (t : Term) :
    (t.liftN n i).compareAs v = (t.compareAs v).liftN n i := by
  unfold liftN
  induction t generalizing i <;> simp [map,compareAs, *]

theorem compare_spine (v : Revision) (t : Term) :
    (t.compareAs v).spine = (t.spine.1.compareAs v,t.spine.2.map (compareAs v)) := by
  induction t with
  | app f a ih => simp [compareAs,spine,ih]
  | _ => rfl

theorem compare_lower (v : Revision) (k : Nat) (xs : List Term) :
    lower k (xs.map (compareAs v)) = (lower k xs).map (List.map (compareAs v)) := by
  cases h : lower k xs with
  | some ys =>
    rw [Option.map_some,lower_iff,lower_iff.mp h]
    simp [compare_lift,Function.comp_def]
  | none =>
    have plain := lower_erase k xs
    rw [h,Option.map_none] at plain
    have current := lower_erase k (xs.map (compareAs v))
    rw [show (xs.map (compareAs v)).map erase = xs.map erase by
      simp [Function.comp_def,compare_erase],← plain] at current
    cases output : lower k (xs.map (compareAs v)) with
    | none => rfl
    | some => rw [output] at current; contradiction

end Term

def Hit.compareAs (v : Revision) (h : Hit) : Hit :=
  ⟨h.key.compareAs v,h.indices.map (Term.compareAs v)⟩

theorem Hit.compare_erase (v : Revision) (h : Hit) : (h.compareAs v).erase = h.erase := by
  simp [compareAs,erase,Key.compare_erase,Term.compare_erase,Function.comp_def]

theorem query_compare (v : Revision) (E : Env) (src : InductDecl) (k : Nat) (t : Term) :
    query E src k (t.compareAs v) = (query E src k t).map (Option.map (Hit.compareAs v)) := by
  unfold query
  rw [Term.compare_spine]
  generalize t.spine = pair
  obtain ⟨f,xs⟩ := pair
  cases f <;> try rfl
  case const I us =>
    simp only [Term.compareAs]
    cases test : E.lookup I with
    | none => rfl
    | some ci =>
      cases ci <;> try rfl
      simp only [List.length_map,← List.map_take,← List.map_drop,List.any_map,
        Function.comp_def,Term.compare_erase,Term.compare_lower]
      split
      · generalize Term.lower k _ = remaining
        cases remaining <;> rfl
      · rfl

def Projects (v : Revision) {α : Type} (x y : Process Book α) : Prop :=
  ∀ q, (x.run q).map (fun p => (p.1,p.2.compareAs v)) = y.run (q.compareAs v)

namespace Projects

theorem pure {α : Type} (a : α) : Projects v (pure a) (pure a) := fun _ => rfl

theorem bind {α β : Type} {x y : Process Book α} {f g : α → Process Book β}
    (first : Projects v x y) (next : ∀ a, Projects v (f a) (g a)) :
    Projects v (x >>= f) (y >>= g) := by
  intro q
  rw [StateT.run_bind,StateT.run_bind,← first]
  cases h : x.run q with
  | error => rfl
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    exact next a mid

end Projects

/-- Discovery with representatives projects to comparison-style
discovery. This also covers a local capture, exhausted fresh-name
budget or missing mutual sibling. -/
theorem visit_issue (E : Env) (src : InductDecl) (v : Revision) (fuel k : Nat) (t : Term) :
    Projects v (visit E src (issue E v fuel) k t)
      (visit E src (assign E fuel) k (t.compareAs v)) := by
  induction t generalizing k with
  | app f a l r =>
    rw [visit,Term.compareAs,visit]
    have projected :
        query E src k (.app (f.compareAs v) (a.compareAs v)) =
          (query E src k (.app f a)).map (Option.map (Hit.compareAs v)) :=
      query_compare v E src k (.app f a)
    rw [projected]
    cases seen : query E src k (.app f a) with
    | error err => intro q; rfl
    | ok found =>
      cases found with
      | none =>
        exact Projects.bind (l k) fun _ => Projects.bind (r k) fun _ => Projects.pure _
      | some o =>
        apply Projects.bind (issue_agrees E v fuel o.key)
        intro name
        change Projects v (pure (o.erase.image src k name))
          (pure ((o.compareAs v).erase.image src k name))
        rw [Hit.compare_erase]
        exact Projects.pure _
  | lam _ _ _ l r | forallE _ _ _ l r =>
    rw [visit,Term.compareAs,visit]
    exact Projects.bind (l k) fun _ => Projects.bind (r (k+1)) fun _ => Projects.pure _
  | letE _ _ _ _ _ l m r =>
    rw [visit,Term.compareAs,visit]
    exact Projects.bind (l k) fun _ => Projects.bind (m k) fun _ =>
      Projects.bind (r (k+1)) fun _ => Projects.pure _
  | proj _ _ _ ih =>
    rw [visit,Term.compareAs,visit]
    exact Projects.bind (ih k) fun _ => Projects.pure _
  | mdata _ _ ih => exact ih k
  | bvar | const | sort | lit => intro q; rfl

/-- The state projected from the full spelling of an input is exactly
the one obtained using the version-specific reader from the start. -/
theorem read_visit {raw : _root_.Lean.Expr} {us : List _root_.Lean.Name}
    {m : Medium} {t : Term} (actual : read ⟨.v438,m⟩ us k raw = some t) (v : Revision)
    (E : Env) (src : InductDecl) (fuel depth : Nat) :
    ∃ key, read ⟨v,m⟩ us k raw = some key ∧
      Projects v (visit E src (issue E v fuel) depth t) (visit E src (assign E fuel) depth key) :=
  ⟨t.compareAs v,by rw [← read_comparison,actual]; rfl,visit_issue E src v fuel depth t⟩

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
