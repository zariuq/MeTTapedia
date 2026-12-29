module

public import Mettapedia.Languages.Lean.Spec.ShapeUniverses

/-!
# Where an observation of Eq.rec comes from

The bound by the minor premise alone does not specify which endpoint
tests a function graph used. Here a finite join of observations at
reflexive, typed inputs witnesses every output. The same test of the
endpoint lies under both supplied endpoints. Finer inputs can disclose
more information without changing an earlier test.

The support follows the observed function through further applications.
Each positive demand must have a contributing reflexive observation.
Different demands may be supplied by different graph entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualitySupport

open NatShapeLattice ProjectionShapes EqualityShapes
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

/-- Finite downward and compatible-join closure. -/
inductive Span (P : TShape → Prop) : TShape → Prop where
  | none {m} : m ≤ TShape.bot → Span P m
  | point {m n} : P n → m ≤ n → Span P m
  | join {m f g} : (h : f.Compat g) → Span P f → Span P g →
      m ≤ TShape.join f g h → Span P m

variable {C : Constant} {m n f g a x y b z p : TShape}
    {us qs : List TShape} {u v u' v' : VLevel}

variable {P Q : TShape → Prop}

theorem Span.lower (supports : Span P m) (le : n ≤ m) : Span P n := by
  cases supports with
  | none bot => exact .none (TShape.le_trans le bot)
  | point ok above => exact .point ok (TShape.le_trans le above)
  | join hc l r above => exact .join hc l r (TShape.le_trans le above)

theorem Span.map (supports : Span P m) (step : ∀ ⦃k⦄, P k → Q k) : Span Q m := by
  induction supports with
  | none bot => exact .none bot
  | point ok above => exact .point (step ok) above
  | join hc _ _ above l r => exact .join hc l r above

theorem Span.upper (supports : Span P m) (maximal : ∀ ⦃k⦄, P k → k ≤ n) : m ≤ n := by
  induction supports with
  | none bot => exact TShape.le_trans bot (TShape.bot_le _)
  | point ok above => exact TShape.le_trans above (maximal ok)
  | join hc _ _ above l r => exact TShape.le_trans above (TShape.join_lub hc l r)

theorem feed_compat (ok : f.Compat g) (args : List TShape) : (feed f args).Compat (feed g args) := by
  induction args generalizing f g with
  | nil => exact ok
  | cons a _ ih => exact ih (TShape.app_compat (a := a) ok)

/-- A finite family of input tests cannot manufacture a new positive
answer that was absent at all contributing points. -/
theorem Span.through (supports : Span P m) (args : List TShape) :
    Span (fun r => ∃ k, P k ∧ r = feed k args) (feed m args) := by
  induction supports with
  | none bot =>
    apply Span.none
    simpa only [feed_bot] using feed_mono bot args
  | point ok above => exact .point ⟨_,ok,rfl⟩ (feed_mono above args)
  | join hc _ _ le l r =>
    have valid := feed_compat hc args
    exact .join valid l r (TShape.le_trans (feed_mono le args)
      (feed_join hc args (TShape.join_le_l valid) (TShape.join_le_r valid)))

theorem Span.contributes (supports : Span P m) (args : List TShape)
    (visible : ¬ feed m args ≤ TShape.bot) :
    ∃ k, P k ∧ ¬ feed k args ≤ TShape.bot := by
  by_contra absent
  apply visible
  refine (supports.through args).upper ?_
  rintro _ ⟨k,member,rfl⟩
  exact Classical.byContradiction fun live => absent ⟨k,member,live⟩

/-- Each contribution has an actual typed six-argument point. -/
def Diagonal (C : Constant) (v u : VLevel) (qs : List TShape) (z : TShape) :=
  ∃ α x p, Point C Valuation.nil (eqRecType.instL [v,u]) [α,x,p,z,x,TShape.bot] z ∧
    List.Forall₂ (· ≤ ·) [α,x,p,z,x,TShape.bot] qs

def Supported (C : Constant) (v u : VLevel) (f : TShape) : Prop :=
  ∀ qs : List TShape, qs.length = 6 → Span (Diagonal C v u qs) (feed f qs)

theorem Supported.bound (ok : Supported C v u f) : Returns minor f := by
  intro args len
  apply (ok args len).upper
  rintro z ⟨α,x,p,_,below⟩
  exact below.get (i := 3) (by simp) (by change args.length = 6 at len; omega)

theorem Supported.lower (ok : Supported C v u f) (small : m ≤ f) : Supported C v u m :=
  fun xs size => (ok xs size).lower (feed_mono small xs)

theorem Supported.join (l : Supported C v u f) (r : Supported C v u g) (ok : f.Compat g) :
    Supported C v u (TShape.join f g ok) := by
  intro args len
  have hc := feed_compat ok args
  exact .join hc (l args len) (r args len)
    (feed_join ok args (TShape.join_le_l hc) (TShape.join_le_r hc))

theorem Supported.cap (ok : Supported C v u f) (len : qs.length = 6)
    (bounded : ∀ ⦃d⦄, Diagonal C v u qs d → d ≤ m) : feed f qs ≤ m :=
  (ok qs len).upper bounded

theorem Supported.demand (ok : Supported C v u f) (args : List TShape)
    (live : ¬ feed (feed f [a,x,p,z,y,b]) args ≤ TShape.bot) :
    ∃ α i q w, Point C Valuation.nil (eqRecType.instL [v,u]) [α,i,q,w,i,TShape.bot] w ∧
      α ≤ a ∧ i ≤ x ∧ q ≤ p ∧ w ≤ z ∧ i ≤ y ∧ ¬ feed w args ≤ TShape.bot := by
  obtain ⟨w,⟨α,i,q,point,below⟩,read⟩ := (ok _ rfl).contributes args live
  exact ⟨α,i,q,w,point,below.get (i := 0) (by simp) (by simp),
    below.get (i := 1) (by simp) (by simp),below.get (i := 2) (by simp) (by simp),
    below.get (i := 3) (by simp) (by simp),below.get (i := 4) (by simp) (by simp),read⟩

def Certified (C : Constant) (v u : VLevel) (m : TShape) :=
  ∃ f t, m ≤ f ∧ f.HasType t ∧ LE_InterpWith C Valuation.nil t (eqRecType.instL [v,u]) ∧
    Supported C v u f

theorem Certified.lower (ok : Certified C v u f) (le : g ≤ f) : Certified C v u g := by
  obtain ⟨h,t,small,r⟩ := ok
  exact ⟨h,t,TShape.le_trans le small,r⟩

theorem Certified.support (ok : Certified C v u f) : Supported C v u f := by
  obtain ⟨_,_,le,_,_,covered⟩ := ok
  exact covered.lower le

theorem Certified.graph (ok : Certified C v u f) :
    Graph C (eqRecType.instL [v,u]) minor f := by
  obtain ⟨_,_,le,typed,domain,covered⟩ := ok
  exact ⟨_,_,le,typed,domain,covered.bound⟩

theorem Certified.combine (lo : Lower C) (jo : Directed C)
    (left : Certified C v u m) (right : Certified C v u n) :
    ∃ hc : m.Compat n, Certified C v u (TShape.join m n hc) := by
  obtain ⟨f,F,l,tf,hF,a⟩ := left
  obtain ⟨g,G,r,tg,hG,b⟩ := right
  have hc := a.bound.compat b.bound (leading lo hF) (leading lo hG) tf tg
  obtain ⟨dom,typeObs⟩ := LE_InterpWith.compat_join lo jo (Valuation.LE.refl _) hF hG
  exact ⟨hc.mono l r,_,_,TShape.join_lub _
      (TShape.le_trans l (TShape.join_le_l hc)) (TShape.le_trans r (TShape.join_le_r hc)),
    TShape.HasType.join hc dom tf tg,typeObs,a.join b hc⟩

theorem issue (lo : Lower C)
    (point : Point C Valuation.nil (eqRecType.instL [v,u]) [a,x,p,z,x,TShape.bot] z) :
    ∃ f, Certified C v u f ∧ z ≤ feed f [a,x,p,z,x,TShape.bot] := by
  obtain ⟨f,t,domain,typed,output,rows⟩ := point.realize lo
  refine ⟨f,⟨f,t,TShape.le_refl _,typed,domain,?_⟩,output⟩
  intro xs len
  rcases rows xs len with bottom | ⟨below,le⟩
  · exact .none bottom
  exact .point ⟨a,x,p,point,below⟩ le

theorem point_levels (respects : Respects C)
    {ρ : Valuation} {A B : Expr} (point : Point C ρ A qs z) (eq : EqUpToLevels A B) :
    Point C ρ B qs z := by
  induction point generalizing B with
  | answer seen typed => exact .answer (respects.action eq seen) typed
  | arg seen typed _ ih =>
    cases eq with
    | forallE dom body => exact .arg (respects.action dom seen) typed (ih body)

theorem Certified.levels (ok : Certified C v u f) (respects : Respects C)
    (result : v ≈ v') (domain : u ≈ u') : Certified C v' u' f := by
  obtain ⟨g,T,le,typed,observed,support⟩ := ok
  have eq := telescope_equiv result domain
  refine ⟨g,T,le,typed,respects.action eq observed,?_⟩
  intro args len
  apply (support args len).map
  rintro w ⟨A,i,q,h,smaller⟩
  exact ⟨A,i,q,point_levels respects h eq,smaller⟩

/-- Only the Eq.rec clause has extra obligations. -/
inductive Indexed (C : Constant) : Constant where
  | old {m : TShape} {c : Name} {ls : List VLevel} :
      c ≠ recName eqName → C m c ls → Indexed C m c ls
  | recursor {v u : VLevel} {m : TShape} :
      Certified C v u m → Indexed C m (recName eqName) [v,u]

theorem forget {c : Name} {ls : List VLevel} (h : Indexed C m c ls) :
    WithRec C m c ls := by
  cases h with
  | old ne h => exact .old ne h
  | recursor h => exact .recursor h.graph

theorem lower (closed : Lower C) : Lower (Indexed C) := by
  intro m n c ls le h
  cases h with
  | old ne h => exact .old ne (closed le h)
  | recursor h => exact .recursor (h.lower le)

theorem directed (closed : Lower C) (join : Directed C) : Directed (Indexed C) := by
  intro m n c ls left right
  cases left with
  | old ne h =>
    cases right with
    | recursor => exact (ne rfl).elim
    | old _ k =>
      obtain ⟨ok,both⟩ := join h k
      exact ⟨ok,both.imp_right (.old ne)⟩
  | recursor h =>
    cases right with
    | old ne => exact (ne rfl).elim
    | recursor k =>
      obtain ⟨ok,both⟩ := h.combine closed join k
      exact ⟨ok,.inr (.recursor both)⟩

theorem levels (respects : Respects C) : Respects (Indexed C) := by
  intro m c us vs same h
  cases h with
  | old ne h => exact .old ne (respects same h)
  | recursor g =>
    cases same with
    | cons v r =>
      cases r with
      | cons u done =>
        cases done
        exact .recursor (g.levels respects v u)

theorem support {ρ : Valuation}
    (seen : LE_InterpWith (Indexed C) ρ m (.const (recName eqName) [v,u])) :
    Supported C v u m := by
  cases seen with
  | bot low =>
    intro xs _
    exact .none (by simpa only [feed_bot] using feed_mono low xs)
  | const h =>
    cases h with
    | old ne => exact (ne rfl).elim
    | recursor h => exact h.support

end Mettapedia.Languages.Lean.Spec.EqualitySupport
