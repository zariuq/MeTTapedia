module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FirstAppearance

/-!
# Holding the transforms beside the space

Keep the same occurrence identifiers on both sides. Those naming the
transforms are reserved until their copies are taken. A transform kept
beside the space has no effect on a data query. Inside, it is visible to
every pattern. The comparison therefore requires data patterns which
cannot match these descriptions, even after substitution.

Each self-clause contributes an equation between two copies of the same
closed term. Such equations have no effect on either solutions or
freshness. The latter matters for arbitrary openings of higher-order
patterns, beyond the canonical fresh opening.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled mem_fire)

universe u v w e i
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {O : Type i} {E : Extensions.{u,w,e} Hom}
  {L : Language X} {a b : Obj}

/-- A term which makes the same observation at any two assignments
with the same target. -/
def Constant (X : Frames Tm Hom) (x : Tm a) : Prop :=
  ∀ {b : Obj} (σ τ : Hom a b), X.E (X.act σ x) (X.act τ x)

theorem Transform.constant (t : Transform X) (a : Obj) : Constant X (t.atom a) := by
  intro b σ τ
  rw [t.closed, t.closed]
  exact (X.equivalence _).refl _

/-- Adding only reflexive equations on constants. -/
structure Extra (X : Frames Tm Hom) (small big : EquationStore (Tm a)) : Prop where
  keeps : ∀ q ∈ small, q ∈ big
  only : ∀ q ∈ big, q ∈ small ∨ (q.1 = q.2 ∧ Constant X q.1)

namespace Extra
variable {A B C D : EquationStore (Tm a)}

theorem refl (A : EquationStore (Tm a)) : Extra X A A :=
  ⟨fun _ h => h, fun _ h => .inl h⟩

theorem models (h : Extra X A B) (σ : Hom a b) : X.Models σ B ↔ X.Models σ A := by
  refine ⟨Frames.models_of_subset h.keeps, fun solved q mem => ?_⟩
  rcases h.only q mem with present | ⟨same,_⟩
  · exact solved q present
  · unfold Frames.Solves
    rw [same]
    exact (X.equivalence _).refl _

theorem append (ab : Extra X A B) (cd : Extra X C D) : Extra X (A ++ C) (B ++ D) := by
  constructor
  · intro q h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (ab.keeps q) (cd.keeps q))
  · intro q h
    rcases List.mem_append.mp h with left | right
    · exact (ab.only q left).imp_left (List.mem_append_left _)
    · exact (cd.only q right).imp_left (List.mem_append_right _)

theorem self (A : EquationStore (Tm a)) {t : Tm a} (closed : Constant X t) :
    Extra X A ((t,t) :: A) := by
  refine ⟨fun _ h => List.mem_cons_of_mem _ h, fun q h => ?_⟩
  rcases List.mem_cons.mp h with rfl | m
  · exact .inr ⟨rfl, closed⟩
  · exact .inl m

theorem weaken (h : Extra X A B) (σ : Hom a b) :
    Extra X (X.applyStore σ A) (X.applyStore σ B) := by
  constructor
  · rintro q mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map_of_mem (h.keeps p hp)
  · rintro q mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    rcases h.only p hp with m | ⟨same, closed⟩
    · exact .inl (List.mem_map_of_mem m)
    · refine .inr ⟨congrArg (X.act σ) same, ?_⟩
      intro c f g
      have stable := closed (X.comp f σ) (X.comp g σ)
      rw [X.act_comp, X.act_comp] at stable
      exact stable

end Extra

/-- Data stay distinct from executable descriptions at every later frame.
This is a property of the patterns, not of any particular match. -/
def Data (L : Language X) (p : Tm a) : Prop :=
  ∀ {b : Obj} (σ : Hom a b) (t : Transform X), t ∈ L.reads → ¬ X.E (X.act σ p) (t.atom b)

theorem Data.act {p : Tm a} (plain : Data L p) (σ : Hom a b) : Data L (X.act σ p) := by
  intro c τ t read
  have separate := plain (X.comp τ σ) t read
  rw [X.act_comp] at separate
  exact separate

/-- Only the patterns that inspect the space must be separate. Terms
in equality tests and tells remain unrestricted. -/
structure DataPatterns (L : Language X) (r : Rule Tm) : Prop where
  take : ∀ x ∈ r.body.take, Data L x
  read : ∀ x ∈ r.body.read, Data L x
  query : ∀ q p, .predicate q p ∈ r.body.checks → Data L p
  count : ∀ p n, .count p n ∈ r.body.checks → Data L p
  collect : ∀ x ∈ r.collect, Data L x

variable [DecidableEq O]

/-- Two spaces over the same frame and labelling. The only extra live
occurrences on the inside are the transforms beside the other space. -/
structure Pair (L : Language X) (O : Type i) [DecidableEq O] where
  frame : Obj
  label : O → Tm frame
  present : Finset O
  hidden : Finset O
  apart : Disjoint present hidden
  plain : EquationStore (Tm frame)
  marked : EquationStore (Tm frame)
  extra : Extra X plain marked
  code : ∀ o ∈ hidden, ∃ t ∈ L.reads, label o = t.atom frame

namespace Pair

variable (p : Pair L O)

def outside : State Tm O := ⟨p.frame, p.plain, p.present, p.label⟩
def inside : State Tm O := ⟨p.frame, p.marked, p.present ∪ p.hidden, p.label⟩

theorem mentions {x : Tm p.frame} (h : p.outside.Mentions x) : p.inside.Mentions x := by
  rcases h with left | right | ⟨o,mem,eq⟩
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp left
    exact .inl (List.mem_map_of_mem (p.extra.keeps e m))
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp right
    exact .inr (.inl (List.mem_map_of_mem (p.extra.keeps e m)))
  · exact .inr (.inr ⟨o, Finset.mem_union.mpr (.inl mem), eq⟩)

theorem mentions_or_closed {x : Tm p.frame} (h : p.inside.Mentions x) :
    p.outside.Mentions x ∨ Constant X x := by
  rcases h with left | right | ⟨o,mem,rfl⟩
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp left
    rcases p.extra.only e m with old | more
    · exact .inl (.inl (List.mem_map_of_mem old))
    · exact .inr more.2
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp right
    rcases p.extra.only e m with old | ⟨eq,closed⟩
    · exact .inl (.inr (.inl (List.mem_map_of_mem old)))
    · exact .inr (eq ▸ closed)
  · rcases Finset.mem_union.mp mem with old | coded
    · exact .inl (.inr (.inr ⟨o,old,rfl⟩))
    · obtain ⟨t,_,eq⟩ := p.code o coded
      exact .inr (show Constant X (p.label o) by rw [eq]; exact t.constant _)

variable {t : Transform X} (d : t.Choice O E p.frame)

theorem terms (x : Tm t.rule.locals) :
    x ∈ t.stored.terms ↔ x ∈ t.rule.terms ∨ x = t.atom t.rule.locals := by
  let allTerms (xs ys : List (Tm t.rule.locals)) :=
    xs ++ ys ++ t.rule.body.tell.map Prod.fst ++ t.rule.body.tell.map Prod.snd ++
    t.rule.body.checks.flatMap checkTerms ++ t.rule.body.produce ++ t.rule.collect
  cases h : t.mode with
  | await =>
    have eq : t.stored.terms =
        allTerms (t.atom t.rule.locals :: t.rule.body.take) t.rule.body.read := by
      simp only [Transform.stored, Rule.terms, h, allTerms]
      rfl
    erw [eq]
    suffices x ∈ allTerms (t.atom t.rule.locals :: t.rule.body.take) t.rule.body.read ↔
        x ∈ t.rule.terms ∨ x = t.atom t.rule.locals from this
    simp only [allTerms, Rule.terms, List.mem_append, List.mem_cons]
    tauto
  | whenever =>
    have eq : t.stored.terms =
        allTerms t.rule.body.take (t.atom t.rule.locals :: t.rule.body.read) := by
      simp only [Transform.stored, Rule.terms, h, allTerms]
      rfl
    erw [eq]
    suffices x ∈ allTerms t.rule.body.take (t.atom t.rule.locals :: t.rule.body.read) ↔
        x ∈ t.rule.terms ∨ x = t.atom t.rule.locals from this
    simp only [allTerms, Rule.terms, List.mem_append, List.mem_cons]
    tauto

theorem fresh : d.firing.Fresh X p.inside ↔ d.beside.Fresh X p.outside := by
  constructor
  · intro fresh b σ τ
    obtain ⟨u, st, rule⟩ := fresh b σ τ
    exact ⟨u, fun x m => st x (p.mentions m), fun x m => rule x ((terms x).mpr (.inl m))⟩
  · intro fresh b σ τ
    obtain ⟨u, st, rule⟩ := fresh b σ τ
    refine ⟨u, ?_, ?_⟩
    · intro x m
      rcases p.mentions_or_closed m with old | closed
      · exact st x old
      · have keep := closed (X.comp u (E.weaken d.ext)) σ
        erw [X.act_comp] at keep
        exact keep
    · intro x m
      rcases (terms (t := t) x).mp m with old | rfl
      · exact rule x old
      · have keep := t.constant _ (X.comp u d.opening) τ
        erw [X.act_comp] at keep
        exact keep

/-- The extra equation always has the same closed atom on both sides. -/
theorem information (self : p.label d.own = t.atom p.frame) :
    Extra X (d.beside.information X p.outside) (d.firing.information X p.inside) := by
  have prior := p.extra.weaken (E.weaken d.ext)
  cases mode : t.mode <;>
    simp only [Firing.information, Firing.matching, Firing.opened, Firing.row, RuleInstance.map,
      Transform.Choice.firing, Transform.Choice.beside, Transform.Choice.withOwn, Transform.stored,
      mode, outside, inside, List.map_cons, List.zipWith_cons_cons, self, t.closed]
  · exact ((prior.append (.self _ (t.constant _))).append (.refl _)).append (.refl _)
  · exact ((prior.append (.refl _)).append (.self _ (t.constant _))).append (.refl _)

theorem rejects {x : Tm b} (plain : Data L x) (σ : Hom p.frame b) {o : O} (h : o ∈ p.hidden) :
    ¬ X.E x (X.act σ (p.label o)) := by
  obtain ⟨r, hr, eq⟩ := p.code o h
  have bad := plain (X.id b) r hr
  rw [X.act_id] at bad
  rw [eq, r.closed]
  exact bad

theorem matches_data {x : Tm a} (plain : Data L x) (ρ : Hom p.frame a) (σ : Hom a b) :
    matchesAt X σ (fun o => X.act ρ (p.label o)) (p.present ∪ p.hidden) x =
      matchesAt X σ (fun o => X.act ρ (p.label o)) p.present x := by
  ext o
  rw [mem_matchesAt, mem_matchesAt, Finset.mem_union]
  constructor
  · rintro ⟨old | code, eq⟩
    · exact ⟨old,eq⟩
    · have bad := p.rejects (plain.act σ) (X.comp σ ρ) code
      rw [X.act_comp] at bad
      exact absurd eq bad
  · exact fun h => ⟨.inl h.1,h.2⟩

theorem holds (patterns : DataPatterns L t.rule) (σ : Hom (E.target d.ext) b) :
    d.firing.Holds X p.inside σ ↔ d.beside.Holds X p.outside σ := by
  have same : (d.firing.opened X).checks = (d.beside.opened X).checks := by
    cases h : t.mode <;>
      simp [Firing.opened, RuleInstance.map, Transform.Choice.firing, Transform.Choice.beside,
        Transform.stored, h]
  unfold Firing.Holds
  erw [same]
  refine and_congr (forall₂_congr fun c mem => ?_) (forall₂_congr fun q mem => ?_)
  · obtain ⟨c,inside,rfl⟩ := List.mem_map.mp mem
    cases c with
    | equal => exact Iff.rfl
    | count x n =>
      exact iff_of_eq (congrArg (fun m : Finset O => m.card = n)
        (p.matches_data (Data.act (patterns.count x n inside) d.opening) (E.weaken d.ext) σ))
    | predicate pred x =>
      have found := p.matches_data (Data.act (patterns.query pred x inside) d.opening) (E.weaken d.ext) σ
      have any : (∃ o ∈ p.inside.present, X.E (X.act σ (X.act d.opening x))
            (X.act σ (d.firing.row X p.inside o))) ↔
          ∃ o ∈ p.outside.present, X.E (X.act σ (X.act d.opening x))
            (X.act σ (d.beside.row X p.outside o)) := by
        have both := iff_of_eq (congrArg Finset.Nonempty found)
        simp only [Finset.Nonempty, mem_matchesAt] at both
        exact both
      cases pred with
      | any => exact any
      | none =>
        exact (Quantifier.holds_none_iff_not_any _ _).trans
          ((not_congr any).trans (Quantifier.holds_none_iff_not_any _ _).symm)
  · obtain ⟨u,seen⟩ := q
    have old : u ∈ t.rule.collect.map (X.act d.opening) := (List.of_mem_zip mem).1
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp old
    have plain : Data L (X.act d.opening x) := Data.act (patterns.collect x inside) d.opening
    exact iff_of_eq (congrArg (· = seen) (p.matches_data plain (E.weaken d.ext) σ))

end Pair
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting
