module

public import Mettapedia.GSLT.Compilation.Correctness.LabelsAndHoles
public import Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment

/-!
# Reading places off the rules

`LabelsAndHoles` says what a search over bags of labels does for a program of which some things are known: which nodes are
places, what the rules can ask about them, and where other rules start.  Here these things are read off the rules, as they
are written, for programs with sorts and native binders (`Mettapedia.OSLF.Binding`).

A rule has two sides, terms with metavariables, and a condition.  Metavariables are applied to the names that are bound
where they stand, so a rule can move things below binders.  A division of some constructors into groups can be read off if

* the left side of every rule starts with a constructor (`Reads.headed`);
* a rule that starts at a member of a group turns it into another member and keeps the parts, each of which is a metavariable
  of its own, applied to exactly the names that are bound there (`Rule.Turns`);
* its condition does not mention the parts, unless the group is marked as one that is `seen`, and then places with the
  same closed parts are alike;
* no step goes on below a member.

All this is a matter of comparing the written rules.  If it holds, the search over bags finds a goal after as many steps as
the program itself, up to labels that have changed over between places (`Reads.goal_reached_iff`), wherever these stand:
directly beside each other, or each below binders of its own.

* `Groups.tree`: a term as a tree in which a group is one constructor.  A tree says which term it is, and in which context
  as far as that matters (`Groups.tree_transfer`, `Groups.closed_of_two_contexts`).
* `Reads.step_tree_iff`: the program on trees does what the program does.
* `Reads.reading`: what `LabelsAndHoles` needs to know.
* `Examples.workshop_reads` and `Examples.compare_does_not_turn`: a program that can be read, and a rule that compares its
  parts and so is none that only changes a head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.AlikePlaces.ScopedRules

open Relation (ReflTransGen)
open Mettapedia.OSLF.Binding (Signature Ctx Var Args Ren Sub MetaArity MetaOp withMetas prefixArgs rename renameArgs liftRen liftSub
  weakenVar argsToSub ContextualAssignment injPrefix)
open Mettapedia.OSLF.Binding.ContextualAssignment (instantiate instantiateArgs joinSub weakenSub mapRen)

variable {S : Signature}

/-- Terms with sorts and native binders. -/
abbrev Scoped (S : Signature) := Mettapedia.OSLF.Binding.Term S

/-! ## Rules and steps -/

/-- What the metavariables stand for, for those that a condition asks about. -/
abbrev Asked (metas : List (MetaArity S)) (asks : Fin metas.length → Prop) (Γ : Ctx S) :=
  (i : Fin metas.length) → asks i → Scoped S ((metas.get i).1 ++ Γ) (metas.get i).2

/-- Nothing is bound in the empty context, so there is one way from it to any other one. -/
def fromNothing (Γ : Ctx S) : Ren S [] Γ
  | _, v => by cases v

/-- The same for terms. -/
def nothing (Γ : Ctx S) : Sub S [] Γ
  | _, v => by cases v

/-- A rule.  Both sides are terms with metavariables, which are applied to the names that are bound where they stand.  The
condition can be anything that is asked about what some of the metavariables stand for; about closed terms it says the
same wherever they stand. -/
structure Rule (S : Signature) where
  metas : List (MetaArity S)
  sort : S.Srt
  left : Scoped (withMetas S metas) [] sort
  right : Scoped (withMetas S metas) [] sort
  asks : Fin metas.length → Prop
  holds : (Γ : Ctx S) → Asked metas asks Γ → Prop
  holds_closed : ∀ (Γ : Ctx S) (v : Asked metas asks []),
    holds Γ (fun i h => rename (liftRen (fromNothing Γ) (metas.get i).1) (v i h)) ↔ holds [] v

/-- One side of a rule, with something for each metavariable. -/
abbrev side {metas : List (MetaArity S)} {Γ : Ctx S} (body : ContextualAssignment S metas Γ) {s : S.Srt}
    (t : Scoped (withMetas S metas) [] s) : Scoped S Γ s :=
  instantiate body (fun _ v => .var v) (nothing Γ) t

/-- The rule turns `t` into `u`. -/
def Rule.Fires (r : Rule S) {Γ : Ctx S} (t u : Scoped S Γ r.sort) : Prop :=
  ∃ body : ContextualAssignment S r.metas Γ, r.holds Γ (fun i _ => body i) ∧ t = side body r.left ∧ u = side body r.right

/-- The part at a port. -/
def part : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → (i : Fin as.length) → Scoped S ((as.get i).1 ++ Γ) (as.get i).2
  | _ :: _, _, .cons t _, ⟨0, _⟩ => t
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩ => part rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Another part at this port. -/
def exchange : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → (i : Fin as.length) → Scoped S ((as.get i).1 ++ Γ) (as.get i).2 →
    Args S as Γ
  | _ :: _, _, .cons _ rest, ⟨0, _⟩, v => .cons v rest
  | _ :: _, _, .cons t rest, ⟨i + 1, h⟩, v => .cons t (exchange rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ v)

/-- A program: rules, and the ports below which steps are allowed. -/
structure Rules (S : Signature) where
  rule : Rule S → Prop
  through : {s : S.Srt} → S.Op s → ℕ → Prop

/-- One step of the program, also below binders. -/
inductive Step (R : Rules S) : {Γ : Ctx S} → {s : S.Srt} → Scoped S Γ s → Scoped S Γ s → Prop
  | here {Γ : Ctx S} {r : Rule S} {t u : Scoped S Γ r.sort} : R.rule r → r.Fires t u → Step R t u
  | inside {Γ : Ctx S} {s : S.Srt} {o : S.Op s} {args : Args S (S.arity o) Γ} {i : Fin (S.arity o).length}
      {v : Scoped S (((S.arity o).get i).1 ++ Γ) ((S.arity o).get i).2} :
      R.through o i → Step R (part args i) v → Step R (.op o args) (.op o (exchange args i v))

/-! ## Rules that change a head only -/

/-- A metavariable, applied to exactly the names that are bound at its place. -/
abbrev slot (metas : List (MetaArity S)) (i : Fin metas.length) : Scoped (withMetas S metas) ((metas.get i).1 ++ []) (metas.get i).2 :=
  Mettapedia.OSLF.Binding.Term.op (S := withMetas S metas) (Sum.inr (MetaOp.mk i)) (prefixArgs (T := withMetas S metas) (metas.get i).1)

/-- Each part is a metavariable of its own, applied to exactly the names that are bound there. -/
inductive Plain {metas : List (MetaArity S)} : {as : List (List S.Srt × S.Srt)} → Args (withMetas S metas) as [] → List (Fin metas.length) → Prop
  | nil : Plain .nil []
  | cons {i : Fin metas.length} {as : List (List S.Srt × S.Srt)} {rest : Args (withMetas S metas) as []} {l : List (Fin metas.length)} :
      i ∉ l → Plain rest l →
      Plain (.cons (S := withMetas S metas) (bs := (metas.get i).1) (s := (metas.get i).2) (slot metas i) rest) (i :: l)

/-- `(P $x …) ~> (Q $x …)`: the rule changes the head and keeps the parts, each of which is a variable. -/
structure Rule.Turns (r : Rule S) (p q : S.Op r.sort) : Prop where
  same : S.arity p = S.arity q
  parts : ∃ (args : Args (withMetas S r.metas) (S.arity p) []) (l : List (Fin r.metas.length)), Plain args l ∧ (∀ i, i ∈ l) ∧
    r.left = .op (.inl p) args ∧ r.right = .op (.inl q) (same ▸ args)

/-- One side of a rule at the root. -/
abbrev sides {metas : List (MetaArity S)} {Γ : Ctx S} (body : ContextualAssignment S metas Γ) {as : List (List S.Srt × S.Srt)}
    (args : Args (withMetas S metas) as []) : Args S as Γ :=
  instantiateArgs body (fun _ v => .var v) (nothing Γ) args

theorem instantiateArgs_prefix {metas : List (MetaArity S)} {Γ Δ Ξ : Ctx S} (body : ContextualAssignment S metas Γ) (ambient : Sub S Γ Δ) :
    ∀ (bs : List S.Srt) (valuation : Sub S (bs ++ Ξ) Δ) (s : S.Srt) (v : Var bs s),
      argsToSub (instantiateArgs body ambient valuation (prefixArgs (T := withMetas S metas) (Γ := Ξ) bs)) s v = valuation s (injPrefix bs v)
  | [], _, _, v => by cases v
  | _ :: rest, valuation, s, v => by
      cases v with
      | zero =>
        simp only [prefixArgs, instantiateArgs, instantiate, argsToSub, injPrefix]
        rfl
      | succ w =>
        simp only [prefixArgs, instantiateArgs, argsToSub, injPrefix]
        rw [Mettapedia.OSLF.Binding.ContextualAssignment.instantiateArgs_renameArgs]
        exact instantiateArgs_prefix body ambient rest (fun s v => valuation s (.succ v)) s w

theorem joinSub_var {Γ Δ : Ctx S} : ∀ (bs : List S.Srt) (rho : Ren S (bs ++ Γ) Δ) (s : S.Srt) (v : Var (bs ++ Γ) s),
    joinSub (S := S) (dependencies := bs) (fun s v => .var (rho s (injPrefix bs v))) (fun s v => .var (rho s (weakenVar bs v))) s v = .var (rho s v)
  | [], _, _, _ => rfl
  | _ :: bs, rho, s, v => by
      cases v with
      | zero => rfl
      | succ w => exact joinSub_var bs (fun s v => rho s (.succ v)) s w

/-- A metavariable at its own place stands for what is given for it. -/
theorem instantiate_slot {metas : List (MetaArity S)} {Γ : Ctx S} (body : ContextualAssignment S metas Γ) (i : Fin metas.length) :
    instantiate body (weakenSub (S := S) (metas.get i).1 fun _ v => .var v) (liftSub (nothing Γ) (metas.get i).1) (slot metas i) = body i := by
  have : (joinSub (argsToSub (instantiateArgs body (weakenSub (S := S) (metas.get i).1 fun _ v => .var v)
      (liftSub (nothing Γ) (metas.get i).1) (prefixArgs (T := withMetas S metas) (Γ := []) (metas.get i).1)))
      (weakenSub (S := S) (metas.get i).1 fun _ v => .var v)) = fun _ v => .var v := by
    funext s v
    have own := joinSub_var (Γ := Γ) (metas.get i).1 (fun _ v => v) s v
    rw [← own]
    congr 1
    funext s v
    rw [instantiateArgs_prefix, Mettapedia.OSLF.Binding.liftSub_injPrefix]
  exact (congrArg (fun sigma => Mettapedia.OSLF.Binding.bind sigma (body i)) this).trans (Mettapedia.OSLF.Binding.bind_id _)

theorem cast_cast {as bs cs : List (List S.Srt × S.Srt)} (one : cs = as) (two : as = bs) (three : cs = bs) {Γ : Ctx S} (g : Args S cs Γ) :
    two ▸ (one ▸ g) = three ▸ g := by
  subst one
  subst two
  rfl

theorem cast_renameArgs {as bs : List (List S.Srt × S.Srt)} (same : as = bs) {Γ Δ : Ctx S} (rho : Ren S Γ Δ) (g : Args S as Γ) :
    same ▸ renameArgs rho g = renameArgs rho (same ▸ g) := by
  subst same
  rfl

theorem args_nil {Γ : Ctx S} (given : Args S [] Γ) : given = .nil := by
  cases given
  rfl

theorem args_cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (given : Args S ((bs, s) :: as) Γ) :
    ∃ t rest, given = .cons t rest := by
  cases given with
  | cons t rest => exact ⟨t, rest, rfl⟩

section Plain

variable {metas : List (MetaArity S)} {as : List (List S.Srt × S.Srt)} {args : Args (withMetas S metas) as []} {l : List (Fin metas.length)}
  {Γ Δ : Ctx S}

theorem sides_slot (body : ContextualAssignment S metas Γ) (i : Fin metas.length) (rest : Args (withMetas S metas) as []) :
    sides body (.cons (S := withMetas S metas) (bs := (metas.get i).1) (s := (metas.get i).2) (slot metas i) rest) = .cons (body i) (sides body rest) := by
  exact congrArg (fun t => Args.cons t (sides body rest)) (instantiate_slot body i)

/-- The parts of an instance say what each metavariable stands for. -/
theorem Plain.unique (plain : Plain args l) {body body' : ContextualAssignment S metas Γ} (same : sides body args = sides body' args) :
    ∀ i ∈ l, body i = body' i := by
  induction plain with
  | nil => exact fun i inside => absurd inside List.not_mem_nil
  | cons _ _ ih =>
    rw [sides_slot, sides_slot] at same
    injection same with _ _ _ _ first rest
    intro i inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact first
    · exact ih rest i inside

/-- Whatever the parts are, the metavariables can stand for them. -/
theorem Plain.exists_part (plain : Plain args l) (given : Args S as Γ) :
    ∃ f : (i : Fin metas.length) → i ∈ l → Scoped S ((metas.get i).1 ++ Γ) (metas.get i).2,
      ∀ body : ContextualAssignment S metas Γ, (∀ i h, body i = f i h) → sides body args = given := by
  induction plain with
  | nil => exact ⟨fun i inside => absurd inside List.not_mem_nil, fun _ _ => (args_nil given).symm⟩
  | @cons i as rest l new _ ih =>
    obtain ⟨t, given, rfl⟩ := args_cons given
    obtain ⟨f, right⟩ := ih given
    refine ⟨fun j inside => if same : j = i then same ▸ t else f j ((List.mem_cons.mp inside).resolve_left same), fun body fits => ?_⟩
    have first : body i = t := (fits i List.mem_cons_self).trans (dite_eq_left rfl)
    rw [sides_slot, first, right body fun j inside => ?_]
    exact (fits j (List.mem_cons_of_mem _ inside)).trans (dite_eq_right fun same : j = i => new (same ▸ inside))

theorem Plain.exists_body (plain : Plain args l) (all : ∀ i, i ∈ l) (given : Args S as Γ) : ∃ body, sides body args = given := by
  obtain ⟨f, right⟩ := plain.exists_part given
  exact ⟨fun i => f i (all i), right _ fun _ _ => rfl⟩

theorem Plain.sides_mapRen (plain : Plain args l) (rho : Ren S Γ Δ) (body : ContextualAssignment S metas Γ) :
    sides (mapRen rho body) args = renameArgs rho (sides body args) := by
  induction plain with
  | nil => rfl
  | cons _ _ ih =>
    rw [sides_slot, sides_slot, ih]
    rfl

theorem sides_cast (body : ContextualAssignment S metas Γ) {bs : List (List S.Srt × S.Srt)} (same : as = bs) (args : Args (withMetas S metas) as []) :
    sides body (same ▸ args) = same ▸ sides body args := by
  subst same
  rfl

end Plain

section Turns

variable {r : Rule S} {p q : S.Op r.sort} {Γ Δ : Ctx S}

/-- What such a rule does is to change the head. -/
theorem Rule.Turns.fires_iff (turns : r.Turns p q) {given : Args S (S.arity p) Γ} {u : Scoped S Γ r.sort} :
    r.Fires (.op p given) u ↔ r.Fires (.op p given) (.op q (turns.same ▸ given)) ∧ u = .op q (turns.same ▸ given) := by
  constructor
  · intro fires
    obtain ⟨args, l, -, -, left, right⟩ := turns.parts
    obtain ⟨body, holds, before, after⟩ := fires
    have own : Mettapedia.OSLF.Binding.Term.op p given = .op p (sides body args) := before.trans (by rw [left]; rfl)
    injection own with _ _ _ own
    have there : u = .op q (turns.same ▸ given) := by
      rw [after, right, own, ← sides_cast]
      rfl
    exact ⟨⟨body, holds, before, there ▸ after⟩, there⟩
  · rintro ⟨fires, rfl⟩
    exact fires

/-- Whether it may do so depends on what the condition says about the parts, and on nothing else. -/
theorem Rule.Turns.fires_iff_holds (turns : r.Turns p q) :
    ∃ (args : Args (withMetas S r.metas) (S.arity p) []) (l : List (Fin r.metas.length)), Plain args l ∧ (∀ i, i ∈ l) ∧
      ∀ {Γ : Ctx S} (given : Args S (S.arity p) Γ), r.Fires (.op p given) (.op q (turns.same ▸ given)) ↔
        ∃ body : ContextualAssignment S r.metas Γ, r.holds Γ (fun i _ => body i) ∧ sides body args = given := by
  obtain ⟨args, l, plain, all, left, right⟩ := turns.parts
  refine ⟨args, l, plain, all, fun given => ⟨fun ⟨body, holds, before, _⟩ => ⟨body, holds, ?_⟩, fun ⟨body, holds, own⟩ => ⟨body, holds, ?_, ?_⟩⟩⟩
  · have own : Mettapedia.OSLF.Binding.Term.op p given = .op p (sides body args) := before.trans (by rw [left]; rfl)
    injection own with _ _ _ own
    exact own.symm
  · rw [left, ← own]
    rfl
  · rw [right, ← own, ← sides_cast]
    rfl

/-- If the condition asks nothing about the parts, then it is the same for all places. -/
theorem Rule.Turns.fires_unasked (turns : r.Turns p q) (unasked : ∀ i, ¬ r.asks i) (given : Args S (S.arity p) Γ) :
    r.Fires (.op p given) (.op q (turns.same ▸ given)) ↔ r.holds [] fun i h => absurd h (unasked i) := by
  obtain ⟨args, l, plain, all, fires⟩ := turns.fires_iff_holds
  rw [fires]
  have same (body : ContextualAssignment S r.metas Γ) : r.holds Γ (fun i _ => body i) ↔ r.holds [] fun i h => absurd h (unasked i) := by
    rw [← r.holds_closed Γ]
    exact iff_of_eq (congrArg _ (funext fun i => funext fun h => absurd h (unasked i)))
  constructor
  · rintro ⟨body, holds, -⟩
    exact (same body).mp holds
  · intro holds
    obtain ⟨body, own⟩ := plain.exists_body all given
    exact ⟨body, (same body).mpr holds, own⟩

/-- For closed parts it is the same wherever the place stands. -/
theorem Rule.Turns.fires_closed (turns : r.Turns p q) (given : Args S (S.arity p) []) :
    r.Fires (.op p (renameArgs (fromNothing Γ) given)) (.op q (turns.same ▸ renameArgs (fromNothing Γ) given)) ↔
      r.Fires (.op p given) (.op q (turns.same ▸ given)) := by
  obtain ⟨args, l, plain, all, fires⟩ := turns.fires_iff_holds
  rw [fires, fires]
  constructor
  · rintro ⟨body, holds, own⟩
    obtain ⟨closed, there⟩ := plain.exists_body all given
    have same : body = mapRen (fromNothing Γ) closed :=
      funext fun i => plain.unique (own.trans (by rw [plain.sides_mapRen, there])) i (all i)
    subst same
    exact ⟨closed, (r.holds_closed Γ fun i _ => closed i).mp holds, there⟩
  · rintro ⟨closed, holds, own⟩
    exact ⟨mapRen (fromNothing Γ) closed, (r.holds_closed Γ fun i _ => closed i).mpr holds, by rw [plain.sides_mapRen, own]⟩

end Turns

/-! ## Terms as trees -/

/-- Constructors that belong together.  All members of a group have the same sort and the same parts. -/
structure Groups (S : Signature) where
  K : Type
  sort : K → S.Srt
  arity : K → List (List S.Srt × S.Srt)
  group : {s : S.Srt} → S.Op s → Option K
  arity_eq : ∀ {s : S.Srt} {o : S.Op s} {k : K}, group o = some k → S.arity o = arity k

namespace Groups

variable (G : Groups S)

/-- The constructors of the trees.  A group is one constructor, and which member stands there is its label.  Every other
node, and every variable, says in which context it stands. -/
abbrev Con := G.K ⊕ (Σ Γ : Ctx S, Σ s : S.Srt, S.Op s ⊕ Var Γ s)

abbrev ar : G.Con → ℕ
  | .inl k => (G.arity k).length
  | .inr ⟨_, _, .inl o⟩ => (S.arity o).length
  | .inr ⟨_, _, .inr _⟩ => 0

abbrev Lab : G.Con → Type
  | .inl k => {o : Σ s : S.Srt, S.Op s // G.group o.2 = some k}
  | .inr _ => Unit

abbrev Tree := Term G.ar G.Lab

/-- The tree with this constructor of the program at its root. -/
def node (Γ : Ctx S) {s : S.Srt} (o : S.Op s) (parts : Fin (S.arity o).length → G.Tree) : G.Tree :=
  match own : G.group o with
  | some k => .node (.inl k) ⟨⟨s, o⟩, own⟩ fun i => parts (i.cast (congrArg List.length (G.arity_eq own)).symm)
  | none => .node (.inr ⟨Γ, s, .inl o⟩) () parts

theorem node_some (Γ : Ctx S) {s : S.Srt} {o : S.Op s} {k : G.K} (own : G.group o = some k) (parts : Fin (S.arity o).length → G.Tree) :
    G.node Γ o parts = .node (.inl k) ⟨⟨s, o⟩, own⟩ fun i => parts (i.cast (congrArg List.length (G.arity_eq own)).symm) := by
  unfold node
  split
  · next k' own' =>
    obtain rfl : k' = k := Option.some.inj (own'.symm.trans own)
    rfl
  · next none => exact absurd (own.symm.trans none) (by simp)

theorem node_none (Γ : Ctx S) {s : S.Srt} {o : S.Op s} (own : G.group o = none) (parts : Fin (S.arity o).length → G.Tree) :
    G.node Γ o parts = .node (.inr ⟨Γ, s, .inl o⟩) () parts := by
  unfold node
  split
  · next k own' => exact absurd (own'.symm.trans own) (by simp)
  · rfl

mutual
/-- A term as a tree. -/
def tree : {Γ : Ctx S} → {s : S.Srt} → Scoped S Γ s → G.Tree
  | Γ, s, .var v => .node (.inr ⟨Γ, s, .inr v⟩) () fun i => i.elim0
  | Γ, _, .op o args => G.node Γ o (trees args)

def trees : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → Fin as.length → G.Tree
  | _, _, .nil => fun i => i.elim0
  | _ :: _, _, .cons t rest => Fin.cons (tree t) (trees rest)
end

mutual
/-- A tree says which term it is, and in which context as far as this matters: what looks like a closed term, put
into another context, is this closed term. -/
theorem tree_transfer : {Θ : Ctx S} → {s : S.Srt} → (t₀ : Scoped S Θ s) → {Γ Γ' : Ctx S} → {rho : Ren S Θ Γ} → {rho' : Ren S Θ Γ'} →
    (∀ (h : Γ = Γ') (s : S.Srt) (v : Var Θ s), h ▸ rho s v = rho' s v) → {t : Scoped S Γ s} → G.tree t = G.tree (rename rho' t₀) → t = rename rho t₀
  | Θ, s, .var v, Γ, Γ', rho, rho', compatible, t, same => by
      cases t with
      | var w =>
        simp only [rename, tree, Term.node.injEq] at same
        obtain ⟨same, -⟩ := same
        obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj same)
        obtain ⟨-, same⟩ := Sigma.mk.inj (eq_of_heq same)
        obtain rfl := Sum.inr.inj (eq_of_heq same)
        rw [rename, ← compatible rfl]
      | op o args =>
        exfalso
        simp only [rename, tree] at same
        cases own : G.group o with
        | some k =>
          rw [G.node_some _ own] at same
          simp only [Term.node.injEq, reduceCtorEq, false_and] at same
        | none =>
          rw [G.node_none _ own] at same
          simp only [Term.node.injEq] at same
          obtain ⟨same, -⟩ := same
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj same)
          obtain ⟨-, same⟩ := Sigma.mk.inj (eq_of_heq same)
          exact absurd (eq_of_heq same) (by simp)
  | Θ, s, .op o₀ args₀, Γ, Γ', rho, rho', compatible, t, same => by
      cases t with
      | var w =>
        exfalso
        simp only [rename, tree] at same
        cases own : G.group o₀ with
        | some k =>
          rw [G.node_some _ own] at same
          simp only [Term.node.injEq, reduceCtorEq, false_and] at same
        | none =>
          rw [G.node_none _ own] at same
          simp only [Term.node.injEq] at same
          obtain ⟨same, -⟩ := same
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj same)
          obtain ⟨-, same⟩ := Sigma.mk.inj (eq_of_heq same)
          exact absurd (eq_of_heq same) (by simp)
      | op o args =>
        simp only [rename, tree] at same
        have both : o = o₀ ∧ HEq (G.trees args) (G.trees (renameArgs rho' args₀)) := by
          cases own : G.group o with
          | some k =>
            cases own₀ : G.group o₀ with
            | some k₀ =>
              rw [G.node_some _ own, G.node_some _ own₀] at same
              simp only [Term.node.injEq] at same
              obtain ⟨head, label, parts⟩ := same
              obtain rfl := Sum.inl.inj head
              obtain rfl := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (eq_of_heq label))).2
              refine ⟨rfl, heq_of_eq (funext fun i => ?_)⟩
              exact congrFun (eq_of_heq parts) (i.cast (congrArg List.length (G.arity_eq own)))
            | none =>
              rw [G.node_some _ own, G.node_none _ own₀] at same
              simp only [Term.node.injEq, reduceCtorEq, false_and] at same
          | none =>
            cases own₀ : G.group o₀ with
            | some k₀ =>
              rw [G.node_none _ own, G.node_some _ own₀] at same
              simp only [Term.node.injEq, reduceCtorEq, false_and] at same
            | none =>
              rw [G.node_none _ own, G.node_none _ own₀] at same
              simp only [Term.node.injEq] at same
              obtain ⟨head, -, parts⟩ := same
              obtain ⟨rfl, head⟩ := Sigma.mk.inj (Sum.inr.inj head)
              obtain ⟨-, head⟩ := Sigma.mk.inj (eq_of_heq head)
              obtain rfl := Sum.inl.inj (eq_of_heq head)
              exact ⟨rfl, parts⟩
        obtain ⟨rfl, parts⟩ := both
        rw [rename, trees_transfer args₀ compatible (eq_of_heq parts)]

theorem trees_transfer : {as : List (List S.Srt × S.Srt)} → {Θ : Ctx S} → (args₀ : Args S as Θ) → {Γ Γ' : Ctx S} → {rho : Ren S Θ Γ} →
    {rho' : Ren S Θ Γ'} → (∀ (h : Γ = Γ') (s : S.Srt) (v : Var Θ s), h ▸ rho s v = rho' s v) → {args : Args S as Γ} →
    G.trees args = G.trees (renameArgs rho' args₀) → args = renameArgs rho args₀
  | [], _, .nil, _, _, _, _, _, args, _ => args_nil args
  | (bs, s) :: as, Θ, .cons t₀ rest₀, Γ, Γ', rho, rho', compatible, args, same => by
      obtain ⟨t, rest, rfl⟩ := args_cons args
      simp only [renameArgs, trees] at same
      obtain ⟨first, others⟩ := Fin.cons_inj.mp same
      have compatible' : ∀ (h : bs ++ Γ = bs ++ Γ') (s : S.Srt) (v : Var (bs ++ Θ) s), h ▸ liftRen rho bs s v = liftRen rho' bs s v := by
        intro h s v
        obtain rfl := List.append_cancel_left h
        have : rho = rho' := funext fun s => funext fun v => compatible rfl s v
        rw [this]
      rw [renameArgs, tree_transfer t₀ compatible' first, trees_transfer rest₀ compatible others]
end

theorem tree_injective {Γ : Ctx S} {s : S.Srt} : Function.Injective (G.tree (Γ := Γ) (s := s)) := by
  intro t u same
  have := G.tree_transfer u (rho := fun _ v => v) (rho' := fun _ v => v) (fun _ _ _ => rfl) (t := t) (by rw [Mettapedia.OSLF.Binding.rename_id]; exact same)
  rwa [Mettapedia.OSLF.Binding.rename_id] at this

theorem trees_injective {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} : Function.Injective (G.trees (as := as) (Γ := Γ)) := by
  intro args args' same
  have := G.trees_transfer args' (rho := fun _ v => v) (rho' := fun _ v => v) (fun _ _ _ => rfl) (args := args) (by rw [Mettapedia.OSLF.Binding.renameArgs_id]; exact same)
  rwa [Mettapedia.OSLF.Binding.renameArgs_id] at this

theorem trees_part : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → (args : Args S as Γ) → (i : Fin as.length) → G.trees args i = G.tree (part args i)
  | _ :: _, _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩ => trees_part rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem trees_exchange : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → (args : Args S as Γ) → (i : Fin as.length) →
    (v : Scoped S ((as.get i).1 ++ Γ) (as.get i).2) → G.trees (exchange args i v) = Function.update (G.trees args) i (G.tree v)
  | _ :: _, _, .cons _ rest, ⟨0, _⟩, v => by
      rw [exchange, trees, trees]
      exact (Fin.update_cons_zero ..).symm
  | _ :: _, _, .cons t rest, ⟨i + 1, h⟩, v => by
      rw [exchange, trees, trees, trees_exchange rest]
      exact (Fin.cons_update ..)

mutual
/-- What looks the same in two different contexts does not depend on either: it is a closed term. -/
theorem closed_of_two_contexts : {Γ Γ' : Ctx S} → {s : S.Srt} → Γ ≠ Γ' → (t : Scoped S Γ s) → (t' : Scoped S Γ' s) → G.tree t = G.tree t' →
    ∃ c : Scoped S [] s, t = rename (fromNothing Γ) c
  | Γ, Γ', s, differ, .var v, t', same => by
      exfalso
      cases t' with
      | var w =>
        simp only [tree, Term.node.injEq] at same
        exact differ (Sigma.mk.inj (Sum.inr.inj same.1)).1
      | op o args =>
        simp only [tree] at same
        cases own : G.group o with
        | some k =>
          rw [G.node_some _ own] at same
          simp only [Term.node.injEq, reduceCtorEq, false_and] at same
        | none =>
          rw [G.node_none _ own] at same
          simp only [Term.node.injEq] at same
          exact differ (Sigma.mk.inj (Sum.inr.inj same.1)).1
  | Γ, Γ', s, differ, .op o args, t', same => by
      cases own : G.group o with
      | none =>
        exfalso
        rw [tree, G.node_none _ own] at same
        cases t' with
        | var w =>
          simp only [tree, Term.node.injEq] at same
          exact differ (Sigma.mk.inj (Sum.inr.inj same.1)).1
        | op o' args' =>
          rw [tree] at same
          cases own' : G.group o' with
          | some k =>
            rw [G.node_some _ own'] at same
            simp only [Term.node.injEq, reduceCtorEq, false_and] at same
          | none =>
            rw [G.node_none _ own'] at same
            simp only [Term.node.injEq] at same
            exact differ (Sigma.mk.inj (Sum.inr.inj same.1)).1
      | some k =>
        cases t' with
        | var w =>
          simp only [tree] at same
          rw [G.node_some _ own] at same
          simp only [Term.node.injEq, reduceCtorEq, false_and] at same
        | op o' args' =>
          simp only [tree] at same
          rw [G.node_some _ own] at same
          cases own' : G.group o' with
          | none =>
            rw [G.node_none _ own'] at same
            simp only [Term.node.injEq, reduceCtorEq, false_and] at same
          | some k' =>
            rw [G.node_some _ own'] at same
            simp only [Term.node.injEq] at same
            obtain ⟨head, label, parts⟩ := same
            obtain rfl := Sum.inl.inj head
            obtain rfl := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (eq_of_heq label))).2
            have parts : G.trees args = G.trees args' :=
              funext fun i => congrFun (eq_of_heq parts) (i.cast (congrArg List.length (G.arity_eq own)))
            obtain ⟨c, rfl⟩ := closed_args_of_two_contexts differ args args' parts
            exact ⟨.op o c, rfl⟩

theorem closed_args_of_two_contexts : {as : List (List S.Srt × S.Srt)} → {Γ Γ' : Ctx S} → Γ ≠ Γ' → (args : Args S as Γ) → (args' : Args S as Γ') →
    G.trees args = G.trees args' → ∃ c : Args S as [], args = renameArgs (fromNothing Γ) c
  | [], _, _, _, args, _, _ => ⟨.nil, args_nil args⟩
  | (bs, s) :: as, Γ, Γ', differ, .cons t rest, args', same => by
      obtain ⟨t', rest', rfl⟩ := args_cons args'
      simp only [trees] at same
      obtain ⟨first, others⟩ := Fin.cons_inj.mp same
      obtain ⟨c, rfl⟩ := closed_of_two_contexts (fun same => differ (List.append_cancel_left same)) t t' first
      obtain ⟨d, rfl⟩ := closed_args_of_two_contexts differ rest rest' others
      refine ⟨.cons (rename (fromNothing (bs ++ [])) c) d, ?_⟩
      rw [renameArgs, Mettapedia.OSLF.Binding.rename_comp]
      congr 2
      funext s v
      cases v
end

/-- A member of a group with these parts. -/
def put {Γ : Ctx S} {s : S.Srt} {o : S.Op s} {k : G.K} (own : G.group o = some k) (g : Args S (G.arity k) Γ) : Scoped S Γ s :=
  .op o ((G.arity_eq own).symm ▸ g)

theorem trees_cast {as bs : List (List S.Srt × S.Srt)} (same : as = bs) {Γ : Ctx S} (g : Args S as Γ) :
    (fun i => G.trees g (i.cast (congrArg List.length same).symm)) = G.trees (same ▸ g) := by
  subst same
  rfl

theorem tree_put {Γ : Ctx S} {s : S.Srt} {o : S.Op s} {k : G.K} (own : G.group o = some k) (g : Args S (G.arity k) Γ) :
    G.tree (G.put own g) = .node (.inl k) ⟨⟨s, o⟩, own⟩ (G.trees g) := by
  rw [put, tree, G.node_some _ own, G.trees_cast (G.arity_eq own), cast_cast (G.arity_eq own).symm (G.arity_eq own) rfl]

theorem exists_put {Γ : Ctx S} {s : S.Srt} {o : S.Op s} {k : G.K} (own : G.group o = some k) (args : Args S (S.arity o) Γ) :
    ∃ g : Args S (G.arity k) Γ, (Mettapedia.OSLF.Binding.Term.op o args) = G.put own g := by
  exact ⟨G.arity_eq own ▸ args, by rw [put, cast_cast (G.arity_eq own) (G.arity_eq own).symm rfl]⟩

/-- Outside of the groups a tree says which term it is, and in which context. -/
theorem eq_of_tree_none {Γ Γ' : Ctx S} {s s' : S.Srt} {o : S.Op s} (own : G.group o = none) (args : Args S (S.arity o) Γ) (t : Scoped S Γ' s')
    (same : G.tree t = G.tree (.op o args)) : Γ' = Γ ∧ s' = s ∧ HEq t (Mettapedia.OSLF.Binding.Term.op o args) := by
  have there := same
  simp only [tree] at same
  rw [G.node_none _ own] at same
  cases t with
  | var w =>
    simp only [tree, Term.node.injEq] at same
    obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj same.1)
    obtain ⟨rfl, same⟩ := Sigma.mk.inj (eq_of_heq same)
    exact absurd (eq_of_heq same) (by simp)
  | op o' args' =>
    simp only [tree] at same
    cases own' : G.group o' with
    | some k =>
      rw [G.node_some _ own'] at same
      simp only [Term.node.injEq, reduceCtorEq, false_and] at same
    | none =>
      rw [G.node_none _ own'] at same
      simp only [Term.node.injEq] at same
      obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj same.1)
      obtain ⟨rfl, -⟩ := Sigma.mk.inj (eq_of_heq same)
      exact ⟨rfl, rfl, heq_of_eq (G.tree_injective there)⟩

/-- In a group it says which member it is, and the parts look the same. -/
theorem eq_of_tree_some {Γ Γ' : Ctx S} {s s' : S.Srt} {o : S.Op s} {k : G.K} (own : G.group o = some k) (g : Args S (G.arity k) Γ) (t : Scoped S Γ' s')
    (same : G.tree t = G.tree (G.put own g)) : ∃ g' : Args S (G.arity k) Γ', s' = s ∧ HEq t (G.put own g') ∧ G.trees g' = G.trees g := by
  rw [G.tree_put own] at same
  cases t with
  | var w => simp only [tree, Term.node.injEq, reduceCtorEq, false_and] at same
  | op o' args' =>
    cases own' : G.group o' with
    | none =>
      simp only [tree] at same
      rw [G.node_none _ own'] at same
      simp only [Term.node.injEq, reduceCtorEq, false_and] at same
    | some k' =>
      obtain ⟨g', here⟩ := G.exists_put own' args'
      rw [here, G.tree_put own'] at same
      simp only [Term.node.injEq] at same
      obtain ⟨head, label, parts⟩ := same
      obtain rfl := Sum.inl.inj head
      have label := congrArg Subtype.val (eq_of_heq label)
      obtain ⟨rfl, label⟩ := Sigma.mk.inj label
      obtain rfl := eq_of_heq label
      exact ⟨g', rfl, heq_of_eq here, eq_of_heq parts⟩

end Groups

/-! ## The reading -/

/-- What is read off the rules.  All of it can be checked on the rules as they are written: which constructor a left side
starts with, whether a rule keeps the parts of both sides, each a variable, and whether its condition mentions one.  For
some groups (`seen`) conditions may mention the parts. -/
structure Reads (R : Rules S) (G : Groups S) (seen : G.K → Prop) : Prop where
  headed : ∀ r, R.rule r → ∃ (o : S.Op r.sort) (args : Args (withMetas S r.metas) (S.arity o) []), r.left = .op (S := withMetas S r.metas) (.inl o) args
  turns : ∀ r, R.rule r → ∀ (o : S.Op r.sort) (args : Args (withMetas S r.metas) (S.arity o) []), r.left = .op (S := withMetas S r.metas) (.inl o) args →
    ∀ k, G.group o = some k → ∃ q, r.Turns o q ∧ G.group q = some k ∧ (¬ seen k → ∀ i, ¬ r.asks i)
  shut : ∀ {s : S.Srt} (o : S.Op s) (k : G.K), G.group o = some k → ∀ i, ¬ R.through o i

section Reading

variable {R : Rules S} {G : Groups S} {seen : G.K → Prop}

theorem Reads.head_of_fires (reads : Reads R G seen) {r : Rule S} (rule : R.rule r) {Γ : Ctx S} {t u : Scoped S Γ r.sort} (fires : r.Fires t u) :
    ∃ (o : S.Op r.sort) (args : Args (withMetas S r.metas) (S.arity o) []) (given : Args S (S.arity o) Γ),
      r.left = .op (S := withMetas S r.metas) (.inl o) args ∧ t = .op o given := by
  obtain ⟨o, args, left⟩ := reads.headed r rule
  obtain ⟨body, -, before, -⟩ := fires
  exact ⟨o, args, sides body args, left, before.trans (by rw [left]; rfl)⟩

/-- **What a rule does to one place, it does to all that it cannot tell from it.** -/
theorem Reads.fires_elsewhere (reads : Reads R G seen) {r : Rule S} (rule : R.rule r) {p q : S.Op r.sort} {k : G.K} (hp : G.group p = some k)
    (hq : G.group q = some k) {Γ Δ : Ctx S} {g : Args S (G.arity k) Γ} {g' : Args S (G.arity k) Δ}
    (same : seen k → ∃ c : Args S (G.arity k) [], g = renameArgs (fromNothing Γ) c ∧ g' = renameArgs (fromNothing Δ) c)
    (fires : r.Fires (G.put hp g) (G.put hq g)) : r.Fires (G.put hp g') (G.put hq g') := by
  obtain ⟨o, args, given, left, own⟩ := reads.head_of_fires rule fires
  injection own with _ _ own _
  subst own
  obtain ⟨q', turns, hq', unasked⟩ := reads.turns r rule _ args left k hp
  have two := (turns.fires_iff.mp fires).2
  injection two with _ _ two _
  subst two
  have cast {Γ : Ctx S} (g : Args S (G.arity k) Γ) : G.put hq g = .op q (turns.same ▸ ((G.arity_eq hp).symm ▸ g)) := by
    rw [Groups.put, cast_cast (G.arity_eq hp).symm turns.same (G.arity_eq hq).symm]
  rw [cast, Groups.put] at fires ⊢
  by_cases look : seen k
  · obtain ⟨c, rfl, rfl⟩ := same look
    rw [cast_renameArgs] at fires ⊢
    exact (turns.fires_closed _).mpr ((turns.fires_closed _).mp fires)
  · exact (turns.fires_unasked (unasked look) _).mpr ((turns.fires_unasked (unasked look) _).mp fires)

variable (G) in
/-- The closed terms that these parts are, if they are closed. -/
def closedParts (k : G.K) (parts : Fin (G.arity k).length → Holey G.ar G.Lab) : Set (Args S (G.arity k) []) :=
  {c | ∃ Γ : Ctx S, parts = fun i => (G.trees (renameArgs (fromNothing Γ) c) i).holey}

variable (R G seen) in
/-- Some rule turns this member of the group into that one, for parts of which `known` is what its condition can see. -/
def TurnsInto (k : G.K) (known : Set (Args S (G.arity k) [])) (a b : G.Lab (.inl k)) : Prop :=
  ∃ (r : Rule S) (p q : S.Op r.sort) (hp : G.group p = some k) (hq : G.group q = some k), R.rule r ∧ a = ⟨⟨r.sort, p⟩, hp⟩ ∧ b = ⟨⟨r.sort, q⟩, hq⟩ ∧
    ∃ (Γ : Ctx S) (g : Args S (G.arity k) Γ), r.Fires (G.put hp g) (G.put hq g) ∧ (seen k → ∃ c ∈ known, g = renameArgs (fromNothing Γ) c)

variable (R G seen) in
/-- The program on trees. -/
def onTrees : Program G.ar G.Lab where
  rule T U :=
    (∃ (r : Rule S) (Γ : Ctx S) (t u : Scoped S Γ r.sort), R.rule r ∧ r.Fires t u ∧ T = G.tree t ∧ U = G.tree u) ∨
      ∃ (k : G.K) (a b : G.Lab (.inl k)) (parts : Fin (G.arity k).length → G.Tree),
        TurnsInto R G seen k (closedParts G k fun i => (parts i).holey) a b ∧ T = .node (.inl k) a parts ∧ U = .node (.inl k) b parts
  through c h i := match c, h, i with
    | .inl _, h, i => R.through h.1.2 i
    | .inr ⟨_, _, .inl o⟩, _, i => R.through o i
    | .inr ⟨_, _, .inr _⟩, _, _ => False

/-- If the parts are the same closed terms, or nobody asks, then what was done to one place can be done to the other. -/
theorem Reads.turns_there (reads : Reads R G seen) {k : G.K} {a b : G.Lab (.inl k)} {Γ : Ctx S} {g : Args S (G.arity k) Γ}
    (turns : TurnsInto R G seen k (closedParts G k fun i => (G.trees g i).holey) a b) :
    ∃ (r : Rule S) (p q : S.Op r.sort) (hp : G.group p = some k) (hq : G.group q = some k), R.rule r ∧ a = ⟨⟨r.sort, p⟩, hp⟩ ∧ b = ⟨⟨r.sort, q⟩, hq⟩ ∧
      r.Fires (G.put hp g) (G.put hq g) := by
  obtain ⟨r, p, q, hp, hq, rule, ha, hb, Δ, g', fires, known⟩ := turns
  refine ⟨r, p, q, hp, hq, rule, ha, hb, reads.fires_elsewhere rule hp hq (fun look => ?_) fires⟩
  obtain ⟨c, ⟨Θ, there⟩, own⟩ := known look
  refine ⟨c, own, G.trees_transfer c (fun same s v => by cases v) (funext fun i => Term.holey_injective (congrFun there i))⟩

/-- A rule that starts at a member of a group does to these parts what it does to parts that look the same. -/
theorem Reads.fires_alike (reads : Reads R G seen) {r : Rule S} (rule : R.rule r) {o : S.Op r.sort} {k : G.K} (own : G.group o = some k)
    {Γ Δ : Ctx S} {g : Args S (G.arity k) Γ} {g' : Args S (G.arity k) Δ} (same : G.trees g' = G.trees g) {u : Scoped S Δ r.sort}
    (fires : r.Fires (G.put own g') u) : ∃ v, r.Fires (G.put own g) v ∧ G.tree v = G.tree u := by
  obtain ⟨p, args, given, left, here⟩ := reads.head_of_fires rule fires
  rw [Groups.put] at here
  injection here with _ _ here _
  subst here
  obtain ⟨q, turns, hq, -⟩ := reads.turns r rule _ args left k own
  have after : u = G.put hq g' := by
    rw [(turns.fires_iff.mp fires).2, Groups.put, cast_cast (G.arity_eq own).symm turns.same (G.arity_eq hq).symm]
  subst after
  refine ⟨G.put hq g, ?_, by rw [G.tree_put, G.tree_put, same]⟩
  by_cases contexts : Δ = Γ
  · subst contexts
    rwa [G.trees_injective same] at fires
  · refine reads.fires_elsewhere rule own hq (fun _ => ?_) fires
    obtain ⟨c, closed⟩ := G.closed_args_of_two_contexts contexts g' g same
    exact ⟨c, closed, G.trees_transfer c (fun same s v => by cases v) (same.symm.trans (congrArg G.trees closed))⟩

theorem Reads.tree_here (reads : Reads R G seen) {Γ : Ctx S} {s : S.Srt} (t : Scoped S Γ s) {U : G.Tree} (rule : (onTrees R G seen).rule (G.tree t) U) :
    ∃ u, Step R t u ∧ U = G.tree u := by
  rcases rule with ⟨r, Γ', t', u', rule, fires, before, rfl⟩ | ⟨k, a, b, parts, turns, before, rfl⟩
  · obtain ⟨p, args, given, -, rfl⟩ := reads.head_of_fires rule fires
    cases own : G.group p with
    | none =>
      obtain ⟨rfl, rfl, same⟩ := G.eq_of_tree_none own given t before
      exact ⟨u', .here rule (eq_of_heq same ▸ fires), rfl⟩
    | some k =>
      obtain ⟨g', here⟩ := G.exists_put own given
      rw [here] at before fires
      obtain ⟨g, rfl, same, parts⟩ := G.eq_of_tree_some own g' t before
      obtain ⟨v, fires, after⟩ := reads.fires_alike rule own parts.symm fires
      exact ⟨v, .here rule (eq_of_heq same ▸ fires), after.symm⟩
  · cases t with
    | var v => simp only [Groups.tree, Term.node.injEq, reduceCtorEq, false_and] at before
    | op o args =>
      cases own : G.group o with
      | none =>
        simp only [Groups.tree] at before
        rw [G.node_none _ own] at before
        simp only [Term.node.injEq, reduceCtorEq, false_and] at before
      | some k' =>
        obtain ⟨g, here⟩ := G.exists_put own args
        rw [here, G.tree_put own] at before
        simp only [Term.node.injEq] at before
        obtain ⟨head, label, same⟩ := before
        obtain rfl := Sum.inl.inj head
        obtain rfl := eq_of_heq label
        obtain rfl := eq_of_heq same
        obtain ⟨r, p, q, hp, hq, rule, ha, rfl, fires⟩ := reads.turns_there turns
        simp only [Subtype.mk.injEq, Sigma.mk.injEq] at ha
        obtain ⟨rfl, same⟩ := ha
        obtain rfl := eq_of_heq same
        exact ⟨G.put hq g, here ▸ .here rule fires, (G.tree_put hq g).symm⟩

mutual
/-- **The program on trees does what the program does**, also below binders. -/
theorem Reads.step_tree_iff (reads : Reads R G seen) : {Γ : Ctx S} → {s : S.Srt} → (t : Scoped S Γ s) → {U : G.Tree} →
    ((onTrees R G seen).Step (G.tree t) U ↔ ∃ u, Step R t u ∧ U = G.tree u)
  | Γ, s, .var v, U => by
      constructor
      · intro step
        rw [Groups.tree] at step
        cases step with
        | here rule => exact reads.tree_here (.var v) (by rw [Groups.tree]; exact rule)
        | inside lets => exact lets.elim
      · rintro ⟨u, step, rfl⟩
        generalize same : (Mettapedia.OSLF.Binding.Term.var v : Scoped S Γ s) = t at step
        cases step with
        | here rule fires => exact .here (.inl ⟨_, _, _, _, rule, fires, rfl, rfl⟩)
        | inside => cases same
  | Γ, s, .op o args, U => by
      constructor
      · intro step
        cases own : G.group o with
        | some k =>
          have there := step
          rw [Groups.tree, G.node_some _ own] at step
          cases step with
          | here rule => exact reads.tree_here (.op o args) (by rw [Groups.tree, G.node_some _ own]; exact rule)
          | inside lets => exact absurd lets (reads.shut o k own _)
        | none =>
          rw [Groups.tree, G.node_none _ own] at step
          cases step with
          | here rule => exact reads.tree_here (.op o args) (by rw [Groups.tree, G.node_none _ own]; exact rule)
          | @inside _ _ _ i w lets below =>
            obtain ⟨v, own', rfl⟩ := (reads.step_trees_iff args i).mp below
            exact ⟨_, .inside lets own', by rw [Groups.tree, G.node_none _ own, G.trees_exchange]⟩
      · rintro ⟨u, step, rfl⟩
        generalize same : (Mettapedia.OSLF.Binding.Term.op o args : Scoped S Γ s) = t at step
        cases step with
        | here rule fires => exact .here (.inl ⟨_, _, _, _, rule, fires, rfl, rfl⟩)
        | @inside _ _ o' args' i v lets below =>
          injection same with _ _ head parts
          subst head
          obtain rfl := eq_of_heq parts
          cases own : G.group o with
          | some k => exact absurd lets (reads.shut o k own _)
          | none =>
            rw [Groups.tree, Groups.tree, G.node_none _ own, G.node_none _ own, G.trees_exchange]
            exact .inside lets ((reads.step_trees_iff args i).mpr ⟨v, below, rfl⟩)

theorem Reads.step_trees_iff (reads : Reads R G seen) : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → (args : Args S as Γ) → (i : Fin as.length) →
    {U : G.Tree} → ((onTrees R G seen).Step (G.trees args i) U ↔ ∃ v, Step R (part args i) v ∧ U = G.tree v)
  | _ :: _, _, .cons t _, ⟨0, _⟩, _ => reads.step_tree_iff t
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩, _ => reads.step_trees_iff rest ⟨i, Nat.lt_of_succ_lt_succ h⟩
end

theorem Reads.runs_tree_iff (reads : Reads R G seen) {n : ℕ} {Γ : Ctx S} {s : S.Srt} {t : Scoped S Γ s} {U : G.Tree} :
    Runs (onTrees R G seen).Step n (G.tree t) U ↔ ∃ u, Runs (Step R) n t u ∧ U = G.tree u := by
  constructor
  · intro run
    generalize same : G.tree t = T at run
    induction run generalizing t with
    | refl => exact ⟨t, .refl t, same.symm⟩
    | head first _ ih =>
      subst same
      obtain ⟨v, step, rfl⟩ := (reads.step_tree_iff t).mp first
      obtain ⟨u, run, same⟩ := ih rfl
      exact ⟨u, .head step run, same⟩
  · rintro ⟨u, run, rfl⟩
    induction run with
    | refl => exact .refl _
    | @head _ t v _ first _ ih => exact .head ((reads.step_tree_iff t).mpr ⟨v, first, rfl⟩) ih

/-- Some rule starts at this constructor. -/
def Rules.Starts (R : Rules S) {s : S.Srt} (o : S.Op s) : Prop :=
  ∃ r, R.rule r ∧ ∃ (p : S.Op r.sort) (args : Args (withMetas S r.metas) (S.arity p) []),
    r.left = .op (S := withMetas S r.metas) (.inl p) args ∧ (⟨r.sort, p⟩ : Σ s : S.Srt, S.Op s) = ⟨s, o⟩

/-- What has been read off the rules is what the search needs to know: members of a group are places, of which a condition
can see closed parts at most, and rules start at the other constructors where they are written to start. -/
def Reads.reading (reads : Reads R G seen) : (onTrees R G seen).Reading where
  place c := match c with
    | .inl _ => True
    | .inr _ => False
  starts c _ := match c with
    | .inl _ => False
    | .inr ⟨_, _, .inl o⟩ => R.Starts o
    | .inr ⟨_, _, .inr _⟩ => False
  Look c := match c with
    | .inl k => Set (Args S (G.arity k) [])
    | .inr _ => Unit
  look c parts := match c, parts with
    | .inl k, parts => {c | seen k ∧ c ∈ closedParts G k parts}
    | .inr _, _ => ()
  fits c parts := match c, parts with
    | .inl k, parts => seen k → (closedParts G k parts).Nonempty
    | .inr _, _ => True
  turn c known a b := match c, known, a, b with
    | .inl k, known, a, b => TurnsInto R G seen k known a b
    | .inr _, _, _, _ => False
  turns := by
    rintro (k | c) parts place fits a u
    · have fits : seen k → (closedParts G k fun i => (parts i).holey).Nonempty := fits
      constructor
      · intro rule
        rcases rule with ⟨r, Γ, t, u, rule, fires, before, rfl⟩ | ⟨k', a', b, parts', turns, before, rfl⟩
        · obtain ⟨p, args, given, left, rfl⟩ := reads.head_of_fires rule fires
          cases own : G.group p with
          | none =>
            simp only [Groups.tree] at before
            rw [G.node_none _ own] at before
            simp only [Term.node.injEq, reduceCtorEq, false_and] at before
          | some k' =>
            obtain ⟨g, here⟩ := G.exists_put own given
            rw [here, G.tree_put own] at before
            rw [here] at fires
            simp only [Term.node.injEq] at before
            obtain ⟨head, label, same⟩ := before
            obtain rfl := Sum.inl.inj head
            obtain rfl := eq_of_heq label
            obtain rfl := eq_of_heq same
            obtain ⟨q, turns, hq, -⟩ := reads.turns r rule _ args left k own
            have after : u = G.put hq g := by
              rw [(turns.fires_iff.mp fires).2, Groups.put, cast_cast (G.arity_eq own).symm turns.same (G.arity_eq hq).symm]
            subst after
            refine ⟨⟨⟨r.sort, q⟩, hq⟩, ⟨r, p, q, own, hq, rule, rfl, rfl, Γ, g, fires, fun look => ?_⟩, G.tree_put hq g⟩
            obtain ⟨c, Δ, there⟩ := fits look
            exact ⟨c, ⟨look, Δ, there⟩, G.trees_transfer c (fun same s v => by cases v) (funext fun i => Term.holey_injective (congrFun there i))⟩
        · simp only [Term.node.injEq] at before
          obtain ⟨head, label, same⟩ := before
          obtain rfl := Sum.inl.inj head
          obtain rfl := eq_of_heq label
          obtain rfl := eq_of_heq same
          obtain ⟨r, p, q, hp, hq, rule, ha, hb, Γ, g, fires, known⟩ := turns
          exact ⟨b, ⟨r, p, q, hp, hq, rule, ha, hb, Γ, g, fires, fun look => (known look).imp fun c ⟨there, own⟩ => ⟨⟨look, there⟩, own⟩⟩, rfl⟩
      · rintro ⟨b, ⟨r, p, q, hp, hq, rule, ha, hb, Γ, g, fires, known⟩, rfl⟩
        exact .inr ⟨k, a, b, parts, ⟨r, p, q, hp, hq, rule, ha, hb, Γ, g, fires, fun look => (known look).imp fun c ⟨there, own⟩ => ⟨there.2, own⟩⟩, rfl, rfl⟩
    · exact place.elim
  shut := by
    rintro (k | c) place a i lets
    · exact reads.shut a.1.2 k a.2 _ lets
    · exact place.elim
  free := by
    rintro (k | ⟨Γ, s, o | v⟩) h notPlace quiet parts u rule
    · exact notPlace trivial
    · rcases rule with ⟨r, Γ', t, u, rule, fires, before, rfl⟩ | ⟨k, a, b, parts', turns, before, rfl⟩
      · obtain ⟨p, args, given, left, rfl⟩ := reads.head_of_fires rule fires
        simp only [Groups.tree] at before
        cases own : G.group p with
        | some k =>
          rw [G.node_some _ own] at before
          simp only [Term.node.injEq, reduceCtorEq, false_and] at before
        | none =>
          rw [G.node_none _ own] at before
          simp only [Term.node.injEq] at before
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj before.1)
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (eq_of_heq same)
          obtain rfl := Sum.inl.inj (eq_of_heq same)
          exact quiet ⟨r, rule, _, args, left, rfl⟩
      · simp only [Term.node.injEq, reduceCtorEq, false_and] at before
    · rcases rule with ⟨r, Γ', t, u, rule, fires, before, rfl⟩ | ⟨k, a, b, parts', turns, before, rfl⟩
      · obtain ⟨p, args, given, left, rfl⟩ := reads.head_of_fires rule fires
        simp only [Groups.tree] at before
        cases own : G.group p with
        | some k =>
          rw [G.node_some _ own] at before
          simp only [Term.node.injEq, reduceCtorEq, false_and] at before
        | none =>
          rw [G.node_none _ own] at before
          simp only [Term.node.injEq] at before
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (Sum.inr.inj before.1)
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (eq_of_heq same)
          exact absurd (eq_of_heq same) (by simp)
      · simp only [Term.node.injEq, reduceCtorEq, false_and] at before

/-- **The search over bags is right for every program whose rules can be read like this.**  A goal is found after `n` steps
exactly if the program itself, with its binders, reaches in `n` steps a term that is the goal up to labels of places
that have changed over. -/
theorem Reads.goal_reached_iff (reads : Reads R G seen) {Q : Program G.ar fun c => Option (G.Lab c)} (goes : reads.reading.Goes Q)
    {n : ℕ} {Γ : Ctx S} {s : S.Srt} {t goal : Scoped S Γ s} :
    Runs (reads.reading.Step Q) n (reads.reading.view (G.tree t)) (reads.reading.view (G.tree goal)) ↔
      ∃ u, Runs (Step R) n t u ∧ ReflTransGen reads.reading.Swap (G.tree u) (G.tree goal) := by
  rw [Program.Reading.goal_reached_iff goes]
  constructor
  · rintro ⟨T, run, swaps⟩
    obtain ⟨u, own, rfl⟩ := reads.runs_tree_iff.mp run
    exact ⟨u, own, swaps⟩
  · rintro ⟨u, run, swaps⟩
    exact ⟨_, reads.runs_tree_iff.mpr ⟨u, run, rfl⟩, swaps⟩

end Reading

/-! ## Jobs below binders -/

namespace Examples

/-- A name `atom`, a job on a name, open or done, two things beside each other, and a new name for something. -/
inductive Op : Unit → Type
  | atom : Op ()
  | job : Op ()
  | done : Op ()
  | same : Op ()
  | gone : Op ()
  | beside : Op ()
  | new : Op ()

@[reducible] def syn : Signature where
  Srt := Unit
  Op := Op
  arity
    | .atom => []
    | .job | .done => [([], ())]
    | .same | .gone | .beside => [([], ()), ([], ())]
    | .new => [([()], ())]

/-- One metavariable, for a thing. -/
abbrev one : List (MetaArity syn) := [([], ())]

/-- `$x`, as a part. -/
abbrev x : Scoped (withMetas syn one) ([] ++ []) () := slot one (0 : Fin 1)

/-- `(job $x) ~> (done $x)`. -/
@[reducible] def work : Rule syn where
  metas := one
  sort := ()
  left := .op (S := withMetas syn one) (.inl .job) (.cons (S := withMetas syn one) x .nil)
  right := .op (S := withMetas syn one) (.inl .done) (.cons (S := withMetas syn one) x .nil)
  asks _ := False
  holds _ _ := True
  holds_closed _ _ := Iff.rfl

/-- `(same $x $x) ~> (gone $x $x)`: this rule compares its parts. -/
@[reducible] def compare : Rule syn where
  metas := one
  sort := ()
  left := .op (S := withMetas syn one) (.inl .same) (.cons (S := withMetas syn one) x (.cons (S := withMetas syn one) x .nil))
  right := .op (S := withMetas syn one) (.inl .gone) (.cons (S := withMetas syn one) x (.cons (S := withMetas syn one) x .nil))
  asks _ := False
  holds _ _ := True
  holds_closed _ _ := Iff.rfl

/-- Jobs are done, also side by side and below a new name. -/
def workshop : Rules syn where
  rule r := r = work
  through o _ := o = .beside ∨ o = .new

/-- Open jobs and done ones belong together. -/
def jobs : Groups syn where
  K := Unit
  sort _ := ()
  arity _ := [([], ())]
  group
    | .job | .done => some ()
    | _ => none
  arity_eq := by
    rintro _ (_ | _) k own <;> first | rfl | exact absurd own (by simp)

theorem work_turns : work.Turns .job .done where
  same := rfl
  parts := ⟨.cons (S := withMetas syn one) x .nil, [(0 : Fin 1)], .cons (metas := one) (i := (0 : Fin 1)) (by simp) .nil, by decide, rfl, rfl⟩

/-- **The workshop can be read.** -/
theorem workshop_reads : Reads workshop jobs fun _ => False where
  headed := by
    rintro r rfl
    exact ⟨.job, _, rfl⟩
  turns := by
    rintro r rfl o args left k own
    injection left with _ _ head _
    obtain rfl := Sum.inl.inj head
    exact ⟨.done, work_turns, rfl, fun _ _ => id⟩
  shut := by
    rintro s o k own i (rfl | rfl) <;> exact absurd own (by simp [jobs])

/-- So the search with the bag finds just what the workshop can become.  `PlacesInBags` has two jobs, each below a name of its own, as an
example (`Examples.whichever_is_finished`), and bags whose members have no order. -/
example (Q : Program jobs.ar fun c => Option (jobs.Lab c)) (goes : workshop_reads.reading.Goes Q) (n : ℕ) (t goal : Scoped syn [] ()) :
    Runs (workshop_reads.reading.Step Q) n (workshop_reads.reading.view (jobs.tree t)) (workshop_reads.reading.view (jobs.tree goal)) ↔
      ∃ u, Runs (Step workshop) n t u ∧ ReflTransGen workshop_reads.reading.Swap (jobs.tree u) (jobs.tree goal) :=
  workshop_reads.goal_reached_iff goes

/-- Two things that are said to be the same. -/
abbrev said (t u : Scoped syn [] ()) : Scoped syn [] () := .op Op.same (.cons (bs := []) t (.cons (bs := []) u .nil))

/-- What `$x` stands for. -/
def given (t : Scoped syn [] ()) : ContextualAssignment syn one []
  | (0 : Fin 1) => t

/-- A rule that compares its parts fires for equal ones, and not for others. -/
theorem compare_looks (t u : Scoped syn [] ()) : (∃ v, compare.Fires (Γ := []) (said t u) v) ↔ t = u := by
  have shape (body : ContextualAssignment syn one []) : side body compare.left = said (body (0 : Fin 1)) (body (0 : Fin 1)) :=
    congrArg (Mettapedia.OSLF.Binding.Term.op (S := syn) Op.same)
      ((sides_slot (metas := one) body (0 : Fin 1) _).trans (congrArg _ (sides_slot (metas := one) body (0 : Fin 1) _)))
  constructor
  · rintro ⟨v, body, -, before, -⟩
    have := before.trans (shape body)
    injection this with _ _ _ parts
    injection parts with _ _ _ _ first rest
    injection rest with _ _ _ _ second _
    exact first.trans second.symm
  · rintro rfl
    exact ⟨_, given t, trivial, (shape (given t)).symm, rfl⟩

/-- **So it is not read as one that only changes a head**, and places that wait for it are not alike. -/
theorem compare_does_not_turn (q : Op ()) : ¬ compare.Turns .same q := by
  intro turns
  have fires := (turns.fires_unasked (fun _ => id) (Γ := []) (.cons (bs := []) (.op Op.atom .nil) (.cons (bs := []) (.op Op.job (.cons (bs := []) (.op Op.atom .nil) .nil)) .nil))).mpr trivial
  have := (compare_looks _ _).mp ⟨_, fires⟩
  injection this with _ _ head _
  exact absurd head (by simp)

end Examples

end Mettapedia.GSLT.AlikePlaces.ScopedRules
