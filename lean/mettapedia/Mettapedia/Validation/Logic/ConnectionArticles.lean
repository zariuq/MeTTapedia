module

public import Mettapedia.Logic.LP.FirstOrderConnectionSoundness
public import Mettapedia.Logic.LP.TermEquality

/-!
# Replay of first-order connections with instantiations at use sites

The source is a list of universally closed formulas in negation normal
form. A proof names a source row and a simultaneous substitution at
each use. Instructions descend to a literal, retain the alternatives
of disjunctions, and keep the path of each waiting sibling separate.
The checker only compares terms structurally.

Two properties justify this format. An accepted article excludes every
nonempty first-order model of the rows. Applying a single substitution
throughout an article preserves acceptance, so a producer can close
remaining parameters once it has solved the last branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Logic.Connection

open Mettapedia.Logic.LP Mettapedia.Logic.LP.FirstOrderBridge

variable {σ : LPSignature}

inductive Form (σ : LPSignature) where
  | bot
  | lit (l : ConnFOLit σ)
  | both (a b : Form σ)
  | either (a b : Form σ)

abbrev Rows (σ : LPSignature) := List (Form σ)
abbrev Jobs (σ : LPSignature) := ConnectionAgenda (Form σ)

def Form.subst (θ : Subst σ) : Form σ → Form σ
  | .bot => .bot
  | .lit l => .lit (θ.applyConnFOLit l)
  | .both a b => .both (a.subst θ) (b.subst θ)
  | .either a b => .either (a.subst θ) (b.subst θ)

theorem Form.subst_comp (θ ψ : Subst σ) (p : Form σ) :
    p.subst (θ ∘ₛ ψ) = (p.subst ψ).subst θ := by
  induction p with
  | lit l => cases l <;> simp [subst, Subst.applyConnFOLit, Subst.applyAtom_comp]
  | _ => simp_all [subst]

inductive Side where
  | left
  | right

/-- Route to an occurrence. Disjuncts bypassed along the way are owed
to the branch, innermost first. An unused conjunct contributes no job. -/
def focus : Form σ → List Side → Rows σ → Option (ConnFOLit σ × Rows σ)
  | .lit l, [], acc => some (l, acc)
  | .both a _, .left :: ds, acc => focus a ds acc
  | .both _ b, .right :: ds, acc => focus b ds acc
  | .either a b, .left :: ds, acc => focus a ds (b :: acc)
  | .either a b, .right :: ds, acc => focus b ds (a :: acc)
  | _, _, _ => none

inductive Step (σ : LPSignature) where
  | close
  | split
  | choose (d : Side)
  | reduce (position : Nat)
  | extend (row : Nat) (args : Subst σ) (route : List Side)

structure Article (σ : LPSignature) where
  root : Nat
  args : Subst σ
  steps : List (Step σ)

section Checking

variable [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]

def sameAtom (a b : Atom σ) : Bool :=
  if h : b.symbol = a.symbol then
    decide (a.args = (h ▸ b.args))
  else false

theorem sameAtom_iff (a b : Atom σ) : sameAtom a b = true ↔ a = b := by
  obtain ⟨p, as⟩ := a
  obtain ⟨q, bs⟩ := b
  by_cases e : q = p
  · subst q
    simp [sameAtom]
  · simp [sameAtom, e, Ne.symm e]

def opposite : ConnFOLit σ → ConnFOLit σ → Bool
  | .pos a, .neg b | .neg a, .pos b => sameAtom a b
  | _, _ => false

theorem opposite_iff (l r : ConnFOLit σ) :
    opposite l r = true ↔ l.complement = r := by
  cases l <;> cases r <;> simp [opposite, sameAtom_iff, ConnFOLit.complement]

def advance (rows : Rows σ) : Step σ → Jobs σ → Option (Jobs σ)
  | .close, ⟨.bot, _⟩ :: rest => some rest
  | .split, ⟨.either a b, path⟩ :: rest =>
      some (⟨a, path⟩ :: ⟨b, path⟩ :: rest)
  | .choose .left, ⟨.both a _, path⟩ :: rest => some (⟨a, path⟩ :: rest)
  | .choose .right, ⟨.both _ b, path⟩ :: rest => some (⟨b, path⟩ :: rest)
  | .reduce i, ⟨.lit l, path⟩ :: rest =>
      match path[i]? with
      | some (.lit r) => if opposite l r then some rest else none
      | _ => none
  | .extend i args ds, ⟨.lit l, path⟩ :: rest =>
      match rows[i]? with
      | some p =>
          match focus (p.subst args) ds [] with
          | some (r, side) =>
              if opposite l r then some (connectionGoals side (.lit l :: path) ++ rest)
              else none
          | none => none
      | none => none
  | _, _ => none

def replay (rows : Rows σ) : List (Step σ) → Jobs σ → Bool
  | [], jobs => jobs.isEmpty
  | s :: more, jobs =>
      match advance rows s jobs with
      | some next => replay rows more next
      | none => false

def check (rows : Rows σ) (a : Article σ) : Bool :=
  match rows[a.root]? with
  | some p => replay rows a.steps [⟨p.subst a.args, []⟩]
  | none => false

end Checking

section Semantics

variable {M : Type*} [(language σ).Structure M]

def Form.Holds (v : σ.vars → M) : Form σ → Prop
  | .bot => False
  | .lit l => l.Holds v
  | .both p q => p.Holds v ∧ q.Holds v
  | .either p q => p.Holds v ∨ q.Holds v

def Models (rows : Rows σ) (D : Type*) [(language σ).Structure D] : Prop :=
  ∀ p ∈ rows, ∀ v : σ.vars → D, p.Holds v

theorem Form.holds_subst (v : σ.vars → M) (θ : Subst σ) (p : Form σ) :
    (p.subst θ).Holds v ↔ p.Holds (fun x => realizeTerm v (θ x)) := by
  induction p with
  | lit l => exact l.holds_substitution v θ
  | _ => simp_all [subst, Holds]

/-- At least one outstanding goal and its own path are true. -/
def Live (v : σ.vars → M) : Jobs σ → Prop
  | [] => False
  | ⟨p, path⟩ :: rest =>
      (p.Holds v ∧ ∀ x ∈ path, x.Holds v) ∨ Live v rest

theorem live_side (v : σ.vars → M) (side path : Rows σ) (rest : Jobs σ) :
    Live v (connectionGoals side path ++ rest) ↔
      ((∃ p ∈ side, p.Holds v) ∧ (∀ x ∈ path, x.Holds v)) ∨ Live v rest := by
  induction side with
  | nil => simp
  | cons p ps ih =>
    simp only [connectionGoals_cons, List.cons_append, Live, ih, List.exists_mem_cons_iff]
    rw [or_and_right, or_assoc]

/-- Under a true source, either the focus holds or some bypassed
disjunct holds. This is the semantic reason to retain the side jobs. -/
theorem focus_holds (v : σ.vars → M) (p : Form σ) (ds : List Side) (acc : Rows σ)
    (l : ConnFOLit σ) (side : Rows σ) (hit : focus p ds acc = some (l, side))
    (ok : p.Holds v ∨ ∃ q ∈ acc, q.Holds v) :
    l.Holds v ∨ ∃ q ∈ side, q.Holds v := by
  induction p generalizing ds acc with
  | bot => cases ds <;> simp [focus] at hit
  | lit r =>
    cases ds with
    | nil =>
      simp only [focus, Option.some.injEq, Prod.mk.injEq] at hit
      obtain ⟨rfl, rfl⟩ := hit
      exact ok
    | cons => simp [focus] at hit
  | both a b left right =>
    cases ds with
    | nil => simp [focus] at hit
    | cons d more =>
      cases d
      · exact left more acc hit (ok.imp_left And.left)
      · exact right more acc hit (ok.imp_left And.right)
  | either a b left right =>
    cases ds with
    | nil => simp [focus] at hit
    | cons d more =>
      simp only [Form.Holds] at ok
      cases d
      · apply left more (b :: acc) hit
        simpa only [List.exists_mem_cons_iff, or_assoc] using ok
      · apply right more (a :: acc) hit
        simp only [List.exists_mem_cons_iff]
        tauto

variable [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]

theorem advance_live (v : σ.vars → M) {rows : Rows σ} (model : Models rows M)
    {s : Step σ} {jobs next : Jobs σ} (went : advance rows s jobs = some next)
    (before : Live v jobs) : Live v next := by
  cases jobs with
  | nil => exact False.elim before
  | cons job rest =>
    obtain ⟨p, path⟩ := job
    cases s with
    | close =>
      cases p <;> simp [advance] at went
      subst next
      simpa [Live, Form.Holds] using before
    | split =>
      cases p <;> simp [advance] at went
      subst next
      simp only [Live, Form.Holds] at before ⊢
      tauto
    | choose d =>
      cases d <;> cases p <;> simp [advance] at went
      all_goals
        subst next
        simp only [Live, Form.Holds] at before ⊢
        tauto
    | reduce i =>
      cases p <;> simp [advance] at went
      rename_i l
      split at went
      · rename_i r h
        split at went
        · rename_i opp
          have member := List.mem_of_getElem? h
          have eq := (opposite_iff l r).mp opp
          obtain rfl := Option.some.inj went
          subst r
          rcases before with ⟨hpos, ancestors⟩ | live
          · exact False.elim ((l.holds_complement v).mp (ancestors _ member) hpos)
          · exact live
        · contradiction
      · contradiction
    | extend i args ds =>
      cases p <;> simp [advance] at went
      rename_i l
      split at went
      · rename_i row hrow
        split at went
        · rename_i r side found
          split at went
          · rename_i opp
            have eq := (opposite_iff l r).mp opp
            obtain rfl := Option.some.inj went
            subst r
            rw [live_side]
            rcases before with ⟨hpos, ancestors⟩ | live
            · have holds := (row.holds_subst v args).mpr
                (model row (List.mem_of_getElem? hrow) _)
              have someSide := (focus_holds v _ _ _ _ _ found (Or.inl holds)).resolve_left
                (fun neg => (l.holds_complement v).mp neg hpos)
              exact Or.inl ⟨someSide, List.forall_mem_cons.mpr ⟨hpos, ancestors⟩⟩
            · exact Or.inr live
          · contradiction
        · contradiction
      · contradiction

theorem replay_excludes (v : σ.vars → M) {rows : Rows σ} (model : Models rows M)
    (steps : List (Step σ)) (jobs : Jobs σ) (accepted : replay rows steps jobs = true) :
    ¬ Live v jobs := by
  induction steps generalizing jobs with
  | nil => cases jobs <;> simp_all [replay, Live]
  | cons s more ih =>
    intro h
    cases next : advance rows s jobs with
    | none => simp [replay, next] at accepted
    | some after =>
      exact ih after (by simpa [replay, next] using accepted) (advance_live v model next h)

theorem check_sound [Nonempty M] {rows : Rows σ} {article : Article σ}
    (accepted : check rows article = true) : ¬ Models rows M := by
  intro model
  obtain ⟨a⟩ := ‹Nonempty M›
  let v : σ.vars → M := fun _ => a
  unfold check at accepted
  split at accepted
  · rename_i row read
    apply replay_excludes v model _ _ accepted
    exact Or.inl ⟨(row.holds_subst v _).mpr (model row (List.mem_of_getElem? read) _),
      by simp⟩
  · contradiction

end Semantics

/-- Embed a source clause without distributive expansion. -/
def disjunction : ConnFOClause σ → Form σ
  | [] => .bot
  | [l] => .lit l
  | l :: k :: more => .either (.lit l) (disjunction (k :: more))

theorem disjunction_holds {M : Type*} [(language σ).Structure M] (v : σ.vars → M)
    (clause : ConnFOClause σ) :
    (disjunction clause).Holds v ↔ ∃ l ∈ clause, l.Holds v := by
  induction clause with
  | nil => simp [disjunction, Form.Holds]
  | cons l more ih =>
    cases more with
    | nil => simp [disjunction, Form.Holds]
    | cons k rest =>
      rw [disjunction, Form.Holds, Form.Holds, ih]
      simp only [List.exists_mem_cons_iff]

section Instantiation

def Step.subst (θ : Subst σ) : Step σ → Step σ
  | .extend i args ds => .extend i (θ ∘ₛ args) ds
  | .close => .close
  | .split => .split
  | .choose d => .choose d
  | .reduce i => .reduce i

def Article.subst (θ : Subst σ) (a : Article σ) : Article σ :=
  ⟨a.root, θ ∘ₛ a.args, a.steps.map (Step.subst θ)⟩

theorem focus_subst (θ : Subst σ) (p : Form σ) (ds : List Side) (acc : Rows σ)
    (l : ConnFOLit σ) (side : Rows σ) (hit : focus p ds acc = some (l, side)) :
    focus (p.subst θ) ds (acc.map (Form.subst θ)) =
      some (θ.applyConnFOLit l, side.map (Form.subst θ)) := by
  induction p generalizing ds acc with
  | bot => cases ds <;> simp [focus] at hit
  | lit r =>
    cases ds with
    | nil =>
      simp only [focus, Option.some.injEq, Prod.mk.injEq] at hit
      obtain ⟨rfl, rfl⟩ := hit
      rfl
    | cons => simp [focus] at hit
  | both a b left right =>
    cases ds with
    | nil => simp [focus] at hit
    | cons d more =>
      cases d
      · exact left more acc hit
      · exact right more acc hit
  | either a b left right =>
    cases ds with
    | nil => simp [focus] at hit
    | cons d more =>
      cases d
      · exact left more (b :: acc) hit
      · exact right more (a :: acc) hit

variable [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]

theorem check_clausal {M : Type*} [Nonempty M] [(language σ).Structure M] {clauses : ConnFOCNF σ}
    {a : Article σ} (checked : check (clauses.map disjunction) a = true) :
    ¬ ConnFOModels clauses M := by
  intro model
  apply check_sound (M := M) checked
  intro p hp v
  obtain ⟨clause, mem, rfl⟩ := List.mem_map.mp hp
  exact (disjunction_holds v clause).mpr (model clause mem v)

theorem opposite_subst (θ : Subst σ) (l r : ConnFOLit σ) (h : opposite l r = true) :
    opposite (θ.applyConnFOLit l) (θ.applyConnFOLit r) = true := by
  rw [opposite_iff] at h ⊢
  subst r
  cases l <;> rfl

theorem advance_subst (θ : Subst σ) {rows : Rows σ}
    {s : Step σ} {jobs next : Jobs σ} (went : advance rows s jobs = some next) :
    advance rows (s.subst θ) (ConnectionAgenda.map (Form.subst θ) jobs) =
      some (ConnectionAgenda.map (Form.subst θ) next) := by
  cases jobs with
  | nil => cases s <;> simp [advance] at went
  | cons job rest =>
    obtain ⟨p, path⟩ := job
    cases s with
    | close | split =>
      cases p <;> simp [advance] at went
      subst next
      rfl
    | choose d =>
      cases d <;> cases p <;> simp [advance] at went
      all_goals subst next; rfl
    | reduce i =>
      cases p <;> simp [advance] at went
      rename_i l
      split at went
      · rename_i r h
        split at went
        · rename_i opp
          obtain rfl := Option.some.inj went
          simp [ConnectionAgenda.map, ConnectionGoal.map, Step.subst,
            Form.subst, advance, List.getElem?_map, h, opposite_subst θ l r opp]
        · contradiction
      · contradiction
    | extend i args ds =>
      cases p <;> simp [advance] at went
      rename_i l
      split at went
      · rename_i row hrow
        split at went
        · rename_i r side found
          split at went
          · rename_i opp
            obtain rfl := Option.some.inj went
            have fs := focus_subst θ _ _ _ _ _ found
            simp only [List.map_nil] at fs
            simp [ConnectionAgenda.map, ConnectionGoal.map, Step.subst, Form.subst,
              advance, hrow, Form.subst_comp, fs, opposite_subst θ l r opp,
              connectionGoals, Function.comp_def]
          · contradiction
        · contradiction
      · contradiction

theorem replay_subst (θ : Subst σ) {rows : Rows σ} (steps : List (Step σ))
    (jobs : Jobs σ) (accepted : replay rows steps jobs = true) :
    replay rows (steps.map (Step.subst θ)) (ConnectionAgenda.map (Form.subst θ) jobs) = true := by
  induction steps generalizing jobs with
  | nil =>
    cases jobs <;> simp_all [replay, ConnectionAgenda.map]
  | cons s more ih =>
    cases next : advance rows s jobs with
    | none => simp [replay, next] at accepted
    | some after =>
      have tail := ih after (by simpa [replay, next] using accepted)
      simpa only [List.map_cons, replay, advance_subst θ next] using tail

theorem check_subst (θ : Subst σ) {rows : Rows σ} {a : Article σ}
    (accepted : check rows a = true) : check rows (a.subst θ) = true := by
  unfold check at accepted ⊢
  cases read : rows[a.root]? with
  | none => simp [read] at accepted
  | some p =>
    simp only [read] at accepted
    have result := replay_subst θ _ _ accepted
    simp only [Article.subst, read, Form.subst_comp]
    exact result

def Closed (a : Article σ) : Prop :=
  (∀ x, (a.args x).isGround) ∧
  ∀ i args ds, Step.extend i args ds ∈ a.steps → ∀ x, (args x).isGround

theorem close_parameters (g : Grounding σ) {rows : Rows σ} {a : Article σ}
    (accepted : check rows a = true) :
    check rows (a.subst g.toSubst) = true ∧ Closed (a.subst g.toSubst) := by
  refine ⟨check_subst _ accepted, fun x => g.applyTerm_isGround (a.args x), ?_⟩
  intro i args ds present x
  obtain ⟨s, _, eq⟩ := List.mem_map.mp present
  cases s <;> simp [Step.subst] at eq
  rename_i prev θ route
  rw [← eq.2.1]
  exact g.applyTerm_isGround _

end Instantiation

namespace Examples

abbrev signature : LPSignature where
  constants := Bool
  vars := Nat
  relationSymbols := Bool
  relationArity _ := 1
  functionSymbols := Unit
  functionArity _ := 1

def pred (p : Bool) (x : Term signature) : Atom signature := ⟨p, fun _ => x⟩
def atTerm (t : Term signature) : Subst signature := fun _ => t

/-- Two uses of the same row take independent arguments. -/
def reused : Rows signature :=
  [.either (.lit (.neg (pred true (.const false)))) (.lit (.neg (pred true (.const true)))),
   .lit (.pos (pred true (.var 0)))]

def uses (other : Bool) : Article signature :=
  ⟨0, Subst.id _, [.split, .extend 1 (atTerm (.const false)) [],
                         .extend 1 (atTerm (.const other)) []]⟩

theorem independent : check reused (uses true) = true := by decide +kernel
theorem copied : check reused (uses false) = false := by decide +kernel

/-- The extension at right-left leaves a disjunction. An ancestor
closes its first child, and another source row closes the second. -/
def nested : Rows signature :=
  let p := pred true (.var 0)
  let q := pred false (.var 0)
  [.lit (.pos p),
   .both (.lit (.pos q)) (.either (.lit (.neg p)) (.either (.lit (.neg p)) (.lit (.pos q)))),
   .lit (.neg q)]

def pathArticle (i : Nat) : Article signature :=
  ⟨0, Subst.id _, [.extend 1 (Subst.id _) [.right, .left], .split,
                     .reduce i, .extend 2 (Subst.id _) []]⟩

theorem nested_open : check nested (pathArticle 0) = true := by decide +kernel
theorem wrong_ancestor : check nested (pathArticle 1) = false := by decide +kernel

theorem nested_ground (g : Grounding signature) :
    check nested ((pathArticle 0).subst g.toSubst) = true ∧
    Closed ((pathArticle 0).subst g.toSubst) :=
  close_parameters g nested_open

/-- A proof that wrongly allows the two siblings to give their shared
variable different values would refute this satisfiable matrix. -/
def shared : ConnFOCNF signature :=
  [[.pos (pred true (.var 0)), .pos (pred false (.var 0))],
   [.neg (pred true (.const false))], [.neg (pred false (.const true))]]

@[instance_reducible]
def twoPoints : (language signature).Structure Bool where
  funMap
    | .constant c, _ => c
    | .function _, args => !(args 0)
  RelMap
    | .relation p, args => args 0 = p

theorem model : @ConnFOModels signature shared Bool twoPoints := by
  intro clause member v
  simp only [shared, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · cases h : v 0 with
    | true => exact ⟨_, List.mem_cons_self, h⟩
    | false => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  · exact ⟨_, List.mem_cons_self, by change ¬ false = true; decide⟩
  · exact ⟨_, List.mem_cons_self, by change ¬ true = false; decide⟩

theorem no_split_instantiation (a : Article signature) :
    check (shared.map disjunction) a = false := by
  let _ := twoPoints
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact check_clausal accepted model

end Examples

end Mettapedia.Validation.Logic.Connection
