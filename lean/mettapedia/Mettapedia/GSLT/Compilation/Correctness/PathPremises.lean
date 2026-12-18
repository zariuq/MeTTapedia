module

public import Mettapedia.GSLT.Compilation.Correctness.ReturnReplayCompleteness
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaning

/-!
# A path premise as a finite sequence of calls

A premise can ask for a step, a path or another judgment. A path
supplies no extra edges. Its evidence is a sequence of requests to
the step relation, each with a separate proof. The end of one has
to be exactly the start of the next. The empty sequence witnesses
reflexivity. All calls, including a path required inside a proof of
an edge, belong to the same least fixed point.

The points can carry the local telescope, the hypotheses, the type
of the endpoint and the endpoint itself. Equality at the intermediate
point then checks the complete local judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PathPremises

open Hosting.Premises CallReturn
open Relation (ReflTransGen)

variable {Q T R K X : Type}

inductive Shape (X : Type) where
  | ordinary
  | step (start finish : X)
  | equation (start finish : X)
  | path (start finish : X)

variable (read : Q → Shape X)

def path (q : Q) : Option (X × X) :=
  match read q with
  | .path x y => some (x,y)
  | _ => none

def step (q : Q) : Option (X × X) :=
  match read q with
  | .step x y => some (x,y)
  | _ => none

def Edge (D : Q → Prop) (x y : X) : Prop :=
  ∃ q, step read q = some (x,y) ∧ D q

variable [DecidableEq X]

def follows (x z : X) : List Q → Bool
  | [] => decide (x = z)
  | q :: qs =>
    match step read q with
    | none => false
    | some (a,y) => decide (a = x) && follows y z qs

def checks (q : Q) (qs : List Q) : Bool :=
  (path read q).any fun (x,y) => follows read x y qs

theorem follows_iff (D : Q → Prop) (x z : X) :
    (∃ qs, follows read x z qs ∧ ∀ q ∈ qs, D q) ↔ ReflTransGen (Edge read D) x z := by
  constructor
  · rintro ⟨qs,linked,accepted⟩
    induction qs generalizing x with
    | nil =>
      obtain rfl := of_decide_eq_true linked
      exact .refl
    | cons q qs ih =>
      rw [follows] at linked
      split at linked
      · contradiction
      · rename_i a y edge
        obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp linked
        obtain rfl := of_decide_eq_true same
        exact .head ⟨q,edge,accepted q List.mem_cons_self⟩
          (ih y rest (fun i h => accepted i (List.mem_cons_of_mem _ h)))
  · intro run
    induction run using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[],by simp [follows]⟩
    | head edge _ ih =>
      obtain ⟨q,arrow,checked⟩ := edge
      obtain ⟨qs,rest,seen⟩ := ih
      exact ⟨q :: qs,by simp [follows,arrow,rest],List.forall_mem_cons.mpr ⟨checked,seen⟩⟩

def sequence : List Q → Body Q Unit T
  | [] => .yield ()
  | q :: qs => .invoke q fun _ => sequence qs

theorem explicit (qs : List Q) :
    withoutFresh (sequence (T := T) qs) = sequence qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sequence,withoutFresh,ih]

theorem sequence_iff (tests : T → Prop) (D : Q → Prop) (qs : List Q) :
    (sequence qs).holdsIn tests (fun q _ => D q) () ↔ ∀ q ∈ qs, D q := by
  induction qs with
  | nil => simp [sequence,Body.holdsIn]
  | cons q qs ih => simp [sequence,Body.holdsIn,ih]

variable (P : Program Q Unit T R)

inductive Enter : Q → R ⊕ List Q → Body Q Unit T → Prop where
  | source {q i b} : path read q = none → P.entry q i b → Enter q (.inl i) b
  | chain {q qs} : checks read q qs → Enter q (.inr qs) (sequence qs)

def program : Program Q Unit T (R ⊕ List Q) where
  entry := Enter read P
  holds := P.holds
  opensNames := P.opensNames

theorem consequence (D : Q → Prop) (q : Q) :
    (program read P).consequence (fun q _ => D q) q () ↔
      match path read q with
      | none => P.consequence (fun q _ => D q) q ()
      | some (x,y) => ReflTransGen (Edge read D) x y := by
  cases h : path read q with
  | none =>
    constructor
    · rintro ⟨id,b,start,enabled⟩
      cases start with
      | source _ entry => exact ⟨_,_,entry,enabled⟩
      | chain signed => simp [checks,h] at signed
    · rintro ⟨i,b,entry,enabled⟩
      exact ⟨_,_,.source h entry,enabled⟩
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have ready (qs : List Q) :
        ((program read P).scopedBody (sequence qs)).holdsIn P.holds (fun q _ => D q) () ↔
          ∀ child ∈ qs, D child := by
      simpa only [Program.scopedBody,explicit,ite_self] using sequence_iff P.holds D qs
    change _ ↔ ReflTransGen (Edge read D) x y
    rw [← follows_iff]
    constructor
    · rintro ⟨id,b,start,enabled⟩
      cases start with
      | source impossible _ => rw [h] at impossible; contradiction
      | @chain qs signed =>
        exact ⟨qs,by simpa [checks,h] using signed,(ready qs).mp enabled⟩
    · rintro ⟨qs,linked,all⟩
      exact ⟨_,_,.chain (by simpa [checks,h] using linked),(ready qs).mpr all⟩

abbrev Derivable (q : Q) := (program read P).leastModel q ()

theorem path_iff {q : Q} {x y : X} (reading : read q = .path x y) :
    Derivable read P q ↔ ReflTransGen (Edge read (Derivable read P)) x y := by
  have unfoldAt := congrFun (congrFun (program read P).consequence_leastModel q) ()
  have forms := consequence read P (Derivable read P) q
  rw [path,reading] at forms
  exact Iff.trans (iff_of_eq unfoldAt.symm) forms

theorem ordinary_iff {q : Q} (reading : path read q = none) :
    Derivable read P q ↔ P.consequence (fun q _ => Derivable read P q) q () := by
  have unfoldAt := congrFun (congrFun (program read P).consequence_leastModel q) ()
  have forms := consequence read P (Derivable read P) q
  rw [reading] at forms
  exact Iff.trans (iff_of_eq unfoldAt.symm) forms

/-- Every transition from a path premise is licensed by an ordinary
step request. This agrees with the path used by judgment semantics. -/
theorem judgments (M : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.Model)
    (a b : Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr) (x y : M.Val) :
    ReflTransGen (fun p q => M.holds .step p.1 q.1 p.2 q.2) (a,x) (b,y) ↔ M.Path a b x y := by
  constructor
  · intro run
    have chain {s t : Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr × M.Val}
        (seen : ReflTransGen (fun p q => M.holds .step p.1 q.1 p.2 q.2) s t) :
        M.Path s.1 t.1 s.2 t.2 := by
      induction seen with
      | refl => exact .refl _
      | tail _ step ih => exact .tail ih step
    exact chain run
  · intro run
    induction run with
    | refl => exact .refl
    | tail _ edge ih => exact .tail ih edge

open ReturnReplay (Reader Complete Move Results)

variable {P} [DecidableEq Q] (base : Reader P K)

/-- Each individual edge is checked by the language's ordinary reader.
A path ticket can specify the edge requests but cannot supply their
proofs. The subsequent calls must discharge them in order. -/
def reader : Reader (program read P) (K ⊕ List Q) where
  clause q
    | .inl k => match path read q with
      | some _ => none
      | none => (base.clause q k).map (fun p => (.inl p.1,p.2))
    | .inr qs => if checks read q qs then some (.inr qs,sequence qs) else none
  entered := by
    intro q ticket r b ok
    cases ticket with
    | inl k =>
      dsimp only at ok
      split at ok
      · contradiction
      · rename_i ordinary
        obtain ⟨⟨idx,body⟩,offered,eq⟩ := Option.map_eq_some_iff.mp ok
        cases eq
        exact .source ordinary (base.entered offered)
    | inr qs =>
      dsimp only at ok
      split at ok
      · rename_i signed
        cases ok
        exact .chain signed
      · contradiction
  test := base.test
  checked := base.checked
  sameRequest q r := decide (q = r)
  transport := by
    intro q r v same seen
    exact (of_decide_eq_true same).symm ▸ seen

theorem complete (all : Complete base) : Complete (reader read base) where
  localScopes := all.localScopes
  names := by
    intro q id b offered
    cases offered with
    | source ordinary found =>
      obtain ⟨k,selected⟩ := all.names _ _ _ found
      exact ⟨.inl k,by simp [reader,ordinary,selected]⟩
    | @chain qs signed => exact ⟨.inr qs,by simp [reader,signed]⟩
  tests := all.tests
  reflexive q := by simp [reader]

abbrev Record (Q K : Type) := List (Move Q Unit (K ⊕ List Q))

def replay (q : Q) (moves : Record Q K) : Bool :=
  match ReturnReplay.replay (reader read base) #[] (fun _ _ => 1) moves ⟨.call q,[]⟩ with
  | some (⟨.returned (),[]⟩,_) => true
  | _ => false

/-- A direct call begins with a real clause of the underlying
presentation. A path ticket cannot stand in for the clause. -/
theorem source_clause {q : Q} {ticket : K} {rest : Record Q K}
    (ok : replay read base q (.enter (.inl ticket) :: rest)) :
    ∃ id body, base.clause q ticket = some (id,body) := by
  cases h : base.clause q ticket with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    have missing : (reader read base).clause q (.inl ticket) = none := by
      simp only [reader]
      split <;> simp [h]
    simp [replay,ReturnReplay.replay,ReturnReplay.step,missing] at ok

theorem replay_iff (all : Complete base) (q : Q) :
    (∃ moves, replay read base q moves) ↔ Derivable read P q := by
  have empty : Results.Valid (program read P) #[] := by
    intro index goal value proof
    simp at proof
  rw [Derivable,Program.leastModel_iff_derivable]
  refine Iff.trans ?_ ((complete read base all).answer empty (fun _ _ => 1) q ())
  apply exists_congr
  intro moves
  constructor
  · intro ok
    unfold replay at ok
    split at ok
    · exact ⟨_,by assumption⟩
    · contradiction
  · rintro ⟨cost,ok⟩
    simp [replay,ok]

theorem checked_path (all : Complete base) {q : Q} {x y : X}
    (query : read q = .path x y) :
    (∃ moves, replay read base q moves) ↔
      ReflTransGen (Edge read (fun goal => ∃ log, replay read base goal log)) x y := by
  have agree : (fun goal => ∃ log, replay read base goal log) = Derivable read P := by
    funext goal
    exact propext (replay_iff read base all goal)
  rw [agree,replay_iff read base all,path_iff read P query]

end Mettapedia.GSLT.Compilation.Correctness.PathPremises

#print axioms Mettapedia.GSLT.Compilation.Correctness.PathPremises.checked_path
#print axioms Mettapedia.GSLT.Compilation.Correctness.PathPremises.judgments
