module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy

/-!
# Demand and local equation changes

A residual computation can be substituted at its unique next use.
The bind laws below hold for complete or interrupted producers and
retain the order and multiplicity of offers. First success, in
contrast, is a delimiter. Moving work across it is not a bind law.

The final example gives an order condition on lowering the fallback
arm of a case. Looking only for an initial answer is sufficient after
trying all the arms on the produced values. The same replacement at
the front of the search changes whether the result can be observed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stream

universe u v w z
variable {Q : Type u} {V : Type v} {W : Type w} {X : Type z}

namespace Producer

theorem append_nil (p : Producer V) :
    append p (fun _ => nil) = p := by
  induction p with
  | stop | nil => rfl
  | offer x t ih =>
    rw [append]
    exact congrArg (offer x) (funext ih)

theorem append_assoc (p : Producer V) (q r : Unit → Producer V) :
    append (append p q) r = append p (fun _ => append (q ()) r) := by
  induction p with
  | stop | nil => rfl
  | offer x t ih =>
    rw [append,append,append]
    exact congrArg (offer x) (funext ih)

theorem flatMap_append (k : V → Producer W) (p : Producer V) (q : Unit → Producer V) :
    flatMap k (append p q) = append (flatMap k p) (fun _ => flatMap k (q ())) := by
  induction p with
  | stop | nil => rfl
  | offer x t ih =>
    rw [append,flatMap,flatMap,append_assoc]
    exact congrArg (append (k x)) (funext ih)

theorem flatMap_single (k : V → Producer W) (x : V) :
    flatMap k (single x) = k x := append_nil _

theorem single_flatMap (p : Producer V) : flatMap single p = p := by
  induction p with
  | stop | nil => rfl
  | offer x t ih => exact congrArg (offer x) (funext ih)

theorem flatMap_assoc (k : V → Producer W) (g : W → Producer X) (p : Producer V) :
    flatMap g (flatMap k p) = flatMap (fun x => flatMap g (k x)) p := by
  induction p with
  | stop | nil => rfl
  | offer x t ih =>
    rw [flatMap,flatMap_append,flatMap]
    exact congrArg (append _) (funext ih)

theorem unfinished_absorbs (p : Producer V) (k : V → Producer W) (later : Unit → Producer W)
    {xs} (incomplete : p.report = .more xs) :
    append (flatMap k p) later = flatMap k p := by
  induction p generalizing xs with
  | stop => rfl
  | nil => cases incomplete
  | offer x t ih =>
    rw [report] at incomplete
    cases h : (t ()).report with
    | done xs => rw [h] at incomplete;cases incomplete
    | more ys =>
      rw [flatMap,append_assoc]
      exact congrArg (append _) (funext fun _ => ih () h)

end Producer

open Producer

/-- An open law. The producer for every named call is a parameter. -/
def EqualAtCalls (left right : Code Q V) :=
  ∀ run : Q → Producer V, execute run left = execute run right

theorem let_value (x : V) (k : V → Code Q V) :
    EqualAtCalls (.letE (.quote x) k) (k x) :=
  fun _ => flatMap_single _ _

theorem let_identity (e : Code Q V) :
    EqualAtCalls (.letE e .quote) e := fun _ => single_flatMap _

theorem let_next (e : Code Q V) (k g : V → Code Q V) :
    EqualAtCalls (.letE (.letE e k) g) (.letE e fun x => .letE (k x) g) :=
  fun _ => flatMap_assoc _ _ _

theorem let_alternatives (a b : Code Q V) (k : V → Code Q V) :
    EqualAtCalls (.letE (.superpose a b) k)
      (.superpose (.letE a k) (.letE b k)) := fun _ => flatMap_append _ _ _

theorem EqualAtCalls.delimited {a b : Code Q V} (h : EqualAtCalls a b) :
    EqualAtCalls (.once a) (.once b) := fun run => congrArg Producer.first (h run)

theorem replace_steps {P P' : Equations Q V} (same : ∀ q, EqualAtCalls (P q) (P' q))
    (depth : Nat) : run P depth = run P' depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext q
    rw [run,run,ih]
    exact same q _

theorem replace_local {P P' : Equations Q V} (same : ∀ q, EqualAtCalls (P q) (P' q))
    (q : Q) (b : Multiset V) :
    P.Returns .written q b ↔ P'.Returns .written q b := by
  unfold Equations.Returns Search.ends
  simp only [end_iff,replace_steps same]

/-- Run the special arm only if the producer has no answers. -/
def fallback (producer other : Code Q V) : Code Q V :=
  .collapse producer fun xs => if xs.card = 0 then other else .empty

theorem after_values (e : Code Q V) (k : V → Code Q V) (other : Code Q V) :
    EqualAtCalls (.superpose (.letE e k) (fallback e other))
      (.superpose (.letE e k) (fallback (.once e) other)) := by
  intro serve
  simp only [fallback,execute,gather,report_first]
  cases h : (execute serve e).report with
  | done xs => cases xs <;> simp [Search.first]
  | more xs =>
    rw [unfinished_absorbs _ _ _ h,unfinished_absorbs _ _ _ h]

namespace Controls

/-- `late` offers one result and never closes. -/
inductive Task where
  | loop | late | choose

def trial (early : Bool) : Equations Task Bool
  | .loop => .call .loop
  | .late => .superpose (.quote true) (.call .loop)
  | .choose =>
    let source : Code Task Bool := .call .late
    .once (.superpose (fallback (if early then .once source else source) (.quote false))
      (.letE source fun _ => .quote true))

theorem loop_stops (n : Nat) : run (trial false) n .loop = .stop := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem blocked (n : Nat) : run (trial false) n .choose = .stop := by
  match n with
  | 0 | 1 => rfl
  | m + 2 =>
    change first (append
      (gather _ (append (single true) (fun _ => run (trial false) m .loop))) _) = _
    rw [loop_stops]
    rfl

theorem fallback_first_changes_termination :
    (trial true).Returns .written .choose {true} ∧
      ∀ b, ¬ (trial false).Returns .written .choose b := by
  refine ⟨⟨[true],(end_iff ..).mpr ⟨2,rfl⟩,rfl⟩,?_⟩
  rintro b ⟨xs,h,_⟩
  obtain ⟨n,e⟩ := (end_iff ..).mp h
  rw [blocked] at e
  cases e

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.Stream
