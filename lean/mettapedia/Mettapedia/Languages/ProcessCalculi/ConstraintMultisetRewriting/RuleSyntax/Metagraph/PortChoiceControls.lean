import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FinitePortWaiting

/-! # Separating controls and a prefix-sharing cost family
Independent possibility of the individual asks is not joint possibility.
A failed catalogue search is not an impossibility certificate unless the
needed constructors are covered. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortChoiceControls
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart JointPartRequests SharedPortSkeleton
open PortEquationPlans PortChoiceSearch
variable {σ : LPSignature} {O : Type} [DecidableEq O] [DecidableEq σ.vars]
  [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Conflict at a shared address, already forced by the base knowledge,
requires no shape probes, regardless of its depth or the catalogue. -/
theorem incompatible_leaf (menu : Addr O → List σ.functionSymbols) (w : World σ O)
    (k : Knowledge σ) (q t : Request σ O) (qs : List (Request σ O))
    (ql : q ∈ qs) (tl : t ∈ qs) (same : (q.occurrence,q.path) = (t.occurrence,t.path))
    (clash : ∀ δ, Unifies δ k → δ.applyTerm q.wanted ≠ δ.applyTerm t.wanted) :
    inspect menu w k qs = ⟨false,0⟩ := by
  cases qs with
  | nil => simp at ql
  | cons first tail =>
    simp only [inspect,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    split
    · rename_i live
      apply no_probes
      rintro ⟨μ,model⟩
      obtain ⟨old,ends⟩ := (base_models w _ k μ (List.all_eq_true.mp live)).mp model
      obtain ⟨_,_,_,left⟩ := ends q ql
      obtain ⟨_,_,_,right⟩ := ends t tl
      rw [same] at left
      apply clash (JointPortPossibility.unpack q.wanted μ)
      · intro e m; simpa only [JointPortPossibility.strip_lift] using congrArg (JointPortPossibility.strip q.wanted) (old e m)
      · simpa only [JointPortPossibility.strip_lift] using congrArg (JointPortPossibility.strip q.wanted) (left.symm.trans right)
    · rfl

abbrev S : LPSignature := ⟨Nat,Nat,Empty,Empty.elim,Bool,fun _ => 1⟩
def fs : List S.functionSymbols := [false,true]
def root (v : Nat) : Term S := .var v
def w (i : Nat) : World S Nat := fun o => if o < 2 then some (root (i*o)) else none
def want (o a : Nat) : Request S Nat := ⟨o,[0],.const a⟩

theorem two_heads : ∀ f : S.functionSymbols, f ∈ fs := by intro f; cases f <;> simp [fs]

private def need : Edge Nat := ((0,[]),0)
private def menu (ns : List (Edge Nat)) (a : Addr Nat) := options (σ := S) fs ns a

private theorem both_heads (n : Nat) (a : Addr Nat) :
    (menu (List.replicate n need) a).length = 2 := by
  simp [menu,options,fs,need]

/-- Demanding the very same port n+1 times creates n+1 raw parent
occurrences. A product taken before identifying addresses makes 2^(n+1)
vectors, versus two vectors after identifying addresses. -/
theorem shared_parent_count (n : Nat) :
    let ns := List.replicate (n+1) need
    (choices (menu ns) (ns.map Prod.fst)).length = 2^(n+1) ∧
      (branches (σ := S) (fun _ => fs) ns).length = 2 := by
  dsimp only
  constructor
  · rw [choice_count _ _ 2 (fun a _ => both_heads _ a),List.length_map,List.length_replicate]
  · have one : parents (List.replicate (n+1) need) = [need.1] := by
      simp only [parents,List.map_replicate]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,List.dedup_cons_of_mem' (by rw [ih]; exact .head _),ih]
    rw [branches,one]
    change (choices (menu (List.replicate (n+1) need)) [need.1]).length = _
    rw [choice_count _ _ 2 (fun a _ => both_heads (n+1) a)]
    decide

theorem same_address_impossible :
    ¬ JointPortPossibility.possible (w 0) [] [want 0 2,want 0 9] := by
  rintro ⟨δ,_,sat⟩
  obtain ⟨s,a,b⟩ := sat (want 0 2) (by simp)
  obtain ⟨t,c,d⟩ := sat (want 0 9) (by simp)
  change w 0 0 = some s at a
  change w 0 0 = some t at c
  rw [a] at c; cases c
  change follow _ [0] = .hit (.const 2 : Term S) at b
  change follow _ [0] = .hit (.const 9 : Term S) at d
  rw [b] at d; cases d

/-- On one caller unknown, either singleton requirement is possible, but
not both. At two independent unknowns the same conjunction has a model. -/
theorem sharing_separates :
    JointPortPossibility.possible (w 0) [] [want 0 2] ∧
    JointPortPossibility.possible (w 0) [] [want 1 9] ∧
    ¬JointPortPossibility.possible (w 0) [] [want 0 2,want 1 9] ∧
    JointPortPossibility.possible (w 1) [] [want 0 2,want 1 9] := by
  let value := fun a => (Term.app false (fun _ => .const a) : Term S)
  refine ⟨⟨fun _ => value 2,by simp [Unifies],?_⟩,
          ⟨fun _ => value 9,by simp [Unifies],?_⟩,?_,
          ⟨fun x => value (if x=0 then 2 else 9),by simp [Unifies],?_⟩⟩
  · simp [JointPartWaiting.Satisfies,Holds,want,w,root,Subst.applyTerm,follow,value,S]
  · simp [JointPartWaiting.Satisfies,Holds,want,w,root,Subst.applyTerm,follow,value,S]
  · rintro ⟨δ,_,sat⟩
    obtain ⟨t,here,hit⟩ := sat (want 0 2) (by simp)
    obtain ⟨s,there,other⟩ := sat (want 1 9) (by simp)
    have tx : t = .var 0 := by simpa [w,root,want,eq_comm] using here
    have sx : s = .var 0 := by simpa [w,root,want,eq_comm] using there
    subst t; subst s
    change follow (δ 0) [0] = .hit (.const 2 : Term S) at hit
    change follow (δ 0) [0] = .hit (.const 9 : Term S) at other
    rw [hit] at other; cases other
  · simp [JointPartWaiting.Satisfies,Holds,want,w,root,Subst.applyTerm,follow,value,S]

private def anchored : Request S Nat := ⟨0,[],.app false (fun _ => .const 2)⟩
private def one : FinitePortWaiting.Supply S :=
  FinitePortWaiting.fromIndex (σ := S) [true] (PortPossibility.maximal_covers (σ := S) true (fun _ => Nat.le_refl _))

/-- Arity alone does not license a literal-head replacement. A single
arity representative *plus* the literal names from this actual query
does suffice, although the representative omits the required head. -/
theorem named_head_boundary :
    JointPortPossibility.check (fun _ => [true]) (w 0) [] [anchored,want 0 2] = false ∧
      FinitePortWaiting.askAll one (w 0) [] [anchored,want 0 2] = .undecided := by
  have may : JointPortPossibility.possible (w 0) [] [anchored,want 0 2] := by
    refine ⟨fun _ => .app false (fun _ => .const 2),by simp [Unifies],?_⟩
    simp [JointPartWaiting.Satisfies,Holds,anchored,want,w,root,Subst.applyTerm,follow,S]
  constructor
  · apply JointPortPossibility.refute (σ := S) (fun _ => [true]) (w 0) [] [anchored,want 0 2]
    intro δ _ sat listed
    obtain ⟨t,here,body⟩ := sat anchored (.head _)
    have tEq : t = .var 0 := by simpa [anchored,w,root,eq_comm] using here
    subst t
    have shape : δ 0 = (.app false (fun _ => .const 2) : Term S) := by
      simpa [anchored,follow,Subst.applyTerm] using body
    have crossed : need ∈ edges [anchored,want 0 2] := by simp [edges,demands,anchored,want,need]
    obtain ⟨f,member,args,seen⟩ := listed need crossed
    have eq : f = true := by simpa using member
    subst f; simp [need,lookup,w,root,walk,Subst.applyTerm,shape] at seen
  · apply (FinitePortWaiting.answers one _ _ _).2.2.1.mpr
    refine ⟨may,Subst.id S,by simp [Unifies],?_⟩
    intro sat
    have bad := sat anchored (.head _)
    simp [Holds,anchored,w,root,follow,Subst.applyTerm_id] at bad

private abbrev EmptySig : LPSignature := ⟨Bool,Unit,Empty,Empty.elim,Empty,Empty.elim⟩
private def noHeads : FinitePortWaiting.Supply EmptySig where
  head _ := none
  enough _ f := nomatch f
  absent _ _ f := nomatch f

/-- A signature with no constructors can still satisfy whole-atom
queries. It cannot provide a child of an unknown. -/
theorem no_constructors : let atom : World EmptySig Unit := fun _ => some (.var ())
    FinitePortWaiting.askAll noHeads atom [] [⟨(),[],.const true⟩] = .undecided ∧
    FinitePortWaiting.askAll noHeads atom [] [⟨(),[0],.const true⟩] = .apart := by
  dsimp only
  constructor
  · apply (FinitePortWaiting.answers noHeads _ _ _).2.2.1.mpr
    exact ⟨⟨fun _ => .const true,by simp [Unifies],by simp [JointPartWaiting.Satisfies,Holds,follow,Subst.applyTerm]⟩,
      fun _ => .const false,by simp [Unifies],by simp [JointPartWaiting.Satisfies,Holds,follow,Subst.applyTerm]⟩
  · apply (FinitePortWaiting.answers noHeads _ _ _).2.2.2.mpr
    refine ⟨⟨Subst.id EmptySig,by simp [Unifies]⟩,?_⟩
    rintro ⟨δ,_,sat⟩
    obtain ⟨_,_,hit⟩ := sat _ (.head _)
    obtain ⟨f,_⟩ := PortPossibility.requires_ports _ _ hit 0 (.head _)
    exact nomatch f

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortChoiceControls
