module

public import Mettapedia.GSLT.Control.NamedEvaluationStrategy
public import Mettapedia.Data.List.ExceptMapM

/-! # Typed source coverage and observations for written one-hole patterns -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax
open Declaration (FieldContext)
open Focus (Mark)

theorem mem_indices (marks : List Mark) (tag : Mark) (i : Nat) :
    i ∈ indices marks tag ↔ marks[i]? = some tag := by
  simp only [indices,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
  exact fun found => (List.getElem?_eq_some_iff.mp found).1

/-- Arity is exact. Every inspected field is ordinary. There is one hole
and its guards are the slots marked Value. -/
def WrittenSite (ps : List TermParam) (marks : List Mark) (r : FieldContext) : Prop :=
  marks.length = ps.length ∧
  (∀ p ∈ ps.zip marks, p.2 = .wildcard ∨ ∃ n ty, p.1 = .simple n ty) ∧
  indices marks .hole = [r.hole] ∧ indices marks .value = r.prerequisites

private theorem inspected_iff (p : TermParam × Mark) :
    inspectedBinder p = false ↔ p.2 = .wildcard ∨ ∃ n ty, p.1 = .simple n ty := by
  obtain ⟨p,m⟩ := p
  cases p <;> cases m <;> simp [inspectedBinder]

theorem site_iff (head : String) (ps : List TermParam) (marks : List Mark) (r : FieldContext) :
    site head ps marks = .ok r ↔ WrittenSite ps marks r := by
  obtain ⟨i,guards⟩ := r
  have allowed : (ps.zip marks).find? inspectedBinder = none ↔
      ∀ p ∈ ps.zip marks, p.2 = .wildcard ∨ ∃ n ty, p.1 = .simple n ty := by
    simp only [List.find?_eq_none,Bool.not_eq_true,inspected_iff]
  unfold site WrittenSite
  by_cases arity : marks.length = ps.length
  · simp only [arity,bne_self_eq_false,true_and,←allowed]
    cases found : (ps.zip marks).find? inspectedBinder with
    | some bad => cases bad; simp
    | none =>
      cases holes : indices marks .hole with
      | nil => simp
      | cons h hs => cases hs <;> simp [FieldContext.mk.injEq]
  · simp [arity]

/-- Direct interpretation of a source clause. Every syntactic hole is
considered and every written value mark has to be settled. -/
def activeFields (marks : List Mark) (pending : Nat → Bool) : List Nat :=
  (indices marks .hole).filter fun i =>
    pending i && (indices marks .value).all (fun k => !pending k)

def sourceOffers (contexts : List (List Mark)) (pending : Nat → Bool) :=
  contexts.flatMap fun ms => activeFields ms pending

private theorem offers_read {ps : List TermParam} {contexts : List (List Mark)} {rows : List FieldContext}
    (read : List.Forall₂ (WrittenSite ps) contexts rows) (pending : Nat → Bool) :
    sourceOffers contexts pending = Focus.offers rows pending := by
  induction read with
  | nil => rfl
  | @cons ms row _ _ pair _ ih =>
    obtain ⟨_,_,holes,guards⟩ := pair
    simp only [sourceOffers,List.flatMap_cons,activeFields,holes,guards] at ih ⊢
    rw [ih]
    by_cases active : (pending row.hole && row.prerequisites.all (fun k => !pending k)) = true <;>
      simp only [Focus.offers,List.filterMap_cons,List.filter_cons,active,ite_true,
        List.filter_nil,List.nil_append,List.cons_append]; rfl

/-- An authored context family is sequential for this constructor when
one declared grammar row types its patterns and their occurrence multiset
is the one-hole expansion of the indicated demand order. -/
def OrderedContexts (l : LanguageDef.Source) (head : String) (contexts : List (List Mark)) (order : List Nat) : Prop :=
  ∃ g, l.terms.filter (fun row => row.label == head) = [g] ∧
    ∃ rows, List.Forall₂ (WrittenSite g.params) contexts rows ∧ Focus.Represents rows order

theorem parameters_iff (l : LanguageDef.Source) (head : String) (ps : List TermParam) :
    parameters l head = .ok ps ↔ ∃ g, l.terms.filter (fun row => row.label == head) = [g] ∧ g.params = ps := by
  unfold parameters
  cases found : l.terms.filter (fun row => row.label == head) with
  | nil => simp
  | cons g gs => cases gs <;> simp

private theorem map_sites {head : String} {ps : List TermParam} {xs : List (List Mark)} {rows : List FieldContext} :
    xs.mapM (site head ps) = .ok rows ↔ List.Forall₂ (WrittenSite ps) xs rows := by
  constructor
  · intro read
    exact (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read).imp (fun _ _ h => (site_iff ..).mp h)
  · intro rel
    induction rel with
    | nil => rfl
    | cons h _ ih => simp [List.mapM_cons,(site_iff ..).mpr h,ih,bind,Except.bind,pure,Except.pure]

private theorem regular_sites {ps : List TermParam} {xs : List (List Mark)} {rows : List FieldContext}
    (read : List.Forall₂ (WrittenSite ps) xs rows) : Focus.Regular rows := by
  intro r mr
  obtain ⟨ms,_,ok⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ ((map_sites (head := "")).mpr read) r mr
  obtain ⟨_,_,holes,guards⟩ := (site_iff ..).mp ok
  have one : r.hole ∈ indices ms .hole := holes ▸ List.mem_cons_self
  rw [← guards]
  constructor
  · intro clash
    have impossible := ((mem_indices ..).mp one).symm.trans ((mem_indices ..).mp clash)
    cases impossible
  · exact List.nodup_range.filter _


theorem focusOrder_iff (l : LanguageDef.Source) (head : String) (contexts : List (List Mark)) (o : Order) :
    focusOrder l head contexts = .ok o ↔ o.head = head ∧ OrderedContexts l head contexts o.positions := by
  obtain ⟨name,order⟩ := o
  simp only [OrderedContexts]
  constructor
  · unfold focusOrder
    cases params : parameters l head with
    | error err => simp [bind,Except.bind]
    | ok ps =>
      obtain ⟨g,found,rfl⟩ := (parameters_iff ..).mp params
      cases sites : contexts.mapM (site head g.params) with
      | error err => simp [bind,Except.bind,sites]
      | ok rows =>
        cases result : Focus.classify rows with
        | overlap _ _ | uncovered _ => simp [bind,Except.bind,sites,result,throw]
        | sequential os =>
          simp only [bind,Except.bind,sites,result,pure,Except.pure,Except.ok.injEq]
          rintro ⟨⟩
          exact ⟨rfl,g,found,rows,map_sites.mp sites,(Focus.classify_iff (regular_sites (map_sites.mp sites)) order).mp result⟩
  · rintro ⟨rfl,g,found,rows,typed,denotes⟩
    have ps := (parameters_iff ..).mpr ⟨g,found,rfl⟩
    have read := (map_sites (head := name)).mpr typed
    simp [focusOrder,ps,read,(Focus.classify_iff (regular_sites typed) order).mpr denotes,bind,Except.bind,pure,Except.pure]

theorem OrderedContexts.word {l : LanguageDef.Source} {head : String} {contexts : List (List Mark)} {order : List Nat}
    (admitted : OrderedContexts l head contexts order) (pending : Nat → Bool) :
    sourceOffers contexts pending = (order.find? pending).toList := by
  obtain ⟨_,_,rows,typed,denotes⟩ := admitted
  exact (offers_read typed pending).trans (Focus.offers_exact ((Focus.recover_iff ..).mpr denotes) pending)

/-- On well-typed written patterns the decision is complete for equality
of observable occurrence words for all readiness assignments. -/
theorem source_serializable {ps : List TermParam} {contexts : List (List Mark)} {rows : List FieldContext}
    (read : List.Forall₂ (WrittenSite ps) contexts rows) :
    (∃ o, Focus.classify rows = .sequential o) ↔
      ∃ o : List Nat, ∀ p : Nat → Bool, sourceOffers contexts p = (o.find? p).toList := by
  simpa only [offers_read read,Focus.Meaning] using Focus.serializable_iff rows (regular_sites read)

theorem traversal_iff {α β ε : Type} (f : α → Except ε β) (rel : α → β → Prop)
    (one : ∀ a b, f a = .ok b ↔ rel a b) (xs : List α) (ys : List β) :
    xs.mapM f = .ok ys ↔ List.Forall₂ rel xs ys := by
  constructor
  · exact fun h => (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ h).imp (fun a b z => (one a b).mp z)
  · intro hs
    induction hs with
    | nil => rfl
    | @cons a b xs ys h _ ih => simp [List.mapM_cons,(one _ _).mpr h,ih,bind,Except.bind,pure,Except.pure]

def ValueHead (l : LanguageDef.Source) (v : String × Nat) (head : String) : Prop :=
  ∃ g, l.terms.filter (fun row => row.label == v.1) = [g] ∧ g.params.length = v.2 ∧ v.1 = head

theorem value_iff (l : LanguageDef.Source) (v : String × Nat) (head : String) :
    resolveValue l v = .ok head ↔ ValueHead l v head := by
  unfold resolveValue ValueHead
  constructor
  · cases h : parameters l v.1 with
    | error err => simp [bind,Except.bind]
    | ok ps =>
      obtain ⟨g,found,rfl⟩ := (parameters_iff ..).mp h
      by_cases arity : g.params.length = v.2
      · simp [arity,bind,Except.bind,pure,Except.pure]; intro eq; exact ⟨g,found,arity,eq⟩
      · simp [arity,bind,Except.bind,throw]
  · rintro ⟨g,found,arity,rfl⟩
    simp [(parameters_iff ..).mpr ⟨g,found,rfl⟩,arity,bind,Except.bind,pure,Except.pure]

def FocusSpec (l : LanguageDef.Source) (values : List (String × Nat)) (rs : List (String × List Mark)) (s : Spec) : Prop :=
  List.Forall₂ (ValueHead l) values s.values ∧
  List.Forall₂ (fun head o => o.head = head ∧ OrderedContexts l head (atHead head rs) o.positions)
    (rs.map Prod.fst).eraseDups s.orders

theorem resolve_focus_iff (target : String) (l : LanguageDef.Source) (name theoryName : String)
    (vs : List (String × Nat)) (rs : List (String × List Mark)) (s : Spec) :
    resolveStrategy target l (.focus name theoryName vs rs) = .ok s ↔ theoryName = target ∧ FocusSpec l vs rs s := by
  have values := traversal_iff (resolveValue l) _ (value_iff l) vs
  have orders := traversal_iff (fun head => focusOrder l head (atHead head rs)) _ (fun h => focusOrder_iff l h _) (rs.map Prod.fst).eraseDups
  obtain ⟨v,o⟩ := s
  by_cases same : theoryName = target
  · simp only [same,FocusSpec,←values,←orders,resolveStrategy,resolveWith,focusOrders,true_and]
    cases first : vs.mapM (resolveValue l) <;>
      cases second : (rs.map Prod.fst).eraseDups.mapM (fun head => focusOrder l head (atHead head rs)) <;>
      simp [bind,Except.bind,pure,Except.pure]
  · simp [resolveStrategy,resolveWith,same,throw,bind,Except.bind]

private theorem table_word {heads : List String} {os : List Order} {l : LanguageDef.Source} {rs : List (String × List Mark)}
    (read : List.Forall₂ (fun h o => o.head = h ∧ OrderedContexts l h (atHead h rs) o.positions) heads os)
    (head : String) (appears : head ∈ heads) (pending : Nat → Bool) :
    sourceOffers (atHead head rs) pending = ((((os.find? (fun o => o.head == head)).map Order.positions).getD []).find? pending).toList := by
  induction read with
  | nil => cases appears
  | @cons h o hs os checked _ ih =>
    obtain ⟨rfl,source⟩ := checked
    by_cases hits : o.head = head
    · subst head; simpa using source.word pending
    · have later := ih ((List.mem_cons.mp appears).resolve_left (Ne.symm hits))
      simpa [List.find?_cons,hits] using later

theorem FocusSpec.word {l vs rs s} (ok : FocusSpec l vs rs s) (head : String) (pending : Nat → Bool) :
    sourceOffers (atHead head rs) pending = ((s.order head).find? pending).toList := by
  by_cases included : head ∈ rs.map Prod.fst
  · exact table_word ok.2 head (by simpa using included) pending
  · have absent : atHead head rs = [] := by
      simp only [atHead,List.map_eq_nil_iff,List.filter_eq_nil_iff]
      intro pair member eq
      exact included (beq_iff_eq.mp eq ▸ List.mem_map_of_mem member)
    have keys : s.orders.map Order.head = (rs.map Prod.fst).eraseDups := by
      have keys := ok.2
      clear ok included absent
      generalize (rs.map Prod.fst).eraseDups = hs at keys ⊢
      generalize s.orders = os at keys ⊢
      induction keys with
      | nil => rfl
      | cons h _ ih => simp [h.1,ih]
    have missing : s.orders.find? (fun o => o.head == head) = none := by
      apply List.find?_eq_none.mpr
      intro o mem eq
      have hit : head ∈ s.orders.map Order.head := beq_iff_eq.mp eq ▸ List.mem_map_of_mem mem
      simp [keys,included] at hit
    simp [absent,Spec.order,missing,sourceOffers]

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named

