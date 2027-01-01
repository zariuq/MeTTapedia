module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingWalk

/-!
# The queue of written keys

Distinctness belongs to pairs of semantic containers and written
arguments. Freshness and activity still concern the original environment
and the erased term. The order of all previous allocations is retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)

variable {E : Env} {src : InductDecl} {k : Key} {q q' : Book} {fuel : Nat} {n : Name}

private structure NewRows (old extra : List Request) : Prop where
  distinct : (extra.map Request.container).Nodup
  fresh : ∀ r ∈ extra, r.container ∉ old.map Request.container

private theorem empty_extra (old : List Request) : NewRows old [] :=
  ⟨List.nodup_nil,fun _ h => nomatch h⟩

private theorem enqueue_new {C : Container} {names : List Name} {before after : Queue}
    (ok : enqueue E fuel C names before = .ok after)
    {extra : List Request} (grew : after.requests = before.requests ++ extra) :
    NewRows before.requests extra := by
  induction names generalizing before extra with
  | nil =>
    cases ok
    have same := List.append_cancel_left ((List.append_nil _).trans grew)
    rw [← same]
    exact empty_extra _
  | cons I rest ih =>
    rw [enqueue] at ok
    split at ok
    · contradiction
    · rename_i unused
      obtain ⟨⟨tmp,m⟩,_,next⟩ := bind_ok.mp ok
      obtain ⟨later,total,_,_⟩ := enqueue_order next
      have valid := ih next total
      let r : Request := ⟨{ C with name := I },tmp⟩
      change after.requests = (before.requests ++ [r]) ++ later at total
      rw [List.append_assoc,List.singleton_append] at total
      have split := List.append_cancel_left (grew.symm.trans total)
      rw [split]
      have miss : r.container ∉ before.requests.map Request.container := by
        intro seen
        obtain ⟨a,prior,same⟩ := List.mem_map.mp seen
        exact unused (List.any_eq_true.mpr ⟨a,prior,sameKey_iff.mpr same.symm⟩)
      constructor
      · rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,valid.distinct⟩
        intro twice
        obtain ⟨a,inside,repeatKey⟩ := List.mem_map.mp twice
        exact valid.fresh a inside (List.mem_map.mpr ⟨r,List.mem_append_right _ List.mem_cons_self,
          repeatKey.symm⟩)
      · intro a member
        rcases List.mem_cons.mp member with rfl | later
        · exact miss
        · intro seen
          exact valid.fresh a later (by rw [List.map_append]; exact List.mem_append_left _ seen)

private theorem assigned_new (ok : (assign E fuel k).run q = .ok (n,q'))
    {added : List Request}
    (grew : q'.entries = q.entries ++ added.map (fun r => ⟨r,k.args⟩)) :
    NewRows (q.view E k).requests added := by
  have registration : (register E fuel k.erase).run (q.view E k) =
      .ok (n,q'.view E k) := by
    rw [← assign_view,ok]
    rfl
  have kept : (added.map (fun r => Entry.mk r k.args)).filter (k.keep E) =
      added.map (fun r => Entry.mk r k.args) := by
    apply List.filter_eq_self.mpr
    rw [List.forall_mem_map]
    exact fun _ _ => Key.keep_iff.mpr (fun _ => rfl)
  have changeList : (q'.view E k).requests = (q.view E k).requests ++ added := by
    simp only [Book.view,grew,List.filter_append,kept,List.map_append,List.map_map,Function.comp_def]
    rw [show added.map (fun r => r) = added from List.map_id _]
  cases prior : lookupKey E q k with
  | error err =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,insert,_⟩ := register_group prior registration
    exact enqueue_new insert changeList
  | ok old =>
    rw [register_reuse prior] at registration
    have same := (Prod.mk.inj (Except.ok.inj registration)).2
    rw [← same] at changeList
    rw [← List.append_cancel_left ((List.append_nil _).trans changeList)]
    exact empty_extra _

structure Valid (E : Env) (src : InductDecl) (q : Book) : Prop where
  distinct : (q.entries.map Entry.pair).Nodup
  paired : ∀ e ∈ q.entries, e.request.container.args = e.written.map Term.erase
  fresh : ∀ e ∈ q.entries, E.lookup e.request.temporary = none
  active : ∀ e ∈ q.entries, e.request.container.args.any (·.mentions src.typeNames) = true

theorem initial : Valid E src {} :=
  ⟨List.nodup_nil,(fun _ h => nomatch h),(fun _ h => nomatch h),fun _ h => nomatch h⟩

def Growth (E : Env) (src : InductDecl) (q q' : Book) :=
  q.entries <+: q'.entries ∧ (Valid E src q → Valid E src q')

theorem Growth.refl (q : Book) : Growth E src q q := ⟨List.prefix_refl _,id⟩

theorem Growth.trans {q'' : Book} (x : Growth E src q q') (y : Growth E src q' q'') :
    Growth E src q q'' := ⟨x.1.trans y.1,y.2 ∘ x.2⟩

theorem assign_growth (active : k.erase.args.any (·.mentions src.typeNames) = true)
    (ok : (assign E fuel k).run q = .ok (n,q')) : Growth E src q q' := by
  obtain ⟨_,added,grew,keys,names⟩ := assigned ok
  have newRows := assigned_new ok grew
  have args (r) (m : r ∈ added) : r.container.args = k.args.map Term.erase := by
    have member : r.container ∈ added.map Request.container := List.mem_map_of_mem m
    rw [keys] at member
    split at member
    · contradiction
    · unfold Key.group at member
      split at member
      · obtain ⟨_,_,same⟩ := List.mem_map.mp member
        rw [← same]
        rfl
      · contradiction
  refine ⟨⟨_,grew.symm⟩,fun prior => ?_⟩
  constructor
  · rw [grew,List.map_append]
    refine List.nodup_append.mpr ⟨prior.distinct,?_,?_⟩
    · have key : ((added.map Request.container).map (fun c => (c,k.args))).Nodup :=
        List.Pairwise.map _ (fun _ _ ne eq => ne (Prod.mk.inj eq).1) newRows.distinct
      rw [List.map_map] at key ⊢
      exact key
    · intro a ma b mb same
      obtain ⟨e,held,rfl⟩ := List.mem_map.mp ma
      obtain ⟨entry,atRow,rfl⟩ := List.mem_map.mp mb
      obtain ⟨r,there,rfl⟩ := List.mem_map.mp atRow
      have eq := Prod.mk.inj same
      have keep : k.keep E e := Key.keep_iff.mpr (fun _ => eq.2)
      have found : e.request ∈ (q.view E k).requests :=
        List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨held,keep⟩,rfl⟩
      exact newRows.fresh r there (List.mem_map.mpr ⟨e.request,found,eq.1⟩)
  · rw [grew,List.forall_mem_append,List.forall_mem_map]
    exact ⟨prior.paired,args⟩
  · rw [grew,List.forall_mem_append,List.forall_mem_map]
    exact ⟨prior.fresh,names⟩
  · rw [grew,List.forall_mem_append,List.forall_mem_map]
    refine ⟨prior.active,fun r m => ?_⟩
    change r.container.args.any _ = true
    rw [args r m]
    exact active

def Grows {α : Type} (E : Env) (src : InductDecl) (proc : Process Book α) : Prop :=
  ∀ {q q' a}, proc.run q = .ok (a,q') → Growth E src q q'

theorem Grows.pure {α : Type} (a : α) : Grows E src (pure a) := by
  intro q q' b ok
  cases ok
  exact Growth.refl _

theorem Grows.next {α β : Type} {x : Process Book α} {f : α → Process Book β}
    (first : Grows E src x) (rest : ∀ a, Grows E src (f a)) : Grows E src (x >>= f) := by
  intro q q' b ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨a,mid⟩,start,finish⟩ := bind_ok.mp ok
  exact (first start).trans (rest _ finish)

theorem visit_growth (E : Env) (src : InductDecl) (fuel depth : Nat) (t : Term) :
    Grows E src (visit E src (assign E fuel) depth t) := by
  induction t generalizing depth with
  | app f a l r =>
    rw [visit]
    cases hit : query E src depth (.app f a) with
    | error err => intro q q' v bad; cases bad
    | ok found =>
      cases found with
      | none => exact Grows.next (l depth) fun _ => Grows.next (r depth) fun _ => Grows.pure _
      | some o =>
        have active := (occurrence_sound (query_sound hit).2).2.1
        simp only [List.any_map,Function.comp_def,Expr.mentions_liftN] at active
        apply Grows.next (fun h => assign_growth active h)
        exact fun _ => Grows.pure _
  | lam _ _ _ l r | forallE _ _ _ l r =>
    rw [visit]
    exact Grows.next (l depth) fun _ => Grows.next (r (depth+1)) fun _ => Grows.pure _
  | letE _ _ _ _ _ l m r =>
    rw [visit]
    exact Grows.next (l depth) fun _ => Grows.next (m depth) fun _ => Grows.next (r (depth+1)) fun _ => Grows.pure _
  | proj _ _ _ ih => rw [visit]; exact Grows.next (ih depth) fun _ => Grows.pure _
  | mdata _ _ ih => exact ih depth
  | bvar | const | sort | lit => rw [visit]; exact Grows.pure _

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
