module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Calls

/-!
# Counting named derivations

The existing call semantics records rule addresses, argument-dependent
calls, tests and returns. Its event lists have no search choices or
failure events. We count those original derivations directly. The key
point is that two successful subcomputations cannot share an event list
with different cuts between them. The proof does not require the rules
to be disjoint or the values to be distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Calls.Menu

open Hosting.Premises.CallReturn

universe u
variable {Q V T I : Type u} {P : Program Q V T I}

theorem unique_entry (m : Menu P) {q i b c}
    (l : P.entry q i b) (r : P.entry q i c) : b = c :=
  (Prod.mk.inj (List.inj_on_of_nodup_map (m.unique q)
    ((m.mem ..).mpr l) ((m.mem ..).mpr r) rfl)).2

/-- At the same control point, two successful event lists cannot be
strict prefixes of one another. A caller can identify exactly where
the child's trace ends, even in a recursive execution. -/
theorem split (m : Menu P) {f v xs} (a : Evaluation P f v xs) {w ys}
    (b : Evaluation P f w ys) (s t : List (Event Q V T I))
    (same : xs ++ s = ys ++ t) : v = w ∧ xs = ys ∧ s = t := by
  induction a generalizing w ys s t with
  | enter h _ ih =>
    cases b with
    | enter h' child =>
      obtain ⟨eq,tail⟩ := List.cons.inj same
      cases eq
      cases m.unique_entry h h'
      obtain ⟨rfl,rfl,rfl⟩ := ih child _ _ tail
      exact ⟨rfl,rfl,rfl⟩
  | check _ _ ih =>
    cases b with
    | check _ child =>
      obtain ⟨rfl,rfl,rfl⟩ := ih child _ _ (List.cons.inj same).2
      exact ⟨rfl,rfl,rfl⟩
  | invoke _ _ left right =>
    cases b with
    | invoke first rest =>
      simp only [List.cons_append,List.append_assoc,List.cons.injEq,true_and] at same
      have e := same
      obtain ⟨rfl,rfl,tail⟩ := left first _ _ e
      obtain ⟨rfl,rfl,rfl⟩ := right rest _ _ (List.cons.inj tail).2
      exact ⟨rfl,rfl,rfl⟩
  | fresh on => simp [m.finiteScope] at on
  | yield =>
    cases b
    exact ⟨rfl,rfl,(List.cons.inj same).2⟩
  | returned =>
    cases b
    exact ⟨rfl,rfl,same⟩

private abbrev Events (_P : Program Q V T I) := List (Event Q V T I)

private def afterCall (q : Q) (k : V → Body Q V T)
    (ts : List (V × Events P)) (v : V) (t : Events P) :=
  ∃ x c d, (x,c) ∈ ts ∧ Evaluation P (.run (k x)) v d ∧ t = .push q :: c ++ .pop x :: d

private theorem sequence (m : Menu P) (q : Q) (k : V → Body Q V T)
    {exec : V → Search V} {ys : List V}
    (h : ∀ x us, exec x (.done us) → Lists (Evaluation P (.run (k x))) us)
    (ts : List (V × Events P)) (distinct : ts.Nodup)
    (sound : ∀ x c, (x,c) ∈ ts → Evaluation P (.call q) x c)
    (run : Search.series exec (Search.exactList []) (ts.map Prod.fst) (.done ys)) :
    Lists (afterCall (P := P) q k ts) ys := by
  induction ts generalizing ys with
  | nil =>
    obtain rfl : ys = [] := Report.done.inj run
    exact Lists.nil (by simp [afterCall])
  | cons p ts ih =>
    obtain ⟨x,c⟩ := p
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨u,v,l,r,rfl⟩ := run
    have left := (h x u l).mark (f := fun d => .push q :: c ++ .pop x :: d) (by
      intro a b e
      exact (List.cons.inj (List.append_cancel_left (List.cons.inj e).2)).2)
    apply left.join (ih distinct (fun _ _ mem => sound _ _ (.tail _ mem)) r)
    · rintro a _ ⟨d,_,rfl⟩ ⟨y,e,f,mem,_,eq⟩
      obtain ⟨rfl,rfl,_⟩ := m.split (sound x c (.head _)) (sound y e (.tail _ mem)) _ _
        (List.cons.inj eq).2
      exact fresh mem
    · intro a t
      constructor
      · rintro ⟨y,e,f,mem,ok,rfl⟩
        rcases List.mem_cons.mp mem with e | g
        · cases e
          exact Or.inl ⟨_,ok,rfl⟩
        · exact Or.inr ⟨_,_,_,g,ok,rfl⟩
      · rintro (⟨d,g,rfl⟩ | ⟨b,e,f,mem,ok,rfl⟩)
        · exact ⟨_,_,_,.head _,g,rfl⟩
        · exact ⟨_,_,_,.tail _ mem,ok,rfl⟩


variable [DecidablePred P.holds] {o : Order} {ρ : Replies Q V}

private theorem lower_lists (m : Menu P)
    (replies : ∀ q xs, ρ q (.done xs) → Lists (Evaluation P (.call q)) xs)
    (b : Body Q V T) {xs} (run : (lower P.holds b).read o ρ (.done xs)) :
    Lists (Evaluation P (.run b)) xs := by
  induction b generalizing xs with
  | refuse =>
    obtain rfl : xs = [] := Report.done.inj (run.resolve_left (by simp))
    exact Lists.nil fun _ _ h => by cases h
  | fresh =>
    obtain rfl : xs = [] := Report.done.inj (run.resolve_left (by simp))
    apply Lists.nil
    intro v t h
    cases h with
    | fresh on => simp [m.finiteScope] at on
  | yield v =>
    obtain rfl : xs = [v] := Report.done.inj (run.resolve_left (by simp))
    refine ⟨[(v,[.yield v])],by simp,rfl,?_⟩
    intro x t
    constructor
    · intro h
      cases List.mem_singleton.mp h
      exact .yield _
    · intro h
      cases h
      exact .head _
  | check g b ih =>
    rw [lower] at run
    split at run
    · rename_i ok
      apply ((ih run).mark (f := List.cons (.checked g))
        (by intro a b e; exact (List.cons.inj e).2)).change
      intro x t
      constructor
      · rintro ⟨d,h,rfl⟩
        exact .check ok h
      · intro h
        cases h with
        | check _ tail => exact ⟨_,tail,rfl⟩
    · rename_i bad
      obtain rfl : xs = [] := Report.done.inj (run.resolve_left (by simp))
      apply Lists.nil
      intro x t h
      cases h with
      | check ok _ => exact bad ok
  | invoke q k ih =>
    obtain ⟨ys,called,rest⟩ := Search.bind_done.mp run
    obtain ⟨ts,d,rfl,mem⟩ := replies q ys (called.resolve_left (by simp))
    apply (sequence (exec := fun x => (lower P.holds (k x)).read o ρ) m q k
      (fun x _ g => ih x g) ts d (fun _ _ => (mem _ _).mp) rest).change
    intro v t
    constructor
    · rintro ⟨x,c,e,h,g,rfl⟩
      exact .invoke ((mem x c).mp h) g
    · intro h
      cases h with
      | invoke invoked later => exact ⟨_,_,_,(mem _ _).mpr invoked,later,rfl⟩

private def entered (P : Program Q V T I) (rows : List (I × Body Q V T)) (v : V) (t : Events P) :=
  ∃ i b u, (i,b) ∈ rows ∧ Evaluation P (.run b) v u ∧ t = .enter i :: u

private theorem alternatives_lists (m : Menu P)
    (replies : ∀ q xs, ρ q (.done xs) → Lists (Evaluation P (.call q)) xs)
    (rows : List (I × Body Q V T)) (unique : (rows.map Prod.fst).Nodup)
    {xs} (run : (alternatives P.holds rows).read o ρ (.done xs)) :
    Lists (entered P rows) xs := by
  induction rows generalizing xs with
  | nil =>
    obtain rfl : xs = [] := Report.done.inj (run.resolve_left (by simp))
    exact Lists.nil (by simp [entered])
  | cons row rest ih =>
    obtain ⟨i,b⟩ := row
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp unique
    let L := Lists.Marked (List.cons (.enter i)) (Evaluation P (.run b))
    have tag : ∀ ys, (lower P.holds b).read o ρ (.done ys) → Lists L ys :=
      fun ys e => (m.lower_lists replies b e).mark (by intro x y g; exact (List.cons.inj g).2)
    have apart : ∀ x t, L x t → entered P rest x t → False := by
      rintro x _ ⟨_,_,rfl⟩ ⟨j,b',u,mem,_,e⟩
      cases (List.cons.inj e).1
      exact fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)
    have parts : ∀ x t, entered P ((i,b)::rest) x t ↔ L x t ∨ entered P rest x t := by
      intro x t
      constructor
      · rintro ⟨j,c,d,mem,h,rfl⟩
        rcases List.mem_cons.mp mem with e | g
        · cases e
          exact Or.inl ⟨_,h,rfl⟩
        · exact Or.inr ⟨_,_,_,g,h,rfl⟩
      · rintro (⟨d,h,rfl⟩ | ⟨j,c,d,mem,h,rfl⟩)
        · exact ⟨_,_,_,.head _,h,rfl⟩
        · exact ⟨_,_,_,.tail _ mem,h,rfl⟩
    rcases run with ⟨_,_,l,r,rfl⟩ | ⟨_,_,_,r,l,rfl⟩
    · exact (tag _ l).join (ih unique r) apart parts
    · exact (ih unique r).join (tag _ l) (fun x t b a => apart x t a b)
        fun x t => (parts x t).trans or_comm

theorem lists (m : Menu P) (q : Q) (xs : List V)
    (run : Reported (Definition.step m.clauses o) q (.done xs)) :
    Lists (Evaluation P (.call q)) xs := by
  let Good : Replies Q V := fun p r => ∀ ys, r = .done ys → Lists (Evaluation P (.call p)) ys
  have all : Reported (Definition.step m.clauses o) ≤ Good := by
    refine Reported.least (fun _ _ h => by cases h) ?_
    intro σ children p r step ys e
    subst r
    apply (alternatives_lists (o := o) (ρ := σ) m
      (fun x zs h => children x _ h zs rfl) (m.rows p) (m.unique p) step).change
    intro x t
    constructor
    · rintro ⟨i,b,u,mem,h,rfl⟩
      exact .enter ((m.mem ..).mp mem) h
    · intro h
      cases h with
      | enter found child => exact ⟨_,_,_,(m.mem ..).mpr found,child,rfl⟩
  exact all _ _ run _ rfl

/-- Count source derivations by their original rule addresses. Only
the listing of applicable rules is finite by assumption. Finiteness of
the successful histories is a conclusion about this specific call. -/
theorem count [DecidableEq V] (m : Menu P) {q : Q} {bag : Multiset V}
    (run : (compile m.clauses).Returns o q bag) (a : V) :
    Finite {t // Evaluation P (.call q) a t} ∧
      bag.count a = Nat.card {t // Evaluation P (.call q) a t} := by
  obtain ⟨xs,h,rfl⟩ := (compile_iff ..).mp run
  rw [Multiset.coe_count]
  exact (m.lists q xs h).fibre a

end Mettapedia.GSLT.Compilation.AnswerSearch.Calls.Menu
