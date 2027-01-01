module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PortUse

/-!
# Structural admission at the observation of a call

The questions can have different names, contexts and private helpers.
A certificate relates their *syntax*, recursively at the required ports.
It has no field asking the caller to prove equality of searches. Closure
is checked on the actual dispatched rows, after overlap and conversion
have been accounted for. The slice construction lives in Dispatch.

Answer payloads here are in a common vocabulary. A change of vocabulary
is handled separately by Transport. These are pure search laws. Reading
the same input twice requires an additional law in a changing store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp

open AnswerSearch AnswerSearch.PortUse AnswerSearch.Search

universe u v w z

variable {Q : Type u} {R : Type w} {V : Type v} {L : Type z}

/-- Calls are edges of the certificate. Swapping the two alternatives
is available only inside a demand for a completed bag. Passing a value
to a binder does not permute the binder's dependencies. -/
inductive Matches (edges : Q → R → Need → Prop) :
    Need → Code Q V → Code R V → Prop
  | empty {d} : Matches edges d .empty .empty
  | quote {d v} : Matches edges d (.quote v) (.quote v)
  | ask {d x y} : edges x y d → Matches edges d (.call x) (.call y)
  | alternatives {d a a' b b'} :
      Matches edges d a a' → Matches edges d b b' →
      Matches edges d (.superpose a b) (.superpose a' b')
  | swap {a a' b b'} :
      Matches edges .bag a a' → Matches edges .bag b b' →
      Matches edges .bag (.superpose a b) (.superpose b' a')
  | bind {d x y k k'} :
      Matches edges (producer d) x y → (∀ v, Matches edges d (k v) (k' v)) →
      Matches edges d (.letE x k) (.letE y k')
  | first {d x y} : Matches edges .first x y → Matches edges d (.once x) (.once y)
  | collect {d x y k k'} :
      Matches edges .bag x y → (∀ b, Matches edges d (k b) (k' b)) →
      Matches edges d (.collapse x k) (.collapse y k')
  | returnLeft {d x y} : Matches edges d x y → Matches edges d (.letE x .quote) y
  | returnRight {d x y} : Matches edges d x y → Matches edges d x (.letE y .quote)
  | stronger {d x y} : Matches edges .stream x y → Matches edges d x y

namespace Matches

variable {d : Need} {x : Code Q V} {y : Code R V} {edges : Q → R → Need → Prop}

theorem flip (h : Matches edges d x y) : Matches (fun b a => edges a b) d y x := by
  induction h with
  | empty => exact .empty
  | quote => exact .quote
  | ask e => exact .ask e
  | alternatives _ _ a b => exact .alternatives a b
  | swap _ _ a b => exact .swap b a
  | bind _ _ a b => exact .bind a b
  | first _ a => exact .first a
  | collect _ _ a b => exact .collect a b
  | returnLeft _ a => exact .returnRight a
  | returnRight _ a => exact .returnLeft a
  | stronger _ a => exact .stronger a

theorem renamed (f : Q → R) {allowed : Q → Need → Prop} (uses : Uses allowed d x)
    (calls : ∀ q n, allowed q n → edges q (f q) n) :
    Matches edges d x (x.subst fun q => .call (f q)) := by
  induction uses with
  | empty => exact .empty
  | quote => exact .quote
  | call e => exact .ask (calls _ _ e)
  | choice _ _ a b => exact .alternatives a b
  | bind _ _ a b => exact .bind a b
  | cut _ a => exact .first a
  | gather _ _ a b => exact .collect a b

private def send (x : V) := start (exactList [x])

private theorem feed_send (r : Report V) : feed send r r := by
  cases r with
  | more xs =>
    induction xs with
    | nil => rfl
    | cons x xs ih => exact Or.inr ⟨[x],xs,Or.inr rfl,ih,rfl⟩
  | done xs =>
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ⟨[x],xs,Or.inr rfl,ih,rfl⟩

private theorem feed_bound {r s : Report V} (h : feed send r s) : s.Below r := by
  cases r with
  | more xs =>
    induction xs generalizing s with
    | nil => obtain rfl : s = .more [] := h; exact .refl _
    | cons x xs ih =>
      cases s with
      | done ys => exact (series_no_end send (x::xs) ys h).elim
      | more ys =>
        rcases h with (z | e) | ⟨left,right,(z|a),rest,rfl⟩
        · cases z; exact List.nil_prefix
        · cases e
        · contradiction
        · obtain rfl : left = [x] := by cases a; rfl
          exact (ih rest).prepend [x]
  | done xs =>
    induction xs generalizing s with
    | nil => obtain rfl : s = .done [] := h; exact .refl _
    | cons x xs ih =>
      cases s with
      | more ys =>
        rcases h with (z | e) | ⟨left,right,(z|a),rest,rfl⟩
        · cases z; exact List.nil_prefix
        · cases e
        · contradiction
        · obtain rfl : left = [x] := by cases a; rfl
          exact (ih rest).prepend [x]
      | done ys =>
        obtain ⟨left,right,(z|a),rest,rfl⟩ := h
        · contradiction
        · obtain rfl : left = [x] := by cases a; rfl
          exact (ih rest).prepend [x]

theorem below_trans {a b c : Report V} (ab : a.Below b) (bc : b.Below c) :
    a.Below c := by
  cases a with
  | done xs => obtain rfl : b = .done xs := ab; exact bc
  | more xs =>
    cases b with
    | done ys => obtain rfl : c = .done ys := bc; exact ab
    | more ys => exact List.IsPrefix.trans ab bc

theorem preserve_trans {p q r : Search V} (a : Preserves p q d) (b : Preserves q r d) :
    Preserves p r d := by
  cases d with
  | bag | first => exact fun _ h => b _ (a _ h)
  | stream =>
    intro i h
    obtain ⟨j,g,ab⟩ := a _ h
    obtain ⟨k,s,bc⟩ := b _ g
    exact ⟨k,s,below_trans ab bc⟩

private theorem drop_return (p : Search V) : Refines (Search.bind p send) p := by
  rintro r ⟨s,h,g⟩
  exact ⟨s,h,feed_bound g⟩

private theorem add_return (p : Search V) : Refines p (Search.bind p send) :=
  fun r h => ⟨r,⟨r,h,feed_send r⟩,.refl _⟩

theorem open_port (h : Matches edges d x y)
    (o : Order) {ρ : Replies Q V} {σ : Replies R V}
    (calls : ∀ i j n, edges i j n → Preserves (ρ i) (σ j) n) :
    Preserves (x.eval o ρ) (y.eval o σ) d := by
  induction h with
  | empty | quote => exact .refl _ _
  | ask ok => exact (calls _ _ _ ok).start
  | @alternatives _ _ a' _ b' _ _ a b => exact a.choice o b (a'.stoppable ..) (b'.stoppable ..)
  | swap _ _ a b =>
    intro m h
    obtain ⟨s,t,hs,ht,rfl⟩ := (Bags.ends_choice ..).mp h
    exact (Bags.ends_choice ..).mpr ⟨t,s,b _ ht,a _ hs,add_comm ..⟩
  | @bind _ _ _ _ k' _ _ a b => exact a.bind b (fun v => (k' v).stoppable ..)
  | @first _ _ y _ a => exact of_stream (FirstUse.cut a (y.stoppable ..)) _
  | @collect _ _ y _ _ _ _ a b => exact gather a b (y.stoppable ..)
  | returnLeft _ a => exact preserve_trans (of_stream (drop_return _) _) a
  | returnRight _ a => exact preserve_trans a (of_stream (add_return _) _)
  | stronger _ a => exact of_stream a _

end Matches

/-- The selected region includes every reachable helper, including
callbacks into the surrounding language. Unrelated requests can be absent. -/
structure Slice (source : Equations Q V) (target : Equations R V) where
  ports : Q → R → Need → Prop
  close : ∀ i j n, ports i j n → Matches ports n (source i) (target j)

namespace Slice

variable {P : Equations Q V} {T : Equations R V} {i : Q} {j : R} {n : Need}

/-- The proof is by size of the *observed call tree*. A syntactic cycle
is permitted and does not by itself witness a successful or empty query. -/
theorem forward (s : Slice P T) (o : Order) (root : s.ports i j n) :
    Preserves (P.runs o i) (T.runs o j) n := by
  let valid : Replies Q V := fun x r => ∀ y d, s.ports x y d → Supplied r (T.runs o y) d
  have incl : P.runs o ≤ valid := by
    refine Reported.least ?_ ?_
    · intro _ _ n _
      exact (pointwise.mp (.refl _ n)) (.more []) (.stop _)
    · intro ρ below x r h y d port
      have call (a b k) (p : s.ports a b k) : Preserves (ρ a) (T.runs o b) k :=
        pointwise.mpr fun t ok => below a t ok b k p
      rw [T.unfold_at o y]
      exact pointwise.mp ((s.close x y d port).open_port o call) r h
  exact pointwise.mpr fun r h => incl i r h j n root

def flip (s : Slice P T) : Slice T P where
  ports j i := s.ports i j
  close _ _ _ p := (s.close _ _ _ p).flip

theorem backward (s : Slice P T) (o : Order) (root : s.ports i j n) :
    Preserves (T.runs o j) (P.runs o i) n :=
  s.flip.forward o root

theorem bags (s : Slice P T) (o : Order) (root : s.ports i j .bag) (b : Multiset V) :
    P.Returns o i b ↔ T.Returns o j b :=
  ⟨s.forward o root b,s.backward o root b⟩

theorem first (s : Slice P T) (o : Order) (root : s.ports i j .first) (xs : List V) :
    once (P.runs o i) (.done xs) ↔ once (T.runs o j) (.done xs) :=
  ⟨s.forward o root xs,s.backward o root xs⟩

/-- Plug both ends into arbitrary recursive clients, possibly using the
same port in several ways. The compilation schedule can differ as well. -/
theorem use_in {I : Type*} {client : L → Code (I ⊕ L) V}
    (s : Slice P T) (plan : Plan client) (a : I → Q) (b : I → R)
    (eligible : ∀ r d, plan.imports r d → s.ports (a r) (b r) d)
    (o : Order) (left : (Q ⊕ L) → (Q ⊕ L) → Bool)
    (right : (R ⊕ L) → (R ⊕ L) → Bool)
    {c : L} (entry : plan.nodes c .bag) (out : Multiset V) :
    ((P.link a client).inlineProgram left).Returns o (.inr c) out ↔
      ((T.link b client).inlineProgram right).Returns o (.inr c) out :=
  plan.replace P T a b o (fun _ _ h => s.forward o (eligible _ _ h))
    (fun _ _ h => s.backward o (eligible _ _ h)) left right entry out

/-- The evidence can be supplied *after* moded rule compilation. The
conclusion refers to the source derivation and the selected program. -/
theorem adequate {D : Definition Q V} (s : Slice (compile D) T)
    (o : Order) (root : s.ports i j .bag) (out : Multiset V) :
    T.Returns o j out ↔ D.Ends o i out :=
  (s.bags o root out).symm.trans (compile_iff D o i out)

end Slice

end Mettapedia.GSLT.Compilation.BottomUp
