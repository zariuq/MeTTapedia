module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Witnesses

/-!
# Resolving the observations of one derivation family

There need not be a single first answer for a judgment. Even two calls
in one run, made on behalf of two equal input occurrences, can choose
different winners. An occurrence hence consists of a value *and* its
proof tree. Its continuation can make its own choices.

A resolution gives all proofs after fixing just the observations. It
does not order the proofs, enumerate them, or appeal to the result of
the enclosing call. Both arms of an ordinary alternative are mandatory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

abbrev Family (V : Type v) := V → Tree V → Prop

namespace Family

def empty : Family V := fun _ _ => False

def leaf (x : V) : Family V := fun y t => y = x ∧ t = .leaf

def both (A B : Family V) : Family V := fun x t =>
  Lists.Marked Tree.left A x t ∨ Lists.Marked Tree.right B x t

def via (A : Family V) (B : V → Tree V → Family V) : Family V := fun x t =>
  ∃ a c d, A a c ∧ B a c x d ∧ t = .via a c d

theorem none : Lists (empty : Family V) [] := Lists.nil fun _ _ => id

theorem one (x : V) : Lists (leaf x) [x] := by
  refine ⟨[(x,Tree.leaf)],by simp,rfl,?_⟩
  simp [leaf]

theorem joined {A B : Family V} {xs ys} (a : Lists A xs) (b : Lists B ys) :
    Lists (both A B) (xs ++ ys) ∧ Lists (both A B) (ys ++ xs) := by
  have left := a.mark (f := Tree.left) (by intro x y h; cases h; rfl)
  have right := b.mark (f := Tree.right) (by intro x y h; cases h; rfl)
  have apart : ∀ x t, Lists.Marked Tree.left A x t → Lists.Marked Tree.right B x t → False := by
    rintro x _ ⟨_,_,rfl⟩ ⟨_,_,e⟩
    cases e
  exact ⟨left.join right apart (fun _ _ => Iff.rfl),
    right.join left (fun x t r l => apart x t l r) (fun _ _ => or_comm)⟩

def occurs (ts : List (V × Tree V)) : Family V := fun x t => (x,t) ∈ ts

theorem cons {x : V} {c : Tree V} {ts : List (V × Tree V)} {B : V → Tree V → Family V}
    {xs ys : List V} (fresh : (x,c) ∉ ts) (first : Lists (B x c) xs)
    (tail : Lists (via (occurs ts) B) ys) :
    Lists (via (occurs ((x,c) :: ts)) B) (xs ++ ys) := by
  apply (first.mark (f := Tree.via x c) (by intro a b e; cases e; rfl)).join tail
  · rintro a _ ⟨_,_,rfl⟩ ⟨_,_,_,mem,_,e⟩
    cases e
    exact fresh mem
  · intro a t
    constructor
    · rintro ⟨y,d,z,mem,g,rfl⟩
      rcases List.mem_cons.mp mem with e | m
      · cases e
        exact Or.inl ⟨_,g,rfl⟩
      · exact Or.inr ⟨_,_,_,m,g,rfl⟩
    · rintro (⟨d,h,rfl⟩ | ⟨_,_,_,m,g,rfl⟩)
      · exact ⟨_,_,_,.head _,h,rfl⟩
      · exact ⟨_,_,_,.tail _ m,g,rfl⟩

theorem restrict {A : Family V} {B C : V → Tree V → Family V}
    (e : ∀ x t, A x t → B x t = C x t) : via A B = via A C := by
  funext x t
  apply propext
  constructor
  · rintro ⟨y,d,z,m,g,rfl⟩
    exact ⟨y,d,z,m,e _ _ m ▸ g,rfl⟩
  · rintro ⟨y,d,z,m,g,rfl⟩
    exact ⟨y,d,z,m,(e _ _ m).symm ▸ g,rfl⟩

/-- Compose a proof family for each occurrence. Nothing is required
of a continuation at a value the child does not produce. -/
theorem follow {A : Family V} {B : V → Tree V → Family V}
    {xs : List V} (givenRows : Lists A xs) (exec : V → Search V)
    (each : ∀ x c, A x c → ∃ ys, exec x (.done ys) ∧ Lists (B x c) ys) :
    ∃ ys, Search.series exec (Search.exactList []) xs (.done ys) ∧ Lists (via A B) ys := by
  obtain ⟨ts,d,rfl,m⟩ := givenRows
  obtain rfl : A = occurs ts := funext fun _ => funext fun _ => propext (m ..).symm
  clear m
  induction ts with
  | nil => exact ⟨[],rfl,Lists.nil (by simp [via,occurs])⟩
  | cons p ts ih =>
    obtain ⟨x,c⟩ := p
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp d
    obtain ⟨u,h,f⟩ := each x c (.head _)
    obtain ⟨v,g,s⟩ := ih d (fun _ _ m => each _ _ (.tail _ m))
    exact ⟨_,⟨u,v,h,g,rfl⟩,cons fresh f s⟩

/-- In the reverse direction, split the actual run into one family
per input occurrence. Distinct addresses make the choice unambiguous. -/
theorem separate {A : Family V} {xs ys : List V} (givenRows : Lists A xs)
    (exec : V → Search V) (R : V → Family V → Prop)
    (each : ∀ x vs, exec x (.done vs) → ∃ F, R x F ∧ Lists F vs)
    (h : Search.series exec (Search.exactList []) xs (.done ys)) :
    ∃ B, (∀ x c, A x c → R x (B x c)) ∧ Lists (via A B) ys := by
  classical
  obtain ⟨ts,d,rfl,m⟩ := givenRows
  obtain rfl : A = occurs ts := funext fun _ => funext fun _ => propext (m ..).symm
  clear m
  induction ts generalizing ys with
  | nil =>
    obtain rfl : ys = [] := Report.done.inj h
    exact ⟨fun _ _ => empty,by simp [occurs],Lists.nil (by simp [via,occurs])⟩
  | cons p ts ih =>
    obtain ⟨x,c⟩ := p
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp d
    obtain ⟨u,v,h1,h2,rfl⟩ := h
    obtain ⟨F,ok,first⟩ := each _ _ h1
    obtain ⟨B,hB,tail⟩ := ih d h2
    let C := fun a t => if (a,t) = (x,c) then F else B a t
    have root : C x c = F := by simp [C]
    have rest : ∀ a t, occurs ts a t → B a t = C a t := by
      intro a t mem
      have ne : (a,t) ≠ (x,c) := fun eq => fresh (eq ▸ mem)
      exact (ite_eq_right ne).symm
    refine ⟨C,?_,cons fresh (B := C) (root.symm ▸ first) ((restrict rest) ▸ tail)⟩
    intro a t mem
    rcases List.mem_cons.mp mem with e | m
    · cases e
      rw [root]
      exact ok
    · rw [← rest _ _ m]
      exact hB _ _ m

end Family

/-- An observation is a side condition on a proof, never a choice of
which ordinary rule occurrences to retain. The first-success observation
may be available even without a completion of the original producer. -/
inductive Resolution (D : Definition Q V) (o : Order) : Clause Q V → Family V → Prop where
  | fail : Resolution D o .fail .empty
  | give (x) : Resolution D o (.give x) (.leaf x)
  | alt {a b A B} : Resolution D o a A → Resolution D o b B →
      Resolution D o (.alt a b) (.both A B)
  | use {q k A B} : Resolution D o (D q) A →
      (∀ x c, A x c → Resolution D o (k x) (B x c)) →
      Resolution D o (.use q k) (.via A B)
  | absent {q k A} : D.Ends o q 0 → Resolution D o k A → Resolution D o (.absent q k) A
  | present {q k b} : D.Ends o q b → b ≠ 0 → Resolution D o (.absent q k) .empty
  | noWinner {q k} : D.Ends o q 0 → Resolution D o (.one q k) .empty
  | winner {q k x A} : Search.once (Reported (D.step o) q) (.done [x]) →
      Resolution D o (k x) A → Resolution D o (.one q k) A
  | collect {q k b A} : D.Ends o q b → Resolution D o (k b) A →
      Resolution D o (.collect q k) A

end Mettapedia.GSLT.Compilation.AnswerSearch
