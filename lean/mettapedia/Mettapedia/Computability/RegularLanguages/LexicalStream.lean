module

public import Mettapedia.Computability.RegularLanguages.LexicalParallel

/-!
# Streaming tokenization and contextual rewriting

After a stable choice, only the chosen token's text is consumed. In
particular, the lookahead that certified the choice is replayed for
the next token. At a chunk boundary the emitted tokens are exactly
the longest common prefix of all finished token streams extending
the chunk. The pending suffix may contain a permanent refusal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Streaming

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

variable {R : Recognizer α} {rules : List (LexerRule α)}
    {xs ys : List α} {m : LexerMatch} {p : ℕ}

def commit (R : Recognizer α) (live : R.Liveness) (xs : List α) : Option LexerMatch :=
  let c := R.feed (fun _ => ()) singleton R.start xs
  if live.test c.state then none else c.seen.choices.head?

variable (ok : R.Recognizes rules) (live : R.Liveness)

include ok in
theorem commit_iff :
    R.commit live xs = some m ↔ ∀ ys, lexOne rules (xs ++ ys) = some m := by
  have head : (R.report (fun _ => ()) singleton xs).choices.head? = lexOne rules xs :=
    ok.chosen (fun _ => ()) _
  rw [commit,snapshot_start,stable_choice,← test_grows ok live]
  simp only [head]
  cases live.test (R.run R.initial xs) <;> simp

include ok in
theorem commit_now (h : R.commit live xs = some m) :
    lexOne rules xs = some m := by
  simpa using (commit_iff ok live).mp h []

include ok in
theorem commit_append (h : R.commit live xs = some m) (ys : List α) :
    R.commit live (xs ++ ys) = some m := by
  apply (commit_iff ok live).mpr
  intro zs
  rw [List.append_assoc]
  exact (commit_iff ok live).mp h _

structure Stream (α : Type u) where
  tokens : List (LexerToken α)
  next : ℕ
  pending : List α

def Stream.emit (tokens : List (LexerToken α)) (s : Stream α) : Stream α :=
  {s with tokens := tokens ++ s.tokens}

def drain (R : Recognizer α) (ok : R.Recognizes rules) (live : R.Liveness)
    (p : ℕ) (xs : List α) : Stream α :=
  match _e : R.commit live xs with
  | none => ⟨[],p,xs⟩
  | some m =>
    Stream.emit [token xs m] (drain R ok live (p+m.length) (xs.drop m.length))
termination_by xs.length
decreasing_by exact lexOne_progress (commit_now ok live _e)

def resume (R : Recognizer α) (ok : R.Recognizes rules) (live : R.Liveness)
    (s : Stream α) (ys : List α) : Stream α :=
  Stream.emit s.tokens (R.drain ok live s.next (s.pending ++ ys))

/-- Once a complete token has been emitted, later chunks never revisit
it. Resumption must keep the entire uncommitted suffix. -/
theorem drain_append (p : ℕ) (xs ys : List α) :
    R.drain ok live p (xs ++ ys) = R.resume ok live (R.drain ok live p xs) ys := by
  fun_induction R.drain ok live p xs with
  | case1 => rfl
  | case2 p xs m found ih =>
    have bound := lexOne_bound (commit_now ok live found)
    rw [drain]
    split
    · rename_i absent
      simp [commit_append ok live found ys] at absent
    · rename_i n yes
      have eq := Option.some.inj (yes.symm.trans (commit_append ok live found ys))
      subst n
      rw [List.drop_append_of_le_length bound,ih]
      simp [resume,Stream.emit,token,List.take_append_of_le_length bound]

theorem drain_chunks (p : ℕ) (xs : List α) (chunks : List (List α)) :
    chunks.foldl (R.resume ok live) (R.drain ok live p xs) =
      R.drain ok live p (xs ++ chunks.flatten) := by
  induction chunks generalizing xs with
  | nil => simp
  | cons ys zs ih =>
    rw [List.foldl_cons,← drain_append,ih,List.flatten_cons,List.append_assoc]

def finish (rules : List (LexerRule α)) (s : Stream α) :=
  attach s.tokens (tokenizeFrom rules s.next s.pending)

theorem drain_spec (p : ℕ) (xs ys : List α) :
    tokenizeFrom rules p (xs ++ ys) =
      attach (R.drain ok live p xs).tokens
        (tokenizeFrom rules (R.drain ok live p xs).next
          ((R.drain ok live p xs).pending ++ ys)) := by
  fun_induction R.drain ok live p xs with
  | case1 => rfl
  | case2 p xs m found ih =>
    have bound := lexOne_bound (commit_now ok live found)
    rw [tokenizeFrom_next ((commit_iff ok live).mp found ys)]
    simp [List.drop_append_of_le_length bound,List.take_append_of_le_length bound,
      ih,attach,Stream.emit,token]

theorem finish_drain (p : ℕ) (xs : List α) :
    finish rules (R.drain ok live p xs) = tokenizeFrom rules p xs := by
  simpa [finish] using (drain_spec ok live p xs []).symm

theorem finish_chunks (p : ℕ) (chunks : List (List α)) :
    finish rules (chunks.foldl (R.resume ok live) (R.drain ok live p [])) =
      tokenizeFrom rules p chunks.flatten := by
  rw [drain_chunks,finish_drain,List.nil_append]

theorem drain_offset (p : ℕ) (xs : List α) :
    (R.drain ok live p xs).next = p + ((R.drain ok live p xs).tokens.flatMap LexerToken.text).length ∧
      (R.drain ok live p xs).tokens.flatMap LexerToken.text ++ (R.drain ok live p xs).pending = xs := by
  fun_induction R.drain ok live p xs with
  | case1 => exact ⟨rfl,rfl⟩
  | case2 p xs m found ih =>
    have bound := lexOne_bound (commit_now ok live found)
    simp only [Stream.emit,List.singleton_append,token,List.flatMap_cons,List.length_append,
      List.length_take_of_le bound,List.append_assoc,ih.2,List.take_append_drop,and_true]
    rw [ih.1,Nat.add_assoc]

theorem first_token {x : LexerToken α} {ts : List (LexerToken α)}
    (head : x :: ts <+: (tokenizeFrom rules p xs).tokens) :
    lexOne rules xs = some ⟨x.ruleIndex,x.text.length⟩ := by
  cases h : lexOne rules xs with
  | none =>
    by_cases empty : xs = []
    · simp [empty,tokenizeFrom_nil] at head
    · simp [tokenizeFrom_refused empty h] at head
  | some m =>
    rw [tokenizeFrom_next h] at head
    have eq := (List.cons_prefix_cons.mp head).1
    rw [eq]
    simp [List.length_take_of_le (lexOne_bound h)]

theorem longest (p : ℕ) (xs : List α) (us : List (LexerToken α)) :
    us <+: (R.drain ok live p xs).tokens ↔
      ∀ ys, us <+: (tokenizeFrom rules p (xs ++ ys)).tokens := by
  constructor
  · intro h ys
    rw [drain_spec ok live]
    exact h.trans ⟨_,rfl⟩
  · fun_induction R.drain ok live p xs generalizing us with
    | case1 p xs absent =>
      intro all
      cases us with
      | nil => exact List.prefix_rfl
      | cons x ts =>
        have yes := (commit_iff ok live).mpr fun ys => first_token (all ys)
        simp [absent] at yes
    | case2 p xs m found ih =>
      intro all
      cases us with
      | nil => exact List.nil_prefix
      | cons x ts =>
        have bound := lexOne_bound (commit_now ok live found)
        have both (ys : List α) : x = token xs m ∧
            ts <+: (tokenizeFrom rules (p+m.length) (xs.drop m.length ++ ys)).tokens := by
          have h := all ys
          rw [tokenizeFrom_next ((commit_iff ok live).mp found ys)] at h
          rw [List.take_append_of_le_length bound,List.drop_append_of_le_length bound] at h
          exact List.cons_prefix_cons.mp h
        exact List.cons_prefix_cons.mpr ⟨(both []).1,ih _ fun ys => (both ys).2⟩

end Recognizer

end Streaming

/-!
## Rewriting with the preceding physical kind

The input to this phase consists of physical tokens. A skip performed
before this phase does not install a predecessor. A physical token
deleted or reclassified by the contextual rewrite *does* install its
original kind. The previous emitted kind is never consulted.

A nonempty block can be summarized by its first physical token, its
last physical kind and the output after its first token. Only one
rewrite at each nonempty seam depends on the neighboring block.
-/

section Predecessors

universe u v
variable {α : Type u} {κ : Type v}

universe w z
variable {ι : Type w} {β : Type z}

structure Context (ι : Type w) (κ : Type v) (β : Type z) where
  physical : ι → κ
  rewrite : Option κ → ι → List β

namespace Context
variable (C : Context ι κ β)

def render (previous : Option κ) : List ι → List β
  | [] => []
  | x :: xs => C.rewrite previous x ++ render (some (C.physical x)) xs

def after (previous : Option κ) (xs : List ι) :=
  (xs.getLast?.map C.physical).or previous

theorem after_cons (p : Option κ) (x : ι) (xs : List ι) :
    C.after p (x :: xs) = C.after (some (C.physical x)) xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    unfold after
    rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (by simp)]
    rfl

theorem after_append (p : Option κ) (xs ys : List ι) :
    C.after p (xs ++ ys) = C.after (C.after p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,after_cons,C.after_cons p x,ih]

theorem render_append (p : Option κ) (xs ys : List ι) :
    C.render p (xs ++ ys) = C.render p xs ++ C.render (C.after p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,render,render,after_cons,ih,List.append_assoc]

/-- Independently initialized right-hand rewriting is correct exactly
when its first physical token receives the same output. -/
theorem seam_iff (p q : Option κ) (xs : List ι) (y : ι) (ys : List ι) :
    C.render p (xs ++ y :: ys) = C.render p xs ++ C.render q (y :: ys) ↔
      C.rewrite (C.after p xs) y = C.rewrite q y := by
  rw [render_append,render,render,List.append_cancel_left_eq,List.append_cancel_right_eq]

/-- A direct relational specification. Rewrites may insert or erase
any number of output tokens. -/
inductive Classified : Option κ → List ι → List β → Prop
  | empty (p : Option κ) : Classified p [] []
  | next {p : Option κ} {x : ι} {xs : List ι} {out : List β}
      (tail : Classified (some (C.physical x)) xs out) :
    Classified p (x :: xs) (C.rewrite p x ++ out)

theorem classified_iff {p : Option κ} {xs : List ι} {out : List β} :
    C.Classified p xs out ↔ C.render p xs = out := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | next _ ih => rw [render,ih]
  · intro eq
    subst out
    revert p
    induction xs with
    | nil => intro p; exact .empty p
    | cons x xs ih => intro p; exact .next ih

structure Chunk (ι : Type w) (κ : Type v) (β : Type z) where
  first : ι
  last : κ
  body : List β

abbrev Summary (ι : Type w) (κ : Type v) (β : Type z) := Option (Chunk ι κ β)

def summarize : List ι → Summary ι κ β
  | [] => none
  | x :: xs => some ⟨x,C.physical ((x :: xs).getLast (by simp)),
                     C.render (some (C.physical x)) xs⟩

def join : Summary ι κ β → Summary ι κ β → Summary ι κ β
  | none, b => b
  | a, none => a
  | some a, some b => some ⟨a.first,b.last,a.body ++ C.rewrite (some a.last) b.first ++ b.body⟩

def read (p : Option κ) : Summary ι κ β → List β
  | none => []
  | some a => C.rewrite p a.first ++ a.body

theorem read_summarize (p : Option κ) (xs : List ι) :
    C.read p (C.summarize xs) = C.render p xs := by
  cases xs <;> rfl

theorem join_assoc (a b c : Summary ι κ β) :
    C.join (C.join a b) c = C.join a (C.join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join]

theorem summarize_append (xs ys : List ι) :
    C.summarize (xs ++ ys) = C.join (C.summarize xs) (C.summarize ys) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases ys with
    | nil => rw [List.append_nil]; rfl
    | cons y ys =>
      have last : C.after (some (C.physical x)) xs =
          some (C.physical ((x :: xs).getLast (by simp))) := by
        rw [← C.after_cons none]
        unfold after
        rw [List.getLast?_eq_some_getLast (by simp)]
        rfl
      simp [summarize,join,render_append,last,render]

theorem parallel (p : Option κ) (xs ys : List ι) :
    C.Classified p (xs ++ ys) (C.read p (C.join (C.summarize xs) (C.summarize ys))) := by
  rw [classified_iff,← summarize_append,read_summarize]

variable (physical : LexerToken α → Option ι)

def tokens (p : Option κ) (ts : List (LexerToken α)) : List β :=
  C.render p (ts.filterMap physical)

theorem tokens_append (p : Option κ) (xs ys : List (LexerToken α)) :
    C.tokens physical p (xs ++ ys) =
      C.tokens physical p xs ++ C.tokens physical (C.after p (xs.filterMap physical)) ys := by
  rw [tokens,tokens,tokens,List.filterMap_append,render_append]

/-- A single inter-block repair suffices even for a right-hand path
ending in refusal. Filtering happens before summaries are formed. -/
theorem parallel_tokens {rules : List (LexerRule α)} {p : ℕ} {xs ys : List α}
    (cut : Compatible rules (fun _ => ()) ys p xs (tokenizeFrom rules p xs)) (prev : Option κ) :
    C.tokens physical prev (tokenizeFrom rules p (xs ++ ys)).tokens =
      C.read prev (C.join
        (C.summarize ((tokenizeFrom rules p xs).tokens.filterMap physical))
        (C.summarize ((tokenizeFrom rules (p+xs.length) ys).tokens.filterMap physical))) := by
  rw [((tokenize_cut_iff _ _ _ _).mpr cut).2,← summarize_append,read_summarize]
  simp [tokens,attach]

theorem stream_tokens {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) (live : R.Liveness) (p : ℕ) (xs ys : List α) (prev : Option κ) :
    let s := R.drain ok live p xs
    C.tokens physical prev (tokenizeFrom rules p (xs ++ ys)).tokens =
      C.tokens physical prev s.tokens ++
        C.tokens physical (C.after prev (s.tokens.filterMap physical))
          (tokenizeFrom rules s.next (s.pending ++ ys)).tokens := by
  rw [Recognizer.drain_spec ok live]
  exact C.tokens_append _ _ _ _

end Context

end Predecessors

/-!
## Ordered contextual reclassification

A rule can inspect the preceding physical kind and the current kind.
The first applicable rule wins once. Reclassification retains the
payload, including any source positions, byte ranges or annotations
carried there. Reclassification cannot affect the next physical test.
-/

section Reclassification

universe u v
variable {α : Type u} {κ : Type v}

structure Edit (κ : Type v) where
  appliesTo : Option κ → κ → Bool
  target : κ

namespace Edit

variable (edits : List (Edit κ))

def change (p : Option κ) (k : κ) :=
  ((edits.find? (fun e => e.appliesTo p k)).map Edit.target).getD k

theorem change_iff (p : Option κ) (k t : κ) :
    change edits p k = t ↔
      (k = t ∧ ∀ e ∈ edits, ¬ e.appliesTo p k) ∨
      ∃ before e later, edits = before ++ e :: later ∧
        (∀ d ∈ before, ¬ d.appliesTo p k) ∧ e.appliesTo p k ∧ e.target = t := by
  let applies := fun e : Edit κ => e.appliesTo p k
  unfold change
  constructor
  · intro eq
    cases h : edits.find? applies with
    | none =>
      exact .inl ⟨by simpa [show edits.find? (fun e => e.appliesTo p k) = none from h] using eq,
        List.find?_eq_none.mp h⟩
    | some e =>
      obtain ⟨yes,before,later,order,no⟩ := List.find?_eq_some_iff_append.mp h
      rw [show edits.find? (fun e => e.appliesTo p k) = some e from h] at eq
      exact .inr ⟨before,e,later,order,fun d hd => by simpa [applies] using no d hd,yes,eq⟩
  · rintro (⟨eq,no⟩ | ⟨before,e,later,order,no,yes,eq⟩)
    · rw [List.find?_eq_none.mpr no]
      exact eq
    · have h : edits.find? (fun e => e.appliesTo p k) = some e :=
        List.find?_eq_some_iff_append.mpr
          ⟨yes,before,later,order,fun d hd => by simpa using no d hd⟩
      rw [h]
      exact eq

def context (α : Type u) : Context (κ × α) κ (κ × α) :=
  ⟨Prod.fst, fun p x => [(change edits p x.1,x.2)]⟩

theorem payloads (p : Option κ) (xs : List (κ × α)) :
    ((context edits α).render p xs).map Prod.snd = xs.map Prod.snd := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [Context.render]
    exact congrArg (x.2 :: ·) (ih _)

theorem at_position (p : Option κ) (xs ys : List (κ × α)) (x : κ × α) :
    ((context edits α).render p (xs ++ x :: ys))[xs.length]? =
      some (change edits ((xs.getLast?.map Prod.fst).or p) x.1,x.2) := by
  have bound : ((context edits α).render p xs).length = xs.length := by
    simpa using congrArg List.length (payloads edits p xs)
  rw [Context.render_append,List.getElem?_append_right (le_of_eq bound),bound,Nat.sub_self]
  rfl

theorem no_cascade (p : Option κ) (x y : κ × α) (xs : List (κ × α)) :
    (context edits α).render p (x :: y :: xs) =
      (change edits p x.1,x.2) :: (change edits (some x.1) y.1,y.2) ::
        (context edits α).render (some y.1) xs := rfl

end Edit

end Reclassification

end Mettapedia.Computability.RegularLanguages.Lexical
