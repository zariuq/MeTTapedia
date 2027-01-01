module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationRows

/-!
# Recursive PeTTa first-answer controls

A source definition and a separately written list of PeTTa equations
exercise the same queries. One producer yields a red packet and then
calls a divergent definition. The next two calls each use a first-answer
delimiter and a real binder. A different consumer enumerates two ordinary
answers, and a negative premise distinguishes absence from interruption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

namespace Controls

inductive Query where
  | loop | offered | winner | outer | colors | many | none | absent | waits | twice
  deriving DecidableEq

def red : Atom := .symbol "red"
def blue : Atom := .symbol "blue"

def source : Definition Query Atom
  | .loop => .use .loop .give
  | .offered => .alt (.give red) (.use .loop .give)
  | .winner => .one .offered .give
  | .outer => .one .winner .give
  | .colors => .alt (.give red) (.give blue)
  | .many => .use .colors .give
  | .none => .fail
  | .absent => .absent .none (.give red)
  | .waits => .absent .offered (.give red)
  | .twice => .alt (.give red) (.give red)

def head : Query → String
  | .loop => "Forever"
  | .offered => "Offer"
  | .winner => "Win"
  | .outer => "TwiceCut"
  | .colors => "Colors"
  | .many => "Enumerate"
  | .none => "NoPackets"
  | .absent => "Absent"
  | .waits => "MustWait"
  | .twice => "Duplicate"

def bare : Allowed := fun a => a = ⟨red, []⟩
def colored : Allowed := fun a => a = ⟨red, []⟩ ∨ a = ⟨blue, []⟩

def bound (name : String) (input : Allowed) : Allowed := fun a =>
  ∃ (i : Nat) (x : Atom), input ⟨x, []⟩ ∧ a = ⟨x, [(Unifying.freshName i name,x)]⟩

def layout : Layout Query where
  head := head
  env := fun _ => []
  result
    | .winner | .outer => bound "x" bare
    | .colors => colored
    | .many => bound "y" colored
    | _ => bare

def expression : Query → Atom
  | .loop => letTerm red (.expression [.symbol "Forever"]) red
  | .offered => pairTerm red (letTerm red (.expression [.symbol "Forever"]) red)
  | .winner => letTerm (.var "x") (firstTerm (.expression [.symbol "Offer"])) (.var "x")
  | .outer => letTerm red (firstTerm (.expression [.symbol "Win"])) red
  | .colors => pairTerm red blue
  | .many => letTerm (.var "y") (.expression [.symbol "Colors"]) (.var "y")
  | .none => .expression [.symbol "empty"]
  | .absent => letTerm (.expression []) (collectTerm (.expression [.symbol "NoPackets"])) red
  | .waits => letTerm (.expression []) (collectTerm (.expression [.symbol "Offer"])) red
  | .twice => pairTerm red red

def registry : Program := {equations := [], declarations := []}

def rows : List SpaceSemantics.Equation :=
  ([.loop, .offered, .winner, .outer, .colors, .many, .none, .absent, .waits, .twice] : List Query).map
    fun q => ⟨head q, [], expression q⟩

/-- An unrelated public fact and I/O buffers make restoration observable. -/
def world : World where
  state := {Effects.empty with core := [.symbol "retained"]}
  input := [.symbol "later"]
  output := [.symbol "earlier"]
  privateCode := rows

variable {post : Allowed} {c : Code Query Atom} {e : Atom}

private theorem bare_call (q : Query) :
    Body layout (.call q) [] (.expression [.symbol (head q)]) (layout.result q) :=
  .call (q := q) (fun _ h => h)

private theorem red_let (first : Body layout c [] e post)
    (onlyRed : ∀ a, post a → a.value = red) :
    Body layout (.letE c .quote) [] (letTerm red e red) post := by
  refine .bind first ?_ ?_ ?_
  · rintro ⟨x, env⟩ ok
    have same : x = red := onlyRed _ ok
    subst x
    have h : matchPacket red ⟨red, env⟩ = .ok env := rfl
    rw [h]
    nofun
  · rintro ⟨x, env⟩ ok clash
    have same : x = red := onlyRed _ ok
    subst x
    have h : matchPacket red ⟨red, env⟩ = .ok env := rfl
    rw [h] at clash
    cases clash
  · rintro ⟨x, env⟩ ok b hit
    have same : x = red := onlyRed _ ok
    subst x
    have h : matchPacket red ⟨red, env⟩ = .ok env := rfl
    rw [h] at hit
    cases hit
    exact .literal ok

private theorem symbol_let (name : String) (i : Nat) (first : Body layout c [] e post)
    (symbol : ∀ a, post a → ∃ x : String, a = ⟨.symbol x, []⟩) :
    Body layout (.letE c .quote) []
      (letTerm (.var (Unifying.freshName i name)) e (.var (Unifying.freshName i name)))
      (bound name post) := by
  let v := Unifying.freshName i name
  have binds (x : String) : matchPacket (.var v) ⟨.symbol x, []⟩ = .ok [(v,.symbol x)] := rfl
  refine .bind first ?_ ?_ ?_
  · intro a h
    obtain ⟨x, rfl⟩ := symbol _ h
    rw [binds]
    nofun
  · intro a h clash
    obtain ⟨x, rfl⟩ := symbol _ h
    rw [binds] at clash
    cases clash
  · intro a h b hit
    obtain ⟨x, rfl⟩ := symbol _ h
    rw [binds] at hit
    cases hit
    exact .bound (by simp [v, Unifying.resolve,
      Mettapedia.Languages.ProcessCalculi.MORK.applySubst, Subst.lookup]) ⟨i, _, h, rfl⟩

private theorem absent_body (first : Body layout c [] e post) :
    Body layout (.collapse c (fun b => if b.card = 0 then .quote red else .empty)) []
      (letTerm (.expression []) (collectTerm e) red) bare := by
  have no (x : Answer) (xs : List Answer) (use : Nat) :
      matchPacket (.expression []) (copied [] use (x :: xs)) = .clash := rfl
  have yes (use : Nat) : matchPacket (.expression []) (copied [] use []) = .ok [] := rfl
  refine .collect first ?_ ?_ ?_
  · rintro (_|⟨a, xs⟩) _ use
    · rw [yes]; nofun
    · rw [no]; nofun
  · rintro (_|⟨a, xs⟩) _ use clash
    · rw [yes] at clash
      cases clash
    · simp [values]
  · rintro (_|⟨a, xs⟩) _ use b hit
    · rw [yes] at hit
      cases hit
      exact .literal rfl
    · rw [no] at hit
      cases hit

theorem concrete_body (q : Query) (use : Nat) :
    Body layout (compile source q) [] (Unifying.rename use (expression q)) (layout.result q) := by
  have reds : ∀ a, bare a → a.value = red := by rintro _ rfl; rfl
  have redSymbol : ∀ a, bare a → ∃ x : String, a = ⟨.symbol x, []⟩ :=
    fun _ h => ⟨"red", h⟩
  have symbols : ∀ a, colored a → ∃ x : String, a = ⟨.symbol x, []⟩ := by
    rintro a (red | blue)
    · exact ⟨"red", red⟩
    · exact ⟨"blue", blue⟩
  have selected : ∀ a, bound "x" bare a → a.value = red := by
    rintro a ⟨_, x, h, rfl⟩
    exact reds ⟨x, []⟩ h
  cases q with
  | loop => exact red_let (bare_call .loop) reds
  | offered => exact .both (.literal rfl) (red_let (bare_call .loop) reds)
  | winner => exact symbol_let "x" use (.once (bare_call .offered)) redSymbol
  | outer => exact red_let (.once (bare_call .winner)) selected
  | colors => exact .both (.literal (.inl rfl)) (.literal (.inr rfl))
  | many => exact symbol_let "y" use (bare_call .colors) symbols
  | none => exact .empty
  | absent => exact absent_body (bare_call .none)
  | waits => exact absent_body (bare_call .offered)
  | twice => exact .both (.literal rfl) (.literal rfl)

theorem implemented : Implements layout registry world (compile source) where
  standard q := by cases q <;> constructor <;> decide +kernel
  dispatch q use := by
    refine ⟨[.evaluate [] (Unifying.rename use (expression q))], 1, ?_, .single (concrete_body q use)⟩
    cases q <;> rfl

abbrev Seen := Reported (source.step .written)

theorem loop_never (xs : List Atom) : ¬ Seen .loop (.done xs) := by
  have no (q : Query) (r : Report Atom) (h : Seen q r) :
      q = .loop → ∀ ys, r = .done ys → False := by
    induction h with
    | stop => rintro _ _ eq; cases eq
    | @step ρ q r _ body ih =>
      rintro rfl ys rfl
      have atCall : Search.bind (Search.start (ρ .loop))
          (fun x => Search.start (Search.exactList [x])) (.done ys) := body
      obtain ⟨zs, (impossible | earlier), _⟩ := Search.bind_done.mp atCall
      · cases impossible
      · exact ih _ _ earlier rfl _ rfl
  exact fun h => no _ _ h rfl xs rfl

theorem offered_prefix : Seen .offered (.more [red]) := by
  rw [Seen, Definition.unfold_at source .written .offered]
  exact Or.inl (Or.inr ⟨[red], [], .inr rfl, ⟨.more [], .inl rfl, rfl⟩, rfl⟩)

theorem offered_never (xs : List Atom) : ¬ Seen .offered (.done xs) := by
  rw [Seen, Definition.unfold_at source .written .offered]
  rintro (⟨ys, zs, _, tail, _⟩ | ⟨order, _⟩)
  · have use : Search.bind (Search.start (Seen .loop))
        (fun x => Search.start (Search.exactList [x])) (.done zs) := tail
    obtain ⟨_, (impossible | earlier), _⟩ := Search.bind_done.mp use
    · cases impossible
    · exact loop_never _ earlier
  · cases order

theorem first_observed : Seen .winner (.done [red]) := by
  rw [Seen, Definition.unfold_at source .written .winner]
  exact ⟨.done [red], ⟨.more [red], .inr offered_prefix, rfl⟩,
    ⟨[red], [], .inr rfl, rfl, rfl⟩⟩

theorem twice_cut : Seen .outer (.done [red]) := by
  rw [Seen, Definition.unfold_at source .written .outer]
  exact ⟨.done [red], ⟨.done [red], .inr first_observed, rfl⟩,
    ⟨[red], [], .inr rfl, rfl, rfl⟩⟩

theorem all_colors : Seen .many (.done [red, blue]) := by
  have both : Seen .colors (.done [red, blue]) := by
    rw [Seen, Definition.unfold_at source .written .colors]
    exact Or.inl ⟨[red], [blue], .inr rfl, .inr rfl, rfl⟩
  rw [Seen, Definition.unfold_at source .written .many]
  exact ⟨.done [red, blue], .inr both,
    ⟨[red], [blue], .inr rfl, ⟨[blue], [], .inr rfl, rfl, rfl⟩, rfl⟩⟩

theorem true_absence : Seen .absent (.done [red]) := by
  have no : Seen .none (.done []) := by
    rw [Seen, Definition.unfold_at source .written .none]
    exact Or.inr rfl
  rw [Seen, Definition.unfold_at source .written .absent]
  exact Or.inl ⟨.inr no, .inr rfl⟩

theorem waiting_negative (xs : List Atom) : ¬ Seen .waits (.done xs) := by
  rw [Seen, Definition.unfold_at source .written .waits]
  rintro (⟨(bad | no), _⟩ | ⟨_, _, (bad | positive), _⟩ | ⟨_, bad⟩)
  · cases bad
  · exact offered_never _ no
  · cases bad
  · exact offered_never _ positive
  · cases bad

theorem repeated : Seen .twice (.done [red, red]) := by
  rw [Seen, Definition.unfold_at source .written .twice]
  exact Or.inl ⟨[red], [red], .inr rfl, .inr rfl, rfl⟩

/-- Enter through the actual public PeTTa source-scoping operation. -/
def launched (q : Query) : State := enter world (callTerm layout q)

theorem observed (q : Query) : observations registry (launched q) = Seen q := by
  rw [launched, public_reports implemented (q := q) rfl (Preserved.refl world), compile_reports]

theorem completion {q : Query} {xs : List Atom} (done : Seen q (.done xs)) :
    ∃ n z, Streaming.run registry n (launched q) = .complete z ∧ values z.answers = xs ∧
      Valid world (layout.result q) z := by
  rw [← observed q] at done
  obtain ⟨n, z, finished, same⟩ := (observations_done ..).mp done
  have valid : Valid world (layout.result q) (advance registry n (launched q)) :=
    request_preserves implemented q ((Preserved.refl world).update 1) 0 n
  rw [((PeTTaFirst.observe_complete ..).mp finished).2] at valid
  exact ⟨n, z, finished, same, valid⟩

theorem does_not_finish {q : Query} (never : ∀ xs, ¬ Seen q (.done xs))
    (n : Nat) (z : State) : Streaming.run registry n (launched q) ≠ .complete z := by
  intro done
  apply never (values z.answers)
  rw [← observed q, observations_done]
  exact ⟨n, z, done, rfl⟩

theorem recursive_prefix :
    (∃ n, output (advance registry n (launched .offered)) = .more [red]) ∧
    ∀ n z, Streaming.run registry n (launched .offered) ≠ .complete z :=
  ⟨(congrFun (observed .offered) (.more [red])).mpr offered_prefix,
    does_not_finish offered_never⟩

/-- The inner `let` really binds the selected red term, with an activation
identity. A second first-answer delimiter keeps exactly that binding. -/
theorem nested_keeps_binding :
    ∃ n z i, Streaming.run registry n (launched .outer) = .complete z ∧
      z.answers = [⟨red, [(Unifying.freshName i "x", red)]⟩] ∧
      z.world.state = world.state ∧ z.world.input = world.input ∧ z.world.output = world.output := by
  obtain ⟨n, z, done, same, valid⟩ := completion twice_cut
  obtain ⟨a, packets, _⟩ := List.map_eq_singleton_iff.mp same
  have winner : bound "x" bare a := valid.answers a (by simp [packets])
  obtain ⟨i, x, bareValue, rfl⟩ := winner
  have val : x = red := congrArg Answer.value (show (⟨x, []⟩ : Answer) = ⟨red, []⟩ from bareValue)
  subst x
  refine ⟨n, z, i, done, packets, valid.world.store, ?_, ?_⟩
  · rw [show z.world = {world with uses := z.world.uses} from valid.world]
  · rw [show z.world = {world with uses := z.world.uses} from valid.world]

/-- The ordinary uncut consumer obtains two different branch-local
bindings. Both values are returned in the order of the alternatives. -/
theorem uncut_bindings :
    ∃ n z i j, Streaming.run registry n (launched .many) = .complete z ∧
      z.answers = [⟨red, [(Unifying.freshName i "y", red)]⟩,
        ⟨blue, [(Unifying.freshName j "y", blue)]⟩] := by
  obtain ⟨n, z, done, same, valid⟩ := completion all_colors
  obtain ⟨a, rest, packets, left, tail⟩ := List.map_eq_cons_iff.mp same
  obtain ⟨b, rfl, right⟩ := List.map_eq_singleton_iff.mp tail
  have first : bound "y" colored a := valid.answers a (by simp [packets])
  have second : bound "y" colored b := valid.answers b (by simp [packets])
  obtain ⟨i, x, _, rfl⟩ := first
  obtain ⟨j, y, _, rfl⟩ := second
  change x = red at left
  change y = blue at right
  subst x y
  exact ⟨n, z, i, j, done, packets⟩

theorem absence_needs_completion :
    (∃ n z, Streaming.run registry n (launched .absent) = .complete z ∧ values z.answers = [red]) ∧
    ∀ n z, Streaming.run registry n (launched .waits) ≠ .complete z := by
  obtain ⟨n, z, done, same, _⟩ := completion true_absence
  exact ⟨⟨n, z, done, same⟩, does_not_finish waiting_negative⟩

theorem duplicates_survive :
    ∃ n z, Streaming.run registry n (launched .twice) = .complete z ∧
      values z.answers = [red, red] := by
  obtain ⟨n, z, done, same, _⟩ := completion repeated
  exact ⟨n, z, done, same⟩

namespace Separate

/-- The same source can use separate equations in place of each inline
alternative. In particular, the last two rows are identical occurrences. -/
def plain (q : Query) : SpaceSemantics.Equation := ⟨head q, [], expression q⟩

def splitWorld : World :=
  {world with privateCode := [
    plain .loop,
    ⟨head .offered, [], red⟩, ⟨head .offered, [], expression .loop⟩,
    plain .winner, plain .outer,
    ⟨head .colors, [], red⟩, ⟨head .colors, [], blue⟩,
    plain .many, plain .none, plain .absent, plain .waits,
    ⟨head .twice, [], red⟩, ⟨head .twice, [], red⟩]}

theorem separate_rows : Implements layout registry splitWorld (compile source) where
  standard q := by cases q <;> constructor <;> decide +kernel
  dispatch q use := by
    by_cases offered : q = .offered
    · subst q
      have first : Branches layout bare (.quote red) [.evaluate [] red] := .one (.literal rfl)
      refine ⟨_, 2, ?_, .rows (.append first (.one (concrete_body .loop (use+1))))⟩
      rfl
    by_cases colors : q = .colors
    · subst q
      have first : Branches layout colored (.quote red) [.evaluate [] red] := .one (.literal (.inl rfl))
      have next : Branches layout colored (.quote blue) [.evaluate [] blue] := .one (.literal (.inr rfl))
      refine ⟨_, 2, ?_, .rows (.append first next)⟩
      rfl
    by_cases twice : q = .twice
    · subst q
      have row : Branches layout bare (.quote red) [.evaluate [] red] := .one (.literal rfl)
      refine ⟨_, 2, ?_, .rows (.append row row)⟩
      rfl
    refine ⟨[.evaluate [] (Unifying.rename use (expression q))], 1, ?_, .single (concrete_body q use)⟩
    cases q <;> first | contradiction | rfl

def launch (q : Query) : State := enter splitWorld (callTerm layout q)

/-- Splitting these alternatives into adjacent equations preserves all
the public observations, including the unfinished ones. -/
theorem same_reports (q : Query) :
    observations registry (launch q) = observations registry (launched q) := by
  rw [observed, launch, public_reports separate_rows (q := q) rfl (Preserved.refl splitWorld),
    compile_reports]

/-- The first equation answers. The next one never terminates. The two
outer first-answer consumers can still deliver a complete result. -/
theorem cut_before_later_equation :
    (∃ n, output (advance registry n (launch .offered)) = .more [red]) ∧
    (∀ n z, Streaming.run registry n (launch .offered) ≠ .complete z) ∧
    (∃ n z, Streaming.run registry n (launch .outer) = .complete z ∧ values z.answers = [red]) := by
  have seen (q : Query) : observations registry (launch q) = Seen q :=
    (same_reports q).trans (observed q)
  refine ⟨(congrFun (seen .offered) _).mpr offered_prefix, ?_, ?_⟩
  · intro n z done
    apply offered_never (values z.answers)
    rw [← seen, observations_done]
    exact ⟨n, z, done, rfl⟩
  · rw [← observations_done, seen]
    exact twice_cut

theorem equal_rows_count_twice :
    ∃ n z, Streaming.run registry n (launch .twice) = .complete z ∧
      values z.answers = [red, red] := by
  rw [← observations_done, same_reports, observed]
  exact repeated

theorem both_rows_feed_the_caller :
    ∃ n z, Streaming.run registry n (launch .many) = .complete z ∧
      values z.answers = [red, blue] := by
  rw [← observations_done, same_reports, observed]
  exact all_colors

end Separate

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
