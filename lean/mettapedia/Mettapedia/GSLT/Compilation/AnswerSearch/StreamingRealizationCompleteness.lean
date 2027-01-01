module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationSoundness

/-!
# Realization of finite answer-search evidence

The induction on syntax is open in the interpretation of calls. To close
it for mutual recursion we use the least fixed point and invert the actual
dispatch of the called equation. The only induction hypotheses at a call
are the strictly earlier justifications of its answers.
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

universe u
variable {Q : Type u} {L : Layout Q} {p : Program} {base w : World} {P : Equations Q Atom}
  {q : Q} {K : List Frame} {key : Nat} {env : Subst} {post offered : Allowed} {n i : Nat}
  {s t : State} {a : Answer} {k : Context} {r : Report Atom} {ρ : Replies Q Atom}
  {c : Code Q Atom} {e : Atom} {S T : SearchAtoms}

/-- All results of the search can be consumed by any structurally saved
caller that serves each offered packet in its reached world. -/
def Delivers (p : Program) (base : World) (offered : Allowed) (env : Subst) (e : Atom)
    (source : SearchAtoms) : Prop :=
  ∀ {K k post}, Provides p base post offered K k → ∀ {w}, Preserved base w →
    ∀ key r, Search.bind source k r → Reaches p base post (evaluate w key env e K) r

theorem Delivers.root (h : Delivers p base offered env e S) (good : Preserved base w)
    (key : Nat) (seen : S r) : Reaches p base offered (evaluate w key env e []) r :=
  h (Provides.root p base offered) good key r (by rwa [Laws.bind_id])

/-- The induction invariant is per justified report, under every caller. -/
def Realized (L : Layout Q) (p : Program) (base : World) : Replies Q Atom :=
  fun q seen => ∀ {K k post}, Provides p base post (L.result q) K k →
    ∀ {w}, Preserved base w → ∀ key r, Search.feed k seen r →
      Reaches p base post (evaluate w key (L.env q) (callTerm L q) K) r

theorem empty_run (p : Program) (good : Preserved base w) (key : Nat)
    (ctrl : Unifying.Control) (K : List Frame)
    (done : advance p 1 (beginWith w key ctrl K) = ⟨w, [], [], key⟩) :
    Reaches p base post (beginWith w key ctrl K) (.done []) :=
  ⟨1, by rw [done]; exact .no_answers good rfl, by rw [done]; rfl⟩

private theorem covers_value (ok : offered a)
    (move : ∀ w key K, step p (evaluate w key env e K) = some (giveBack w key a K)) :
    Delivers p base offered env e ((Code.quote a.value : Code Q Atom).eval .written ρ) := by
  intro K k post ctx w good key r seen
  rcases seen with ⟨_, (rfl | shown), result⟩
  · have eq : r = .more [] := result
    rw [eq]
    exact .start p good ..
  · cases shown
    rw [Laws.feed_ret] at result
    exact (ctx.deliver _ ok _ good key r result).before (move ..)

private theorem covers_pair {a b : Code Q Atom} {f : Atom}
    (l : Delivers p base offered env e (a.eval .written ρ))
    (h : Delivers p base offered env f (b.eval .written ρ)) :
    Delivers p base offered env (pairTerm e f) ((Code.superpose a b).eval .written ρ) := by
  intro K k post ctx w good key r seen
  change under ρ (.superpose a b) k r at seen
  rw [under_pair ctx.live] at seen
  obtain ⟨s, t, left, right, rfl⟩ := (Laws.append_iff (under_live ..) _).mp seen
  apply Reaches.before _ (pair_step ..)
  apply Reaches.before _ (pair_enqueue ..)
  exact reaches_append (began ctx.plain ..) (fun u => began ctx.plain ..)
    (l ctx good key s left) (fun u ok => h ctx ok u.nextBoundary t right)

private theorem covers_binding {pat body : Atom}
    (good : Preserved base w) (decided : matchPacket pat a ≠ .exhausted)
    (miss : matchPacket pat a = .clash → c = .empty)
    (next : ∀ bound, matchPacket pat a = .ok bound →
      Reaches p base post (evaluate w key bound body K) r)
    (out : under ρ c k r) :
    Reaches p base post (giveBack w key a (binder pat body :: K)) r := by
  cases matched : matchPacket pat a with
  | exhausted => exact (decided matched).elim
  | clash =>
    rw [miss matched] at out
    apply Reaches.before _ (match_miss matched)
    rcases out with ⟨_, (rfl | empty), evidence⟩
    · have eq : r = .more [] := evidence
      rw [eq]
      exact .start p good ..
    · cases empty
      have eq : r = .done [] := evidence
      rw [eq]
      exact empty_run p good _ _ _ (miss_finish ..)
  | ok bound =>
    exact ((next bound matched).before (selected_step ..)).before (match_ok matched)

private theorem covers_once (impl : Implements L p base P)
    (body : Body L c env e offered)
    (earlier : Delivers p base offered env e (c.eval .written ρ)) :
    Delivers p base offered env (firstTerm e) ((Code.once c).eval .written ρ) := by
  intro K k post ctx w good key r seen
  rcases seen with ⟨_, ⟨raw, given, rfl⟩, out⟩
  obtain ⟨n, yes, shown⟩ := earlier.root good (key+1) given
  change output (advance p n (producer w env e key)) = raw at shown
  have on_hit (x : Atom) (hit : raw.visible.head? = some x) (response : k x r) :
      Reaches p base post (evaluate w key env (firstTerm e) K) r := by
    rw [← shown, output_visible, values, List.head?_map] at hit
    obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨i, j, packet, handoff⟩ := first_handoff ctx.plain found
    have valid : Valid base offered (advance p i (producer w env e key)) :=
      (sound impl i body (Responds.root ..) good (key+1)).1
    have allowed : offered a := valid.answers a (by simp [packet])
    apply Reaches.earlier (i := j)
    rw [handoff]
    exact ctx.deliver a allowed _ valid.world _ _ response
  cases raw with
  | more xs =>
    cases xs with
    | nil =>
      have eq : r = .more [] := out
      rw [eq]
      exact .start p good ..
    | cons x xs =>
      exact on_hit x rfl ((congrFun (Laws.feed_ret k x) r).mp out)
  | done xs =>
    cases xs with
    | nil =>
      have eq : r = .done [] := out
      rw [eq]
      obtain ⟨done, none⟩ := output_done_iff.mp shown
      have empty := (PeTTaFirst.done_iff _ []).mpr ⟨done, by simpa [values] using none⟩
      obtain ⟨j, endState, world⟩ := empty_handoff K empty
      exact ⟨j, .no_answers (by rw [world]; exact yes.world)
        ((PeTTaFirst.done_iff ..).mp endState).2, output_done endState⟩
    | cons x xs =>
      exact on_hit x rfl ((congrFun (Laws.feed_ret k x) r).mp out)

private theorem covers_collect {pat f : Atom} {b : Multiset Atom → Code Q Atom}
    (earlier : Delivers p base offered env e (c.eval .written ρ))
    (decided : ∀ xs : List Answer, (∀ a ∈ xs, offered a) → ∀ use, matchPacket pat (copied env use xs) ≠ .exhausted)
    (miss : ∀ xs : List Answer, (∀ a ∈ xs, offered a) → ∀ use, matchPacket pat (copied env use xs) = .clash →
      b (values xs) = .empty)
    (next : ∀ xs : List Answer, (∀ a ∈ xs, offered a) → ∀ use bound,
      matchPacket pat (copied env use xs) = .ok bound →
      Delivers p base post bound f ((b (values xs)).eval .written ρ)) :
    Delivers p base post env (letTerm pat (collectTerm e) f) ((Code.collapse c b).eval .written ρ) := by
  intro K k out ctx w good key r seen
  change under ρ (.collapse c b) k r at seen
  rw [under_collect] at seen
  rcases seen with ⟨xs, first, result⟩ | ⟨_, rfl⟩
  · obtain ⟨n, valid, shown⟩ := earlier.root good (key+1) first
    let s := advance p n (producer w env e key)
    change Valid base offered s at valid
    change output s = .done xs at shown
    obtain ⟨done, rfl⟩ := output_done_iff.mp shown
    have pushed : Caller (binder pat f :: K) := ctx.plain.push _
    obtain ⟨i, _, handoff⟩ := collect_handoff (p := p) (w := w) (key := key)
      (env := env) (e := e) (n := n) pushed done
    apply Reaches.before _ (let_step ..)
    apply Reaches.earlier (i := i+2)
    rw [handoff]
    refine covers_binding (valid.world.update _) (decided _ valid.answers s.world.uses)
      (miss _ valid.answers s.world.uses) ?_ result
    intro bound matched
    exact next _ valid.answers _ _ matched ctx (valid.world.update _) _ _ result
  · exact .start p good ..


/-- The open theorem is by structural induction only. A call uses its
previously realized evidence, with the caller active at that very site. -/
theorem open_delivers (impl : Implements L p base P) (calls : ρ ≤ Realized L p base)
    (body : Body L c env e offered) :
    Delivers p base offered env e (c.eval .written ρ) := by
  induction body with
  | empty =>
    intro K k post ctx w good key r seen
    rcases seen with ⟨_, (rfl | endOfInput), out⟩
    · have eq : r = .more [] := out
      rw [eq]
      exact .start p good ..
    · cases endOfInput
      have eq : r = .done [] := out
      rw [eq]
      apply Reaches.before _ (empty_step ..)
      exact empty_run p good _ _ _ (empty_finish ..)
  | quote val ok => exact covers_value ok (fun _ _ _ => quote_step val)
  | bound val ok => exact covers_value ok (fun _ _ _ => variable_step val)
  | literal ok => exact covers_value ok (fun _ _ _ => literal_step _)
  | call keep =>
    intro K k post ctx w good key r seen
    rcases seen with ⟨raw, (rfl | given), result⟩
    · have eq : r = .more [] := result
      rw [eq]
      exact .start p good ..
    · exact calls _ raw given (ctx.weaken keep) good key r result
  | both _ _ l h => exact covers_pair l h
  | once child earlier => exact covers_once impl child earlier
  | @bind env _ offered' child f pat before after _ decided miss _ first next =>
    intro K k post ctx w good key r seen
    change under ρ (.letE child f) k r at seen
    rw [under_bind ctx.live] at seen
    apply Reaches.before _ (let_step ..)
    apply first (k := fun x => under ρ (f x) k) _ good key r seen
    refine ⟨ctx.plain.push _, fun _ => under_live .., ?_⟩
    intro t ht w' hg key' r' out
    apply covers_binding hg (decided t ht) (miss t ht) _ out
    intro bound matched
    exact next t ht bound matched ctx hg key' _ out
  | collect _ decided miss _ first next => exact covers_collect first decided miss next

theorem covers_branches (impl : Implements L p base P) (calls : ρ ≤ Realized L p base)
    {cs : List Unifying.Control} (rows : Branches L offered c cs)
    (ctx : Provides p base post offered K k) (good : Preserved base w)
    (key : Nat) (seen : under ρ c k r) :
    Reaches p base post (queued w key cs K) r := by
  induction rows generalizing w key r with
  | one body => exact open_delivers impl calls body ctx good key r seen
  | @append a b left right _ _ first later =>
    rw [queue_append]
    rw [under_pair ctx.live] at seen
    obtain ⟨s, t, l, h, rfl⟩ := (Laws.append_iff (under_live ..) _).mp seen
    exact reaches_append (queue_good ctx.plain w key left)
      (fun u => queue_good ctx.plain u.world u.nextBoundary right)
      (first good key l) (fun u hg => later hg u.nextBoundary h)

theorem covers_selection (impl : Implements L p base P) (calls : ρ ≤ Realized L p base)
    {cs : List Unifying.Control} (rows : Selection L offered c cs)
    (ctx : Provides p base post offered K k) (good : Preserved base w)
    (key : Nat) (seen : under ρ c k r) :
    Reaches p base post (beginWith w key (.sequence cs []) K) r := by
  cases rows with
  | empty =>
    rcases seen with ⟨_, (rfl | endOfInput), out⟩
    · have eq : r = .more [] := out
      rw [eq]
      exact .start p good ..
    · cases endOfInput
      have eq : r = .done [] := out
      rw [eq]
      exact empty_run p good _ _ _ (miss_finish ..)
  | rows branches =>
    exact (covers_branches impl calls branches ctx good key seen).before (queue_step ..)

theorem realized (impl : Implements L p base P) :
    P.runs .written ≤ Realized L p base := by
  apply Reported.least
  · intro q K k post ctx w good key r seen
    have eq : r = .more [] := seen
    rw [eq]
    exact .start p good ..
  · intro ρ calls q raw evidence K k post ctx w good key r result
    obtain ⟨cs, used, selectedAt, rows⟩ := impl.dispatch q w.uses
    apply Reaches.before _ (start_call (impl.standard q) good)
    apply (prepare_call L p q w key K).before
    apply Reaches.before _ (select_rows (impl.standard q) good selectedAt)
    exact covers_selection impl calls rows ctx (good.update _) key ⟨_, evidence, result⟩

/-- No open-call assumptions remain. This works even for unfinished
reports witnessing a packet of a nonterminating computation. -/
theorem complete (impl : Implements L p base P) (body : Body L c env e offered) :
    Delivers p base offered env e (c.eval .written (P.runs .written)) :=
  open_delivers impl (realized impl) body

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
