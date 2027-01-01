module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationArguments

/-!
# Reflection of every finite streaming observation

Induction on the number of machine transitions permits recursive calls
in any branch. The induction hypothesis covers arbitrary PeTTa binder
stacks. Installing a fresh caller for a `let` therefore consumes each
answer as it arrives, with its own substitution, even if a later branch
never finishes.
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

theorem Checked.mono (h : Checked base post S s) (sub : S ≤ T) : Checked base post T s :=
  ⟨h.1, sub _ h.2⟩

theorem Responds.use (ctx : Responds p base post offered K k n) (ok : offered a)
    (good : Preserved base w) (key : Nat) (wait : S (.more [])) (sub : k a.value ≤ S)
    (le : i ≤ n) : Checked base post S (advance p i (giveBack w key a K)) := by
  cases i with
  | zero => exact Checked.start good wait ..
  | succ i => exact (ctx.valid a ok w good key _ (by omega) le).mono sub

theorem checked_binding {pat body : Atom}
    (good : Preserved base w) (decided : matchPacket pat a ≠ .exhausted)
    (miss : matchPacket pat a = .clash → c = .empty)
    (next : ∀ bound, matchPacket pat a = .ok bound → ∀ i ≤ n,
      Checked base post (under ρ c k) (advance p i (evaluate w key bound body K))) :
    Checked base post (under ρ c k)
      (advance p n (giveBack w key a (binder pat body :: K))) := by
  cases n with
  | zero => exact Checked.start good (under_start ..) ..
  | succ n =>
    cases matched : matchPacket pat a with
    | exhausted => exact (decided matched).elim
    | clash =>
      rw [advanced_one (match_miss matched), miss matched]
      cases n with
      | zero => exact Checked.start good (under_start ..) ..
      | succ n =>
        rw [miss_finish]
        exact ⟨.no_answers good rfl, under_empty ..⟩
    | ok bound =>
      rw [advanced_one (match_ok matched)]
      cases n with
      | zero => exact Checked.start good (under_start ..) ..
      | succ n =>
        rw [advanced_one (selected_step ..)]
        exact next bound matched n (by omega)

theorem checked_first (ctx : Responds p base post offered K k (n+1))
    (child : ∀ i ≤ n, Checked base offered (c.eval .written ρ)
      (advance p i (producer w env e key))) :
    Checked base post (under ρ (.once c) k)
      (advance p (n+1) (evaluate w key env (firstTerm e) K)) := by
  cases first_stage p w key env e ctx.plain n with
  | pending i le world out =>
    exact .wait (world.symm ▸ (child i le).1.world) (under_start ..) out
  | empty i le world seen out =>
    obtain ⟨valid, input⟩ := child i le
    rw [output_done seen] at input
    refine ⟨.no_answers (by rw [world]; exact valid.world) ((PeTTaFirst.done_iff ..).mp out).2, ?_⟩
    rw [output_done out]
    exact ⟨.done [], ⟨.done [], input, rfl⟩, rfl⟩
  | win i j le left a seen reached =>
    obtain ⟨valid, input⟩ := child i le
    have ok : offered a := valid.answers a (by simp [seen])
    rw [reached]
    apply ctx.use ok valid.world _ (under_start ..) _ (by omega)
    intro r out
    refine ⟨.done [a.value], ⟨_, input, ?_⟩, by rwa [Laws.feed_ret]⟩
    unfold output
    rw [seen]
    split <;> rfl

theorem checked_quote (ctx : Responds p base post offered K k (n+1))
    (good : Preserved base w) (ok : offered a) (key : Nat) :
    Checked base post (under ρ (.quote a.value) k) (advance p n (giveBack w key a K)) :=
  ctx.use ok good key (under_start ..) (fun _ out => under_give ρ out) (by omega)

/-- Induction includes the actual remaining caller. A recursive call only
uses the assertion at the smaller bound after dispatch. -/
def SoundAt (L : Layout Q) (p : Program) (base : World) (P : Equations Q Atom) (n : Nat) : Prop :=
  ∀ {c env e offered}, Body L c env e offered →
  ∀ {K k post}, Responds p base post offered K k n →
  ∀ {w}, Preserved base w → ∀ key,
    Checked base post (under (P.runs .written) c k) (advance p n (evaluate w key env e K))

theorem checked_branches {cs : List Unifying.Control} (rows : Branches L offered c cs)
    (ih : ∀ i ≤ n, SoundAt L p base P i)
    (ctx : Responds p base post offered K k n) (good : Preserved base w) (key : Nat) :
    Checked base post (under (P.runs .written) c k)
      (advance p n (queued w key cs K)) := by
  induction rows generalizing n w key with
  | one body => exact ih n le_rfl body ctx good key
  | @append a b left right _ _ first later =>
    rw [queue_append, under_pair ctx.live]
    apply checked_append (queue_good ctx.plain w key left)
      (fun t => queue_good ctx.plain t.world t.nextBoundary right)
    · intro i le
      exact first (fun j lim => ih j (lim.trans le)) (ctx.restrict le) good key
    · intro t h i le
      exact later (fun j lim => ih j (lim.trans le)) (ctx.restrict le) h t.nextBoundary

theorem checked_selection {cs : List Unifying.Control} (selected : Selection L offered c cs)
    (ih : ∀ i ≤ n, SoundAt L p base P i)
    (ctx : Responds p base post offered K k n) (good : Preserved base w) (key : Nat) :
    Checked base post (under (P.runs .written) c k)
      (advance p n (queued w key cs K)) := by
  cases selected with
  | empty =>
    change Checked _ _ _ (advance p n ⟨w, [], [], key⟩)
    rw [advance_finished]
    exact ⟨.no_answers good rfl, under_empty ..⟩
  | rows branches => exact checked_branches branches ih ctx good key

private theorem checked_call (impl : Implements L p base P)
    (ih : ∀ i ≤ n, SoundAt L p base P i)
    (ctx : Responds p base post (L.result q) K k (n+1)) (good : Preserved base w) (key : Nat) :
    Checked base post (under (P.runs .written) (.call q) k)
      (advance p (n+1) (evaluate w key (L.env q) (callTerm L q) K)) := by
  rw [advanced_one (start_call (impl.standard q) good)]
  apply (prepare_call L p q w key K).checked good (under_start ..)
  intro remaining upper
  cases remaining with
  | zero => exact Checked.start good (under_start ..) ..
  | succ n =>
    obtain ⟨cs, used, selectedAt, rows⟩ := impl.dispatch q w.uses
    rw [advanced_one (select_rows (impl.standard q) good selectedAt)]
    cases n with
    | zero => exact Checked.start (good.update _) (under_start ..) ..
    | succ n =>
      rw [advanced_one (queue_step ..), under_call]
      exact checked_selection rows (fun j le => ih j (by omega))
        (ctx.restrict (by omega)) (good.update _) key

private theorem checked_pair {a b : Code Q Atom} {f : Atom}
    (ih : ∀ i ≤ n, SoundAt L p base P i)
    (ctx : Responds p base post offered K k (n+1)) (good : Preserved base w) (key : Nat)
    (left : Body L a env e offered) (right : Body L b env f offered) :
    Checked base post (under (P.runs .written) (.superpose a b) k)
      (advance p (n+1) (evaluate w key env (pairTerm e f) K)) := by
  rw [advanced_one (pair_step ..)]
  cases n with
  | zero => exact Checked.start good (under_start ..) ..
  | succ n =>
    rw [advanced_one (queue_step ..)]
    exact checked_branches (.append (.one left) (.one right)) (fun j le => ih j (by omega))
      (ctx.restrict (by omega)) good key


theorem sound (impl : Implements L p base P) (budget : Nat) : SoundAt L p base P budget := by
  induction budget using Nat.strong_induction_on with
  | ind budget ih =>
    intro c env e offered body K k post ctx w good key
    cases budget with
    | zero => exact Checked.start good (under_start ..) ..
    | succ n =>
      have smaller : ∀ i ≤ n, SoundAt L p base P i := fun i le => ih i (by omega)
      cases body with
      | empty =>
        rw [advanced_one (empty_step ..)]
        cases n with
        | zero => exact Checked.start good (under_start ..) ..
        | succ n =>
          rw [empty_finish]
          exact ⟨.no_answers good rfl, under_empty ..⟩
      | quote val ok =>
        rw [advanced_one (quote_step val)]
        exact checked_quote ctx good ok key
      | bound val ok =>
        rw [advanced_one (variable_step val)]
        exact checked_quote ctx good ok key
      | literal ok =>
        rw [advanced_one (literal_step _)]
        exact checked_quote ctx good ok key
      | call keep => exact checked_call impl smaller (ctx.weaken keep) good key
      | both left right => exact checked_pair smaller ctx good key left right
      | once first =>
        apply checked_first ctx
        intro i le
        have result := smaller i le first (Responds.root p base _ i) good (key+1)
        rw [under_root] at result
        exact result
      | @bind _ _ offered' child f pat before after first decided miss next =>
        rw [advanced_one (let_step ..), under_bind ctx.live]
        apply smaller n le_rfl first _ good key
        refine ⟨ctx.plain.push _, fun _ => under_live .., ?_⟩
        intro t ok w' hg key' i _ le
        refine checked_binding hg (decided t ok) (miss t ok) ?_
        intro bound matched j lim
        exact smaller j (by omega) (next t ok bound matched) (ctx.restrict (by omega)) hg key'
      | @collect _ _ offered' child f pat before after first decided miss next =>
        rw [advanced_one (let_step ..)]
        cases n with
        | zero => exact Checked.start good (under_start ..) ..
        | succ n =>
          have pushed : Caller (binder pat after :: K) := ctx.plain.push _
          cases collect_stage p w key env before pushed n with
          | pending world out =>
            have safe := (smaller n (by omega) first (Responds.root p base _ n) good (key+1)).1.world
            exact .wait (by rw [world]; exact safe) (under_start ..) out
          | sent j left endOfInput reached =>
            let u := advance p n (producer w env before key)
            have checked := smaller n (by omega) first (Responds.root p base _ n) good (key+1)
            rw [under_root] at checked
            have valid : Valid base offered' u := checked.1
            have seen : child.eval .written (P.runs .written) (.done (values u.answers)) := by
              have out : output u = .done (values u.answers) := output_done_iff.mpr ⟨endOfInput, rfl⟩
              rw [← out]
              exact checked.2
            have preserved : Preserved base (PeTTaCollection.close env u).world :=
              valid.world.update _
            rw [reached, under_collect]
            refine Checked.mono (S := under (P.runs .written) (f (values u.answers)) k) ?_
              (fun _ result => Or.inl ⟨values u.answers, seen, result⟩)
            refine checked_binding preserved (decided _ valid.answers u.world.uses)
              (miss _ valid.answers u.world.uses) ?_
            intro bound matched l le
            exact smaller l (by omega) (next _ valid.answers _ bound matched)
              (ctx.restrict (by omega)) preserved u.nextBoundary

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
