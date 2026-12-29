module

import all Init.Prelude

public import Mettapedia.Languages.MeTTa.Relay.MethodArguments
public import Mettapedia.Languages.MeTTa.Relay.ConversionArticle
public import Mettapedia.Machines.VersionedValidation.TaskCredit

/-!
# From a prepared mathematical method to a live task

The admissibility judgment for a proposed value concerns the original
question. The executable comparison may instead see the transported
residual, with its type ascribed at the application boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Intention

open SignatureFormation TransparentComparison DependentInterface InterfaceRelocation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ScopedPrefix NumbersWithIdentity LateArguments
open WrittenPrefix (spine)
open Mettapedia.Machines.VersionedValidation TaskCredit

abbrev Term (t : Frame) := ATm Tower.Head t.size

variable {s t v : Frame} {p : Reading s} {r : Reading t} {out : Reading v}
    {l : Levels} {h u T a U : Term t} {args : List (Term t)}

def Justified (l : Levels) (r : Reading t) (original : Term t) (proposal : Term t × Term t) :=
  Equal (rules l) r.target (subst r.assign original.erase)
    (subst r.assign proposal.1.erase) (subst r.assign proposal.2.erase)

def compare (l : Levels) (r : Reading t) (fuel : ℕ) (u T : Term t)
    (args : List (Term t)) (answer U : Term t) : Bool :=
  ConversionArticle.comparePaths l fuel (plain r.target)
    (ATm.through r.assign (spine (ATm.ascribe T u) args))
    (ATm.through r.assign answer) (ATm.through r.assign U)

theorem read_spine (r : Reading t) (f : Term t) (xs : List (Term t)) :
    subst r.assign (spine f xs).erase =
      appSpine (subst r.assign f.erase) (inputs r.assign xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x _ ih => exact ih (.app f x)

/-- The extra type annotation is used for checking. It does not get
to change the question distinguished by the publication protocol. -/
theorem report {fuel : ℕ} (agrees : compare l r fuel u T args a U = true)
    (cut : Equal (rules l) r.target
      (appSpine (subst r.assign h.erase) (inputs r.assign args))
      (appSpine (subst r.assign u.erase) (inputs r.assign args)) (subst r.assign U.erase)) :
    Justified l r (spine h args) (a,U) := by
  obtain ⟨ctx,_,typed,_,same⟩ := ConversionArticle.comparePaths_sound l agrees
  have wf := ctx.erase
  have first := typed.erase
  rw [plain_erase] at wf
  simp only [plain_erase,ATm.erase_through] at first same
  have step : StepCore (rules l).computation (rules l).headEq
      (subst r.assign (ATm.ascribe T u).erase) (subst r.assign u.erase) := by
    exact .betaPi (.var 0) _
  have sub := under_suffix (R := rules l) (f := ATm.ascribe T u) (u := u)
    (σ := r.assign) step args
  have eq := (Reduces.preserve (S := setting l) (facts l) (roots l) (heads l) wf
    (Relation.ReflTransGen.single sub) first).2
  rw [← read_spine,← read_spine] at cut
  exact .trans cut (.trans (.symm eq) same)

variable {entries : List Entry} {ds : List Binding}
    {d : Table Tower.Head s.size} {reads : List (Fin s.size)}
    {f op A : Term s} {xs : List (Term s)}

/-- The method is established before the requests. Any receiving
operands can now be supplied. A comparison on the remaining program
licenses the *value judgment* of a possible final turn, not a grant. -/
theorem admissible (use : DeclName → Bool) {budget fuel : ℕ}
    (initial : CtxFormed (rules l) out.target)
    (seen : scan ⟨v,out⟩ entries = some ⟨s,p⟩)
    (source : accepts l fuel p (spine f xs) A = true)
    (installed : install l budget ⟨v,out⟩ ds = some ⟨t,r⟩)
    (kept : entries ⊆ ds.map (present use))
    (visible : PrefixRelocation.Disclosed s entries d reads) (path : Run d f xs reads op) :
    ∃ link : Link (rules l) p r,
      let head := ATm.rename link.pos (spine f xs)
      let method := ATm.rename link.pos op
      let domain := ATm.rename link.pos A
      let wf := (install_sound installed).formed initial
      ∃ start : IsType (rules l) r.target (subst r.assign domain.erase),
      ∀ (late : Table Tower.Head t.size) (showLate : DeclName → Bool)
        (offered : PrefixRelocation.Disclosed t (ds.map (present showLate)) late (List.finRange t.size)),
      ∀ depth n k more B answer,
        CarriedDomains.read (S := setting l) wf
          (MethodArguments.exposure (depth := depth) initial installed offered)
          (MethodArguments.operand l k r wf) domain start more = (B,[]) →
        compare l r k method domain more answer B = true →
        Authorized (Justified l r) (.send n (spine head more) (answer,B)) := by
  obtain ⟨link,start,checks⟩ := MethodArguments.prepare use initial seen source installed kept visible path
  refine ⟨link,?_⟩
  intro head method domain wf
  refine ⟨start,?_⟩
  intro late showLate available depth n k more B answer ran comp
  obtain ⟨inputs',all,_,eq,_⟩ := checks late showLate available depth k more B [] ran
  rw [List.append_nil] at all
  subst inputs'
  apply Authorized.send n
  apply report comp
  simpa only [head,method,ATm.erase_rename] using eq

open DeferredStep

/-- After arbitrary intervening edits a current publication has
the approved value at the original call and the exact paid turn. -/
theorem authorized_now [DecidableEq (Term t)] {D : Type} [DecidableEq D]
    (read : D → Reading t) {before live : D}
    {origin now after : State (Task (Term t) (Term t × Term t))}
    {n g k supplied : ℕ} {draft : Offer (Task (Term t) (Term t × Term t))
                                    (Action (Term t) (Term t × Term t))}
    (ok : Authorized (Justified l (read before)) (.send n h (a,U)))
    (selected : prepare (select (.send n h (a,U))) origin g k = some draft)
    (later : Later origin now)
    (posted : settle before live now supplied draft = some (.send n h (a,U),after)) :
    now.data = .live n (some h) ∧ Justified l (read live) h (a,U) ∧
    g ∉ now.revoked ∧ k ∉ now.spent ∧ after.data = .sent (a,U) := by
  obtain ⟨_,step,_,active,free,_⟩ := delayed
    (accepts := fun b => Justified l (read b)) ok selected later posted
  generalize he : now.data = s at step
  generalize hf : after.data = u at step
  cases step with
  | send _ eq => exact ⟨rfl,eq,active,free,rfl⟩

namespace Controls

open DependentInterface.Controls (levels base)
open PrefixRelocation.Controls (dest image source target showBody setup exposed applies
  installed changed signature wrong_position)
open TowerNumbersModel

def N {n} : ATm Tower.Head n := .const num
def Z {n} : ATm Tower.Head n := .const zero
def one {n} : ATm Tower.Head n := .app (.const succ) Z
def saved : Term target := .lamBare (.var (2 : Fin 3))

theorem checks :
    compare levels dest 96 saved (.pi N N) [Z] one N = true ∧
    compare levels dest 96 saved (.pi N N) [Z] Z N = false := by
  decide +kernel

/-- The declarations have exchanged positions. The original source
call now has value one, even though its old result was zero. -/
def moved : Term target := .app (.var (0 : Fin 2)) (.var (1 : Fin 2))

theorem approved (left : ℕ) :
    Authorized (Justified levels dest) (.send left (spine moved [Z]) (one,N)) :=
  .send left (report checks.1 PrefixRelocation.Controls.after_edit)

end Controls

end Mettapedia.Languages.MeTTa.Relay.Intention
