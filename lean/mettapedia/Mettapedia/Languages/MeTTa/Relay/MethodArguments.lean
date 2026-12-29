module

import all Init.Prelude

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenSchemaMatching
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ComputedProducts
public import Mettapedia.Languages.MeTTa.Relay.PrefixRelocation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CarriedDomains

/-!
# One relocated method, many independent calls

The link is chosen before the late arguments. In particular these
arguments may name definitions absent from the source library.
The receiver uses its own annotated checker for every new operand.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MethodArguments

open SignatureFormation TransparentComparison DependentInterface InterfaceRelocation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ScopedPrefix NumbersWithIdentity LateArguments
open WrittenPrefix (spine)

variable {s t v : Frame} {p : Reading s} {r : Reading t} {out : Reading v}
    {entries : List Entry} {ds : List Binding}
    {d : Table Tower.Head s.size} {reads : List (Fin s.size)}
    {l : Levels} {f u A : ATm Tower.Head s.size} {xs : List (ATm Tower.Head s.size)}

def test (l : Levels) (fuel : Nat) (r : Reading t) (need : Need Tower.Head t.size) :=
  accepts l fuel r need.1 need.2

theorem test_sound (l : Levels) (fuel : Nat) (r : Reading t) :
    Sound (rules l) r.target r.assign (test l fuel r) := by
  intro x T ok
  have checked := (accepts_sound (r := r) (l := l) (fuel := fuel) (x := x) (A := T) ok).2
  simpa only [ATm.erase_through] using checked.erase

/-- The expected type is a consequence of the previous elimination,
not a new request to synthesize its possibly bare written syntax. -/
def operand (l : Levels) (fuel : Nat) (r : Reading t)
    (wf : CtxFormed (rules l) r.target) : CarriedDomains.Test (rules l) r.target r.assign :=
  fun x A dom => do
    let proof ← ExecutableWrittenChecking.check (setting l)
      (facts l) (roots l) (heads l) (algebra l) (formed l)
      (ExecutableNumbersWithIdentity.choices l) (ExecutableNumbersWithIdentity.reducer l)
      fuel r.target wf (ATm.through r.assign x) (subst r.assign A.erase) dom
    return ⟨by simpa only [ATm.erase_through] using! proof.down.erase⟩

theorem exposure {budget depth : Nat} {late : Table Tower.Head t.size}
    {showLate : DeclName → Bool}
    (initial : CtxFormed (rules l) out.target)
    (installed : install l budget ⟨v,out⟩ ds = some ⟨t,r⟩)
    (available : PrefixRelocation.Disclosed t (ds.map (present showLate)) late (List.finRange t.size)) :
    Exposes (rules l) r.target r.assign (ProductExposure.expose ComputedProducts.plan late depth) := by
  have admitted := install_sound installed
  have wf := admitted.formed initial
  have offered := (supplied showLate admitted).2
  have realizes := available.realize (Link.identity (rules l) r) offered
  exact ProductExposure.sound (S := setting l) (σ := r.assign) (k := depth)
    (facts l) (roots l) (heads l) wf (ComputedProducts.licensed l) fun i z h => realizes i (List.mem_finRange i) z h

theorem prepare (use : DeclName → Bool) {budget fuel : Nat}
    (initial : CtxFormed (rules l) out.target)
    (seen : scan ⟨v,out⟩ entries = some ⟨s,p⟩)
    (source : accepts l fuel p (spine f xs) A = true)
    (installed : install l budget ⟨v,out⟩ ds = some ⟨t,r⟩)
    (kept : entries ⊆ ds.map (present use))
    (visible : PrefixRelocation.Disclosed s entries d reads) (path : Run d f xs reads u) :
    ∃ link : Link (rules l) p r,
      let read := fun x => subst r.assign (rename link.pos x)
      let T := ATm.rename link.pos A
      let wf := (install_sound installed).formed initial
      ∃ start : IsType (rules l) r.target (subst r.assign T.erase),
      ∀ (late : Table Tower.Head t.size) (showLate : DeclName → Bool)
        (offered : PrefixRelocation.Disclosed t (ds.map (present showLate)) late (List.finRange t.size)),
      ∀ depth k args U rest,
      let see := ProductExposure.expose ComputedProducts.plan late depth
      let check := operand l k r wf
      let run := CarriedDomains.read (S := setting l) wf
        (exposure (depth := depth) initial installed offered) check
      run T start args = (U,rest) →
        ∃ used, args = used ++ rest ∧ Stuck see (CarriedDomains.answer check) U rest ∧
          Equal (rules l) r.target
            (appSpine (read (spine f xs).erase) (inputs r.assign used))
            (appSpine (read u.erase) (inputs r.assign used)) (subst r.assign U.erase) ∧
          ∃ now : IsType (rules l) r.target (subst r.assign U.erase),
            ∀ tail, run T start (used ++ tail) = run U now tail := by
  obtain ⟨link,_,eq⟩ := PrefixRelocation.transfer use
    (ys := []) (xs := xs) (f := f) initial seen
    (by simpa only [List.append_nil] using source) installed kept visible path
  refine ⟨link, ?_⟩
  intro read T wf
  have nil : spine u [] = u := rfl
  have startEq : Equal (rules l) r.target (read (spine f xs).erase) (read u.erase)
      (subst r.assign T.erase) := by
    simpa only [T,read,ATm.erase_rename,List.append_nil,nil] using eq
  have start := Typed.isType (S := setting l) (Equal.typed (S := setting l) startEq wf).1 wf
  refine ⟨start,?_⟩
  intro late showLate offered depth k args U rest see check run ran
  unfold run at ran
  erw [CarriedDomains.agreement] at ran
  obtain ⟨used,all,halt,same,later⟩ := retained (S := setting l) wf
    (exposure initial installed offered) ran (CarriedDomains.sound check) startEq
  have now := Typed.isType (S := setting l) (Equal.typed (S := setting l) same wf).1 wf
  refine ⟨used,all,halt,same,now,?_⟩
  intro tail
  unfold run
  erw [CarriedDomains.agreement,CarriedDomains.agreement,later]

namespace Controls

open DependentInterface.Controls (levels report z)
open TowerNumbersModel

def frame := Frame.empty.add `report (.const num)
def old : Reading frame :=
  (Reading.initial Frame.empty).add (report z) (.const num) (.const zero)
def revised : Reading frame :=
  (Reading.initial Frame.empty).add (report (.app (.const `succ) z)) (.const num)
    (.app (.const succ) (.const zero))

def operand : ATm Tower.Head frame.size := .var (0 : Fin 1)
def numeral {n} : ATm Tower.Head n := .const num
def previous : ATm Tower.Head frame.size := .refl (.const zero)
def updated : ATm Tower.Head frame.size := .refl operand
def evidence := ATm.id numeral operand operand
def remaining : ATm Tower.Head frame.size := .pi evidence (.pi numeral numeral)
def method : ATm Tower.Head frame.size :=
  .pi numeral (.pi (.id numeral (.var 0) (.var 0)) (.pi numeral numeral))

/-- The reading is unchanged as a name and has the same type.
Only the proof ceases to check. The last argument is still available. -/
theorem pause_and_replace :
    advance written (test levels 96 old) method [operand, previous, operand] = (numeral, []) ∧
    advance written (test levels 96 revised) method [operand, previous, operand] =
      (remaining, [previous, operand]) ∧
    advance written (test levels 96 revised) remaining [updated, operand] = (numeral, []) := by
  have before : test levels 96 old (operand,numeral) = true := by decide +kernel
  have now : test levels 96 revised (operand,numeral) = true := by decide +kernel
  have ok : test levels 96 old (previous,evidence) = true := by decide +kernel
  have stale : test levels 96 revised (previous,evidence) = false := by decide +kernel
  have fresh : test levels 96 revised (updated,evidence) = true := by decide +kernel
  have first : ∀ check : Need Tower.Head frame.size → Bool, check (operand,numeral) = true →
      ∀ tail, advance written check method (operand::tail) = advance written check remaining tail := by
    intro check h tail
    simp only [method, advance, written, h, ite_true]
    rfl
  have second : ∀ (check : Need Tower.Head frame.size → Bool) witness, check (witness,evidence) = true →
      check (operand,numeral) = true →
      advance written check remaining [witness,operand] = (numeral, []) := by
    intro check witness h g
    simp only [remaining,advance,written,h,ite_true]
    change advance written check (.pi numeral numeral) [operand] = (numeral, [])
    simp [advance,written,g,ATm.inst0]
    rfl
  rw [first _ before, first _ now]
  refine ⟨second _ _ ok before,?_,second _ _ fresh now⟩
  simp only [remaining,advance,written,stale,Bool.false_eq_true,ite_false]

def library := Reading.initial Frame.empty
def packageType : ATm Tower.Head 0 := .sigma (.head (.sort (.const 0))) (.var 0)
def package : ATm Tower.Head 0 :=
  .pair (.pi numeral numeral) (.lamBare (.app (.const succ) (.var 0)))
def identity : ATm Tower.Head 0 := .lamBare (.var 0)
def chooseType : ATm Tower.Head 0 :=
  .pi packageType (.pi (.fst (.var 0)) (.fst (.var 1)))

theorem choose_formed : IsType (rules levels) library.target (subst library.assign chooseType.erase) :=
  (accepts_sound (l := levels) (fuel := 96) (r := library)
    (x := .lamBare (.lamBare (.var 0))) (A := chooseType) (by decide +kernel)).1.formed

def blank : Table Tower.Head 0 := Fin.elim0

theorem computed : Exposes (rules levels) library.target library.assign
    (ProductExposure.expose ComputedProducts.plan blank 12) :=
  ProductExposure.sound (S := setting levels) (σ := library.assign) (k := 12)
    (facts levels) (roots levels) (heads levels) .nil (ComputedProducts.licensed levels) (fun i => i.elim0)

def choose (args : List (ATm Tower.Head 0)) : ATm Tower.Head 0 × List (ATm Tower.Head 0) :=
  CarriedDomains.read (S := setting levels) .nil computed (MethodArguments.operand levels 96 library .nil)
    chooseType choose_formed args

/-- After substitution the projected domain mentions an unannotated
lambda. Synthesizing the package again loses its checking context.
The carried reader accepts the identity at this domain, then exposes
a further function. A number cannot fill the identity's slot. -/
theorem stored_domain :
    accepts levels 96 library identity (.fst package) = false ∧
    choose [package,identity,.const zero] = (numeral, []) ∧
    choose [package,.const zero,identity] =
      (.pi (.fst package) (.fst (.pair (.pi numeral numeral) (.lamBare (.app (.const succ) (.var 0))))),
        [.const zero,identity]) := by
  decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.Relay.MethodArguments
