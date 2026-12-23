module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Definitions
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeDeclarations

/-!
# The declarations that a session of Dedukti accepts

`Session.declare` is the check of a declaration in a session. `accepted` says what it has checked when it accepts
`c : A := t`: that `c` had no type, that `A` was a type, and that `t` had the type `A`, all in the signature that the
session had reached before. So a definition that a session accepts adds nothing, and neither does a theorem, which is
stored without its proof (`typed_accepted_iff`, `convertible_accepted_iff`). A declaration without a body or a proof is
an axiom, and nothing is said about it.

The signature must mention only what it declares (`SelfContained`). This holds in a new session (`start_contained`), and
an accepted declaration, an accepted rewrite rule and a judgment keep it (`declare_contained`, `install_contained`,
`issue_signature`).

`accepted_avoids`: no session accepts a definition that mentions its own constant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule Avoids)

/-- **The signature mentions only what it declares.** Its types and definitions are closed terms, and a constant that
has no type in it does not occur in it. -/
structure SelfContained (Θ : Theory) : Prop where
  bodies : Θ.ClosedBodies
  types : Θ.ClosedTypes
  new : ∀ c, Θ.constType c = none → New Θ c

theorem SelfContained.declared {Θ : Theory} (contained : SelfContained Θ) {c : String} {A : LF.Term} {u : LF.Srt}
    {b : Option LF.Term} (formed : LambdaPiModulo Θ [] A (.srt u))
    (typing : ∀ t, b = some t → LambdaPiModulo Θ [] t A) : SelfContained (declare Θ c A b) where
  bodies n s found := by
    dsimp only [declare] at found
    split at found
    exacts [(scoped_of_typed (typing s found)).1, contained.bodies n s found]
  types n B found := by
    dsimp only [declare] at found
    split at found
    exacts [Option.some.inj found ▸ (scoped_of_typed formed).1, contained.types n B found]
  new n undeclared := by
    dsimp only [declare] at undeclared
    split at undeclared
    · cases undeclared
    · next other =>
      have new := contained.new n undeclared
      refine ⟨fun m B found => ?_, fun m s found => ?_, new.rule⟩ <;> dsimp only [declare] at found <;>
        split at found
      · next same =>
        exact ⟨fun eq => other (eq ▸ same), Option.some.inj found ▸ (scoped_of_typed formed).2 n undeclared⟩
      · exact new.constType m B found
      · next same => exact ⟨fun eq => other (eq ▸ same), (scoped_of_typed (typing s found)).2 n undeclared⟩
      · exact new.body m s found

/-- The signature `Θ` with one more rewrite rule. -/
def addRule (Θ : Theory) (r : RewriteRule) : Theory := ⟨Θ.constType, Θ.body, fun k => Θ.rule k ∨ k = r⟩

theorem SelfContained.ruled {Θ : Theory} (contained : SelfContained Θ) {r : RewriteRule} {Δ : Ctx} {B : LF.Term}
    (left : LambdaPiModulo Θ Δ r.lhs B) (right : LambdaPiModulo Θ Δ r.rhs B) : SelfContained (addRule Θ r) where
  bodies := contained.bodies
  types := contained.types
  new c undeclared := by
    have new := contained.new c undeclared
    refine ⟨new.constType, new.body, fun k member => ?_⟩
    rcases member with old | rfl
    exacts [new.rule k old, ⟨(scoped_of_typed left).2 c undeclared, (scoped_of_typed right).2 c undeclared⟩]

section Session
open DeduktiNative (Session Declaration Candidate Entry World Law den sortAt_iff)

/-- The signature that a session has reached. -/
abbrev signatureOf (s : Session) : Theory := s.world.source s.arena

theorem source_enter (w : World) (g : DeduktiNative.Arena) (e : Entry) :
    ({w with declarations := e :: w.declarations} : World).source g =
      declare (w.source g) e.name (den g e.type) (e.body?.map (den g)) := by
  have found (n : String) : ({w with declarations := e :: w.declarations} : World).find n =
      if n = e.name then some e else w.find n := by
    by_cases same : n = e.name
    · simp [World.find, same]
    · simp [World.find, same, Ne.symm same]
  unfold World.source declare
  congr 1 <;> funext n <;> simp only [found] <;> split <;> rfl

theorem signature_enter (s : Session) (e : Entry) (fresh) (typeLive) (bodyLive) :
    signatureOf (DeduktiNative.enter s e fresh typeLive bodyLive) =
      declare (signatureOf s) e.name (den s.arena e.type) (e.body?.map (den s.arena)) := by
  unfold signatureOf DeduktiNative.enter
  erw [Session.installWorld_world, Session.installWorld_arena]
  exact source_enter ..

theorem signature_syntax {s out : Session} {n : DeduktiNative.Node} {i : Nat} (yes : s.syntax n = some (out, i)) :
    signatureOf out = signatureOf s := by
  obtain ⟨g, _, made⟩ := Option.bind_eq_some_iff.mp yes
  cases Option.some.inj made
  exact (s.registryLive.meaning g.grows).symm

theorem role_checked {s : Session} {role : Declaration} {name : String} {type : Nat} {body : Option Nat} {r}
    (yes : DeduktiNative.declaredRole s role name type body = some r) :
    (body = none ∧ (⟨name, type, r.val⟩ : Entry).body? = none) ∨
      ∃ t, LambdaPiModulo (signatureOf s) [] (den s.arena t) (den s.arena type) ∧
        ((⟨name, type, r.val⟩ : Entry).body? = some t ∨ (⟨name, type, r.val⟩ : Entry).body? = none) := by
  unfold DeduktiNative.declaredRole at yes
  split at yes
  · obtain rfl := Option.some.inj yes
    exact .inl ⟨rfl, rfl⟩
  · obtain rfl := Option.some.inj yes
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨t, _, made⟩ := Option.bind_eq_some_iff.mp yes
    obtain rfl := Option.some.inj made
    exact .inr ⟨t.val, t.property.2, .inl rfl⟩
  · obtain ⟨t, _, made⟩ := Option.bind_eq_some_iff.mp yes
    obtain rfl := Option.some.inj made
    exact .inr ⟨t.val, t.property.2, .inr rfl⟩
  · cases yes

/-- **What a session has checked when it accepts a declaration of `c`**: `c` had no type, and `A` was a type. If a
proof was given with it, it proved that a term `t` has the type `A`. This term is the definition of `c`, or it is
forgotten and `c` is a theorem. All this was checked in the signature that the session had reached before. -/
theorem accepted {s out : Session} {role : Declaration} {c : String} {typeProof : Nat} {bodyProof : Option Nat}
    {i : Nat} (yes : s.declare role c typeProof bodyProof = some (out, i)) :
    (signatureOf s).constType c = none ∧ ∃ (A : LF.Term) (u : LF.Srt) (b : Option LF.Term),
      LambdaPiModulo (signatureOf s) [] A (.srt u) ∧ signatureOf out = declare (signatureOf s) c A b ∧
        (bodyProof = none ∧ b = none ∨ ∃ t, LambdaPiModulo (signatureOf s) [] t A ∧ (b = some t ∨ b = none)) := by
  unfold Session.declare at yes
  split at yes
  · next fresh =>
    obtain ⟨⟨j, checked⟩, _, rest⟩ := Option.bind_eq_some_iff.mp yes
    cases j with
    | equal => cases rest
    | typing ctx type sort =>
      obtain ⟨_, empty, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨u, sorted, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨entry, roled, rest⟩ := Option.bind_eq_some_iff.mp rest
      have isEmpty : ctx = [] := by
        cases ctx with
        | nil => rfl
        | cons => cases empty
      subst isEmpty
      refine ⟨by simp [World.source, fresh], den s.arena type, u, _, ?_,
        (signature_syntax rest).trans (signature_enter s ⟨c, type, entry.val⟩ fresh _ _), ?_⟩
      · have typed := checked.holds
        rwa [DeduktiNative.Judgment.Holds, ((sortAt_iff ..).mp sorted).den_eq] at typed
      · rcases role_checked roled with ⟨none, unknown⟩ | ⟨t, typed, known⟩
        · exact .inl ⟨none, congrArg (Option.map (den s.arena)) unknown⟩
        · exact .inr ⟨den s.arena t, typed, known.imp (congrArg (Option.map (den s.arena)))
            (congrArg (Option.map (den s.arena)))⟩
  · cases yes

/-! The signature of a session that starts empty is self-contained. -/

theorem start_contained : SelfContained (signatureOf DeduktiNative.start) where
  bodies _ _ found := nomatch found
  types _ _ found := nomatch found
  new _ _ := ⟨fun _ _ found => (nomatch found), fun _ _ found => (nomatch found), fun _ ⟨_, member, _⟩ => by
    simp [DeduktiNative.start] at member⟩

/-- An accepted declaration keeps the signature self-contained, -/
theorem declare_contained {s out : Session} (contained : SelfContained (signatureOf s)) {role : Declaration}
    {c : String} {typeProof : Nat} {bodyProof : Option Nat} {i : Nat}
    (yes : s.declare role c typeProof bodyProof = some (out, i)) : SelfContained (signatureOf out) := by
  obtain ⟨_, A, u, b, formed, same, proved⟩ := accepted yes
  refine same ▸ contained.declared formed fun t found => ?_
  rcases proved with ⟨_, none⟩ | ⟨t', typing, body | none⟩
  · cases none.symm.trans found
  · exact Option.some.inj (body.symm.trans found) ▸ typing
  · cases none.symm.trans found

/-- and so does an accepted rewrite rule. -/
theorem install_contained {s out : Session} (contained : SelfContained (signatureOf s)) {candidate : Candidate}
    {slot : Nat} (yes : s.install candidate = some (out, slot)) : SelfContained (signatureOf out) := by
  obtain ⟨p, _, made⟩ := Option.bind_eq_some_iff.mp yes
  cases Option.some.inj made
  obtain ⟨Δ, B, _, left, right⟩ := p.admission.typed
  refine cast (congrArg SelfContained ?_) (contained.ruled (r := p.law.read s.arena) left right)
  unfold signatureOf
  erw [Session.installWorld_world, Session.installWorld_arena]
  unfold addRule World.source
  refine congrArg _ (funext fun r => propext ?_)
  constructor
  · rintro (⟨k, member, same⟩ | rfl)
    exacts [⟨k, Array.mem_push.mpr (.inl member), same⟩, ⟨_, Array.mem_push.mpr (.inr rfl), rfl⟩]
  · rintro ⟨k, member, same⟩
    rcases Array.mem_push.mp member with old | rfl
    exacts [.inl ⟨k, old, same⟩, .inr same.symm]

/-- Issuing a judgment does not touch the signature. -/
theorem issue_signature {s out : Session} {call : DeduktiNative.Call} {i : Nat} (yes : s.issue call = some (out, i)) :
    signatureOf out = signatureOf s := by
  obtain ⟨⟨_, _⟩, _, rest⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨result, _, made⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj made
  exact (s.registryLive.meaning result.grows).symm

/-- **A session refuses a definition that mentions the constant itself.** -/
theorem accepted_avoids {s out : Session} {role : Declaration} {c : String} {typeProof : Nat} {bodyProof : Option Nat}
    {i : Nat} (yes : s.declare role c typeProof bodyProof = some (out, i)) {t : LF.Term}
    (body : (signatureOf out).body c = some t) : Avoids c t := by
  obtain ⟨undeclared, A, u, b, formed, same, proved⟩ := accepted yes
  have found : b = some t := by rw [same] at body; exact (ite_eq_left rfl).symm.trans body
  rcases proved with ⟨_, none⟩ | ⟨t', typing, known | none⟩
  · cases none.symm.trans found
  · exact Option.some.inj (known.symm.trans found) ▸ (scoped_of_typed typing).2 c undeclared
  · cases none.symm.trans found

section
variable {s out : Session} (contained : SelfContained (signatureOf s)) {role : Declaration} {c : String}
  {typeProof bodyProof i : Nat} (yes : s.declare role c typeProof (some bodyProof) = some (out, i)) {Δ : Ctx}
  (context : InScope Δ) {t B : LF.Term}
include contained yes context

/-- **A definition or a theorem that a session accepts adds nothing.** A typing that does not mention the new constant
holds after the declaration exactly when it held before. -/
theorem typed_accepted_iff (type : LF.WellScoped Δ.length B) (avoids : ∀ X ∈ t :: B :: Δ, Avoids c X) :
    LambdaPiModulo (signatureOf out) Δ t B ↔ LambdaPiModulo (signatureOf s) Δ t B := by
  obtain ⟨undeclared, A, u, b, formed, same, ⟨none, _⟩ | ⟨t, typing, given⟩⟩ := accepted yes
  · cases none
  · exact same ▸ typed_declare_iff contained.bodies contained.types formed typing given (contained.new c undeclared)
      context type avoids

/-- Terms that do not mention the new constant are convertible after the declaration exactly when they were before. -/
theorem convertible_accepted_iff (left : LF.WellScoped Δ.length t) (right : LF.WellScoped Δ.length B)
    (avoids : ∀ X ∈ t :: B :: Δ, Avoids c X) : Conv (signatureOf out) t B ↔ Conv (signatureOf s) t B := by
  obtain ⟨undeclared, A, u, b, formed, same, ⟨none, _⟩ | ⟨t, typing, given⟩⟩ := accepted yes
  · cases none
  · exact same ▸ convertible_declare_iff contained.bodies contained.types formed typing given
      (contained.new c undeclared) context left right avoids
end
end Session

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
