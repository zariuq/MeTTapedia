module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory
public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport
public import Mettapedia.Languages.Lean.Spec.AdmissionTransport

/-!
# Reusing independently checked Lean declarations

Workers may return ordinary definitions, theorems, assumptions and opaque
values. Their positive typing evidence can survive edits. Publication
still observes the absence of the name, the current axiom policy, and
the permission to publish partial definitions or unsafe declarations.

The criterion below concerns all orders. In a particular order an earlier
declaration might make a canonical axiom available to a later one. To
admit every permutation the axiom must already be admissible at the cut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Independent

open Evidence Theory
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

variable {p q : AxiomPolicy} {t u : Theory} {c : ConstInfo} {cs ds : List ConstInfo}

/-- The safety at which the positive judgments must be read.
Bodies admitted by the single-declaration rule are always checked safely. -/
def mode : ConstInfo → DefinitionSafety
  | .axiomInfo _ _ _ true => .unsafe
  | _ => .safe

/-- All permissions still consulted on publication. Only the canonical
axiom check can depend on other declarations. -/
def allowed (p : AxiomPolicy) (t : Theory) : ConstInfo → Prop
  | .axiomInfo n U A danger =>
    axiomAllowed p n danger ∧ (p.allowedAxioms.isSome = true → canonical t.revision t.env n U A)
  | .defnInfo n _ _ _ safety =>
    isQuotFamily n = false ∧ safety ≠ .unsafe ∧ (safety = .partial → p.allowPartial = true)
  | .thmInfo n .. => isQuotFamily n = false
  | .opaqueInfo n _ _ _ danger => isQuotFamily n = false ∧ (danger = true → p.allowUnsafe = true)
  | _ => False

theorem unreserved (h : allowed p t c) : isQuotFamily c.name = false := by
  cases c with
  | axiomInfo => exact h.1.1
  | defnInfo | opaqueInfo => exact h.1
  | thmInfo => exact h
  | _ => exact False.elim h

theorem allowed_of_single (ok : Single p t c) (free : isQuotFamily c.name = false) : allowed p t c := by
  cases ok with
  | assumption permission shape => exact ⟨permission, shape⟩
  | definition safe granted => exact ⟨free, safe, granted⟩
  | proof => exact free
  | opaqueValue danger => exact ⟨free, danger⟩

theorem allowed_grows (more : Grows t u) (yes : allowed p t c) : allowed p u c := by
  cases c with
  | axiomInfo n U A danger =>
    refine ⟨yes.1, fun check => ?_⟩
    have canonicalBefore := yes.2 check
    rw [more.revision] at canonicalBefore
    unfold canonical at canonicalBefore ⊢
    by_cases hn : n = quotSoundName <;> simp only [hn, ite_true, ite_false] at canonicalBefore ⊢
    · exact ⟨canonicalBefore.1, canonicalBefore.2.1, canonicalBefore.2.2.mono more.names⟩
    · exact StdAxiomCanonical.mono more.names canonicalBefore
  | _ => exact yes

/-- Extract evidence from the type and the actual value. It is independent
of a future policy. The policy controls which of these facts may be used. -/
theorem support (ok : Single p t c) :
    Supports t (mode c) (fun u => ∀ q, allowed q u c → Single q u c) := by
  cases ok with
  | @assumption n U A danger l _ _ wf type =>
    have modeEq : mode (.axiomInfo n U A danger) = if danger then .unsafe else .safe := by cases danger <;> rfl
    rw [modeEq]
    exact type.support.map fun _ _ ht _ permission => .assumption permission.1 permission.2 wf ht
  | definition _ _ wf wv type body =>
    exact (type.support.both body.support).map fun _ _ h _ permission =>
      .definition permission.2.1 permission.2.2 wf wv h.1 h.2
  | proof wf wv type prop body =>
    exact (type.support.both body.support).map fun _ _ h _ _ => .proof wf wv h.1 prop h.2
  | opaqueValue _ wf wv type body =>
    exact (type.support.both body.support).map fun _ _ h _ permission =>
      .opaqueValue permission.2 wf wv h.1 h.2

theorem profile (more : Grows t u) : SameProfile t u := ⟨more.revision, more.guard⟩

theorem transport (more : Grows t u) (ok : Single p t c) (yes : allowed q u c) : Single q u c := by
  obtain ⟨_, found, use⟩ := support ok
  exact use _ (profile more) (preserved more found) _ yes

/-- Insertion proceeds at the actual prefix, including the negative read. -/
inductive InOrder (p : AxiomPolicy) : Theory → List ConstInfo → Prop
  | empty {t : Theory} : InOrder p t []
  | next {t : Theory} {c : ConstInfo} {cs : List ConstInfo} : t.env.lookup c.name = none → isQuotFamily c.name = false →
      Single p t c → InOrder p (t.append [c]) cs → InOrder p t (c :: cs)

theorem InOrder.history (done : InOrder p t cs) (prior : History p t) :
    History p (t.append cs) := by
  induction done with
  | empty => exact prior
  | next fresh clear ok _ ih => exact ih (.step prior (.single fresh clear ok))

theorem InOrder.fresh (done : InOrder p t cs) :
    (cs.map ConstInfo.name).Nodup ∧ ∀ c ∈ cs, t.env.lookup c.name = none := by
  induction done with
  | empty => exact ⟨.nil, fun _ mem => nomatch mem⟩
  | @next t c cs free _ _ _ ih =>
    have other (d : ConstInfo) (mem : d ∈ cs) : d.name ≠ c.name := by
      intro eq
      have miss : (t.env.extend c).lookup d.name = none := ih.2 _ mem
      rw [eq, Env.lookup_extend_self] at miss
      contradiction
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, ih.1⟩, ?_⟩
    · intro same
      obtain ⟨d, mem, eq⟩ := List.mem_map.mp same
      exact other _ mem eq
    · intro d mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact free
      · exact (Env.lookup_extend_ne _ _ (other d later)).symm.trans (ih.2 _ later)

theorem insert (names : (cs.map ConstInfo.name).Nodup)
    (ready : ∀ c ∈ cs, t.env.lookup c.name = none ∧ isQuotFamily c.name = false ∧ Single p t c) :
    InOrder p t cs := by
  induction cs generalizing t with
  | nil => exact .empty
  | cons c cs ih =>
    obtain ⟨free, clear, ok⟩ := ready c List.mem_cons_self
    obtain ⟨apart, rest⟩ := List.nodup_cons.mp names
    refine .next free clear ok (ih rest ?_)
    have more : Grows t (t.append [c]) :=
      grows_append (by simpa) (by simp)
    intro d mem
    obtain ⟨fresh, reserved, checked⟩ := ready d (List.mem_cons_of_mem _ mem)
    have diff : d.name ≠ c.name := fun h => apart (List.mem_map.mpr ⟨d, mem, h⟩)
    exact ⟨(Env.lookup_extend_ne _ _ diff).trans fresh, reserved,
      transport more checked (allowed_grows more (allowed_of_single checked reserved))⟩

/-- Every declaration can arrive first precisely when all of the
individual admissions hold at the cut and all publication names differ. -/
theorem all_orders :
    (∀ ds, cs.Perm ds → InOrder p t ds) ↔
    (cs.map ConstInfo.name).Nodup ∧
      ∀ c ∈ cs, t.env.lookup c.name = none ∧ isQuotFamily c.name = false ∧ Single p t c := by
  constructor
  · intro all
    refine ⟨(all _ (.refl _)).fresh.1, fun c mem => ?_⟩
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
    cases all _ List.perm_middle with
    | next fresh clear ok => exact ⟨fresh, clear, ok⟩
  · rintro ⟨distinct, ready⟩ ds perm
    exact insert ((perm.map ConstInfo.name).nodup_iff.mp distinct)
      (fun c m => ready c (perm.mem_iff.mpr m))

theorem same_theory (done : InOrder p t cs) (perm : cs.Perm ds) :
    t.append cs = t.append ds := by
  unfold Theory.append
  rw [TypedDeclStep.order_irrelevant (F := t.env) perm done.fresh.1]

/-- The permission used for reading a signature travels with that read. -/
abbrev Footprint := List (DefinitionSafety × Need)

def keeps (t : Theory) (facts : Footprint) : Prop :=
  ∀ s d, (s, d) ∈ facts → Holds t s d

def recheck (t : Theory) (laws : List Equation) (facts : Footprint) : Bool :=
  facts.all fun (s, d) => inspect t laws s d

theorem recheck_iff {laws : List Equation} {facts : Footprint} (complete : Core.Complete t laws) :
    recheck t laws facts = true ↔ keeps t facts := by
  rw [recheck, List.all_eq_true]
  constructor
  · intro ok s d found
    exact (inspect_iff complete).mp (ok (s, d) found)
  · rintro ok ⟨s, d⟩ found
    exact (inspect_iff complete).mpr (ok s d found)

theorem keep_more {facts : Footprint} (more : Grows t u) (yes : keeps t facts) : keeps u facts := by
  intro s d found
  have one : Matches t s [d] := by
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact yes _ _ found
  exact preserved more one d List.mem_cons_self

/-- There is a common finite list for all the positive facts, including
the ones beneath binders. A new policy can accept fewer declarations. -/
theorem finite_reads (checked : ∀ c ∈ cs, Single p t c) :
    ∃ facts, keeps t facts ∧ ∀ u, SameProfile t u → keeps u facts →
      ∀ q c, c ∈ cs → allowed q u c → Single q u c := by
  induction cs with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · intro _ _ h
      cases h
    · intro _ _ _ _ _ h
      cases h
  | cons c cs ih =>
    obtain ⟨first, here, deliver⟩ := support (checked _ List.mem_cons_self)
    obtain ⟨rest, prior, other⟩ := ih (fun d m => checked _ (List.mem_cons_of_mem _ m))
    refine ⟨(first.map fun n => (mode c, n)) ++ rest, ?_, ?_⟩
    · intro s d h
      rcases List.mem_append.mp h with hit | after
      · obtain ⟨n, mem, eq⟩ := List.mem_map.mp hit
        cases eq
        exact here _ mem
      · exact prior s d after
    · intro u same all q d mem permit
      rcases List.mem_cons.mp mem with rfl | later
      · exact deliver u same (fun n m => all _ _ (List.mem_append_left _ (List.mem_map_of_mem m))) q permit
      · exact other u same (fun s n m => all s n (List.mem_append_right _ m)) q _ later permit

/-- After an edit, test the positive reads, the permissions at the
destination, and the absence of each new name. These last two tests
are necessary for publication in arbitrary order, even after a hit
in every positive cache. -/
theorem reuse_iff (checked : ∀ c ∈ cs, Single p t c) :
    ∃ facts, keeps t facts ∧ ∀ u, SameProfile t u → keeps u facts → ∀ q,
      (∀ ds, cs.Perm ds → InOrder q u ds) ↔
      (cs.map ConstInfo.name).Nodup ∧ ∀ c ∈ cs, u.env.lookup c.name = none ∧ allowed q u c := by
  obtain ⟨facts, seen, again⟩ := finite_reads checked
  refine ⟨facts, seen, fun u same reads q => all_orders.trans ?_⟩
  apply and_congr_right
  intro _
  constructor
  · intro ready c mem
    obtain ⟨free, clear, typed⟩ := ready c mem
    exact ⟨free, allowed_of_single typed clear⟩
  · intro ready c mem
    obtain ⟨free, permit⟩ := ready c mem
    exact ⟨free, unreserved permit, again u same reads q c mem permit⟩

/-- For admitted inputs the resulting environment is a genuine history,
including under a change of policy. The entire resulting theory agrees
across orders. -/
theorem publish (checked : ∀ c ∈ cs, Single p t c) :
    ∃ facts, keeps t facts ∧ ∀ u, SameProfile t u → ∀ laws, Core.Complete u laws →
      recheck u laws facts = true → ∀ q, History q u → (cs.map ConstInfo.name).Nodup →
      (∀ c ∈ cs, u.env.lookup c.name = none ∧ allowed q u c) →
      ∀ ds, cs.Perm ds → History q (u.append ds) ∧ u.append ds = u.append cs := by
  obtain ⟨facts, seen, iff⟩ := reuse_iff checked
  refine ⟨facts, seen, ?_⟩
  intro u same laws table valid q history distinct eligible ds order
  have done := (iff u same ((recheck_iff table).mp valid) q).mpr ⟨distinct, eligible⟩ ds order
  exact ⟨done.history history, same_theory done order.symm⟩

/-- When the only changes are fresh extensions at fixed permissions,
no rescan of the positive facts is required. -/
theorem extensions (checked : ∀ c ∈ cs, Single p t c ∧ isQuotFamily c.name = false)
    (more : Grows t u) :
    (∀ ds, cs.Perm ds → InOrder p u ds) ↔
      (cs.map ConstInfo.name).Nodup ∧ ∀ c ∈ cs, u.env.lookup c.name = none := by
  obtain ⟨_, seen, iff⟩ := reuse_iff (p := p) (t := t) (cs := cs) (fun c m => (checked c m).1)
  refine (iff u (profile more) (keep_more more seen) p).trans (and_congr_right fun _ => ?_)
  constructor
  · exact fun h c m => (h c m).1
  · intro h c m
    obtain ⟨ok, clear⟩ := checked c m
    exact ⟨h c m, allowed_grows more (allowed_of_single ok clear)⟩

namespace Controls

open TypedDeclStep (proofIdentity)

theorem identity_ok (n : Name) : Single p t (proofIdentity n) :=
  .proof (u := .imax (.succ .zero) (.imax .zero .zero))
    (by decide) (by decide)
    (.forallEDF (.sortDF trivial trivial rfl)
      (.forallEDF (.bvar .zeroC) (.bvar (.succ .zeroC))))
    (by decide) (.lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC)))

/-- The declarations really do contain proof terms. They may share the
same proof and statement, while publication observes the two names. -/
theorem identity_pair (a b : Name) (ha : isQuotFamily a = false) (hb : isQuotFamily b = false) :
    (∀ ds, [proofIdentity a, proofIdentity b].Perm ds → InOrder p Theory.empty ds) ↔ a ≠ b := by
  rw [all_orders]
  have first : isQuotFamily (proofIdentity a).name = false := ha
  have second : isQuotFamily (proofIdentity b).name = false := hb
  have ready : ∀ c ∈ [proofIdentity a, proofIdentity b], Theory.empty.env.lookup c.name = none ∧
      isQuotFamily c.name = false ∧ Single p Theory.empty c := by
    intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨rfl, first, identity_ok _⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, second, identity_ok _⟩
  rw [and_iff_left ready]
  simp [proofIdentity, ConstInfo.name]

/-- A new entry occupies the exact address queried for freshness.
All the positive type evidence survives. -/
theorem stale_name (n : Name) (fresh : isQuotFamily n = false) :
    let u := Theory.empty.append [proofIdentity n]
    History p u ∧ Single p u (proofIdentity n) ∧ ¬ InOrder p u [proofIdentity n] := by
  intro u
  refine ⟨.step .empty (.single rfl fresh (identity_ok n)), identity_ok n, fun repeated => ?_⟩
  have used := repeated.fresh.2 _ List.mem_cons_self
  cases (Env.lookup_extend_self Env.empty (proofIdentity n)).symm.trans used

/-- Changing the policy does not invalidate formation, but can invalidate
the right to add the declaration. -/
theorem revoked :
    let c := ConstInfo.axiomInfo `ExternalAssumption 0 (.sort .zero) false
    Single {} Theory.empty c ∧
    ¬ InOrder AxiomPolicy.standard Theory.empty [c] := by
  intro c
  refine ⟨.assumption (u := .succ .zero) ?_ ?_ (by decide) (.sortDF trivial trivial rfl), ?_⟩
  · exact ⟨by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName], by simp, trivial⟩
  · intro test
    cases test
  · intro published
    cases published with
    | next _ _ proof =>
      unfold c at proof
      cases proof with
      | assumption permission =>
        have listed : `ExternalAssumption ∈ [propextName, quotSoundName, choiceName] := permission.2.2
        simp [propextName, quotSoundName, choiceName] at listed

end Controls

end Mettapedia.Languages.Lean.Spec.Revision.Independent
