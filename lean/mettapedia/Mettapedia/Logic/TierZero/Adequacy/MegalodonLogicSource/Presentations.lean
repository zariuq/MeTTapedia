module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.LeastTheory
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.ShownTerms

/-!
# When a theory of the page is the logic of an environment

`Presents environment D heads κ` collects what makes a set `D` of sequents of the page the logic of an environment.
`heads` are terms of the kernel for the symbols, and `κ` are closed terms of the page for the constants.

* What `D` contains holds in every simply typed logic of the environment. The kernel's acceptance is one of these, so
  the kernel accepts it (`Presents.accepted`).
* `D` has what the environment stores and equates the symbols with constants. So its sequents are a simply typed logic,
  too, and such a logic contains what the kernel accepts (`Presents.derives`).

Both together are the agreement, for plain terms (`Presents.agreement`). `Presents.agreement_closed` is that for a
proposition with type variables, over which the kernel quantifies in front. `presents_of_lines` is how one shows that
what a theory of the page derives presents an environment.

A simply typed term is written on the page with the terms `κ` for the constants. When the kernel computes these back to
the constants (`Returns`), every sequent and every statement of the kernel is, up to computation, one of the page
(`Presents.exists_sequent`, `Presents.exists_statement`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding (bindArgs_id)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open Mettapedia.Logic.HOL.BetaEtaConfluence (varIdx)
open Mettapedia.Logic.HOL.BetaEtaSubstitution (app_congr lam_congr imp_congr all_congr)
open GuardedPremises (Query Facts)
open FamilyFormation (Reading Equality Instances DerivesWith)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment}
  {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-- There is an interpretation of guards, so a statement about every interpretation is not empty. -/
theorem exists_interpretation (B : Frame (Constructor.signature (Terms ks) (Params d))) :
    Nonempty (GuardedPremises.Interpretation B) :=
  ⟨⟨fun Γ a => letI := Classical.decEq (PremiseValues.Item B Γ a)
      PremiseValues.Classes.equality, fun _ => none⟩⟩

/-- A theorem that follows from theorems follows from what these follow from. -/
theorem cut {D : Query Judged B → Prop} (closed : Closed D) {Γ : List (Srt d)}
    (weaken : ∀ p : T B Γ prop, D ⟨Γ, [], «theorem» p⟩ → ∀ hs, D ⟨Γ, hs, «theorem» p⟩) :
    ∀ {ms : List (T B Γ prop)} {p : T B Γ prop}, D ⟨Γ, ms.map «theorem», «theorem» p⟩ →
      ∀ {hs : Facts Judged B Γ}, (∀ m ∈ ms, D ⟨Γ, hs, «theorem» m⟩) → D ⟨Γ, hs, «theorem» p⟩
  | [], p, h, hs, _ => weaken p h hs
  | m :: _, p, h, hs, all =>
    closed.proofApp hs m p (cut closed weaken (closed.proofLam _ m p h) fun r mem => all r (.tail _ mem))
      (all m (.head _))

/-- **What holds in the kernel's logic is accepted**, when the terms for the symbols are those for their meanings. -/
theorem accepts_of_valid {g : Meanings B environment} {heads : Heads B} (agree : ∀ y, Codes (g y) (heads y))
    {Γ : List (Simple d)} {hs : List (T B (Γ.map sort) prop)} {p : T B (Γ.map sort) prop}
    (valid : Valid (Accepted environment d) g ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) :
    Accepts environment ⟨d, Γ.map reify, hs.map (write heads)⟩ (write heads p) := by
  have pures : ∀ r ∈ hs.map (mean g), Pure (a := .prop) r := fun r mem => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp mem
    exact (codes_write agree q).1
  have found := (valid.proved rfl pures).2
  have all : (hs.map (mean g)).map (erase (a := .prop)) = hs.map (write heads) :=
    List.map_map.trans (List.map_congr_left fun q _ => (codes_write agree q).2)
  have found : Accepts environment ⟨d, ((Γ.map sort).map kind).map reify, hs.map (write heads)⟩ (write heads p) :=
    (congrArg₂ (fun H t => Accepts environment ⟨d, ((Γ.map sort).map kind).map reify, H⟩ t) all
      (codes_write agree p).2).mp found
  rwa [map_kind_sort] at found

theorem exists_images {D : Query Judged B → Prop} {κ : Written B environment} {Γ : List (Simple d)} :
    ∀ {hs : List (T B (Γ.map sort) prop)} {us : List Tm}, List.Forall₂ (Shown D κ) hs us →
      ∃ ms : List (STerm environment Γ .prop), (∀ m ∈ ms, Pure m) ∧ ms.map erase = us ∧
        ∀ m ∈ ms, ∃ q ∈ hs, Same D q (onPage κ m)
  | [], [], .nil => ⟨[], by simp, rfl, by simp⟩
  | q :: hs, _ :: _, .cons one rest => by
    obtain ⟨m, codes, equal⟩ := Shown.at (α := .prop) one
    obtain ⟨ms, pures, same, images⟩ := exists_images rest
    refine ⟨m :: ms, List.forall_mem_cons.mpr ⟨codes.1, pures⟩, congrArg₂ List.cons codes.2 same,
      List.forall_mem_cons.mpr ⟨⟨q, .head _, equal⟩, fun m mem => ?_⟩⟩
    obtain ⟨r, member, related⟩ := images m mem
    exact ⟨r, .tail _ member, related⟩

/-- **What the kernel accepts is derived**, for propositions that equal simply typed ones: by every set of sequents that
has the core, the equalities and what the environment stores, and in which a theorem holds under hypotheses. -/
theorem derived_of_accepts {D : Query Judged B → Prop} {κ : Written B environment} (checked : Checked environment)
    (stores : Stores environment D κ)
    (weaken : ∀ {Γ : List (Srt d)} (p : T B Γ prop), D ⟨Γ, [], «theorem» p⟩ → ∀ hs, D ⟨Γ, hs, «theorem» p⟩)
    {Γ : List (Simple d)} {hs : List (T B (Γ.map sort) prop)} {p : T B (Γ.map sort) prop} {us : List Tm} {u : Tm}
    (all : List.Forall₂ (Shown D κ) hs us) (shown : Shown D κ p u)
    (accepted : Accepts environment ⟨d, Γ.map reify, us⟩ u) : D ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ := by
  obtain ⟨m, codes, equal⟩ := Shown.at (α := .prop) shown
  obtain ⟨ms, pures, rfl, images⟩ := exists_images all
  rw [← codes.2] at accepted
  have found := (stores.theory checked).of_accepts checked (List.forall_mem_cons.mpr ⟨codes.1, pures⟩) accepted
  refine stores.closed.conversion _ _ _ (cut stores.closed weaken found fun r mem => ?_)
    (stores.equality.symm (equal _))
  obtain ⟨n, member, rfl⟩ := List.mem_map.mp mem
  obtain ⟨q, origin, related⟩ := images n member
  exact stores.closed.conversion _ _ _ (stores.closed.hypothesis (List.mem_map_of_mem origin)) (related _)

/-! ## The logic of an environment -/

/-- **The sequents in `D` are the logic of the environment**, for the terms `heads` of the kernel for the symbols and
the closed terms `κ` for the constants. -/
structure Presents (environment : Environment) (D : Query Judged B → Prop) (heads : Heads B)
    (κ : Written B environment) : Prop where
  checked : Checked environment
  /-- The symbols have meanings, for which `heads` are the kernel's terms, such that what `D` contains holds in every
  simply typed logic of the environment. -/
  sound : ∃ g : Meanings B environment, (∀ y, Codes (g y) (heads y)) ∧
    ∀ {E : Sequents environment d}, Theory environment E → ∀ q, D q → Valid E g q
  /-- The core, the equalities, and the definitions and known theorems of the environment. -/
  stores : Stores environment D κ
  /-- A theorem holds under hypotheses. -/
  weaken : ∀ {Γ : List (Srt d)} (p : T B Γ prop), D ⟨Γ, [], «theorem» p⟩ → ∀ hs, D ⟨Γ, hs, «theorem» p⟩
  /-- The symbols equal simply typed terms, for which `heads` are the kernel's terms. -/
  symbols : ShownSymbols D κ heads

/-- **What a theory of the page derives is the logic of the environment**, when its further lines and inferences hold in
every simply typed logic of the environment and give what the environment stores. The further lines have no premises,
and the further inferences hold in every context when they hold in one (`Stable`). -/
theorem presents_of_lines {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
    {lines : List (Reading (extension ks rs))}
    (read : FamilyFormation.readings (extension ks rs) = .ok (inferences ++ lines))
    (unconditional : ∀ r ∈ lines, r.body.1 = []) {I : Instances Judged B}
    (stable : ∀ {D : Query Judged B → Prop}, I.Holds D → I.Holds (Stable D)) {C : GuardedPremises.Interpretation B}
    {heads : Heads B} {κ : Written B environment} (checked : Checked environment) {g : Meanings B environment}
    (agree : ∀ y, Codes (g y) (heads y))
    (holds : ∀ {E : Sequents environment d}, Theory environment E →
      (∀ r ∈ lines, r.Holds B C (Valid E g)) ∧ I.Holds (Valid E g))
    (stores : ∀ {D : Query Judged B → Prop}, Closed D → (∀ r ∈ lines, r.Holds B C D) → I.Holds D →
      Stores environment D κ)
    (symbols : ∀ {D : Query Judged B → Prop}, Equality (js := judgments) D → ShownSymbols D κ heads) :
    Presents environment (DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I) heads κ := by
  obtain ⟨closed, within, further⟩ := derives_closed (C := C) read I
  have stored := stores closed within further
  refine ⟨checked, ⟨g, agree, fun theory q derived => ?_⟩, stored, fun {Γ} p derived hs => ?_, symbols stored.equality⟩
  · exact sound theory (fun y => (agree y).1) read (holds theory).1 (holds theory).2 derived
  · have found := derives_stable read unconditional stable derived Γ (fun _ x => .var x) hs fun _ mem => nomatch mem
    exact (congrArg (fun j => DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I ⟨Γ, hs, j⟩)
      (congrArg (HypotheticalJudgments.JudgmentAt.mk _) (bindArgs_id _))).mp found

namespace Presents
variable {D : Query Judged B → Prop} {heads : Heads B} {κ : Written B environment}
  (presents : Presents environment D heads κ) {Γ : List (Simple d)}
include presents

/-- **What is derived is accepted**, for all terms. -/
theorem accepted {hs : List (T B (Γ.map sort) prop)} {p : T B (Γ.map sort) prop}
    (derived : D ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) :
    Accepts environment ⟨d, Γ.map reify, hs.map (write heads)⟩ (write heads p) := by
  obtain ⟨g, agree, sound⟩ := presents.sound
  exact accepts_of_valid agree (sound (accepted_theory presents.checked) _ derived)

/-- The simply typed logic of `D`. -/
theorem theory : Theory environment fun Δ hs s =>
    D ⟨Δ.map sort, (hs.map (onPage κ)).map «theorem», «theorem» (onPage κ s)⟩ :=
  presents.stores.theory presents.checked

/-- **What the kernel accepts is derived**, for plain terms. -/
theorem derives {hs : List (T B (Γ.map sort) prop)} {p : T B (Γ.map sort) prop} (plain : ∀ q ∈ p :: hs, Plain q)
    (accepted : Accepts environment ⟨d, Γ.map reify, hs.map (write heads)⟩ (write heads p)) :
    D ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ := by
  have shown (q : T B (Γ.map sort) prop) (mem : q ∈ p :: hs) : Shown D κ q (write heads q) :=
    shown presents.stores.equality presents.stores.closed presents.symbols q (plain q mem)
  exact derived_of_accepts presents.checked presents.stores presents.weaken
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun q mem => shown q (.tail _ mem)))
    (shown p (.head _)) accepted

/-- **`D` contains a sequent exactly when the kernel accepts it.** -/
theorem agreement (hs : List (T B (Γ.map sort) prop)) (p : T B (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    D ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
      Accepts environment ⟨d, Γ.map reify, hs.map (write heads)⟩ (write heads p) :=
  ⟨presents.accepted, presents.derives plain⟩

/-- **Polymorphic theorems.** `D` contains a closed proposition with `d` type variables exactly when the kernel's
checker accepts a proof of it with `d` type quantifiers in front. -/
theorem agreement_proof (p : T B [] prop) (plain : Plain p) :
    D ⟨[], [], «theorem» p⟩ ↔ HasProof environment (typeAlls d (write heads p)) := by
  obtain ⟨closed, equality, -, -⟩ := presents.stores
  constructor
  · intro derived
    exact hasProof_of_accepts (presents.accepted (Γ := []) (hs := []) derived).typeAlls
  · rintro ⟨fuel, proof, arguments, accepted⟩
    obtain ⟨m, codes, equal⟩ := Shown.at (Δ := []) (α := .prop) (shown equality closed presents.symbols p plain)
    have found := presents.theory.of_checkProof presents.checked (reads_erase codes.1) arguments
      ((congrArg (fun t => checkProof environment fuel 0 [] [] proof (typeAlls d t) = true) codes.2).mpr accepted)
    exact closed.conversion _ _ _ found (equality.symm (equal _))

/-- It does so exactly when the kernel accepts the quantified proposition by the inferences of the checking file. -/
theorem agreement_closed (p : T B [] prop) (plain : Plain p) :
    D ⟨[], [], «theorem» p⟩ ↔ Accepts environment ⟨0, [], []⟩ (typeAlls d (write heads p)) :=
  ⟨fun derived => (presents.accepted (Γ := []) (hs := []) derived).typeAlls,
    fun accepted => (presents.agreement_proof p plain).mpr (hasProof_of_accepts accepted)⟩
end Presents

/-! ## Every statement of the kernel -/

/-- **The terms for the constants stand for them**: they are plain, and the kernel's terms for them are convertible to
the constants. -/
def Returns (heads : Heads B) (κ : Written B environment) : Prop :=
  ∀ (Δ : Ctx (Fin d ⊕ Nat)) {a : Simple d} (c : Constant environment a),
    Plain (onPage κ (.const c : STerm environment Δ a)) ∧ ∃ n : STerm environment Δ a,
      Codes n (write heads (onPage κ (.const c : STerm environment Δ a))) ∧ BetaEtaConv n (.const c)

theorem index_pvar : ∀ {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (v : HOL.Var Δ a), index (pvar v) = varIdx v
  | _, _, .vz => rfl
  | _, _, .vs v => congrArg (· + 1) (index_pvar v)

section
variable {heads : Heads B} {κ : Written B environment} (returns : Returns heads κ)
include returns

/-- **A term as it is written on the page has the kernel's term of a term that is convertible to it.** -/
theorem write_onPage : ∀ {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (m : STerm environment Δ a), Pure m →
    ∃ n : STerm environment Δ a, Codes n (write heads (onPage κ m)) ∧ BetaEtaConv n m
  | _, _, .var v, _ => ⟨.var v, ⟨trivial, congrArg Tm.db (index_pvar v).symm⟩, .refl _⟩
  | Δ, _, .const c, _ => (returns Δ c).2
  | _, _, .app f x, pure => by
    obtain ⟨f', codes, one⟩ := write_onPage f pure.1
    obtain ⟨x', codes', two⟩ := write_onPage x pure.2
    exact ⟨.app f' x', ⟨⟨codes.1, codes'.1⟩, congrArg₂ Tm.app codes.2 codes'.2⟩, app_congr one two⟩
  | _, _, .lam (σ := b) t, pure => by
    obtain ⟨t', codes, one⟩ := write_onPage t pure
    exact ⟨.lam t', ⟨codes.1, congrArg₂ Tm.lam (congrArg reify (kind_sort b).symm) codes.2⟩, lam_congr one⟩
  | _, _, .imp p q, pure => by
    obtain ⟨p', codes, one⟩ := write_onPage p pure.1
    obtain ⟨q', codes', two⟩ := write_onPage q pure.2
    exact ⟨.imp p' q', ⟨⟨codes.1, codes'.1⟩, congrArg₂ Tm.imp codes.2 codes'.2⟩, imp_congr one two⟩
  | _, _, .all (σ := b) p, pure => by
    obtain ⟨p', codes, one⟩ := write_onPage p pure
    exact ⟨.all p', ⟨codes.1, congrArg₂ Tm.all (congrArg reify (kind_sort b).symm) codes.2⟩, all_congr one⟩

/-- **A simply typed term is written on the page as a plain one.** -/
theorem plain_onPage : ∀ {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (m : STerm environment Δ a), Pure m →
    Plain (onPage κ m)
  | _, _, .var v, _ => ⟨[], rfl, by simp⟩
  | Δ, _, .const c, _ => (returns Δ c).1
  | _, _, .app f x, pure =>
    plain_Ap.mpr ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, plain_onPage f pure.1, plain_onPage x pure.2⟩
  | _, _, .lam t, pure => plain_Lam.mpr ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, plain_onPage t pure⟩
  | _, _, .imp p q, pure => plain_Imp.mpr ⟨plain_onPage p pure.1, plain_onPage q pure.2⟩
  | _, _, .all p, pure => plain_All.mpr ⟨⟨_, rfl⟩, plain_onPage p pure⟩

variable (checked : Checked environment)
include checked

/-- A term of the kernel and its reading, written on the page, have the same normal form. -/
theorem sameNormal_onPage {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {t : Tm} {m : STerm environment Δ a}
    (reads : Reads environment (generic d) [] t m) : SameNormal environment (write heads (onPage κ m)) t := by
  obtain ⟨n, codes, conv⟩ := write_onPage returns m reads.pure
  have same := sameNormal_of_conv checked (reads_erase codes.1) reads (expand_conv conv)
  rwa [codes.2] at same

/-- **Every proposition of the kernel is one of the page**, up to computation. -/
theorem exists_proposition {Γ : List (Simple d)} {t : Tm}
    (typed : inferTerm environment d (Γ.map reify) t = some .prop) :
    ∃ p : T B (Γ.map sort) prop, Plain p ∧ SameNormal environment (write heads p) t := by
  obtain ⟨m, reads⟩ := exists_reading_generic (a := .prop) checked.types typed
  exact ⟨onPage κ m, plain_onPage returns m reads.pure, sameNormal_onPage returns checked reads⟩

theorem exists_propositions {Γ : List (Simple d)} : ∀ {H : List Tm},
    (∀ t ∈ H, inferTerm environment d (Γ.map reify) t = some .prop) →
      ∃ hs : List (T B (Γ.map sort) prop), (∀ q ∈ hs, Plain q) ∧
        List.Forall₂ (SameNormal environment) (hs.map (write heads)) H
  | [], _ => ⟨[], by simp, .nil⟩
  | t :: H, typed => by
    obtain ⟨p, plain, same⟩ := exists_proposition returns checked (typed t (.head _))
    obtain ⟨hs, plains, sames⟩ := exists_propositions fun t mem => typed t (.tail _ mem)
    exact ⟨p :: hs, List.forall_mem_cons.mpr ⟨plain, plains⟩, .cons same sames⟩
end

/-- **A simply typed proposition whose form on the page is derived holds in every simply typed logic of the
environment.** -/
theorem Presents.holds {D : Query Judged B → Prop} {heads : Heads B} {κ : Written B environment}
    (presents : Presents environment D heads κ) (returns : Returns heads κ) {E : Sequents environment d}
    (theory : Theory environment E) {s : ClosedTerm (Constant environment) .prop} (pure : Pure s)
    (derived : D ⟨[], [], «theorem» (onPage κ s)⟩) : E [] [] s := by
  obtain ⟨n, codes, conv⟩ := write_onPage returns s pure
  have accepted : Accepts environment ⟨d, [], []⟩ (erase n) :=
    (congrArg (Accepts environment ⟨d, [], []⟩) codes.2).mpr (presents.accepted (Γ := []) (hs := []) derived)
  have found := theory.of_accepts presents.checked (Δ := []) (hs := []) (by simpa using codes.1) accepted
  exact theory.conversion pure found (expand_conv conv)

namespace Presents
variable {ι : Sort*} {D : ι → Query Judged B → Prop} {heads : Heads B} {κ : Written B environment}
  (presents : ∀ i, Presents environment (D i) heads κ) (returns : Returns heads κ) (checked : Checked environment)
include presents returns checked

/-- **Every sequent of the kernel can be asked of the page.** For propositions `q` and `H` in a context of plain types
there is a sequent of the page with the same normal forms, and each of the sets contains it exactly when the kernel
accepts `q` from `H`. -/
theorem exists_sequent {Θ : List Tp} {H : List Tm} {q : Tm} (types : ∀ a ∈ Θ, a.plainWellFormed d = true)
    (typed : ∀ t ∈ q :: H, inferTerm environment d Θ t = some .prop) :
    ∃ (Γ : List (Simple d)) (hs : List (T B (Γ.map sort) prop)) (p : T B (Γ.map sort) prop), Γ.map reify = Θ ∧
      (∀ r ∈ p :: hs, Plain r) ∧ SameNormal environment (write heads p) q ∧
        List.Forall₂ (SameNormal environment) (hs.map (write heads)) H ∧
          ∀ i, D i ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔ Accepts environment ⟨d, Θ, H⟩ q := by
  obtain ⟨Γ, rfl⟩ := exists_types types
  obtain ⟨p, plain, same⟩ := exists_proposition returns checked (typed q (.head _))
  obtain ⟨hs, plains, sames⟩ := exists_propositions returns checked fun t mem => typed t (.tail _ mem)
  have all := List.forall_mem_cons.mpr ⟨plain, plains⟩
  exact ⟨Γ, hs, p, rfl, all, same, sames, fun i =>
    ((presents i).agreement hs p all).trans (accepts_congr same sames)⟩

/-- **Every statement of the kernel can be asked of the page**: a closed proposition `r` with `d` type variables, with
the quantifiers over these in front. There is a proposition of the page with the same normal form. Each of the sets
contains it exactly when the checker accepts a proof of `r`, and exactly when the kernel accepts `r` by the inferences
of the checking file. -/
theorem exists_statement {r : Tm} (typed : inferTerm environment d [] r = some .prop) :
    ∃ q : T B [] prop, Plain q ∧ SameNormal environment (typeAlls d (write heads q)) (typeAlls d r) ∧
      ∀ i, (D i ⟨[], [], «theorem» q⟩ ↔ HasProof environment (typeAlls d r)) ∧
        (D i ⟨[], [], «theorem» q⟩ ↔ Accepts environment ⟨0, [], []⟩ (typeAlls d r)) := by
  obtain ⟨m, reads⟩ := exists_reading_generic (Δ := []) (a := .prop) checked.types typed
  have plain := plain_onPage returns m reads.pure
  have same := (sameNormal_onPage returns checked reads).typeAlls d
  refine ⟨onPage κ m, plain, same, fun i => ?_⟩
  have accepts := ((presents i).agreement_closed _ plain).trans (accepts_congr same .nil)
  refine ⟨⟨fun derived => hasProof_of_accepts (accepts.mp derived), ?_⟩, accepts⟩
  rintro ⟨fuel, proof, arguments, accepted⟩
  exact (presents i).theory.of_checkProof checked reads arguments accepted
end Presents

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
