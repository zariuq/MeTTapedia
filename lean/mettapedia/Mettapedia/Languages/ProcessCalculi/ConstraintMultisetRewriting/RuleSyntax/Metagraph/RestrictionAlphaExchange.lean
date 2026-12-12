module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerExchange

/-! # Unconditional alpha-modulo transport and fresh-name interchange on the restriction host
`FreshExchangeControls.capture_breaks_literal_substitute_commutation` proves that
`CaptureFree` (`z ∉ P.boundNames`) is strictly necessary for literal commutation
`act e (P.substitute y z) = (act e P).substitute (e y) (e z)` whenever capture-avoiding
substitution invokes `freshFor`.

In locally nameless `piToPattern`, however, bound names are de Bruijn indices, so
`piToPattern (act e (P.substitute y z)) = piToPattern ((act e P).substitute (e y) (e z))`
holds unconditionally — even when capture avoidance triggers. This lifts nominal
transport and fresh-name interchange of restriction issuances to all free-name-fresh
allocations (even when an issued name collides with an inner bound name of a process),
preserving `Sound`, `Related`, `HoldsResidue`, and `potential`. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionAlphaExchange
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Restriction
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir rule naming Enumerates stateOf)
open RestrictionNameAction (act occurrences free)
open RestrictionLedgerAction (World moved)
open RestrictionLedgerExchange (issuance issuance_admits mem_present_issuance)

/-! ## Unconditional locally nameless equivariance of capture-avoiding substitution -/

theorem piToPattern_act_substitute (e : Equiv.Perm Name) (P : Process) (y z : Name) :
    piToPattern (act e (P.substitute y z)) = piToPattern ((act e P).substitute (e y) (e z)) := by
  rw [RestrictionNameAction.translation, piToPattern_substitute, piToPattern_substitute,
    RestrictionNameAction.translation,
    applySubst_single_eq_mapFVars y z (piToPattern P) (piToPattern_noExplicitSubst P),
    applySubst_single_eq_mapFVars (e y) (e z) _
      (by rw [noExplicitSubst_mapFVars]; exact piToPattern_noExplicitSubst P),
    mapFVars_mapFVars, mapFVars_mapFVars]
  apply mapFVars_congr
  intro a _
  by_cases hay : a = y <;> simp [hay, e.injective.eq_iff]

theorem key_act_substitute (e : Equiv.Perm Name) (P : Process) (y z : Name) :
    key (act e (P.substitute y z)) = key ((act e P).substitute (e y) (e z)) := by
  unfold key
  rw [piToPattern_act_substitute]

theorem freeNames_act_substitute (e : Equiv.Perm Name) (P : Process) (y z : Name) :
    (act e (P.substitute y z)).freeNames = ((act e P).substitute (e y) (e z)).freeNames := by
  ext n
  obtain ⟨a, rfl⟩ := e.surjective n
  rw [free, Process.substitute_freeNames_eq, Process.substitute_freeNames_eq]
  simp only [Finset.mem_image, Process.replaceName]
  constructor
  · rintro ⟨b, hb, hEq⟩
    refine ⟨e b, (free e P b).mpr hb, ?_⟩
    by_cases hby : b = y <;> simp [hby, e.injective.eq_iff] at hEq ⊢ <;> exact hEq
  · rintro ⟨c, hc, hEq⟩
    obtain ⟨b, rfl⟩ := e.surjective c
    refine ⟨b, (free e P b).mp hc, ?_⟩
    by_cases hby : b = y <;> simp [hby, e.injective.eq_iff] at hEq ⊢ <;> exact hEq

theorem heat_act (e : Equiv.Perm Name) (P : Process) : heat (act e P) = heat P := by
  induction P <;> simp_all [act, heat]

theorem heat_act_substitute (e : Equiv.Perm Name) (P : Process) (y z : Name) :
    heat (act e (P.substitute y z)) = heat ((act e P).substitute (e y) (e z)) := by
  rw [heat_act, heat_substitute, heat_substitute, heat_act]

theorem replicationFree_act_substitute (e : Equiv.Perm Name) (P : Process) (y z : Name) :
    replicationFree (act e (P.substitute y z)) = replicationFree ((act e P).substitute (e y) (e z)) := by
  rw [RestrictionNameAction.replication, replicationFree_substitute, replicationFree_substitute,
    RestrictionNameAction.replication]

theorem piToPattern_act_of_fixed (e : Equiv.Perm Name) (P : Process)
    (fix : ∀ a ∈ P.freeNames, e a = a) :
    piToPattern (act e P) = piToPattern P := by
  rw [RestrictionNameAction.translation]
  exact (mapFVars_congr (g := id) (piToPattern P)
    (fun n hn => fix n ((freeVars_piToPattern P n).mp hn))).trans (mapFVars_id _)

theorem freeNames_eq_of_piToPattern_eq {P Q : Process} (h : piToPattern P = piToPattern Q) :
    P.freeNames = Q.freeNames := by
  ext n
  rw [← freeVars_piToPattern P n, ← freeVars_piToPattern Q n, h]

/-! ## Alpha-equivalence on sound restriction worlds -/

private theorem forall₂_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    (f : α → γ) (g : β → δ) (hfg : ∀ a b, R a b → S (f a) (g b)) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → List.Forall₂ S (xs.map f) (ys.map g)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h rest => .cons (hfg _ _ h) (forall₂_map f g hfg rest)

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {a : α}, a ∈ xs → ∃ b ∈ ys, R a b
  | [], [], .nil, _, ha => by cases ha
  | _ :: _, _ :: _, .cons h rest, _, ha => by
    rcases List.mem_cons.mp ha with rfl | tail
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem_right rest tail
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {b : β}, b ∈ ys → ∃ a ∈ xs, R a b
  | [], [], .nil, _, hb => by cases hb
  | _ :: _, _ :: _, .cons h rest, _, hb => by
    rcases List.mem_cons.mp hb with rfl | tail
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_left rest tail
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ → List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h rest, h2 => .cons h (forall₂_append rest h2)

private theorem piToPattern_parList_congr :
    ∀ {ps qs : List Process}, List.Forall₂ (fun p q => piToPattern p = piToPattern q) ps qs →
      piToPattern (parList ps) = piToPattern (parList qs)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hp rest => by
    simp only [parList, piToPattern, hp, piToPattern_parList_congr rest]

private theorem piToPattern_nuList_congr (ns : List Name) {P Q : Process}
    (h : piToPattern P = piToPattern Q) :
    piToPattern (nuList ns P) = piToPattern (nuList ns Q) := by
  induction ns with
  | nil => exact h
  | cons n ns ih => simp only [nuList, piToPattern, ih]

private theorem sum_heat_congr :
    ∀ {os₁ os₂ : List (Occ Process)},
      List.Forall₂ (fun o₁ o₂ => piToPattern o₁.1 = piToPattern o₂.1 ∧ heat o₁.1 = heat o₂.1) os₁ os₂ →
      (os₁.map fun o => heat o.1).sum = (os₂.map fun o => heat o.1).sum
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h rest => by
    simp only [List.map_cons, List.sum_cons, h.2, sum_heat_congr rest]

/-- Two sound restriction worlds agree up to bound-variable spellings on their
atoms when they share the same ledger, mention the same hidden names (including
historical equations), and have a bijection on present occurrences preserving
`piToPattern` and `heat`. -/
structure AlphaWorld (F : Finset Name) (s t : World) : Prop where
  soundLeft : Sound F s
  soundRight : Sound F t
  ledger : s.2 = t.2
  mentioned : ∀ n, n ∈ (naming (hidden F)).state s.1 ↔ n ∈ (naming (hidden F)).state t.1
  presentRel : ∃ os₁ os₂ : List (Occ Process),
    os₁.Nodup ∧ (∀ o, o ∈ os₁ ↔ o ∈ s.1.present) ∧
    os₂.Nodup ∧ (∀ o, o ∈ os₂ ↔ o ∈ t.1.present) ∧
    List.Forall₂ (fun o₁ o₂ => piToPattern o₁.1 = piToPattern o₂.1 ∧ heat o₁.1 = heat o₂.1) os₁ os₂

theorem AlphaWorld.refl {F : Finset Name} {s : World} (hs : Sound F s) : AlphaWorld F s s := by
  refine ⟨hs, hs, rfl, fun _ => Iff.rfl, s.1.present.toList, s.1.present.toList,
    Finset.nodup_toList _, fun _ => Finset.mem_toList,
    Finset.nodup_toList _, fun _ => Finset.mem_toList,
    List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩⟩

theorem AlphaWorld.symm {F : Finset Name} {s t : World} (h : AlphaWorld F s t) : AlphaWorld F t s := by
  obtain ⟨os₁, os₂, nd₁, mem₁, nd₂, mem₂, rel⟩ := h.presentRel
  exact ⟨h.soundRight, h.soundLeft, h.ledger.symm, fun n => (h.mentioned n).symm,
    os₂, os₁, nd₂, mem₂, nd₁, mem₁, rel.flip.imp fun _ _ ⟨hp, hh⟩ => ⟨hp.symm, hh.symm⟩⟩

theorem AlphaWorld.related_iff {F : Finset Name} {s t : World} (h : AlphaWorld F s t) (a : Pattern) :
    Related F a s ↔ Related F a t := by
  obtain ⟨os₁, os₂, nd₁, mem₁, nd₂, mem₂, rel⟩ := h.presentRel
  have hKeyEq : ∀ ns : List Name, key (readback ns os₁) = key (readback ns os₂) := fun ns => by
    unfold key readback
    rw [piToPattern_nuList_congr ns (piToPattern_parList_congr (forall₂_map Prod.fst Prod.fst (fun _ _ x => x.1) rel))]
  constructor
  · intro r1
    obtain ⟨ns, os, enum, obs⟩ := r1.shows
    have enum₁ : Enumerates s ns os₁ := ⟨enum.names_nodup, enum.mem_names, nd₁, mem₁⟩
    have enum₂ : Enumerates t ns os₂ :=
      ⟨enum.names_nodup, fun n => (enum.mem_names n).trans (h.ledger ▸ Iff.rfl), nd₂, mem₂⟩
    refine ⟨h.soundRight, ns, os₂, enum₂, ?_⟩
    rw [← hKeyEq ns, ← obs]
    exact key_eq_of_congruent (readback_congruent enum₁ enum)
  · intro r2
    obtain ⟨ns, os, enum, obs⟩ := r2.shows
    have enum₂ : Enumerates t ns os₂ := ⟨enum.names_nodup, enum.mem_names, nd₂, mem₂⟩
    have enum₁ : Enumerates s ns os₁ :=
      ⟨enum.names_nodup, fun n => (enum.mem_names n).trans (h.ledger ▸ Iff.rfl), nd₁, mem₁⟩
    refine ⟨h.soundLeft, ns, os₁, enum₁, ?_⟩
    rw [hKeyEq ns, ← obs]
    exact key_eq_of_congruent (readback_congruent enum₂ enum)

theorem AlphaWorld.residue_iff {F : Finset Name} {s t : World} (h : AlphaWorld F s t)
    {a : Pattern} (r : Related F a s) :
    HoldsResidue (Related F) LedgerPart a s ↔ HoldsResidue (Related F) LedgerPart a t := by
  rw [ledger_residue_iff r, ledger_residue_iff ((h.related_iff a).mp r)]
  constructor
  · rintro ⟨n, hin, hnot⟩
    exact ⟨n, h.ledger ▸ hin, fun hm => hnot ((h.mentioned n).mpr hm)⟩
  · rintro ⟨n, hin, hnot⟩
    exact ⟨n, h.ledger.symm ▸ hin, fun hm => hnot ((h.mentioned n).mp hm)⟩

theorem AlphaWorld.potential_eq {F : Finset Name} {s t : World} (h : AlphaWorld F s t) :
    potential s = potential t := by
  obtain ⟨os₁, os₂, nd₁, mem₁, nd₂, mem₂, rel⟩ := h.presentRel
  have h1 : s.1.present = os₁.toFinset := Finset.ext fun o => by rw [List.mem_toFinset]; exact (mem₁ o).symm
  have h2 : t.1.present = os₂.toFinset := Finset.ext fun o => by rw [List.mem_toFinset]; exact (mem₂ o).symm
  rw [potential_eq_sum, potential_eq_sum, h1, h2,
    List.sum_toFinset _ nd₁, List.sum_toFinset _ nd₂]
  exact sum_heat_congr rel

/-! ## Unconditional step transport for all four π-calculus rules -/

private theorem moved_step_alpha_helper {F : Finset Name} (e : Equiv.Perm Name)
    (fix : NameAlignment.Fixes e F) {s : World} (sound : Sound F s)
    {f f' : Fir Process × List Name}
    (adm : (store F).Admits (s := s) f) (adm' : (store F).Admits (s := moved e s) f')
    (hFresh : f'.2 = f.2.map e)
    (hTaken : f'.1.selection.taken = f.1.selection.taken.map (occurrences e))
    (hMadeRel : List.Forall₂ (fun o₁ o₂ => piToPattern o₁.1 = piToPattern o₂.1 ∧ heat o₁.1 = heat o₂.1)
      (f.1.selection.made.map (occurrences e)) f'.1.selection.made) :
    AlphaWorld F (moved e ((store F).result (s := s) f adm))
      ((store F).result (s := moved e s) f' adm') := by
  let r₁ := (store F).result (s := s) f adm
  let r₂ := (store F).result (s := moved e s) f' adm'
  have s₁ : Sound F (moved e r₁) := RestrictionLedgerAction.sound e F fix (sound_after sound adm)
  have s₂ : Sound F r₂ := sound_after (RestrictionLedgerAction.sound e F fix sound) adm'
  have hLed : (moved e r₁).2 = r₂.2 := by
    ext n
    obtain ⟨a, rfl⟩ := e.surjective n
    rw [RestrictionLedgerAction.issued, Ledger.ledger_after adm, Ledger.ledger_after adm',
      RestrictionLedgerAction.issued, hFresh]
    simp [e.injective.eq_iff]
  have hFreeSame : ∀ {o₁ o₂ : Occ Process}, piToPattern o₁.1 = piToPattern o₂.1 →
      ∀ n, n ∈ Restriction.hidden F o₁.1 ↔ n ∈ Restriction.hidden F o₂.1 := fun hp n => by
    have hfn := freeNames_eq_of_piToPattern_eq hp
    simp only [Restriction.hidden, Set.mem_ofPred_eq, hfn]
  have hPresMent : ∀ n, (∃ o ∈ (moved e r₁).1.present, n ∈ Restriction.hidden F o.1) ↔
      (∃ o ∈ r₂.1.present, n ∈ Restriction.hidden F o.1) := by
    intro n
    constructor
    · rintro ⟨o, ho, hn⟩
      obtain ⟨a, rfl⟩ := (occurrences e).surjective o
      rw [RestrictionLedgerAction.present, Ledger.mem_present_after adm] at ho
      rcases ho with ⟨hInS, hNotTaken⟩ | hMade
      · refine ⟨occurrences e a,
          (Ledger.mem_present_after adm').mpr (Or.inl ⟨(RestrictionLedgerAction.present e s a).mpr hInS, ?_⟩), hn⟩
        rw [hTaken]; simp [(occurrences e).injective.eq_iff, hNotTaken]
      · have hMemM : occurrences e a ∈ f.1.selection.made.map (occurrences e) := List.mem_map_of_mem hMade
        obtain ⟨b, hb, hrel⟩ := forall₂_mem_right hMadeRel hMemM
        exact ⟨b, (Ledger.mem_present_after adm').mpr (Or.inr hb), (hFreeSame hrel.1 n).mp hn⟩
    · rintro ⟨b, hb, hn⟩
      rw [Ledger.mem_present_after adm'] at hb
      rcases hb with ⟨hInMS, hNotTaken⟩ | hMade
      · obtain ⟨a, rfl⟩ := (occurrences e).surjective b
        refine ⟨occurrences e a, (RestrictionLedgerAction.present e r₁ a).mpr
          ((Ledger.mem_present_after adm).mpr (Or.inl ⟨(RestrictionLedgerAction.present e s a).mp hInMS, ?_⟩)), hn⟩
        intro hT; exact hNotTaken (hTaken ▸ List.mem_map_of_mem hT)
      · obtain ⟨a, ha, hrel⟩ := forall₂_mem_left hMadeRel hMade
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
        exact ⟨occurrences e a₀, (RestrictionLedgerAction.present e r₁ a₀).mpr
          ((Ledger.mem_present_after adm).mpr (Or.inr ha₀)), (hFreeSame hrel.1 n).mpr hn⟩
  have hEqMent : ∀ n, (∃ p ∈ (moved e r₁).1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ↔
      (∃ p ∈ r₂.1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) := by
    have noRead₁ : f.1.rule.read = [] := by
      rcases adm.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;> simp [hr, rule]
    have noTell₁ : f.1.rule.tell = [] := by
      rcases adm.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;> simp [hr, rule]
    have noRead₂ : f'.1.rule.read = [] := by
      rcases adm'.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;> simp [hr, rule]
    have noTell₂ : f'.1.rule.tell = [] := by
      rcases adm'.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;> simp [hr, rule]
    have hEqSame : (moved e r₁).1.equations = r₂.1.equations := by
      have hTake₁ := Ledger.taken_labels adm
      have hTake₂ := Ledger.taken_labels adm'
      have selRead₁ : f.1.selection.read = [] := by
        have hlen := (Ledger.valid_of adm).read_length; rw [noRead₁, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have selRead₂ : f'.1.selection.read = [] := by
        have hlen := (Ledger.valid_of adm').read_length; rw [noRead₂, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      change (((s.1.equations ++ Selection.equations Prod.fst f.1.rule.take f.1.selection.taken) ++
          Selection.equations Prod.fst f.1.rule.read f.1.selection.read) ++ f.1.rule.tell).map
          (fun p => (act e p.1, act e p.2)) =
        (((moved e s).1.equations ++ Selection.equations Prod.fst f'.1.rule.take f'.1.selection.taken) ++
          Selection.equations Prod.fst f'.1.rule.read f'.1.selection.read) ++ f'.1.rule.tell
      simp only [moved, noRead₁, noTell₁, noRead₂, noTell₂, selRead₁, selRead₂,
        Selection.equations, List.zipWith_nil_left, List.append_nil, List.map_append]
      congr 1
      rw [← hTake₁, ← hTake₂, hTaken]
      generalize f.1.selection.taken = ts
      induction ts with
      | nil => simp
      | cons o os ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, occurrences, RestrictionNameAction.processes]
        exact congrArg₂ List.cons rfl ih
    intro n; rw [hEqSame]
  have hMent : ∀ n, n ∈ (naming (hidden F)).state (moved e r₁).1 ↔ n ∈ (naming (hidden F)).state r₂.1 := fun n => by
    change ((∃ p ∈ (moved e r₁).1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ∨
        ∃ o ∈ (moved e r₁).1.present, n ∈ Restriction.hidden F o.1) ↔
      ((∃ p ∈ r₂.1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ∨
        ∃ o ∈ r₂.1.present, n ∈ Restriction.hidden F o.1)
    exact or_congr (hEqMent n) (hPresMent n)
  let baseList := s.1.present.toList.filter (fun o => decide (o ∉ f.1.selection.taken))
  let os₁ := f.1.selection.made.map (occurrences e) ++ baseList.map (occurrences e)
  let os₂ := f'.1.selection.made ++ baseList.map (occurrences e)
  have hBaseNodup : baseList.Nodup := (Finset.nodup_toList _).filter _
  have hDisj₁ : ∀ x ∈ f.1.selection.made.map (occurrences e), ∀ y ∈ baseList.map (occurrences e), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hy
    have hab : a = b := (occurrences e).injective hEq.symm
    subst hab
    have hbIn : a ∈ s.1.present := Finset.mem_toList.mp (List.mem_filter.mp hb).1
    exact Ledger.made_absent adm ha hbIn
  have hDisj₂ : ∀ x ∈ f'.1.selection.made, ∀ y ∈ baseList.map (occurrences e), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have hbIn : b ∈ s.1.present := Finset.mem_toList.mp (List.mem_filter.mp hb).1
    exact Ledger.made_absent adm' hx ((RestrictionLedgerAction.present e s b).mpr hbIn)
  refine ⟨s₁, s₂, hLed, hMent, os₁, os₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨(Ledger.valid_of adm).output_distinct.map (occurrences e).injective,
      hBaseNodup.map (occurrences e).injective, hDisj₁⟩
  · intro o
    obtain ⟨a, rfl⟩ := (occurrences e).surjective o
    rw [RestrictionLedgerAction.present, Ledger.mem_present_after adm]
    simp only [os₁, baseList, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
      decide_eq_true_eq, (occurrences e).injective.eq_iff, exists_eq_right]
    tauto
  · exact List.nodup_append.mpr ⟨(Ledger.valid_of adm').output_distinct,
      hBaseNodup.map (occurrences e).injective, hDisj₂⟩
  · intro o
    obtain ⟨a, rfl⟩ := (occurrences e).surjective o
    rw [Ledger.mem_present_after adm', RestrictionLedgerAction.present, hTaken]
    simp only [os₂, baseList, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
      decide_eq_true_eq, (occurrences e).injective.eq_iff, exists_eq_right]
    tauto
  · exact forall₂_append hMadeRel (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)

/-- **Unconditional step transport for every π-calculus restriction rule.**
Unlike `RestrictionLedgerExchange.moveFiring_admits`, this theorem requires NO
`CaptureFree` hypothesis: even when `communicate` or `issue` triggers `freshFor`
capture avoidance, `moved e s` admits the moved step (with fresh output copies)
and its result is `AlphaWorld`-equivalent to `moved e (result f)`, preserving
`Related`, `HoldsResidue`, and `potential`. -/
theorem step_transport_alpha (e : Equiv.Perm Name) {F : Finset Name} (fix : NameAlignment.Fixes e F)
    {s : World} (sound : Sound F s) {f : Fir Process × List Name}
    (adm : (store F).Admits (s := s) f)
    (freshCopies : ∀ o ∈ f.1.selection.made, ∀ P : Process, (P, o.2) ∉ s.1.present) :
    ∃ (f' : Fir Process × List Name) (adm' : (store F).Admits (s := moved e s) f'),
      AlphaWorld F (moved e ((store F).result (s := s) f adm))
        ((store F).result (s := moved e s) f' adm') := by
  have valid := Ledger.valid_of adm
  have hSoundM : Sound F (moved e s) := RestrictionLedgerAction.sound e F fix sound
  rcases adm.2.2.2 with ⟨x, y, z, R, hrule, hfresh⟩ | ⟨P, Q, hrule, hfresh⟩ |
      ⟨hrule, hfresh⟩ | ⟨x, P, n, notPub, hrule, hfresh⟩
  · -- `communicate` (capture-avoiding `R.substitute y z` allowed!)
    have hTakenLen : f.1.selection.taken.length = 2 := by
      have h := valid.take_length; rw [hrule] at h; exact h.symm
    have hMadeLen : f.1.selection.made.length = 1 := by
      have h := congrArg List.length valid.outputs; rw [List.length_map, hrule] at h; exact h
    rcases ht : f.1.selection.taken with _ | ⟨o₁, _ | ⟨o₂, _ | _⟩⟩ <;> simp [ht] at hTakenLen
    rcases hm : f.1.selection.made with _ | ⟨m₁, _ | _⟩ <;> simp [hm] at hMadeLen
    have hLabels := Ledger.taken_labels adm; rw [ht, hrule] at hLabels
    have ho₁ : o₁.1 = .input x y R := (List.cons.inj hLabels).1
    have ho₂ : o₂.1 = .output x z := (List.cons.inj (List.cons.inj hLabels).2).1
    have hm₁ : m₁.1 = R.substitute y z := by
      have h := valid.outputs; rw [hm, hrule] at h; exact (List.cons.inj h).1
    let f' := communication (occurrences e o₁) (occurrences e o₂) (e x) (e y) (e z) (act e R) m₁.2
    have ho₁M : (occurrences e o₁).1 = .input (e x) (e y) (act e R) := by
      simp [occurrences, RestrictionNameAction.processes, ho₁, act]
    have ho₂M : (occurrences e o₂).1 = .output (e x) (e z) := by
      simp [occurrences, RestrictionNameAction.processes, ho₂, act]
    have hIn₁ : occurrences e o₁ ∈ (moved e s).1.present :=
      (RestrictionLedgerAction.present e s o₁).mpr (Ledger.taken_present adm (by simp [ht]))
    have hIn₂ : occurrences e o₂ ∈ (moved e s).1.present :=
      (RestrictionLedgerAction.present e s o₂).mpr (Ledger.taken_present adm (by simp [ht]))
    have hMadeOut : ((act e R).substitute (e y) (e z), m₁.2) ∉ (moved e s).1.present := by
      intro hmem
      obtain ⟨o', ho', hEq⟩ := Finset.mem_map.mp hmem
      have hSnd : o'.2 = m₁.2 := by
        simpa [occurrences, RestrictionNameAction.processes] using congrArg Prod.snd hEq
      exact freshCopies m₁ (by simp [hm]) o'.1 (hSnd ▸ ho')
    have adm' : (store F).Admits (s := moved e s) f' :=
      communication_admits hSoundM ho₁M ho₂M hIn₁ hIn₂ hMadeOut
    refine ⟨f', adm', moved_step_alpha_helper e fix sound adm adm'
      (by simp [f', communication, hfresh]) (by simp [f', communication, ht]) ?_⟩
    simp only [f', communication, hm, List.map_cons, List.map_nil]
    refine List.Forall₂.cons ⟨?_, ?_⟩ .nil
    · change piToPattern (act e m₁.1) = piToPattern ((act e R).substitute (e y) (e z))
      rw [hm₁]; exact piToPattern_act_substitute e R y z
    · change heat (act e m₁.1) = heat ((act e R).substitute (e y) (e z))
      rw [hm₁]; exact heat_act_substitute e R y z
  · -- `split` (literal `CaptureFree`!)
    have cf : RestrictionLedgerExchange.CaptureFree F f := Or.inr (Or.inl ⟨P, Q, hrule, hfresh⟩)
    have adm' := RestrictionLedgerExchange.moveFiring_admits e fix sound adm cf
    have hEq := RestrictionLedgerExchange.moveFiring_result e fix sound adm cf
    refine ⟨RestrictionLedgerExchange.moveFiring e f, adm', ?_⟩
    rw [← hEq]
    exact AlphaWorld.refl (RestrictionLedgerAction.sound e F fix (sound_after sound adm))
  · -- `clear` (literal `CaptureFree`!)
    have cf : RestrictionLedgerExchange.CaptureFree F f := Or.inr (Or.inr (Or.inl ⟨hrule, hfresh⟩))
    have adm' := RestrictionLedgerExchange.moveFiring_admits e fix sound adm cf
    have hEq := RestrictionLedgerExchange.moveFiring_result e fix sound adm cf
    refine ⟨RestrictionLedgerExchange.moveFiring e f, adm', ?_⟩
    rw [← hEq]
    exact AlphaWorld.refl (RestrictionLedgerAction.sound e F fix (sound_after sound adm))
  · -- `issue` (capture-avoiding `P.substitute x n` allowed!)
    have hTakenLen : f.1.selection.taken.length = 1 := by
      have h := valid.take_length; rw [hrule] at h; exact h.symm
    have hMadeLen : f.1.selection.made.length = 1 := by
      have h := congrArg List.length valid.outputs; rw [List.length_map, hrule] at h; exact h
    rcases ht : f.1.selection.taken with _ | ⟨o₁, _ | _⟩ <;> simp [ht] at hTakenLen
    rcases hm : f.1.selection.made with _ | ⟨m₁, _ | _⟩ <;> simp [hm] at hMadeLen
    have hLabels := Ledger.taken_labels adm; rw [ht, hrule] at hLabels
    have ho₁ : o₁.1 = .nu x P := (List.cons.inj hLabels).1
    have hm₁ : m₁.1 = P.substitute x n := by
      have h := valid.outputs; rw [hm, hrule] at h; exact (List.cons.inj h).1
    let f' := issuance (occurrences e o₁) (e x) (act e P) (e n) m₁.2
    have ho₁M : (occurrences e o₁).1 = .nu (e x) (act e P) := by
      simp [occurrences, RestrictionNameAction.processes, ho₁, act]
    have hIn₁ : occurrences e o₁ ∈ (moved e s).1.present :=
      (RestrictionLedgerAction.present e s o₁).mpr (Ledger.taken_present adm (by simp [ht]))
    have hMadeOut : ((act e P).substitute (e x) (e n), m₁.2) ∉ (moved e s).1.present := by
      intro hmem
      obtain ⟨o', ho', hEq⟩ := Finset.mem_map.mp hmem
      have hSnd : o'.2 = m₁.2 := by
        simpa [occurrences, RestrictionNameAction.processes] using congrArg Prod.snd hEq
      exact freshCopies m₁ (by simp [hm]) o'.1 (hSnd ▸ ho')
    have hNotPub' : e n ∉ F := fun h => notPub ((RestrictionLedgerAction.public_fixed e F fix n).mp h)
    have hNotIss' : e n ∉ (moved e s).2 := fun h =>
      adm.2.1.2.1 n (by simp [hfresh]) ((RestrictionLedgerAction.issued e s n).mp h)
    have adm' : (store F).Admits (s := moved e s) f' :=
      issuance_admits hSoundM ho₁M hIn₁ hMadeOut hNotPub' hNotIss'
    refine ⟨f', adm', moved_step_alpha_helper e fix sound adm adm'
      (by simp [f', issuance, hfresh]) (by simp [f', issuance, ht]) ?_⟩
    simp only [f', issuance, hm, List.map_cons, List.map_nil]
    refine List.Forall₂.cons ⟨?_, ?_⟩ .nil
    · change piToPattern (act e m₁.1) = piToPattern ((act e P).substitute (e x) (e n))
      rw [hm₁]; exact piToPattern_act_substitute e P x n
    · change heat (act e m₁.1) = heat ((act e P).substitute (e x) (e n))
      rw [hm₁]; exact heat_act_substitute e P x n

/-! ## Unconditional fresh-name interchange of two restriction issuances (capture allowed!) -/

/-- Only the FREE names of present atoms and stored equations in `s` — inner bound
names are NOT protected, so fresh allocators may collide with bound names and
trigger capture-avoiding `freshFor`. -/
def worldFreeNames (s : World) : Finset Name :=
  s.1.present.biUnion (fun o => o.1.freeNames) ∪
    (s.1.equations.foldr (fun p acc => p.1.freeNames ∪ p.2.freeNames ∪ acc) ∅)

theorem mem_worldFreeNames_present {s : World} {o : Occ Process} (ho : o ∈ s.1.present) {a : Name}
    (ha : a ∈ o.1.freeNames) : a ∈ worldFreeNames s :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨o, ho, ha⟩)

theorem mem_worldFreeNames_equations {s : World} {p : Equation Process} (hp : p ∈ s.1.equations)
    {a : Name} (ha : a ∈ p.1.freeNames ∨ a ∈ p.2.freeNames) : a ∈ worldFreeNames s := by
  apply Finset.mem_union_right
  generalize s.1.equations = eqs at hp ⊢
  induction eqs with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hp with rfl | tail
    · tauto
    · exact Or.inr (ih tail)

/-- **Unconditional fresh-name interchange for two restriction issuances.**
The allocated fresh names `n₁, n₂, n₁', n₂'` only need to avoid `F`, `worldFreeNames s`,
and `s.2` — they MAY collide with bound names inside `P₁` or `P₂` and trigger
capture-avoiding `freshFor`. `NameAlignment.align` builds a finite permutation `e`
fixing `F` and all free names of `s` such that `AlphaWorld F (moved e t₁) t₂`,
preserving `Related F`, `HoldsResidue (Related F) LedgerPart`, and `potential`. -/
theorem issue_exchange_alpha {F : Finset Name} {s : World} (sound : Sound F s)
    {o₁ o₂ : Occ Process} {x₁ x₂ : Name} {P₁ P₂ : Process} {n₁ n₂ n₁' n₂' : Name} {k₁ k₂ : ℕ}
    (isNu₁ : o₁.1 = .nu x₁ P₁) (isNu₂ : o₂.1 = .nu x₂ P₂)
    (in₁ : o₁ ∈ s.1.present) (in₂ : o₂ ∈ s.1.present) (apart : o₁ ≠ o₂)
    (freshCopy₁ : ∀ P, (P, k₁) ∉ s.1.present) (freshCopy₂ : ∀ P, (P, k₂) ∉ s.1.present)
    (copiesApart : k₁ ≠ k₂)
    (diffL : n₁ ≠ n₂) (diffR : n₁' ≠ n₂')
    (freshL₁ : n₁ ∉ F ∪ worldFreeNames s ∧ n₁ ∉ s.2)
    (freshL₂ : n₂ ∉ F ∪ worldFreeNames s ∧ n₂ ∉ s.2)
    (freshR₁ : n₁' ∉ F ∪ worldFreeNames s ∧ n₁' ∉ s.2)
    (freshR₂ : n₂' ∉ F ∪ worldFreeNames s ∧ n₂' ∉ s.2) :
    ∃ (moves : NameAlignment.Word Name)
      (a₁ : (store F).Admits (s := s) (issuance o₁ x₁ P₁ n₁ k₁))
      (a₂ : (store F).Admits (s := (store F).result (s := s) _ a₁) (issuance o₂ x₂ P₂ n₂ k₂))
      (b₂ : (store F).Admits (s := s) (issuance o₂ x₂ P₂ n₂' k₂))
      (b₁ : (store F).Admits (s := (store F).result (s := s) _ b₂) (issuance o₁ x₁ P₁ n₁' k₁)),
      NameAlignment.align (F ∪ worldFreeNames s) [n₁, n₂] [n₁', n₂'] = some moves ∧
      let e := NameAlignment.perm moves
      let t₁ := (store F).result (s := (store F).result (s := s) _ a₁) _ a₂
      let t₂ := (store F).result (s := (store F).result (s := s) _ b₂) _ b₁
      NameAlignment.Fixes e F ∧
      AlphaWorld F (moved e t₁) t₂ ∧
      (∀ a : Pattern, Related F a t₁ ↔ Related F a t₂) ∧
      (∀ a : Pattern, Related F a t₁ →
        (HoldsResidue (Related F) LedgerPart a t₁ ↔ HoldsResidue (Related F) LedgerPart a t₂)) ∧
      potential t₁ = potential t₂ := by
  have hAlignSome : (NameAlignment.align (F ∪ worldFreeNames s) [n₁, n₂] [n₁', n₂']).isSome :=
    NameAlignment.fresh (F ∪ worldFreeNames s) [n₁, n₂] [n₁', n₂']
      (by simp [diffL]) (by simp [diffR]) rfl
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> [exact freshL₁.1; exact freshL₂.1])
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> [exact freshR₁.1; exact freshR₂.1])
  obtain ⟨moves, hAlign⟩ := Option.isSome_iff_exists.mp hAlignSome
  obtain ⟨hMap, hFixProt⟩ := NameAlignment.sound (F ∪ worldFreeNames s) [n₁, n₂] [n₁', n₂'] hAlign
  let e := NameAlignment.perm moves
  have he1 : e n₁ = n₁' := by simpa [e] using (List.cons.inj hMap).1
  have he2 : e n₂ = n₂' := by simpa [e] using (List.cons.inj (List.cons.inj hMap).2).1
  have hFixF : NameAlignment.Fixes e F := fun a ha => hFixProt a (Finset.mem_union_left _ ha)
  have hFixW : NameAlignment.Fixes e (worldFreeNames s) := fun a ha => hFixProt a (Finset.mem_union_right _ ha)
  have hFixLed : ∀ a ∈ s.2, e a = a := fun a ha =>
    NameAlignment.outside hAlign a
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => freshL₁.2 (h ▸ ha), fun h => freshL₂.2 (h ▸ ha)⟩)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => freshR₁.2 (h ▸ ha), fun h => freshR₂.2 (h ▸ ha)⟩)
  have notPubL₁ : n₁ ∉ F := fun h => freshL₁.1 (Finset.mem_union_left _ h)
  have notPubL₂ : n₂ ∉ F := fun h => freshL₂.1 (Finset.mem_union_left _ h)
  have notPubR₁ : n₁' ∉ F := fun h => freshR₁.1 (Finset.mem_union_left _ h)
  have notPubR₂ : n₂' ∉ F := fun h => freshR₂.1 (Finset.mem_union_left _ h)
  have a₁ : (store F).Admits (s := s) (issuance o₁ x₁ P₁ n₁ k₁) :=
    issuance_admits sound isNu₁ in₁ (freshCopy₁ _) notPubL₁ freshL₁.2
  have s₁Sound := sound_after sound a₁
  have a₂ : (store F).Admits (s := (store F).result (s := s) _ a₁) (issuance o₂ x₂ P₂ n₂ k₂) :=
    issuance_admits s₁Sound isNu₂
      ((mem_present_issuance a₁).mpr (Or.inl ⟨in₂, apart.symm⟩))
      (fun h => by
        rcases (mem_present_issuance a₁).mp h with ⟨hm, _⟩ | heq
        · exact freshCopy₂ _ hm
        · exact copiesApart (congrArg Prod.snd heq).symm)
      notPubL₂
      (fun h => by
        rcases (Ledger.ledger_after a₁).mp h with hold | hnew
        · exact freshL₂.2 hold
        · simp [issuance] at hnew; exact diffL hnew.symm)
  have b₂ : (store F).Admits (s := s) (issuance o₂ x₂ P₂ n₂' k₂) :=
    issuance_admits sound isNu₂ in₂ (freshCopy₂ _) notPubR₂ freshR₂.2
  have s₂Sound := sound_after sound b₂
  have b₁ : (store F).Admits (s := (store F).result (s := s) _ b₂) (issuance o₁ x₁ P₁ n₁' k₁) :=
    issuance_admits s₂Sound isNu₁
      ((mem_present_issuance b₂).mpr (Or.inl ⟨in₁, apart⟩))
      (fun h => by
        rcases (mem_present_issuance b₂).mp h with ⟨hm, _⟩ | heq
        · exact freshCopy₁ _ hm
        · exact copiesApart (congrArg Prod.snd heq))
      notPubR₁
      (fun h => by
        rcases (Ledger.ledger_after b₂).mp h with hold | hnew
        · exact freshR₁.2 hold
        · simp [issuance] at hnew; exact diffR hnew)
  let t₁ := (store F).result (s := (store F).result (s := s) _ a₁) _ a₂
  let t₂ := (store F).result (s := (store F).result (s := s) _ b₂) _ b₁
  have t₁Sound := sound_after s₁Sound a₂
  have t₂Sound := sound_after s₂Sound b₁
  -- Key alpha-equality for the two opened bodies, even under capture!
  have hSubPat₁ : piToPattern (act e (P₁.substitute x₁ n₁)) = piToPattern (P₁.substitute x₁ n₁') := by
    rw [RestrictionNameAction.translation, piToPattern_substitute, piToPattern_substitute,
      applySubst_single_eq_mapFVars x₁ n₁ (piToPattern P₁) (piToPattern_noExplicitSubst P₁),
      applySubst_single_eq_mapFVars x₁ n₁' (piToPattern P₁) (piToPattern_noExplicitSubst P₁),
      mapFVars_mapFVars]
    apply mapFVars_congr
    intro a ha
    have haFree : a ∈ P₁.freeNames := (freeVars_piToPattern P₁ a).mp ha
    by_cases hax : a = x₁
    · subst hax; simp [he1]
    · simp only [Function.comp_def, ite_eq_right hax]
      exact hFixW a (mem_worldFreeNames_present in₁ (by
        rw [isNu₁]; simp only [Process.freeNames, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨haFree, hax⟩))
  have hSubPat₂ : piToPattern (act e (P₂.substitute x₂ n₂)) = piToPattern (P₂.substitute x₂ n₂') := by
    rw [RestrictionNameAction.translation, piToPattern_substitute, piToPattern_substitute,
      applySubst_single_eq_mapFVars x₂ n₂ (piToPattern P₂) (piToPattern_noExplicitSubst P₂),
      applySubst_single_eq_mapFVars x₂ n₂' (piToPattern P₂) (piToPattern_noExplicitSubst P₂),
      mapFVars_mapFVars]
    apply mapFVars_congr
    intro a ha
    have haFree : a ∈ P₂.freeNames := (freeVars_piToPattern P₂ a).mp ha
    by_cases hax : a = x₂
    · subst hax; simp [he2]
    · simp only [Function.comp_def, ite_eq_right hax]
      exact hFixW a (mem_worldFreeNames_present in₂ (by
        rw [isNu₂]; simp only [Process.freeNames, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨haFree, hax⟩))
  have hLedEq : (moved e t₁).2 = t₂.2 := by
    ext n
    obtain ⟨a, rfl⟩ := e.surjective n
    rw [RestrictionLedgerAction.issued, Ledger.ledger_after a₂, Ledger.ledger_after a₁,
      Ledger.ledger_after b₁, Ledger.ledger_after b₂]
    have hLedS : e a ∈ s.2 ↔ a ∈ s.2 := by
      constructor
      · intro h
        have hEq := hFixLed (e a) h
        exact e.injective hEq ▸ h
      · intro h; rwa [hFixLed a h]
    simp only [issuance, List.mem_singleton, hLedS]
    rw [← he1, ← he2, e.injective.eq_iff, e.injective.eq_iff]
    tauto
  -- Present occurrence bijection preserving `piToPattern` and `heat`.
  let rest := s.1.present.toList.filter (fun o => decide (o ≠ o₁ ∧ o ≠ o₂))
  let os₁ := [(act e (P₁.substitute x₁ n₁), k₁), (act e (P₂.substitute x₂ n₂), k₂)] ++
    rest.map (occurrences e)
  let os₂ := [(P₁.substitute x₁ n₁', k₁), (P₂.substitute x₂ n₂', k₂)] ++ rest
  have hRestNodup : rest.Nodup := (Finset.nodup_toList _).filter _
  have hRestMem : ∀ o, o ∈ rest ↔ o ∈ s.1.present ∧ o ≠ o₁ ∧ o ≠ o₂ := fun o => by
    simp [rest]
  have hSub₁NotRest : ∀ o ∈ rest, occurrences e o ≠ (act e (P₁.substitute x₁ n₁), k₁) := fun o ho hEq => by
    have hSnd : o.2 = k₁ := by
      simpa [occurrences, RestrictionNameAction.processes] using congrArg Prod.snd hEq
    have hIn : (o.1, o.2) ∈ s.1.present := ((hRestMem o).mp ho).1
    exact freshCopy₁ o.1 (hSnd ▸ hIn)
  have hSub₂NotRest : ∀ o ∈ rest, occurrences e o ≠ (act e (P₂.substitute x₂ n₂), k₂) := fun o ho hEq => by
    have hSnd : o.2 = k₂ := by
      simpa [occurrences, RestrictionNameAction.processes] using congrArg Prod.snd hEq
    have hIn : (o.1, o.2) ∈ s.1.present := ((hRestMem o).mp ho).1
    exact freshCopy₂ o.1 (hSnd ▸ hIn)
  have hSub₁'NotRest : ∀ o ∈ rest, o ≠ (P₁.substitute x₁ n₁', k₁) := fun o ho hEq =>
    freshCopy₁ _ (hEq ▸ (hRestMem o).mp ho |>.1)
  have hSub₂'NotRest : ∀ o ∈ rest, o ≠ (P₂.substitute x₂ n₂', k₂) := fun o ho hEq =>
    freshCopy₂ _ (hEq ▸ (hRestMem o).mp ho |>.1)
  have hOs₁Nodup : os₁.Nodup := by
    refine List.nodup_append.mpr ⟨by simp [copiesApart], hRestNodup.map (occurrences e).injective, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h1 | h2
    · exact hSub₁NotRest o ho h1
    · exact hSub₂NotRest o ho h2
  have hOs₂Nodup : os₂.Nodup := by
    refine List.nodup_append.mpr ⟨by simp [copiesApart], hRestNodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h1 | h2
    · exact hSub₁'NotRest x hy h1
    · exact hSub₂'NotRest x hy h2
  have hOs₁Mem : ∀ o, o ∈ os₁ ↔ o ∈ (moved e t₁).1.present := by
    intro o
    obtain ⟨a, rfl⟩ := (occurrences e).surjective o
    rw [RestrictionLedgerAction.present, mem_present_issuance a₂, mem_present_issuance a₁]
    have hEq1 : occurrences e a = (act e (P₁.substitute x₁ n₁), k₁) ↔ a = (P₁.substitute x₁ n₁, k₁) := by
      have h : occurrences e (P₁.substitute x₁ n₁, k₁) = (act e (P₁.substitute x₁ n₁), k₁) := rfl
      rw [← h, (occurrences e).injective.eq_iff]
    have hEq2 : occurrences e a = (act e (P₂.substitute x₂ n₂), k₂) ↔ a = (P₂.substitute x₂ n₂, k₂) := by
      have h : occurrences e (P₂.substitute x₂ n₂, k₂) = (act e (P₂.substitute x₂ n₂), k₂) := rfl
      rw [← h, (occurrences e).injective.eq_iff]
    simp only [os₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      (occurrences e).injective.eq_iff, exists_eq_right, hRestMem, hEq1, hEq2]
    have hNe : (P₁.substitute x₁ n₁, k₁) ≠ o₂ := fun h => freshCopy₁ _ (h ▸ in₂)
    constructor
    · rintro ((rfl | rfl) | ⟨ha, h1, h2⟩)
      · exact Or.inl ⟨Or.inr rfl, hNe⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inl ⟨ha, h1⟩, h2⟩
    · rintro (⟨⟨ha, h1⟩ | rfl, h2⟩ | rfl)
      · exact Or.inr ⟨ha, h1, h2⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
  have hOs₂Mem : ∀ o, o ∈ os₂ ↔ o ∈ t₂.1.present := by
    intro o
    rw [mem_present_issuance b₁, mem_present_issuance b₂]
    simp only [os₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hRestMem]
    have hNe : (P₂.substitute x₂ n₂', k₂) ≠ o₁ := fun h => freshCopy₂ _ (h ▸ in₁)
    constructor
    · rintro ((rfl | rfl) | ⟨ho, h1, h2⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inr rfl, hNe⟩
      · exact Or.inl ⟨Or.inl ⟨ho, h2⟩, h1⟩
    · rintro (⟨⟨ho, h2⟩ | rfl, h1⟩ | rfl)
      · exact Or.inr ⟨ho, h1, h2⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
  have hForall₂ : List.Forall₂
      (fun o₁ o₂ => piToPattern o₁.1 = piToPattern o₂.1 ∧ heat o₁.1 = heat o₂.1) os₁ os₂ := by
    refine List.Forall₂.cons ⟨hSubPat₁, by simp [heat_act, heat_substitute]⟩
      (List.Forall₂.cons ⟨hSubPat₂, by simp [heat_act, heat_substitute]⟩ ?_)
    have hRestRel : ∀ l : List (Occ Process), (∀ o ∈ l, o ∈ s.1.present) →
        List.Forall₂ (fun o₁ o₂ => piToPattern o₁.1 = piToPattern o₂.1 ∧ heat o₁.1 = heat o₂.1)
          (l.map (occurrences e)) l := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons o ls ih =>
        refine List.Forall₂.cons ⟨?_, heat_act e o.1⟩
          (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact piToPattern_act_of_fixed e o.1 fun a ha =>
          hFixW a (mem_worldFreeNames_present (hl o List.mem_cons_self) ha)
    exact hRestRel rest fun o ho => (hRestMem o).mp ho |>.1
  have hMent : ∀ n, n ∈ (naming (hidden F)).state (moved e t₁).1 ↔ n ∈ (naming (hidden F)).state t₂.1 := by
    intro n
    have hPresM : (∃ o ∈ (moved e t₁).1.present, n ∈ Restriction.hidden F o.1) ↔
        (∃ o ∈ t₂.1.present, n ∈ Restriction.hidden F o.1) := by
      have hFreeSame : ∀ {o₁ o₂ : Occ Process}, piToPattern o₁.1 = piToPattern o₂.1 →
          (n ∈ Restriction.hidden F o₁.1 ↔ n ∈ Restriction.hidden F o₂.1) := fun hp => by
        simp only [Restriction.hidden, Set.mem_ofPred_eq, freeNames_eq_of_piToPattern_eq hp]
      constructor
      · rintro ⟨o, ho, hn⟩
        obtain ⟨b, hb, hrel⟩ := forall₂_mem_right hForall₂ ((hOs₁Mem o).mpr ho)
        exact ⟨b, (hOs₂Mem b).mp hb, (hFreeSame hrel.1).mp hn⟩
      · rintro ⟨b, hb, hn⟩
        obtain ⟨o, ho, hrel⟩ := forall₂_mem_left hForall₂ ((hOs₂Mem b).mpr hb)
        exact ⟨o, (hOs₁Mem o).mp ho, (hFreeSame hrel.1).mpr hn⟩
    have hEqM : (∃ p ∈ (moved e t₁).1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ↔
        (∃ p ∈ t₂.1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) := by
      have ht1Eq : t₁.1.equations =
          (s.1.equations ++ [(Process.nu x₁ P₁, o₁.1)]) ++ [(Process.nu x₂ P₂, o₂.1)] := by
        change ((((((s.1.equations ++ Selection.equations Prod.fst [Process.nu x₁ P₁] [o₁]) ++
            Selection.equations Prod.fst [] []) ++ []) ++
            Selection.equations Prod.fst [Process.nu x₂ P₂] [o₂]) ++
            Selection.equations Prod.fst [] []) ++ []) = _
        simp [Selection.equations]
      have ht2Eq : t₂.1.equations =
          (s.1.equations ++ [(Process.nu x₂ P₂, o₂.1)]) ++ [(Process.nu x₁ P₁, o₁.1)] := by
        change ((((((s.1.equations ++ Selection.equations Prod.fst [Process.nu x₂ P₂] [o₂]) ++
            Selection.equations Prod.fst [] []) ++ []) ++
            Selection.equations Prod.fst [Process.nu x₁ P₁] [o₁]) ++
            Selection.equations Prod.fst [] []) ++ []) = _
        simp [Selection.equations]
      have hFreeFixed : ∀ P : Process, (∀ a ∈ P.freeNames, e a = a) →
          (n ∈ Restriction.hidden F (act e P) ↔ n ∈ Restriction.hidden F P) := fun P hP => by
        have hfn := freeNames_eq_of_piToPattern_eq (piToPattern_act_of_fixed e P hP)
        simp only [Restriction.hidden, Set.mem_ofPred_eq, hfn]
      have hO₁F : ∀ a ∈ o₁.1.freeNames, e a = a := fun a ha =>
        hFixW a (mem_worldFreeNames_present in₁ ha)
      have hO₂F : ∀ a ∈ o₂.1.freeNames, e a = a := fun a ha =>
        hFixW a (mem_worldFreeNames_present in₂ ha)
      have hNu₁F : ∀ a ∈ (Process.nu x₁ P₁).freeNames, e a = a := isNu₁ ▸ hO₁F
      have hNu₂F : ∀ a ∈ (Process.nu x₂ P₂).freeNames, e a = a := isNu₂ ▸ hO₂F
      change (∃ p ∈ t₁.1.equations.map (fun q : Equation Process => (act e q.1, act e q.2)),
          n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ↔
        (∃ p ∈ t₂.1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2)
      rw [ht1Eq, ht2Eq]
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, ⟨q, (hqS | rfl) | rfl, rfl⟩, hSide⟩
        · refine ⟨q, Or.inl (Or.inl hqS), ?_⟩
          rcases hSide with hL | hR
          · exact Or.inl ((hFreeFixed q.1 fun a ha => hFixW a (mem_worldFreeNames_equations hqS (Or.inl ha))).mp hL)
          · exact Or.inr ((hFreeFixed q.2 fun a ha => hFixW a (mem_worldFreeNames_equations hqS (Or.inr ha))).mp hR)
        · refine ⟨(Process.nu x₁ P₁, o₁.1), Or.inr rfl, ?_⟩
          rcases hSide with hL | hR
          · exact Or.inl ((hFreeFixed _ hNu₁F).mp hL)
          · exact Or.inr ((hFreeFixed _ hO₁F).mp hR)
        · refine ⟨(Process.nu x₂ P₂, o₂.1), Or.inl (Or.inr rfl), ?_⟩
          rcases hSide with hL | hR
          · exact Or.inl ((hFreeFixed _ hNu₂F).mp hL)
          · exact Or.inr ((hFreeFixed _ hO₂F).mp hR)
      · rintro ⟨q, (hqS | rfl) | rfl, hSide⟩
        · refine ⟨(act e q.1, act e q.2), ⟨q, Or.inl (Or.inl hqS), rfl⟩, ?_⟩
          rcases hSide with hL | hR
          · exact Or.inl ((hFreeFixed q.1 fun a ha => hFixW a (mem_worldFreeNames_equations hqS (Or.inl ha))).mpr hL)
          · exact Or.inr ((hFreeFixed q.2 fun a ha => hFixW a (mem_worldFreeNames_equations hqS (Or.inr ha))).mpr hR)
        · refine ⟨(act e (Process.nu x₂ P₂), act e o₂.1), ⟨(Process.nu x₂ P₂, o₂.1), Or.inr rfl, rfl⟩, ?_⟩
          rcases hSide with hL | hR
          · exact Or.inl ((hFreeFixed _ hNu₂F).mpr hL)
          · exact Or.inr ((hFreeFixed _ hO₂F).mpr hR)
        · refine ⟨(act e (Process.nu x₁ P₁), act e o₁.1), ⟨(Process.nu x₁ P₁, o₁.1), Or.inl (Or.inr rfl), rfl⟩, ?_⟩
          rcases hSide with hL | hR
          · exact Or.inl ((hFreeFixed _ hNu₁F).mpr hL)
          · exact Or.inr ((hFreeFixed _ hO₁F).mpr hR)
    change ((∃ p ∈ (moved e t₁).1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ∨
        ∃ o ∈ (moved e t₁).1.present, n ∈ Restriction.hidden F o.1) ↔
      ((∃ p ∈ t₂.1.equations, n ∈ Restriction.hidden F p.1 ∨ n ∈ Restriction.hidden F p.2) ∨
        ∃ o ∈ t₂.1.present, n ∈ Restriction.hidden F o.1)
    exact or_congr hEqM hPresM
  have hAlpha : AlphaWorld F (moved e t₁) t₂ :=
    ⟨RestrictionLedgerAction.sound e F hFixF t₁Sound, t₂Sound, hLedEq, hMent,
      os₁, os₂, hOs₁Nodup, hOs₁Mem, hOs₂Nodup, hOs₂Mem, hForall₂⟩
  have hRelIff : ∀ a : Pattern, Related F a t₁ ↔ Related F a t₂ := fun a => by
    constructor
    · intro r1
      exact (hAlpha.related_iff a).mp (RestrictionLedgerAction.related e F hFixF r1)
    · intro r2
      have rMoved := (hAlpha.related_iff a).mpr r2
      have hFixSymm : NameAlignment.Fixes e.symm F := fun c hc => e.symm_apply_eq.mpr (hFixF c hc).symm
      have hBack := RestrictionLedgerAction.related e.symm F hFixSymm rMoved
      have hUndo : moved e.symm (moved e t₁) = t₁ := by
        have heq : (moved e.symm (moved e t₁)).1.equations = t₁.1.equations := by
          simp [moved, List.map_map, Function.comp_def, RestrictionNameAction.undo]
        have hpr : (moved e.symm (moved e t₁)).1.present = t₁.1.present := by
          ext o
          simp only [moved, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨o', ho', rfl⟩, rfl⟩
            cases o'; simpa [occurrences, RestrictionNameAction.processes, RestrictionNameAction.undo] using ho'
          · intro ho
            exact ⟨occurrences e o, ⟨o, ho, rfl⟩, by
              cases o; simp [occurrences, RestrictionNameAction.processes, RestrictionNameAction.undo]⟩
        have hld : (moved e.symm (moved e t₁)).2 = t₁.2 := by ext c; simp [moved]
        exact Prod.ext (by cases u1 : (moved e.symm (moved e t₁)).1; cases u2 : t₁.1; simp only [u1, u2] at heq hpr; subst heq hpr; rfl) hld
      rwa [hUndo] at hBack
  have hResIff : ∀ a : Pattern, Related F a t₁ →
      (HoldsResidue (Related F) LedgerPart a t₁ ↔ HoldsResidue (Related F) LedgerPart a t₂) := by
    intro a r1
    rw [← RestrictionLedgerAction.residue e F hFixF r1]
    exact hAlpha.residue_iff (RestrictionLedgerAction.related e F hFixF r1)
  have hPotEq : potential t₁ = potential t₂ := by
    have hMovedPot : potential (moved e t₁) = potential t₁ := by
      rw [potential_eq_sum, potential_eq_sum]
      change ∑ o ∈ t₁.1.present.map (occurrences e).toEmbedding, heat o.1 = ∑ o ∈ t₁.1.present, heat o.1
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro o _
      exact heat_act e o.1
    rw [← hMovedPot]
    exact hAlpha.potential_eq
  exact ⟨moves, a₁, a₂, b₂, b₁, hAlign, hFixF, hAlpha, hRelIff, hResIff, hPotEq⟩

/-! ## Positive control where capture ACTUALLY triggers (`n₁ = "b" ∈ P₁.boundNames`) -/

def capBody1 : Process := .nu "b" (.output "x" "b")
def capBody2 : Process := .output "y" "a"
def capOcc1 : Occ Process := (.nu "x" capBody1, 0)
def capOcc2 : Occ Process := (.nu "y" capBody2, 1)
def capStart : World := stateOf [] [capOcc1, capOcc2]

theorem capStart_sound : Sound ({"a"} : Finset Name) capStart := by
  refine sound_stateOf ?_ ?_ ?_
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl
  · intro o ho n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · left; simp [capOcc1, capBody1, Process.freeNames] at hn
    · left
      simp only [capOcc2, capBody2, Process.freeNames, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hn
      rcases hn with ⟨rfl | rfl, hne⟩
      · exact absurd rfl hne
      · simp
  · intro n hn; cases hn

/-- **Live capturing control:** opening `(ν x)(ν b)(x⟨b⟩)` with `n₁ = "b"`
deliberately collides with the inner binder `"b" ∈ capBody1.boundNames` (so
`freshFor` runs and `CaptureFree` fails!), yet `issue_exchange_alpha` still
aligns Order 1 (`"b", "f1"`) with Order 2 (`"b", "f1"` in opposite order) via
`"b" ↔ "f1"`, establishing `AlphaWorld`, `Related`, `HoldsResidue`, and `potential`. -/
theorem capturing_allocator_issue_exchange :
    ("b" : Name) ∈ capBody1.boundNames ∧
    ∃ (moves : NameAlignment.Word Name)
      (a₁ : (store {"a"}).Admits (s := capStart) (issuance capOcc1 "x" capBody1 "b" 2))
      (a₂ : (store {"a"}).Admits (s := (store {"a"}).result (s := capStart) _ a₁)
        (issuance capOcc2 "y" capBody2 "f1" 3))
      (b₂ : (store {"a"}).Admits (s := capStart) (issuance capOcc2 "y" capBody2 "b" 3))
      (b₁ : (store {"a"}).Admits (s := (store {"a"}).result (s := capStart) _ b₂)
        (issuance capOcc1 "x" capBody1 "f1" 2)),
      let e := NameAlignment.perm moves
      let t₁ := (store {"a"}).result (s := (store {"a"}).result (s := capStart) _ a₁) _ a₂
      let t₂ := (store {"a"}).result (s := (store {"a"}).result (s := capStart) _ b₂) _ b₁
      e "b" = "f1" ∧ e "f1" = "b" ∧ e "a" = "a" ∧
      AlphaWorld {"a"} (moved e t₁) t₂ ∧
      (∀ a : Pattern, Related {"a"} a t₁ ↔ Related {"a"} a t₂) ∧
      (∀ a : Pattern, Related {"a"} a t₁ →
        (HoldsResidue (Related {"a"}) LedgerPart a t₁ ↔ HoldsResidue (Related {"a"}) LedgerPart a t₂)) ∧
      potential t₁ = potential t₂ := by
  have hCapMem : ("b" : Name) ∈ capBody1.boundNames := by simp [capBody1, Process.boundNames]
  have hFresh : ∀ s ∈ (["b", "f1"] : List Name),
      s ∉ ({"a"} : Finset Name) ∪ worldFreeNames capStart ∧ s ∉ capStart.2 := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    refine ⟨?_, by simp [capStart, stateOf]⟩
    rcases hs with rfl | rfl <;> decide
  obtain ⟨moves, a₁, a₂, b₂, b₁, hAlign, hFix, hAlpha, hRel, hRes, hPot⟩ :=
    issue_exchange_alpha capStart_sound
      (o₁ := capOcc1) (o₂ := capOcc2) (x₁ := "x") (x₂ := "y")
      (P₁ := capBody1) (P₂ := capBody2)
      (n₁ := "b") (n₂ := "f1") (n₁' := "f1") (n₂' := "b") (k₁ := 2) (k₂ := 3)
      rfl rfl (by simp [capStart, stateOf]) (by simp [capStart, stateOf])
      (by decide)
      (by intro P; simp [capStart, stateOf, capOcc1, capOcc2])
      (by intro P; simp [capStart, stateOf, capOcc1, capOcc2])
      (by decide) (by decide) (by decide)
      (hFresh "b" (by simp)) (hFresh "f1" (by simp))
      (hFresh "f1" (by simp)) (hFresh "b" (by simp))
  obtain ⟨hMap, _⟩ := NameAlignment.sound _ ["b", "f1"] ["f1", "b"] hAlign
  refine ⟨hCapMem, moves, a₁, a₂, b₂, b₁,
    by simpa using (List.cons.inj hMap).1,
    by simpa using (List.cons.inj (List.cons.inj hMap).2).1,
    hFix "a" (by simp), hAlpha, hRel, hRes, hPot⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionAlphaExchange
