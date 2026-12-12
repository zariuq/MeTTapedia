module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerAction

/-! # Transport and fresh-name interchange on the restriction ledger host
Capture-free π-calculus store firings (`split`, `clear`, `issue` with fresh
binder-disjoint name, `communicate` with binder-disjoint payload) transport
literally under `RestrictionLedgerAction.moved`. When two independent `issue`
steps run in opposite orders under independently chosen fresh names (including
a deterministic allocator that reuses the first fresh name in each order),
`NameAlignment.align` builds a finite permutation fixing the public names and
the starting state, relating the two resulting worlds up to `storeTransport.Iso`,
preserving `Related` and `HoldsResidue`, and transporting arbitrary capture-free
continuations. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerExchange
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled)
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Restriction
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir rule naming ground)
open RestrictionNameAction (act occurrences free)
open RestrictionLedgerAction (World moved)

/-! ## Capture-free substitution equivariance -/

theorem bound (e : Equiv.Perm Name) (p : Process) (a : Name) :
    e a ∈ (act e p).boundNames ↔ a ∈ p.boundNames := by
  induction p <;> simp_all [act, Process.boundNames]

theorem act_eq_self (e : Equiv.Perm Name) (p : Process) (fix : ∀ a ∈ p.names, e a = a) :
    act e p = p := by
  induction p with
  | nil => rfl
  | par p q ihp ihq =>
    simp only [act]
    exact congrArg₂ Process.par
      (ihp fun a ha => fix a (by simp [Process.names, Process.freeNames, Process.boundNames] at ha ⊢; tauto))
      (ihq fun a ha => fix a (by simp [Process.names, Process.freeNames, Process.boundNames] at ha ⊢; tauto))
  | output x z =>
    simp only [act]
    exact congrArg₂ Process.output
      (fix x (by simp [Process.names, Process.freeNames]))
      (fix z (by simp [Process.names, Process.freeNames]))
  | input x y p ih =>
    simp only [act]
    have hx : e x = x := fix x (by simp [Process.names, Process.freeNames])
    have hy : e y = y := fix y (by simp [Process.names, Process.boundNames])
    have hp : act e p = p := ih fun a ha => fix a (by
      by_cases hay : a = y
      · subst hay; simp [Process.names, Process.boundNames]
      · simp only [Process.names, Process.freeNames, Process.boundNames, Finset.mem_union,
          Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at ha ⊢
        tauto)
    rw [hx, hy, hp]
  | nu x p ih =>
    simp only [act]
    refine congrArg₂ Process.nu
      (fix x (by simp [Process.names, Process.boundNames]))
      (ih fun a ha => fix a ?_)
    by_cases hax : a = x
    · subst hax; simp [Process.names, Process.boundNames]
    · simp only [Process.names, Process.freeNames, Process.boundNames, Finset.mem_union,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at ha ⊢
      tauto
  | replicate x y p ih =>
    simp only [act]
    have hx : e x = x := fix x (by simp [Process.names, Process.freeNames])
    have hy : e y = y := fix y (by simp [Process.names, Process.boundNames])
    have hp : act e p = p := ih fun a ha => fix a (by
      by_cases hay : a = y
      · subst hay; simp [Process.names, Process.boundNames]
      · simp only [Process.names, Process.freeNames, Process.boundNames, Finset.mem_union,
          Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at ha ⊢
        tauto)
    rw [hx, hy, hp]

theorem substitute_noCapture (e : Equiv.Perm Name) (p : Process) (y z : Name)
    (nocap : z ∉ p.boundNames) :
    act e (p.substitute y z) = (act e p).substitute (e y) (e z) := by
  induction p with
  | nil => simp [act]
  | output x w =>
    simp only [Process.substitute_output, act]
    by_cases hxy : x = y <;> by_cases hwy : w = y <;> simp [hxy, hwy]
  | par p q ihp ihq =>
    simp only [Process.boundNames, Finset.mem_union, not_or] at nocap
    simp only [Process.substitute_par, act, ihp nocap.1, ihq nocap.2]
  | input x w p ih =>
    simp only [Process.boundNames, Finset.mem_insert, not_or] at nocap
    have hwz : w ≠ z := Ne.symm nocap.1
    have hewz : e w ≠ e z := fun h => hwz (e.injective h)
    rw [Process.substitute, act, Process.substitute]
    by_cases hwy : w = y
    · subst hwy
      by_cases hxw : x = w <;> simp [act, hxw]
    · have hewy : e w ≠ e y := fun h => hwy (e.injective h)
      have hc1 : ¬(w = z ∧ y ∈ p.freeNames) := fun h => hwz h.1
      have hc2 : ¬(e w = e z ∧ e y ∈ (act e p).freeNames) := fun h => hewz h.1
      simp only [ite_eq_right hwy, ite_eq_right hc1, ite_eq_right hewy, ite_eq_right hc2, act,
        ih nocap.2]
      by_cases hxy : x = y <;> simp [hxy]
  | nu x p ih =>
    simp only [Process.boundNames, Finset.mem_insert, not_or] at nocap
    have hxz : x ≠ z := Ne.symm nocap.1
    have hexz : e x ≠ e z := fun h => hxz (e.injective h)
    rw [Process.substitute, act, Process.substitute]
    by_cases hxy : x = y
    · subst hxy; simp [act]
    · have hexy : e x ≠ e y := fun h => hxy (e.injective h)
      have hc1 : ¬(x = z ∧ y ∈ p.freeNames) := fun h => hxz h.1
      have hc2 : ¬(e x = e z ∧ e y ∈ (act e p).freeNames) := fun h => hexz h.1
      simp only [ite_eq_right hxy, ite_eq_right hc1, ite_eq_right hexy, ite_eq_right hc2, act,
        ih nocap.2]
  | replicate x w p ih =>
    simp only [Process.boundNames, Finset.mem_insert, not_or] at nocap
    have hwz : w ≠ z := Ne.symm nocap.1
    have hewz : e w ≠ e z := fun h => hwz (e.injective h)
    rw [Process.substitute, act, Process.substitute]
    by_cases hwy : w = y
    · subst hwy
      by_cases hxw : x = w <;> simp [act, hxw]
    · have hewy : e w ≠ e y := fun h => hwy (e.injective h)
      have hc1 : ¬(w = z ∧ y ∈ p.freeNames) := fun h => hwz h.1
      have hc2 : ¬(e w = e z ∧ e y ∈ (act e p).freeNames) := fun h => hewz h.1
      simp only [ite_eq_right hwy, ite_eq_right hc1, ite_eq_right hewy, ite_eq_right hc2, act,
        ih nocap.2]
      by_cases hxy : x = y <;> simp [hxy]

/-! ## Restriction-issue firing constructor -/

/-- Issuing a fresh name `n` for a restriction occurrence `(νx)P`, placing the
opened body at copy number `k`. -/
def issuance (taken : Occ Process) (x : Name) (P : Process) (n : Name) (k : ℕ) : Fir Process × List Name :=
  (⟨rule [.nu x P] [] [P.substitute x n], [], ⟨[taken], [], [(P.substitute x n, k)]⟩⟩, [n])

theorem issuance_writes (x : Name) (P : Process) (n : Name) :
    ∀ S ∈ [P.substitute x n], ∀ a ∈ S.freeNames,
      a ∈ ([n] : List Name) ∨ ∃ S' ∈ [Process.nu x P], a ∈ S'.freeNames := by
  intro S hS a ha
  rw [List.mem_singleton] at hS; subst hS
  have inside := Process.substitute_freeNames P x n ha
  rw [Finset.mem_insert] at inside
  rcases inside with rfl | hrest
  · exact Or.inl (List.mem_singleton_self _)
  · exact Or.inr ⟨.nu x P, List.mem_singleton_self _, hrest⟩

theorem issuance_admits {F : Finset Name} {s : World} (sound : Sound F s)
    {taken : Occ Process} {x : Name} {P : Process} {n : Name} {k : ℕ}
    (isNu : taken.1 = .nu x P) (takenIn : taken ∈ s.1.present)
    (madeOut : (P.substitute x n, k) ∉ s.1.present)
    (notPublic : n ∉ F) (notIssued : n ∉ s.2) :
    (store F).Admits (s := s) (issuance taken x P n k) :=
  admits_firing sound (take := [.nu x P]) (produce := [P.substitute x n])
    (taken := [taken]) (made := [(P.substitute x n, k)]) (fresh := [n])
    (List.nodup_singleton _) (List.nodup_singleton _)
    (by simp [isNu]) rfl (by simp [takenIn])
    (by intro o ho; rw [List.mem_singleton] at ho; subst ho; exact madeOut)
    (List.nodup_singleton _)
    (by intro a ha; rw [List.mem_singleton] at ha; subst ha; exact notIssued)
    (issuance_writes x P n) (Or.inr (Or.inr (Or.inr ⟨x, P, n, notPublic, rfl, rfl⟩)))

theorem mem_present_issuance {F : Finset Name} {s : World} {taken : Occ Process} {x : Name} {P : Process}
    {n : Name} {k : ℕ} (admitted : (store F).Admits (s := s) (issuance taken x P n k)) {o : Occ Process} :
    o ∈ ((store F).result (s := s) _ admitted).1.present ↔
      (o ∈ s.1.present ∧ o ≠ taken) ∨ o = (P.substitute x n, k) := by
  rw [Ledger.mem_present_after admitted]
  simp [issuance]

/-! ## Transport of capture-free restriction firings under `moved e` -/

def moveCheck (e : Equiv.Perm Name) : Check Process → Check Process
  | .equal l r => .equal (act e l) (act e r)
  | .predicate q p => .predicate q (act e p)
  | .count p n => .count (act e p) n

def moveRule (e : Equiv.Perm Name) (r : RuleInstance Process) : RuleInstance Process :=
  ⟨r.take.map (act e), r.read.map (act e),
    r.tell.map (fun p => (act e p.1, act e p.2)),
    r.checks.map (moveCheck e),
    r.produce.map (act e)⟩

def moveSelection (e : Equiv.Perm Name) (sel : Selection (Occ Process)) : Selection (Occ Process) :=
  ⟨sel.taken.map (occurrences e), sel.read.map (occurrences e), sel.made.map (occurrences e)⟩

def moveFiring (e : Equiv.Perm Name) (f : Fir Process × List Name) : Fir Process × List Name :=
  (⟨moveRule e f.1.rule, [], moveSelection e f.1.selection⟩, f.2.map e)

/-- A restriction firing is capture-free when any substitution it performs has
its replacement name outside the body's bound names. -/
def CaptureFree (F : Finset Name) (f : Fir Process × List Name) : Prop :=
  (∃ (x y z : Name) (R : Process),
      z ∉ R.boundNames ∧ f.1.rule = rule [.input x y R, .output x z] [] [R.substitute y z] ∧ f.2 = []) ∨
    (∃ P Q : Process, f.1.rule = rule [.par P Q] [] [P, Q] ∧ f.2 = []) ∨
    (f.1.rule = rule [.nil] [] [] ∧ f.2 = []) ∨
    (∃ (x : Name) (P : Process) (n : Name),
      n ∉ F ∧ n ∉ P.boundNames ∧ f.1.rule = rule [.nu x P] [] [P.substitute x n] ∧ f.2 = [n])

theorem captureFree_move (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F)
    {f : Fir Process × List Name} (cf : CaptureFree F f) :
    CaptureFree F (moveFiring e f) := by
  rcases cf with ⟨x, y, z, R, nocap, hrule, hfresh⟩ | ⟨P, Q, hrule, hfresh⟩ |
      ⟨hrule, hfresh⟩ | ⟨x, P, n, notPub, nocap, hrule, hfresh⟩
  · refine Or.inl ⟨e x, e y, e z, act e R, fun h => nocap ((bound e R z).mp h), ?_, ?_⟩
    · simp only [moveFiring, moveRule, hrule, rule, List.map_cons, List.map_nil, act,
        substitute_noCapture e R y z nocap]
    · simp [moveFiring, hfresh]
  · refine Or.inr (Or.inl ⟨act e P, act e Q, ?_, ?_⟩)
    · simp [moveFiring, moveRule, hrule, rule, act]
    · simp [moveFiring, hfresh]
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · simp [moveFiring, moveRule, hrule, rule, act]
    · simp [moveFiring, hfresh]
  · refine Or.inr (Or.inr (Or.inr ⟨e x, act e P, e n,
      fun h => notPub ((RestrictionLedgerAction.public_fixed e F fix n).mp h),
      fun h => nocap ((bound e P n).mp h), ?_, ?_⟩))
    · simp only [moveFiring, moveRule, hrule, rule, List.map_cons, List.map_nil, act,
        substitute_noCapture e P x n nocap]
    · simp [moveFiring, hfresh]

theorem captureFree_piRule {F : Finset Name} {f : Fir Process × List Name} (cf : CaptureFree F f) :
    PiRule F f.1.rule f.2 := by
  rcases cf with ⟨x, y, z, R, _, hrule, hfresh⟩ | ⟨P, Q, hrule, hfresh⟩ |
      ⟨hrule, hfresh⟩ | ⟨x, P, n, notPub, _, hrule, hfresh⟩
  · exact Or.inl ⟨x, y, z, R, hrule, hfresh⟩
  · exact Or.inr (Or.inl ⟨P, Q, hrule, hfresh⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hrule, hfresh⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, P, n, notPub, hrule, hfresh⟩))

theorem moveFiring_admits (e : Equiv.Perm Name) {F : Finset Name} (fix : NameAlignment.Fixes e F)
    {s : World} (sound : Sound F s) {f : Fir Process × List Name}
    (admitted : (store F).Admits (s := s) f) (cf : CaptureFree F f) :
    (store F).Admits (s := moved e s) (moveFiring e f) := by
  have valid := Ledger.valid_of admitted
  have cf' := captureFree_move e F fix cf
  have noRead : f.1.rule.read = [] := by
    rcases admitted.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;>
      simp [hr, rule]
  have noTell : f.1.rule.tell = [] := by
    rcases admitted.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;>
      simp [hr, rule]
  have noChecks : f.1.rule.checks = [] := by
    rcases admitted.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;>
      simp [hr, rule]
  have selReadNil : f.1.selection.read = [] := by
    have hlen := valid.read_length
    rw [noRead, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  refine Ledger.admits_of (r := moveRule e f.1.rule) (sel := moveSelection e f.1.selection)
    (valid.take_distinct.map (occurrences e).injective)
    (valid.output_distinct.map (occurrences e).injective)
    ?_ (by simp [moveRule, moveSelection, noRead, selReadNil]) ?_ ?_
    (RestrictionLedgerAction.sound e F fix sound).trivialEquations
    (by simp [moveRule, noTell]) (by simp [moveRule, noChecks]) ?_
  · simp only [moveRule, moveSelection]
    rw [← Ledger.taken_labels admitted]
    simp [List.map_map, Function.comp_def, occurrences, RestrictionNameAction.processes]
  · simp only [moveRule, moveSelection]
    rw [← valid.outputs]
    simp [List.map_map, Function.comp_def, occurrences, RestrictionNameAction.processes]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o ho
      rw [Selection.commit, moveSelection, List.mem_toFinset, List.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact (RestrictionLedgerAction.present e s o').mpr (Ledger.taken_present admitted ho')
    · simp [Selection.commit, moveSelection, selReadNil]
    · simp [Selection.commit, moveSelection, selReadNil]
    · rw [Finset.disjoint_left]
      intro o ho
      rw [Selection.commit, moveSelection, List.mem_toFinset, List.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      intro hmem
      exact Ledger.made_absent admitted ho' ((RestrictionLedgerAction.present e s o').mp hmem)
    · simp [Selection.commit, moveSelection, selReadNil]
  · refine ⟨⟨admitted.2.1.1.map e.injective, ?_, ?_⟩, rfl, captureFree_piRule cf'⟩
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      intro hmem
      exact admitted.2.1.2.1 a ha ((RestrictionLedgerAction.issued e s a).mp hmem)
    · intro n hn
      obtain ⟨a, rfl⟩ := e.surjective n
      have hOld : a ∈ firingNames (hidden F) f.1 := by
        rcases mem_firingNames.mp hn with ⟨S, hS, hid⟩ | ⟨S, hS, _⟩ | ⟨eq_, heq, _⟩ | ⟨S, hS, hid⟩
        · obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
          exact mem_firingNames.mpr (Or.inl ⟨S', hS', (RestrictionLedgerAction.hidden_exact e F fix a S').mp hid⟩)
        · simp [moveRule, noRead] at hS
        · simp [moveRule, noTell] at heq
        · obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
          exact mem_firingNames.mpr
            (Or.inr (Or.inr (Or.inr ⟨S', hS', (RestrictionLedgerAction.hidden_exact e F fix a S').mp hid⟩)))
      rcases admitted.2.1.2.2 hOld with hOldLed | hOldFresh
      · exact Set.mem_union_left _ ((RestrictionLedgerAction.issued e s a).mpr hOldLed)
      · exact Set.mem_union_right _ (List.mem_map_of_mem hOldFresh)

theorem moveFiring_result (e : Equiv.Perm Name) {F : Finset Name} (fix : NameAlignment.Fixes e F)
    {s : World} (sound : Sound F s) {f : Fir Process × List Name}
    (admitted : (store F).Admits (s := s) f) (cf : CaptureFree F f) :
    moved e ((store F).result (s := s) f admitted) =
      (store F).result (s := moved e s) (moveFiring e f) (moveFiring_admits e fix sound admitted cf) := by
  have adm' := moveFiring_admits e fix sound admitted cf
  have noRead : f.1.rule.read = [] := by
    rcases admitted.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;>
      simp [hr, rule]
  have noTell : f.1.rule.tell = [] := by
    rcases admitted.2.2.2 with ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, _, hr, _⟩ <;>
      simp [hr, rule]
  have selReadNil : f.1.selection.read = [] := by
    have hlen := (Ledger.valid_of admitted).read_length
    rw [noRead, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  have hEq : (moved e ((store F).result (s := s) f admitted)).1.equations =
      ((store F).result (s := moved e s) (moveFiring e f) adm').1.equations := by
    change (((s.1.equations ++
        Selection.equations Prod.fst f.1.rule.take f.1.selection.taken) ++
        Selection.equations Prod.fst f.1.rule.read f.1.selection.read) ++
        f.1.rule.tell).map (fun p => (act e p.1, act e p.2)) =
      (((moved e s).1.equations ++
        Selection.equations Prod.fst (moveRule e f.1.rule).take (moveSelection e f.1.selection).taken) ++
        Selection.equations Prod.fst (moveRule e f.1.rule).read (moveSelection e f.1.selection).read) ++
        (moveRule e f.1.rule).tell
    simp only [moved, noRead, noTell, selReadNil, Selection.equations, moveRule, moveSelection,
      List.zipWith_nil_left, List.map_nil, List.append_nil, List.map_append]
    congr 1
    generalize f.1.rule.take = ts
    generalize f.1.selection.taken = os
    induction ts generalizing os with
    | nil => simp
    | cons p ps ih =>
      cases os with
      | nil => simp
      | cons o os =>
        simp only [List.map_cons, List.zipWith_cons_cons, occurrences, RestrictionNameAction.processes]
        exact congrArg₂ List.cons rfl (ih os)
  have hPres : (moved e ((store F).result (s := s) f admitted)).1.present =
      ((store F).result (s := moved e s) (moveFiring e f) adm').1.present := by
    ext o
    obtain ⟨a, rfl⟩ := (occurrences e).surjective o
    rw [RestrictionLedgerAction.present, Ledger.mem_present_after admitted, Ledger.mem_present_after adm',
      RestrictionLedgerAction.present]
    simp only [moveFiring, moveSelection, List.mem_map, (occurrences e).injective.eq_iff, exists_eq_right]
  have hLed : (moved e ((store F).result (s := s) f admitted)).2 =
      ((store F).result (s := moved e s) (moveFiring e f) adm').2 := by
    ext n
    obtain ⟨a, rfl⟩ := e.surjective n
    rw [RestrictionLedgerAction.issued, Ledger.ledger_after admitted, Ledger.ledger_after adm',
      RestrictionLedgerAction.issued]
    simp only [moveFiring, List.mem_map, e.injective.eq_iff, exists_eq_right]
  exact Prod.ext (by cases h1 : (moved e ((store F).result (s := s) f admitted)).1; cases h2 : ((store F).result (s := moved e s) (moveFiring e f) adm').1; simp only [h1, h2] at hEq hPres; subst hEq hPres; rfl) hLed

/-! ## Finite capture-free runs under `moved e` -/

/-- A finite sequence of capture-free restriction firings ending at `t`. -/
inductive CaptureFreeRun (F : Finset Name) : World → List (Fir Process × List Name) → World → Prop where
  | nil (s : World) : CaptureFreeRun F s [] s
  | cons {s m t : World} (f : Fir Process × List Name) (admitted : (store F).Admits (s := s) f)
      (cf : CaptureFree F f) (mid : (store F).result (s := s) f admitted = m)
      {fs : List (Fir Process × List Name)} (rest : CaptureFreeRun F m fs t) :
      CaptureFreeRun F s (f :: fs) t

theorem moveFiring_run (e : Equiv.Perm Name) {F : Finset Name} (fix : NameAlignment.Fixes e F)
    {s t : World} (sound : Sound F s) {fs : List (Fir Process × List Name)}
    (run : CaptureFreeRun F s fs t) :
    CaptureFreeRun F (moved e s) (fs.map (moveFiring e)) (moved e t) := by
  induction run with
  | nil s => exact .nil (moved e s)
  | cons f admitted cf mid rest ih =>
    subst mid
    have adm' := moveFiring_admits e fix sound admitted cf
    have resEq := moveFiring_result e fix sound admitted cf
    have soundNext := sound_after sound admitted
    exact .cons (moveFiring e f) adm' (captureFree_move e F fix cf) resEq.symm (ih soundNext)

theorem iso_run {F : Finset Name} {u v end₁ : World} (iso : (storeTransport F).Iso u v)
    {fs : List (Fir Process × List Name)} (run : CaptureFreeRun F u fs end₁) :
    ∃ end₂ : World, CaptureFreeRun F v fs end₂ ∧ Nonempty ((storeTransport F).Iso end₁ end₂) := by
  induction run generalizing v with
  | nil _ => exact ⟨v, .nil v, ⟨iso⟩⟩
  | cons f admitted cf mid rest ih =>
    subst mid
    have adm' : (store F).Admits (s := v) f := ((storeTransport F).admits_move iso f).mpr admitted
    have iso' := (storeTransport F).result_move iso f admitted
    obtain ⟨end₂, rest', endIso⟩ := ih iso'
    exact ⟨end₂, .cons f adm' cf rfl rest', endIso⟩

/-! ## Fresh-name interchange for two independent restriction issuances -/

/-- The finite set of all names (free and bound) appearing in any atom or
stored equation of a restriction world. -/
def worldNames (s : World) : Finset Name :=
  s.1.present.biUnion (fun o => o.1.names) ∪
    (s.1.equations.foldr (fun p acc => p.1.names ∪ p.2.names ∪ acc) ∅)

theorem mem_worldNames_present {s : World} {o : Occ Process} (ho : o ∈ s.1.present) {a : Name}
    (ha : a ∈ o.1.names) : a ∈ worldNames s :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨o, ho, ha⟩)

theorem mem_worldNames_equations {s : World} {p : Equation Process} (hp : p ∈ s.1.equations)
    {a : Name} (ha : a ∈ p.1.names ∨ a ∈ p.2.names) : a ∈ worldNames s := by
  apply Finset.mem_union_right
  generalize s.1.equations = eqs at hp ⊢
  induction eqs with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hp with rfl | tail
    · tauto
    · exact Or.inr (ih tail)

theorem moved_eq_self (e : Equiv.Perm Name) (s : World)
    (fixNames : NameAlignment.Fixes e (worldNames s)) (fixLedger : ∀ n ∈ s.2, e n = n) :
    moved e s = s := by
  have hEq : (moved e s).1.equations = s.1.equations := by
    change s.1.equations.map (fun p => (act e p.1, act e p.2)) = s.1.equations
    conv_rhs => rw [← List.map_id s.1.equations]
    apply List.map_congr_left
    intro p hp
    exact Prod.ext
      (act_eq_self e p.1 fun a ha => fixNames a (mem_worldNames_equations hp (Or.inl ha)))
      (act_eq_self e p.2 fun a ha => fixNames a (mem_worldNames_equations hp (Or.inr ha)))
  have hPres : (moved e s).1.present = s.1.present := by
    ext o
    constructor
    · intro h
      rw [moved, Finset.mem_map] at h
      obtain ⟨o', ho', rfl⟩ := h
      have hfix : occurrences e o' = o' :=
        Prod.ext (act_eq_self e o'.1 fun a ha => fixNames a (mem_worldNames_present ho' ha)) rfl
      simpa [hfix] using ho'
    · intro h
      have hfix : occurrences e o = o :=
        Prod.ext (act_eq_self e o.1 fun a ha => fixNames a (mem_worldNames_present h ha)) rfl
      rw [← hfix]
      exact (RestrictionLedgerAction.present e s o).mpr h
  have hLed : (moved e s).2 = s.2 := by
    ext n
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [fixLedger a ha]
    · intro hn; exact ⟨n, hn, fixLedger n hn⟩
  exact Prod.ext (by cases h1 : (moved e s).1; cases h2 : s.1; simp only [h1, h2] at hEq hPres; subst hEq hPres; rfl) hLed

private theorem sound_sameUpTo {F : Finset Name} {s t : World} (hs : Sound F s) (ht : Sound F t)
    (hPres : s.1.present = t.1.present) :
    GuardFreeProcessOrders.SameUpTo (ground Process) s.1 t.1 := by
  refine ⟨fun _ => ?_, hPres⟩
  constructor
  · intro _ p hp; exact ht.trivialEquations p hp
  · intro _ p hp; exact hs.trivialEquations p hp

/-- **Fresh-name interchange for two restriction issuances.**
From a sound state containing two distinct restrictions `(ν x₁)P₁` and `(ν x₂)P₂`,
issuing fresh names `(n₁, n₂)` in order `o₁ ; o₂` versus issuing independently chosen
fresh names `(n₂', n₁')` in order `o₂ ; o₁` (for instance, a deterministic allocator
reusing `n₂' = n₁` and `n₁' = n₂`) both succeed, and `NameAlignment.align` builds a
finite permutation `e` fixing `F` and `s` such that `moved e t₁` is isomorphic to `t₂`
in `storeTransport F`, preserves `Related F` and `HoldsResidue`, and transports every
capture-free continuation from `t₁` to `t₂`. -/
theorem issue_exchange {F : Finset Name} {s : World} (sound : Sound F s)
    {o₁ o₂ : Occ Process} {x₁ x₂ : Name} {P₁ P₂ : Process} {n₁ n₂ n₁' n₂' : Name} {k₁ k₂ : ℕ}
    (isNu₁ : o₁.1 = .nu x₁ P₁) (isNu₂ : o₂.1 = .nu x₂ P₂)
    (in₁ : o₁ ∈ s.1.present) (in₂ : o₂ ∈ s.1.present) (apart : o₁ ≠ o₂)
    (freshCopy₁ : ∀ P, (P, k₁) ∉ s.1.present) (freshCopy₂ : ∀ P, (P, k₂) ∉ s.1.present)
    (copiesApart : k₁ ≠ k₂)
    (diffL : n₁ ≠ n₂) (diffR : n₁' ≠ n₂')
    (freshL₁ : n₁ ∉ F ∪ worldNames s ∧ n₁ ∉ s.2)
    (freshL₂ : n₂ ∉ F ∪ worldNames s ∧ n₂ ∉ s.2)
    (freshR₁ : n₁' ∉ F ∪ worldNames s ∧ n₁' ∉ s.2)
    (freshR₂ : n₂' ∉ F ∪ worldNames s ∧ n₂' ∉ s.2) :
    ∃ (moves : NameAlignment.Word Name)
      (a₁ : (store F).Admits (s := s) (issuance o₁ x₁ P₁ n₁ k₁))
      (a₂ : (store F).Admits (s := (store F).result (s := s) _ a₁) (issuance o₂ x₂ P₂ n₂ k₂))
      (b₂ : (store F).Admits (s := s) (issuance o₂ x₂ P₂ n₂' k₂))
      (b₁ : (store F).Admits (s := (store F).result (s := s) _ b₂) (issuance o₁ x₁ P₁ n₁' k₁)),
      NameAlignment.align (F ∪ worldNames s) [n₁, n₂] [n₁', n₂'] = some moves ∧
      let e := NameAlignment.perm moves
      let t₁ := (store F).result (s := (store F).result (s := s) _ a₁) _ a₂
      let t₂ := (store F).result (s := (store F).result (s := s) _ b₂) _ b₁
      NameAlignment.Fixes e F ∧
      moved e s = s ∧
      Nonempty ((storeTransport F).Iso (moved e t₁) t₂) ∧
      (∀ a : Pattern, Related F a t₁ ↔ Related F a t₂) ∧
      (∀ a : Pattern, Related F a t₁ →
        (HoldsResidue (Related F) LedgerPart a t₁ ↔ HoldsResidue (Related F) LedgerPart a t₂)) ∧
      (∀ (fs : List (Fir Process × List Name)) (end₁ : World),
        CaptureFreeRun F t₁ fs end₁ →
        ∃ end₂ : World, CaptureFreeRun F t₂ (fs.map (moveFiring e)) end₂ ∧
          Nonempty ((storeTransport F).Iso (moved e end₁) end₂)) := by
  have hAlignSome : (NameAlignment.align (F ∪ worldNames s) [n₁, n₂] [n₁', n₂']).isSome :=
    NameAlignment.fresh (F ∪ worldNames s) [n₁, n₂] [n₁', n₂']
      (by simp [diffL]) (by simp [diffR]) rfl
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> [exact freshL₁.1; exact freshL₂.1])
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> [exact freshR₁.1; exact freshR₂.1])
  obtain ⟨moves, hAlign⟩ := Option.isSome_iff_exists.mp hAlignSome
  obtain ⟨hMap, hFixProt⟩ := NameAlignment.sound (F ∪ worldNames s) [n₁, n₂] [n₁', n₂'] hAlign
  let e := NameAlignment.perm moves
  have he1 : e n₁ = n₁' := by simpa [e] using (List.cons.inj hMap).1
  have he2 : e n₂ = n₂' := by simpa [e] using (List.cons.inj (List.cons.inj hMap).2).1
  have hFixF : NameAlignment.Fixes e F := fun a ha => hFixProt a (Finset.mem_union_left _ ha)
  have hFixW : NameAlignment.Fixes e (worldNames s) := fun a ha => hFixProt a (Finset.mem_union_right _ ha)
  have hFixLed : ∀ a ∈ s.2, e a = a := fun a ha =>
    NameAlignment.outside hAlign a
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => freshL₁.2 (h ▸ ha), fun h => freshL₂.2 (h ▸ ha)⟩)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => freshR₁.2 (h ▸ ha), fun h => freshR₂.2 (h ▸ ha)⟩)
  have hMovedS : moved e s = s := moved_eq_self e s hFixW hFixLed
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
  have hFixP₁ : ∀ a ∈ P₁.names, e a = a := fun a ha => by
    apply hFixW a
    apply mem_worldNames_present in₁
    rw [isNu₁]
    by_cases hax : a = x₁
    · subst hax; simp [Process.names, Process.boundNames]
    · simp only [Process.names, Process.freeNames, Process.boundNames, Finset.mem_union,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at ha ⊢
      tauto
  have hFixP₂ : ∀ a ∈ P₂.names, e a = a := fun a ha => by
    apply hFixW a
    apply mem_worldNames_present in₂
    rw [isNu₂]
    by_cases hax : a = x₂
    · subst hax; simp [Process.names, Process.boundNames]
    · simp only [Process.names, Process.freeNames, Process.boundNames, Finset.mem_union,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at ha ⊢
      tauto
  have hFixX₁ : e x₁ = x₁ :=
    hFixW x₁ (mem_worldNames_present in₁ (by rw [isNu₁]; simp [Process.names, Process.boundNames]))
  have hFixX₂ : e x₂ = x₂ :=
    hFixW x₂ (mem_worldNames_present in₂ (by rw [isNu₂]; simp [Process.names, Process.boundNames]))
  have hNoCap₁ : n₁ ∉ P₁.boundNames := fun hb =>
    freshL₁.1 (Finset.mem_union_right _
      (mem_worldNames_present in₁ (by rw [isNu₁]; simp [Process.names, Process.boundNames, hb])))
  have hNoCap₂ : n₂ ∉ P₂.boundNames := fun hb =>
    freshL₂.1 (Finset.mem_union_right _
      (mem_worldNames_present in₂ (by rw [isNu₂]; simp [Process.names, Process.boundNames, hb])))
  have hActSub₁ : act e (P₁.substitute x₁ n₁) = P₁.substitute x₁ n₁' := by
    rw [substitute_noCapture e P₁ x₁ n₁ hNoCap₁, act_eq_self e P₁ hFixP₁, hFixX₁, he1]
  have hActSub₂ : act e (P₂.substitute x₂ n₂) = P₂.substitute x₂ n₂' := by
    rw [substitute_noCapture e P₂ x₂ n₂ hNoCap₂, act_eq_self e P₂ hFixP₂, hFixX₂, he2]
  have hPresEq : (moved e t₁).1.present = t₂.1.present := by
    ext o
    obtain ⟨a, rfl⟩ := (occurrences e).surjective o
    rw [RestrictionLedgerAction.present, mem_present_issuance a₂, mem_present_issuance a₁,
      mem_present_issuance b₁, mem_present_issuance b₂]
    have hMoveIn : occurrences e a ∈ s.1.present ↔ a ∈ s.1.present := by
      have h := RestrictionLedgerAction.present e s a
      rw [hMovedS] at h; exact h
    have hO₁Fix : occurrences e o₁ = o₁ :=
      Prod.ext (act_eq_self e o₁.1 fun c hc => hFixW c (mem_worldNames_present in₁ hc)) rfl
    have hO₂Fix : occurrences e o₂ = o₂ :=
      Prod.ext (act_eq_self e o₂.1 fun c hc => hFixW c (mem_worldNames_present in₂ hc)) rfl
    have hNe₁ : occurrences e a ≠ o₁ ↔ a ≠ o₁ := by
      conv_lhs => rw [← hO₁Fix]
      rw [ne_eq, ne_eq, (occurrences e).injective.eq_iff]
    have hNe₂ : occurrences e a ≠ o₂ ↔ a ≠ o₂ := by
      conv_lhs => rw [← hO₂Fix]
      rw [ne_eq, ne_eq, (occurrences e).injective.eq_iff]
    have hSub₁Eq : occurrences e a = (P₁.substitute x₁ n₁', k₁) ↔ a = (P₁.substitute x₁ n₁, k₁) := by
      have : occurrences e (P₁.substitute x₁ n₁, k₁) = (P₁.substitute x₁ n₁', k₁) :=
        Prod.ext hActSub₁ rfl
      rw [← this, (occurrences e).injective.eq_iff]
    have hSub₂Eq : occurrences e a = (P₂.substitute x₂ n₂', k₂) ↔ a = (P₂.substitute x₂ n₂, k₂) := by
      have : occurrences e (P₂.substitute x₂ n₂, k₂) = (P₂.substitute x₂ n₂', k₂) :=
        Prod.ext hActSub₂ rfl
      rw [← this, (occurrences e).injective.eq_iff]
    have hSub₁NeO₂ : (P₁.substitute x₁ n₁, k₁) ≠ o₂ := fun h => freshCopy₁ _ (h ▸ in₂)
    have hSub₂NeO₁ : (P₂.substitute x₂ n₂, k₂) ≠ o₁ := fun h => freshCopy₂ _ (h ▸ in₁)
    rw [hMoveIn, hNe₁, hNe₂, hSub₁Eq, hSub₂Eq]
    constructor
    · rintro (⟨⟨ha, hne1⟩ | rfl, hne2⟩ | rfl)
      · exact Or.inl ⟨Or.inl ⟨ha, hne2⟩, hne1⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inr rfl, hSub₂NeO₁⟩
    · rintro (⟨⟨ha, hne2⟩ | rfl, hne1⟩ | rfl)
      · exact Or.inl ⟨Or.inl ⟨ha, hne1⟩, hne2⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inr rfl, hSub₁NeO₂⟩
  have hLedEq : (moved e t₁).2 = t₂.2 := by
    ext n
    obtain ⟨a, rfl⟩ := e.surjective n
    rw [RestrictionLedgerAction.issued, Ledger.ledger_after a₂, Ledger.ledger_after a₁,
      Ledger.ledger_after b₁, Ledger.ledger_after b₂]
    have hLedS : e a ∈ s.2 ↔ a ∈ s.2 := by
      have h := RestrictionLedgerAction.issued e s a
      rw [hMovedS] at h; exact h
    simp only [issuance, List.mem_singleton, hLedS]
    rw [← he1, ← he2, e.injective.eq_iff, e.injective.eq_iff]
    tauto
  have hIso : (storeTransport F).Iso (moved e t₁) t₂ :=
    ⟨⟨sound_sameUpTo (RestrictionLedgerAction.sound e F hFixF t₁Sound) t₂Sound hPresEq, hLedEq⟩⟩
  have hSameRel : ∀ {u v : World}, Sound F u → Sound F v → u.1.present = v.1.present → u.2 = v.2 →
      ∀ a : Pattern, Related F a u ↔ Related F a v := by
    intro u v hu hv hp hl a
    constructor <;> intro rel
    · obtain ⟨ns, os, enum, obs⟩ := rel.shows
      refine ⟨hv, ns, os, ⟨enum.names_nodup, fun n => (enum.mem_names n).trans (hl ▸ Iff.rfl),
        enum.occurrences_nodup, fun o => (enum.mem_occurrences o).trans (hp ▸ Iff.rfl)⟩, obs⟩
    · obtain ⟨ns, os, enum, obs⟩ := rel.shows
      refine ⟨hu, ns, os, ⟨enum.names_nodup, fun n => (enum.mem_names n).trans (hl ▸ Iff.rfl),
        enum.occurrences_nodup, fun o => (enum.mem_occurrences o).trans (hp ▸ Iff.rfl)⟩, obs⟩
  have hRelIff : ∀ a : Pattern, Related F a t₁ ↔ Related F a t₂ := fun a => by
    constructor
    · intro r1
      exact (hSameRel (RestrictionLedgerAction.sound e F hFixF t₁Sound) t₂Sound hPresEq hLedEq a).mp
        (RestrictionLedgerAction.related e F hFixF r1)
    · intro r2
      have rMoved := (hSameRel (RestrictionLedgerAction.sound e F hFixF t₁Sound) t₂Sound hPresEq hLedEq a).mpr r2
      have hFixSymm : NameAlignment.Fixes e.symm F := fun c hc => by
        have := hFixF c hc; exact (e.symm_apply_eq.mpr this.symm)
      have hBack := RestrictionLedgerAction.related e.symm F hFixSymm rMoved
      have hUndo : moved e.symm (moved e t₁) = t₁ := by
        have heq : (moved e.symm (moved e t₁)).1.equations = t₁.1.equations := by
          simp [moved, List.map_map, Function.comp_def, RestrictionNameAction.undo]
        have hpr : (moved e.symm (moved e t₁)).1.present = t₁.1.present := by
          ext o
          simp only [moved, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨o', ho', rfl⟩, rfl⟩
            cases o'
            simpa [occurrences, RestrictionNameAction.processes, RestrictionNameAction.undo] using ho'
          · intro ho
            exact ⟨occurrences e o, ⟨o, ho, rfl⟩, by
              cases o; simp [occurrences, RestrictionNameAction.processes, RestrictionNameAction.undo]⟩
        have hld : (moved e.symm (moved e t₁)).2 = t₁.2 := by
          ext c; simp [moved]
        exact Prod.ext (by cases u1 : (moved e.symm (moved e t₁)).1; cases u2 : t₁.1; simp only [u1, u2] at heq hpr; subst heq hpr; rfl) hld
      rwa [hUndo] at hBack
  have hEqPerm : (moved e t₁).1.equations.Perm t₂.1.equations := by
    have hEqS : s.1.equations.map (fun p => (act e p.1, act e p.2)) = s.1.equations := by
      have h := congrArg (fun w : World => w.1.equations) hMovedS
      exact h
    have hO₁Act : act e o₁.1 = o₁.1 :=
      act_eq_self e o₁.1 fun c hc => hFixW c (mem_worldNames_present in₁ hc)
    have hO₂Act : act e o₂.1 = o₂.1 :=
      act_eq_self e o₂.1 fun c hc => hFixW c (mem_worldNames_present in₂ hc)
    have hNu₁Act : act e (.nu x₁ P₁) = .nu x₁ P₁ := by rw [← isNu₁]; exact hO₁Act
    have hNu₂Act : act e (.nu x₂ P₂) = .nu x₂ P₂ := by rw [← isNu₂]; exact hO₂Act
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
    change List.Perm (t₁.1.equations.map (fun p : Equation Process => (act e p.1, act e p.2)))
      t₂.1.equations
    rw [ht1Eq, ht2Eq]
    simp only [List.map_append, List.map_cons, List.map_nil, hEqS, hNu₁Act, hNu₂Act, hO₁Act, hO₂Act,
      List.append_assoc]
    exact List.Perm.append_left s.1.equations (List.Perm.swap _ _ [])
  have hResIff : ∀ a : Pattern, Related F a t₁ →
      (HoldsResidue (Related F) LedgerPart a t₁ ↔ HoldsResidue (Related F) LedgerPart a t₂) := by
    intro a r1
    have r2 := (hRelIff a).mp r1
    rw [← RestrictionLedgerAction.residue e F hFixF r1,
      ledger_residue_iff (RestrictionLedgerAction.related e F hFixF r1),
      ledger_residue_iff r2]
    have hMent : ∀ n, n ∈ (naming (hidden F)).state (moved e t₁).1 ↔ n ∈ (naming (hidden F)).state t₂.1 := by
      intro n
      change ((∃ p ∈ (moved e t₁).1.equations, n ∈ hidden F p.1 ∨ n ∈ hidden F p.2) ∨
          ∃ o ∈ (moved e t₁).1.present, n ∈ hidden F o.1) ↔
        ((∃ p ∈ t₂.1.equations, n ∈ hidden F p.1 ∨ n ∈ hidden F p.2) ∨
          ∃ o ∈ t₂.1.present, n ∈ hidden F o.1)
      simp only [hEqPerm.mem_iff, hPresEq]
    constructor
    · rintro ⟨n, hmem, hnot⟩
      exact ⟨n, hLedEq ▸ hmem, fun h => hnot ((hMent n).mpr h)⟩
    · rintro ⟨n, hmem, hnot⟩
      exact ⟨n, hLedEq.symm ▸ hmem, fun h => hnot ((hMent n).mp h)⟩
  refine ⟨moves, a₁, a₂, b₂, b₁, hAlign, hFixF, hMovedS, ⟨hIso⟩, hRelIff, hResIff, ?_⟩
  intro fs end₁ run₁
  exact iso_run hIso (moveFiring_run e hFixF t₁Sound run₁)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerExchange
