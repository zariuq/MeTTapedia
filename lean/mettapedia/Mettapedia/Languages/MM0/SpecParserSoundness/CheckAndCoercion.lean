module

public import Mettapedia.Languages.MM0.SpecGrammarStage1
public import Mettapedia.Languages.MM0.SpecGrammarStage2
public import Mettapedia.Languages.MM0.RuleModuleSpecSoundness

public meta import Mettapedia.Languages.MM0.SpecGrammarStage1
import all Mettapedia.Languages.MM0.SpecGrammarStage1
public meta import Mettapedia.Languages.MM0.SpecGrammarStage2
import all Mettapedia.Languages.MM0.SpecGrammarStage2
public meta import Mettapedia.Languages.MM0.RuleModuleSpecSoundness
import all Mettapedia.Languages.MM0.RuleModuleSpecSoundness
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# `MM0Spec.module` Soundness: `checkExpr`, Math Lexer, and Coercion Engine
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecParserSoundness

open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar Derives DerivesItems check)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness

/-! ## Section 1: Canonical Dummy Ordering for `checkExpr` -/

/-- Every dummy variable (`≥ nargs`) occurring in `e` already appears in `acc`. -/
inductive AllDummiesIn (nargs : Nat) (acc : List Nat) : SExpr → Prop where
  | var {v : Nat} (h : nargs ≤ v → v ∈ acc) : AllDummiesIn nargs acc (.var v)
  | app {tid : Nat} {args : List SExpr} (h : ∀ a ∈ args, AllDummiesIn nargs acc a) :
      AllDummiesIn nargs acc (.app tid args)

private theorem allDummiesIn_mono {nargs : Nat} {a1 a2 : List Nat}
    (hsub : ∀ x ∈ a1, x ∈ a2) :
    ∀ {e : SExpr}, AllDummiesIn nargs a1 e → AllDummiesIn nargs a2 e
  | .var _, .var h => .var fun hge => hsub _ (h hge)
  | .app _ _, .app h => .app fun a ha => allDummiesIn_mono hsub (h a ha)

private theorem firstOccDummiesAcc_var (nargs : Nat) (acc : List Nat) (v : Nat) :
    firstOccDummiesAcc nargs acc (.var v) =
      if nargs ≤ v && !acc.contains v then acc ++ [v] else acc := by
  rw [firstOccDummiesAcc.eq_def]

private theorem firstOccDummiesAcc_app (nargs : Nat) (acc : List Nat) (tid : Nat) (args : List SExpr) :
    firstOccDummiesAcc nargs acc (.app tid args) = args.foldl (firstOccDummiesAcc nargs) acc := by
  rw [firstOccDummiesAcc.eq_def]

private theorem listSize_ge_mem {a : SExpr} {es : List SExpr} (ha : a ∈ es) :
    a.size ≤ SExpr.listSize es := by
  induction es with
  | nil => cases ha
  | cons hd tl ih =>
      simp only [SExpr.listSize]
      rcases List.mem_cons.mp ha with rfl | htl
      · omega
      · have := ih htl; omega

private theorem sexpr_size_pos (e : SExpr) : 1 ≤ e.size := by
  cases e <;> simp [SExpr.size]

private theorem firstOccDummiesAcc_eq_of_allDummiesIn (nargs : Nat) :
    ∀ (e : SExpr) (acc : List Nat),
      AllDummiesIn nargs acc e → firstOccDummiesAcc nargs acc e = acc := by
  suffices key : ∀ n (e : SExpr) (acc : List Nat), e.size ≤ n →
      AllDummiesIn nargs acc e → firstOccDummiesAcc nargs acc e = acc from
    fun e acc h => key e.size e acc (Nat.le_refl _) h
  intro n
  induction n with
  | zero => intro e _ hsz; have := sexpr_size_pos e; omega
  | succ n ih =>
      intro e acc hsz h
      cases h with
      | @var v hv =>
          rw [firstOccDummiesAcc_var]
          by_cases hge : nargs ≤ v
          · have hmem : v ∈ acc := hv hge
            simp [hge, hmem]
          · simp [hge]
      | @app tid args hargs =>
          rw [firstOccDummiesAcc_app]
          have hsub : ∀ a ∈ args, a.size ≤ n := fun a ha => by
            have := listSize_ge_mem ha; simp only [SExpr.size] at hsz; omega
          clear hsz
          induction args generalizing acc with
          | nil => rfl
          | cons a rest ihr =>
              have h1 : firstOccDummiesAcc nargs acc a = acc :=
                ih a acc (hsub a List.mem_cons_self) (hargs a List.mem_cons_self)
              simp only [List.foldl_cons, h1]
              exact ihr acc (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
                (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

private theorem firstOccDummiesAcc_prefix (nargs : Nat) :
    ∀ (e : SExpr) (acc : List Nat),
      ∃ ext, firstOccDummiesAcc nargs acc e = acc ++ ext := by
  suffices key : ∀ n (e : SExpr) (acc : List Nat), e.size ≤ n →
      ∃ ext, firstOccDummiesAcc nargs acc e = acc ++ ext from
    fun e acc => key e.size e acc (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro e _ hsz; have := sexpr_size_pos e; omega
  | succ n ih =>
      intro e acc hsz
      cases e with
      | var v =>
          rw [firstOccDummiesAcc_var]
          split
          · exact ⟨[v], rfl⟩
          · exact ⟨[], by simp⟩
      | app tid args =>
          rw [firstOccDummiesAcc_app]
          have hsub : ∀ a ∈ args, a.size ≤ n := fun a ha => by
            have := listSize_ge_mem ha; simp only [SExpr.size] at hsz; omega
          clear hsz
          induction args generalizing acc with
          | nil => exact ⟨[], by simp⟩
          | cons a rest ihr =>
              obtain ⟨ext1, h1⟩ := ih a acc (hsub a List.mem_cons_self)
              obtain ⟨ext2, h2⟩ := ihr (firstOccDummiesAcc nargs acc a)
                (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
              refine ⟨ext1 ++ ext2, ?_⟩
              simp only [List.foldl_cons]
              rw [h2, h1, List.append_assoc]

private theorem allDummiesIn_firstOccDummiesAcc (nargs : Nat) :
    ∀ (e : SExpr) (acc : List Nat),
      AllDummiesIn nargs (firstOccDummiesAcc nargs acc e) e := by
  suffices key : ∀ n (e : SExpr) (acc : List Nat), e.size ≤ n →
      AllDummiesIn nargs (firstOccDummiesAcc nargs acc e) e from
    fun e acc => key e.size e acc (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro e _ hsz; have := sexpr_size_pos e; omega
  | succ n ih =>
      intro e acc hsz
      cases e with
      | var v =>
          refine .var fun hge => ?_
          rw [firstOccDummiesAcc_var]
          by_cases hc : v ∈ acc
          · simp [hge, hc]
          · simp [hge, hc]
      | app tid args =>
          rw [firstOccDummiesAcc_app]
          have hsub : ∀ a ∈ args, a.size ≤ n := fun a ha => by
            have := listSize_ge_mem ha; simp only [SExpr.size] at hsz; omega
          clear hsz
          refine .app fun a ha => ?_
          induction args generalizing acc with
          | nil => cases ha
          | cons hd tl ihr =>
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp ha with rfl | htl
              · have h1 := ih a acc (hsub a List.mem_cons_self)
                have hfold : ∀ (ts : List SExpr) (cur : List Nat),
                    ∃ ext, ts.foldl (firstOccDummiesAcc nargs) cur = cur ++ ext := by
                  intro ts
                  induction ts with
                  | nil => intro cur; exact ⟨[], by simp⟩
                  | cons x xs ihx =>
                      intro cur
                      obtain ⟨e1, h1'⟩ := firstOccDummiesAcc_prefix nargs x cur
                      obtain ⟨e2, h2'⟩ := ihx (firstOccDummiesAcc nargs cur x)
                      exact ⟨e1 ++ e2, by simp only [List.foldl_cons]; rw [h2', h1', List.append_assoc]⟩
                obtain ⟨ext, hext⟩ := hfold tl (firstOccDummiesAcc nargs acc a)
                rw [hext]
                exact allDummiesIn_mono (fun x hx => List.mem_append_left ext hx) h1
              · exact ihr (firstOccDummiesAcc nargs acc hd)
                  (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) htl

/-- Invariant during `checkExprLoop` on a `def` body (empty `rhyps`):
1. `nargs ≤ uh.length` and `drev` contains exactly the dummy variables in `uh[nargs..]` (no duplicates);
2. Every heap element `he ∈ uh` either already has all its dummies recorded in `drev.reverse`,
   or is an in-progress `termSave` ancestor strictly larger than `bound`. -/
private structure DefHeapInv (nargs bound : Nat) (uh : List SExpr) (drev : List Nat) : Prop where
  lenGe : nargs ≤ uh.length
  nodup : drev.Nodup
  geNargs : ∀ v ∈ drev, nargs ≤ v
  hasDummy : ∀ v, v ∈ drev ↔ ∃ i, nargs ≤ i ∧ i < uh.length ∧ uh[i]? = some (.var v)
  entries : ∀ e ∈ uh, AllDummiesIn nargs drev.reverse e ∨ bound < e.size

private theorem defHeapInv_init (nargs bound : Nat) :
    DefHeapInv nargs bound ((List.range nargs).map SExpr.var) [] where
  lenGe := by simp
  nodup := List.nodup_nil
  geNargs := fun _ h => by cases h
  hasDummy := fun v => by
    constructor
    · intro h; cases h
    · rintro ⟨i, hge, hlt, _⟩; simp at hlt; omega
  entries := fun e he => by
    rw [List.mem_map] at he
    rcases he with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact Or.inl (.var fun hge => absurd hi (Nat.not_lt.mpr hge))

private theorem defHeapInv_weaken {nargs b1 b2 : Nat} {uh : List SExpr} {drev : List Nat}
    (hle : b1 ≤ b2) (h : DefHeapInv nargs b2 uh drev) : DefHeapInv nargs b1 uh drev :=
  { h with
    entries := fun e he => (h.entries e he).imp_right (fun hgt => Nat.lt_of_le_of_lt hle hgt) }

private theorem defHeapInv_push_dummy {nargs bound : Nat} {uh : List SExpr} {drev : List Nat}
    {vid : Nat} (h : DefHeapInv nargs bound uh drev) (hge : nargs ≤ vid) (hnot : vid ∉ drev) :
    DefHeapInv nargs bound (uh ++ [.var vid]) (vid :: drev) where
  lenGe := by have := h.lenGe; simp; omega
  nodup := List.nodup_cons.mpr ⟨hnot, h.nodup⟩
  geNargs := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hge
    · exact h.geNargs v hv
  hasDummy := fun v => by
    constructor
    · intro hv
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨uh.length, h.lenGe, by simp, ?_⟩
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · obtain ⟨i, hi, hlt, hget⟩ := (h.hasDummy v).mp hv
        exact ⟨i, hi, by simp; omega, by rw [List.getElem?_append_left hlt]; exact hget⟩
    · rintro ⟨i, hi, hlt, hget⟩
      by_cases hlt' : i < uh.length
      · rw [List.getElem?_append_left hlt'] at hget
        exact List.mem_cons_of_mem _ ((h.hasDummy v).mpr ⟨i, hi, hlt', hget⟩)
      · simp only [List.length_append, List.length_singleton] at hlt
        have heq : i = uh.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        cases Option.some.inj hget
        exact List.mem_cons_self
  entries := fun e he => by
    rcases List.mem_append.mp he with he | he
    · rcases h.entries e he with hall | hgt
      · exact Or.inl (allDummiesIn_mono (fun x hx => by simp [hx]) hall)
      · exact Or.inr hgt
    · rw [List.mem_singleton] at he
      subst he
      exact Or.inl (.var fun _ => by simp)

private theorem defHeapInv_push_app {nargs bound : Nat} {uh : List SExpr} {drev : List Nat}
    {tid : Nat} {eargs : List SExpr} (h : DefHeapInv nargs bound uh drev)
    (hgt : bound < (SExpr.app tid eargs).size) :
    DefHeapInv nargs bound (uh ++ [.app tid eargs]) drev where
  lenGe := by have := h.lenGe; simp; omega
  nodup := h.nodup
  geNargs := h.geNargs
  hasDummy := fun v => by
    constructor
    · intro hv
      obtain ⟨i, hi, hlt, hget⟩ := (h.hasDummy v).mp hv
      exact ⟨i, hi, by simp; omega, by rw [List.getElem?_append_left hlt]; exact hget⟩
    · rintro ⟨i, hi, hlt, hget⟩
      by_cases hlt' : i < uh.length
      · rw [List.getElem?_append_left hlt'] at hget
        exact (h.hasDummy v).mpr ⟨i, hi, hlt', hget⟩
      · simp only [List.length_append, List.length_singleton] at hlt
        have heq : i = uh.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        cases hget
  entries := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact h.entries e he
    · rw [List.mem_singleton] at he; subst he; exact Or.inr hgt

/-- Core fuel induction proving `checkExprLoop` on a `def` body (with `rhyps = []`) discovers
dummies in exact `firstOccDummiesAcc` left-to-right order, even in the presence of `termSave`
and `ref` sharing. -/
private theorem checkExprLoop_firstOcc_both (nargs : Nat) (vs : Nat → Option Nat) (fuel : Nat) :
    (∀ (ucmds : List UnifyCmd) (e : SExpr) (srest uh : List SExpr) (drev dids : List Nat)
        (uhEnd : List SExpr) (bound : Nat),
      e.size ≤ bound →
      2 * ucmds.length ≤ fuel →
      DefHeapInv nargs bound uh drev →
      checkExprLoop nargs vs ucmds (e :: srest) [] uh drev = some (dids, uhEnd) →
      ∃ rest uh1 drev1,
        rest.length < ucmds.length ∧
        drev1.reverse = firstOccDummiesAcc nargs drev.reverse e ∧
        (∀ x ∈ uh1, x ∈ uh ∨ AllDummiesIn nargs drev1.reverse x) ∧
        DefHeapInv nargs bound uh1 drev1 ∧
        checkExprLoop nargs vs rest srest [] uh1 drev1 = some (dids, uhEnd)) ∧
    (∀ (ucmds : List UnifyCmd) (es srest uh : List SExpr) (drev dids : List Nat)
        (uhEnd : List SExpr) (bound : Nat),
      (∀ a ∈ es, a.size ≤ bound) →
      2 * ucmds.length + 1 ≤ fuel →
      DefHeapInv nargs bound uh drev →
      checkExprLoop nargs vs ucmds (es ++ srest) [] uh drev = some (dids, uhEnd) →
      ∃ rest uh1 drev1,
        rest.length ≤ ucmds.length ∧
        drev1.reverse = es.foldl (firstOccDummiesAcc nargs) drev.reverse ∧
        (∀ x ∈ uh1, x ∈ uh ∨ AllDummiesIn nargs drev1.reverse x) ∧
        DefHeapInv nargs bound uh1 drev1 ∧
        checkExprLoop nargs vs rest srest [] uh1 drev1 = some (dids, uhEnd)) := by
  induction fuel with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro ucmds e srest uh drev dids uhEnd bound _ hfuel _ hrun
        have hu : ucmds = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu; cases hrun
      · intro ucmds _ _ _ _ _ _ _ _ hfuel _ _; omega
  | succ fuel ih =>
      rcases ih with ⟨ihExpr, ihList⟩
      refine ⟨?_, ?_⟩
      · intro ucmds e srest uh drev dids uhEnd bound hle hfuel hinv hrun
        cases ucmds with
        | nil => cases hrun
        | cons cmd urest =>
            cases cmd with
            | ref idx =>
                unfold checkExprLoop at hrun
                cases hget : uh[idx]? with
                | none => simp [hget] at hrun
                | some he =>
                    simp only [hget] at hrun
                    split at hrun
                    · next heq =>
                        have heEq : he = e := (deepEq_iff_eq he e).mp heq
                        subst heEq
                        have hmem : he ∈ uh := List.mem_of_getElem? hget
                        rcases hinv.entries he hmem with hall | hgt
                        · refine ⟨urest, uh, drev, by simp, ?_, fun x hx => Or.inl hx, hinv, hrun⟩
                          exact (firstOccDummiesAcc_eq_of_allDummiesIn nargs he drev.reverse hall).symm
                        · omega
                    · cases hrun
            | dummy wsrt =>
                cases e with
                | app _ _ => cases hrun
                | var vid =>
                    unfold checkExprLoop at hrun
                    split at hrun
                    · next hge =>
                        cases hvs : vs vid with
                        | none => simp [hvs] at hrun
                        | some gsrt =>
                            simp only [hvs] at hrun
                            split at hrun
                            · next hok =>
                                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
                                have hnot : vid ∉ drev := by
                                  intro hmem
                                  have htrue := (uheapHasDummy_iff nargs uh vid).mpr
                                    ((hinv.hasDummy vid).mp hmem)
                                  rw [hok.2] at htrue; exact Bool.noConfusion htrue
                                refine ⟨urest, uh ++ [.var vid], vid :: drev, by simp, ?_, ?_,
                                  defHeapInv_push_dummy hinv hge hnot, hrun⟩
                                · rw [firstOccDummiesAcc_var]
                                  simp [hge, hnot]
                                · intro x hx
                                  rcases List.mem_append.mp hx with hx | hx
                                  · exact Or.inl hx
                                  · rw [List.mem_singleton] at hx; subst hx
                                    exact Or.inr (.var fun _ => by simp)
                            · cases hrun
                    · cases hrun
            | term tid =>
                cases e with
                | var _ => cases hrun
                | app gtid eargs =>
                    unfold checkExprLoop at hrun
                    split at hrun
                    · have hbound : ∀ a ∈ eargs, a.size ≤ bound := fun a ha => by
                        have h1 := listSize_ge_mem ha
                        simp only [SExpr.size] at hle; omega
                      have hfuel' : 2 * urest.length + 1 ≤ fuel := by
                        simp only [List.length_cons] at hfuel; omega
                      obtain ⟨rest, uh1, drev1, hlen, hf, hnew, hinv1, hrun1⟩ :=
                        ihList urest eargs srest uh drev dids uhEnd bound hbound hfuel' hinv hrun
                      exact ⟨rest, uh1, drev1, by simp; omega, by rw [firstOccDummiesAcc_app]; exact hf,
                        hnew, hinv1, hrun1⟩
                    · cases hrun
            | termSave tid =>
                cases e with
                | var _ => cases hrun
                | app gtid eargs =>
                    unfold checkExprLoop at hrun
                    split at hrun
                    · let bInner := (SExpr.app gtid eargs).size - 1
                      have hbLe : bInner ≤ bound := by omega
                      have hgtSelf : bInner < (SExpr.app gtid eargs).size := by
                        have := sexpr_size_pos (.app gtid eargs); omega
                      have hinvInner : DefHeapInv nargs bInner (uh ++ [.app gtid eargs]) drev :=
                        defHeapInv_push_app (defHeapInv_weaken hbLe hinv) hgtSelf
                      have hboundInner : ∀ a ∈ eargs, a.size ≤ bInner := fun a ha => by
                        have h1 := listSize_ge_mem ha
                        simp only [bInner, SExpr.size]; omega
                      have hfuel' : 2 * urest.length + 1 ≤ fuel := by
                        simp only [List.length_cons] at hfuel; omega
                      obtain ⟨rest, uh1, drev1, hlen, hf, hnew, hinv1, hrun1⟩ :=
                        ihList urest eargs srest (uh ++ [.app gtid eargs]) drev dids uhEnd bInner
                          hboundInner hfuel' hinvInner hrun
                      have hfApp : drev1.reverse = firstOccDummiesAcc nargs drev.reverse (.app gtid eargs) := by
                        rw [firstOccDummiesAcc_app]; exact hf
                      have hallSelf : AllDummiesIn nargs drev1.reverse (.app gtid eargs) := by
                        rw [hfApp]; exact allDummiesIn_firstOccDummiesAcc nargs (.app gtid eargs) drev.reverse
                      have hsub : ∀ x ∈ drev.reverse, x ∈ drev1.reverse := by
                        obtain ⟨ext, hext⟩ := firstOccDummiesAcc_prefix nargs (.app gtid eargs) drev.reverse
                        intro x hx; rw [hfApp, hext]; exact List.mem_append_left ext hx
                      have hnew' : ∀ x ∈ uh1, x ∈ uh ∨ AllDummiesIn nargs drev1.reverse x := by
                        intro x hx
                        rcases hnew x hx with hx' | hall
                        · rcases List.mem_append.mp hx' with hx'' | hx''
                          · exact Or.inl hx''
                          · rw [List.mem_singleton] at hx''; subst hx''; exact Or.inr hallSelf
                        · exact Or.inr hall
                      have hinvRestored : DefHeapInv nargs bound uh1 drev1 :=
                        { hinv1 with
                          entries := fun x hx => by
                            rcases hnew' x hx with hx0 | hall
                            · rcases hinv.entries x hx0 with hall0 | hgt0
                              · exact Or.inl (allDummiesIn_mono hsub hall0)
                              · exact Or.inr hgt0
                            · exact Or.inl hall }
                      exact ⟨rest, uh1, drev1, by simp; omega, hfApp, hnew', hinvRestored, hrun1⟩
                    · cases hrun
            | hyp => cases hrun
      · intro ucmds es srest uh drev dids uhEnd bound hbound hfuel hinv hrun
        cases es with
        | nil =>
            exact ⟨ucmds, uh, drev, Nat.le_refl _, rfl, fun x hx => Or.inl hx, hinv, hrun⟩
        | cons a tl =>
            simp only [List.cons_append] at hrun
            have haLe : a.size ≤ bound := hbound a List.mem_cons_self
            have hfuel1 : 2 * ucmds.length ≤ fuel := by omega
            obtain ⟨rest1, uh1, drev1, hlen1, hf1, hnew1, hinv1, hrun1⟩ :=
              ihExpr ucmds a (tl ++ srest) uh drev dids uhEnd bound haLe hfuel1 hinv hrun
            have hfuel2 : 2 * rest1.length + 1 ≤ fuel := by omega
            obtain ⟨rest2, uh2, drev2, hlen2, hf2, hnew2, hinv2, hrun2⟩ :=
              ihList rest1 tl srest uh1 drev1 dids uhEnd bound
                (fun x hx => hbound x (List.mem_cons_of_mem _ hx)) hfuel2 hinv1 hrun1
            have hsub12 : ∀ x ∈ drev1.reverse, x ∈ drev2.reverse := by
              rw [hf2]
              have hfoldSub : ∀ (ys : List SExpr) (acc : List Nat),
                  ∀ x ∈ acc, x ∈ ys.foldl (firstOccDummiesAcc nargs) acc := by
                intro ys
                induction ys with
                | nil => intro acc x hx; exact hx
                | cons y ys' ihy =>
                    intro acc x hx
                    simp only [List.foldl_cons]
                    obtain ⟨ext, hext⟩ := firstOccDummiesAcc_prefix nargs y acc
                    exact ihy (firstOccDummiesAcc nargs acc y) x (hext ▸ List.mem_append_left ext hx)
              exact hfoldSub tl drev1.reverse
            refine ⟨rest2, uh2, drev2, by omega, ?_, ?_, hinv2, hrun2⟩
            · simp only [List.foldl_cons, ← hf1]; exact hf2
            · intro x hx
              rcases hnew2 x hx with hx1 | hall2
              · rcases hnew1 x hx1 with hx0 | hall1
                · exact Or.inl hx0
                · exact Or.inr (allDummiesIn_mono hsub12 hall1)
              · exact Or.inr hall2

/-- **Canonical Dummy Ordering Theorem:** any accepted `checkExpr` run on a `def` body `body`
produces `dids = firstOccDummies nargs body` (exact left-to-right first-occurrence order). -/
theorem checkExpr_def_dids_eq_firstOccDummies
    (nargs : Nat) (vs : Nat → Option Nat) (ucmds : List UnifyCmd)
    (body : SExpr) (dids : List Nat)
    (hcheck : checkExpr nargs vs ucmds body [] = some dids) :
    dids = firstOccDummies nargs body := by
  unfold checkExpr at hcheck
  cases hrun : checkExprLoop nargs vs ucmds [body] [] ((List.range nargs).map SExpr.var) [] with
  | none => simp [hrun] at hcheck
  | some res =>
      rcases res with ⟨d, uhEnd⟩
      simp only [hrun, Option.map_some, Option.some.injEq] at hcheck
      subst d
      have hboth := checkExprLoop_firstOcc_both nargs vs (2 * ucmds.length)
      obtain ⟨rest, uh1, drev1, _, hf, _, _, hrunRest⟩ :=
        hboth.1 ucmds body [] ((List.range nargs).map SExpr.var) [] dids uhEnd body.size
          (Nat.le_refl _) (Nat.le_refl _) (defHeapInv_init nargs body.size) hrun
      cases rest with
      | nil =>
          simp only [checkExprLoop, Option.some.injEq, Prod.mk.injEq] at hrunRest
          rw [← hrunRest.1, hf]; rfl
      | cons cmd _ =>
          cases cmd <;> simp [checkExprLoop] at hrunRest

private theorem mapM_eq_some_of_map_eq_map_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.map f = ys.map some → xs.mapM f = some ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hxy, hrest⟩ := h
      have ih := mapM_eq_some_of_map_eq_map_some f xs ys hrest
      simp [hxy, ih]

/-- **Definition-Body Canonicalization Refinement:** combining `checkExpr_def_dids_eq_firstOccDummies`
and `RuleModuleSpecSoundness.checkExpr_def_refines_decodeExpr`, any accepted `checkExpr` run on a
`def` body yields the exact `Definition.Body` produced by `SpecGrammarStage2.canonicalizeDefBody`. -/
theorem checkExpr_def_eq_canonicalizeDefBody
    (terms : List TermEntry) (nargs : Nat) (vs : Nat → Option Nat)
    (ucmds : List UnifyCmd) (body : SExpr) (dids : List Nat)
    (harity : body.AritiesOk (Statements.arityOf terms))
    (hcheck : checkExpr nargs vs ucmds body [] = some dids) :
    dids = firstOccDummies nargs body ∧
    ∃ (pt : Preterm) (dec : Statements.Decoding),
      Statements.decodeExpr (Statements.arityOf terms) nargs (2 * ucmds.length + 2)
        (Statements.initial nargs) ucmds = some (pt, dec, []) ∧
      canonicalizeDefBody nargs vs body = some ⟨dec.dummies, pt⟩ := by
  have hdids : dids = firstOccDummies nargs body :=
    checkExpr_def_dids_eq_firstOccDummies nargs vs ucmds body dids hcheck
  obtain ⟨pt, dec, hdec, hren, hmap, _⟩ :=
    checkExpr_def_refines_decodeExpr terms nargs vs ucmds body dids harity hcheck
  refine ⟨hdids, pt, dec, hdec, ?_⟩
  unfold canonicalizeDefBody
  dsimp only
  rw [← hdids, mapM_eq_some_of_map_eq_map_some vs dids dec.dummies hmap]
  simp [hren]

/-! ## Section 2: Secondary Math Lexer (`ws.math`, `math.at-end`, `math.tok`) -/

/-- Exact transcription of `ws.math` in `MM0Spec.module` (lines 1554–1557). -/
def wsMath : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isBlankByte b then wsMath rest else b :: rest

/-- Exact transcription of `math.at-end` in `MM0Spec.module` (lines 2076–2077). -/
def mathAtEnd : List UInt8 → Bool
  | [] => true
  | b :: _ => b == 0x24

/-- Initial delimiter table matching `spec.init` (`0x20 ↦ 3`, `0x0A ↦ 3`, `'$' ↦ 2`). -/
def initDelims : Nat → Nat
  | 32 => 3
  | 10 => 3
  | 36 => 2
  | _ => 0

def addDelimFlag (dt : Nat → Nat) (n flag : Nat) : Nat → Nat :=
  fun k => if k == n then dt k ||| flag else dt k

/-- Exact transcription of `math.tok.loop` and `math.tok` in `MM0Spec.module` (lines 2079–2088). -/
def mathTokLoop (dt : Nat → Nat) : List UInt8 → Bool → List UInt8 → List UInt8 × List UInt8
  | bs, true, acc => (acc.reverse, wsMath bs)
  | [], false, acc => (acc.reverse, [])
  | b :: rest, false, acc =>
      let df := dt b.toNat
      if (df &&& 2) != 0 then (acc.reverse, wsMath (b :: rest))
      else mathTokLoop dt rest ((df &&& 1) != 0) (b :: acc)

def mathTok (dt : Nat → Nat) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
      if b == 0x24 then none
      else some (mathTokLoop dt rest ((dt b.toNat &&& 1) != 0) [b])

/-- Correspondence between `MM0Spec.module`'s delimiter table `dt` and `Math.Env`'s `left`/`right`. -/
def DelimsRel (left right : List Nat) (dt : Nat → Nat) : Prop :=
  (∀ n, n ≠ 32 → n ≠ 10 → n ≠ 36 →
    ((dt n &&& 1) != 0) = left.contains n ∧
    ((dt n &&& 2) != 0) = right.contains n) ∧
  dt 32 = 3 ∧ dt 10 = 3 ∧ (dt 36 &&& 2) != 0

theorem delimsRel_init : DelimsRel [] [] initDelims := by
  refine ⟨fun n h32 h10 h36 => ?_, rfl, rfl, rfl⟩
  have h0 : initDelims n = 0 := by
    unfold initDelims
    split
    · exact absurd rfl h32
    · exact absurd rfl h10
    · exact absurd rfl h36
    · rfl
  simp [h0]

private theorem testBit_one_succ (k : Nat) : Nat.testBit 1 (k + 1) = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.div_eq_of_lt (by omega)]
  rfl

private theorem testBit_two_succ_succ (k : Nat) : Nat.testBit 2 (k + 2) = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.div_eq_of_lt (by omega)]
  rfl

private theorem nat_or1_and1 (x : Nat) : ((x ||| 1) &&& 1) = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases i with
  | zero => simp
  | succ k => simp [testBit_one_succ]

private theorem nat_or1_and2 (x : Nat) : ((x ||| 1) &&& 2) = (x &&& 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases i with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp [testBit_one_succ]
      | succ m => simp [testBit_one_succ, testBit_two_succ_succ]

private theorem nat_or2_and1 (x : Nat) : ((x ||| 2) &&& 1) = (x &&& 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases i with
  | zero => simp
  | succ k => simp [testBit_one_succ]

private theorem nat_or2_and2 (x : Nat) : ((x ||| 2) &&& 2) = 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases i with
  | zero => simp
  | succ k =>
      cases k with
      | zero =>
          have h21 : Nat.testBit 2 1 = true := by decide
          simp [h21]
      | succ m => simp [testBit_two_succ_succ]

theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  simp only [UInt8.toNat] at h
  exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq h)

theorem delimsRel_addLeft {left right : List Nat} {dt : Nat → Nat} {b : Nat}
    (hrel : DelimsRel left right dt) (h32 : b ≠ 32) (h10 : b ≠ 10) (h36 : b ≠ 36) :
    DelimsRel (left ++ [b]) right (addDelimFlag dt b 1) := by
  refine ⟨fun n hn32 hn10 hn36 => ?_, ?_, ?_, ?_⟩
  · unfold addDelimFlag
    by_cases heq : n = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, nat_or1_and1, nat_or1_and2]
      refine ⟨by simp, (hrel.1 n hn32 hn10 hn36).2⟩
    · have hne : (n == b) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hmem : (left ++ [b]).contains n = left.contains n := by
        simp [heq]
      rw [hmem]
      exact hrel.1 n hn32 hn10 hn36
  · simp [addDelimFlag, beq_false_of_ne h32.symm, hrel.2.1]
  · simp [addDelimFlag, beq_false_of_ne h10.symm, hrel.2.2.1]
  · simp [addDelimFlag, beq_false_of_ne h36.symm, hrel.2.2.2]

theorem delimsRel_addRight {left right : List Nat} {dt : Nat → Nat} {b : Nat}
    (hrel : DelimsRel left right dt) (h32 : b ≠ 32) (h10 : b ≠ 10) (h36 : b ≠ 36) :
    DelimsRel left (right ++ [b]) (addDelimFlag dt b 2) := by
  refine ⟨fun n hn32 hn10 hn36 => ?_, ?_, ?_, ?_⟩
  · unfold addDelimFlag
    by_cases heq : n = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, nat_or2_and1, nat_or2_and2]
      refine ⟨(hrel.1 n hn32 hn10 hn36).1, by simp⟩
    · have hne : (n == b) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hmem : (right ++ [b]).contains n = right.contains n := by
        simp [heq]
      rw [hmem]
      exact hrel.1 n hn32 hn10 hn36
  · simp [addDelimFlag, beq_false_of_ne h32.symm, hrel.2.1]
  · simp [addDelimFlag, beq_false_of_ne h10.symm, hrel.2.2.1]
  · simp [addDelimFlag, beq_false_of_ne h36.symm, hrel.2.2.2]

theorem isBlankByte_iff_isMathSpace (b : UInt8) :
    isBlankByte b = isMathSpace b.toNat := by
  unfold isBlankByte isMathSpace
  have h1 : (b == (0x20 : UInt8)) = (b.toNat == 32) := by
    cases h : (b == (0x20 : UInt8))
    · have hne : b ≠ 0x20 := beq_eq_false_iff_ne.mp h
      have : b.toNat ≠ 32 := fun h' => hne (uint8_eq_of_toNat h')
      exact (beq_false_of_ne this).symm
    · have heq : b = 0x20 := eq_of_beq h; subst heq; rfl
  have h2 : (b == (0x0A : UInt8)) = (b.toNat == 10) := by
    cases h : (b == (0x0A : UInt8))
    · have hne : b ≠ 0x0A := beq_eq_false_iff_ne.mp h
      have : b.toNat ≠ 10 := fun h' => hne (uint8_eq_of_toNat h')
      exact (beq_false_of_ne this).symm
    · have heq : b = 0x0A := eq_of_beq h; subst heq; rfl
  rw [h1, h2]

private theorem wsMath_split_dollar (inner after : List UInt8) :
    ∃ inner', inner'.length ≤ inner.length ∧
      (∀ x ∈ inner', x ∈ inner) ∧
      wsMath (inner ++ 0x24 :: after) = inner' ++ 0x24 :: after ∧
      (∀ b r, inner' = b :: r → isBlankByte b = false) ∧
      (∀ left right, lexGo left right [] (inner.map UInt8.toNat) =
        lexGo left right [] (inner'.map UInt8.toNat)) := by
  induction inner with
  | nil => exact ⟨[], Nat.le_refl _, fun _ h => h, rfl, (fun _ _ h => by cases h), fun _ _ => rfl⟩
  | cons b rest ih =>
      simp only [List.cons_append, wsMath]
      by_cases hb : isBlankByte b = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨inner', hlen, hsub, hws, hhead, hlex⟩ := ih
        refine ⟨inner', by simp; omega, fun x hx => List.mem_cons_of_mem _ (hsub x hx),
          hws, hhead, fun left right => ?_⟩
        have hms : isMathSpace b.toNat = true := (isBlankByte_iff_isMathSpace b).symm.trans hb
        simp only [List.map_cons, lexGo, hms, ↓reduceIte, List.isEmpty_nil, List.nil_append]
        exact hlex left right
      · have hbf : isBlankByte b = false := by cases h : isBlankByte b <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨b :: rest, Nat.le_refl _, fun _ h => h, rfl, (fun _ _ h => by cases h; exact hbf),
          fun _ _ => rfl⟩

theorem bytesOf_bytesToRawString (bs : List UInt8) :
    bytesOf (bytesToRawString bs) = bs.map UInt8.toNat := by
  unfold bytesOf bytesToRawString
  rw [String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.map_cons, Function.comp_apply, char_ofNat_uint8_toNat]
      exact congrArg (b.toNat :: ·) ih

theorem ofBytes_map_toNat (bs : List UInt8) :
    ofBytes (bs.map UInt8.toNat) = bytesToRawString bs := by
  unfold ofBytes bytesToRawString
  rw [List.map_map]; rfl

theorem inside_math_bytes (inner : List UInt8) :
    inside (bytesToRawString (0x24 :: inner ++ [0x24])) = bytesToRawString inner := by
  unfold inside bytesToRawString
  rw [String.toList_ofList]
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
    List.drop_succ_cons, List.drop_zero, List.dropLast_concat]

theorem mathAtEnd_spec {left right : List Nat} (inner after : List UInt8)
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24) :
    (mathAtEnd (wsMath (inner ++ 0x24 :: after)) = true ↔
      mathTokens left right (bytesToRawString inner) = []) ∧
    (mathAtEnd (wsMath (inner ++ 0x24 :: after)) = true →
      wsMath (inner ++ 0x24 :: after) = 0x24 :: after) := by
  obtain ⟨inner', _, hsub, hws, hhead, hlex⟩ := wsMath_split_dollar inner after
  rw [hws]
  have hmt : mathTokens left right (bytesToRawString inner) =
      (lexGo left right [] (inner'.map UInt8.toNat)).map ofBytes := by
    unfold mathTokens
    rw [bytesOf_bytesToRawString, hlex left right]
  rw [hmt]
  cases inner' with
  | nil =>
      simp [mathAtEnd, lexGo]
  | cons b rest =>
      have hne : b ≠ 0x24 := hnoDol b (hsub b List.mem_cons_self)
      have hbf : isBlankByte b = false := hhead b rest rfl
      have hms : isMathSpace b.toNat = false := (isBlankByte_iff_isMathSpace b).symm.trans hbf
      have hfalse : mathAtEnd ((b :: rest) ++ 0x24 :: after) = false := by
        simp [mathAtEnd, beq_false_of_ne hne]
      have hnonnil : lexGo left right [] (b.toNat :: rest.map UInt8.toNat) ≠ [] := by
        have hsound := lexGo_sound left right (b.toNat :: rest.map UInt8.toNat)
        intro hempty
        rw [hempty] at hsound
        generalize hx : b.toNat :: rest.map UInt8.toNat = xs at hsound
        cases hsound with
        | nil => cases hx
        | space hs _ =>
            cases hx; rw [hms] at hs; exact Bool.noConfusion hs
      constructor
      · constructor
        · intro ht; rw [hfalse] at ht; exact Bool.noConfusion ht
        · intro he; exact absurd (List.map_eq_nil_iff.mp he) hnonnil
      · intro ht; rw [hfalse] at ht; exact Bool.noConfusion ht

private theorem mathTokLoop_spec {left right : List Nat} {dt : Nat → Nat}
    (hrel : DelimsRel left right dt) (after : List UInt8) :
    ∀ (rem acc : List UInt8) (prevLeft : Bool),
      (∀ b ∈ rem, b ≠ 0x24) →
      (∀ b ∈ acc, b ≠ 0x24 ∧ isBlankByte b = false) →
      (∀ a r, acc = a :: r → prevLeft = left.contains a.toNat) →
      acc ≠ [] →
      ∃ tok rem',
        mathTokLoop dt (rem ++ 0x24 :: after) prevLeft acc = (tok, wsMath (rem' ++ 0x24 :: after)) ∧
        tok ≠ [] ∧
        (∀ b ∈ tok, b ≠ 0x24) ∧
        (∀ b ∈ rem', b ≠ 0x24) ∧
        rem'.length ≤ rem.length ∧
        lexGo left right (acc.map UInt8.toNat) (rem.map UInt8.toNat) =
          tok.map UInt8.toNat :: lexGo left right [] (rem'.map UInt8.toNat) := by
  intro rem
  induction rem with
  | nil =>
      intro acc prevLeft _ hacc hpl hne
      cases prevLeft with
      | true =>
          refine ⟨acc.reverse, [], rfl, by simp [hne], ?_, (fun _ h => by cases h), Nat.le_refl _, ?_⟩
          · intro b hb; exact (hacc b (List.mem_reverse.mp hb)).1
          · cases acc with
            | nil => exact absurd rfl hne
            | cons _ _ => simp [lexGo, List.map_reverse]
      | false =>
          have hd : (dt (0x24 : UInt8).toNat &&& 2) != 0 := hrel.2.2.2
          refine ⟨acc.reverse, [], ?_, by simp [hne], ?_, (fun _ h => by cases h), Nat.le_refl _, ?_⟩
          · simp only [List.nil_append, mathTokLoop, hd, ↓reduceIte]
          · intro b hb; exact (hacc b (List.mem_reverse.mp hb)).1
          · cases acc with
            | nil => exact absurd rfl hne
            | cons _ _ => simp [lexGo, List.map_reverse]
  | cons b rest ih =>
      intro acc prevLeft hnoDol hacc hpl hne
      cases acc with
      | nil => exact absurd rfl hne
      | cons a aTail =>
          have hplEq : prevLeft = left.contains a.toNat := hpl a aTail rfl
          subst hplEq
          cases hleft : left.contains a.toNat with
          | true =>
              refine ⟨(a :: aTail).reverse, b :: rest, ?_, by simp, ?_, hnoDol, Nat.le_refl _, ?_⟩
              · simp [mathTokLoop]
              · intro x hx; exact (hacc x (List.mem_reverse.mp hx)).1
              · by_cases hsp : isMathSpace b.toNat = true
                · simp only [List.map_cons, lexGo, hsp, ↓reduceIte, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_eq_true, List.singleton_append, List.nil_append,
                    List.map_reverse]
                · have hspf : isMathSpace b.toNat = false := by cases h : isMathSpace b.toNat <;> simp_all
                  simp only [List.map_cons, lexGo, hspf, Bool.false_eq_true, ↓reduceIte, hleft,
                    Bool.true_or, List.map_reverse]
          | false =>
              have hbNoDol : b ≠ 0x24 := hnoDol b List.mem_cons_self
              have hb36 : b.toNat ≠ 36 := fun h => hbNoDol (uint8_eq_of_toNat h)
              by_cases hsp : isBlankByte b = true
              · have hms : isMathSpace b.toNat = true := (isBlankByte_iff_isMathSpace b).symm.trans hsp
                have hdt : (dt b.toNat &&& 2) != 0 := by
                  unfold isMathSpace at hms
                  simp only [Bool.or_eq_true, beq_iff_eq] at hms
                  rcases hms with h32 | h10
                  · rw [h32, hrel.2.1]; rfl
                  · rw [h10, hrel.2.2.1]; rfl
                refine ⟨(a :: aTail).reverse, b :: rest, ?_, by simp, ?_, hnoDol, Nat.le_refl _, ?_⟩
                · simp only [List.cons_append, mathTokLoop, hdt, ↓reduceIte]
                · intro x hx; exact (hacc x (List.mem_reverse.mp hx)).1
                · simp only [List.map_cons, lexGo, hms, ↓reduceIte, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_eq_true, List.singleton_append, List.nil_append,
                    List.map_reverse]
              · have hbf : isBlankByte b = false := by cases h : isBlankByte b <;> simp_all
                have hms : isMathSpace b.toNat = false := (isBlankByte_iff_isMathSpace b).symm.trans hbf
                have h32 : b.toNat ≠ 32 := fun h => by
                  have : isMathSpace b.toNat = true := by simp [isMathSpace, h]
                  rw [hms] at this; exact Bool.noConfusion this
                have h10 : b.toNat ≠ 10 := fun h => by
                  have : isMathSpace b.toNat = true := by simp [isMathSpace, h]
                  rw [hms] at this; exact Bool.noConfusion this
                have ⟨hlb, hrb⟩ := hrel.1 b.toNat h32 h10 hb36
                cases hrc : right.contains b.toNat with
                | true =>
                    rw [hrc] at hrb
                    refine ⟨(a :: aTail).reverse, b :: rest, ?_, by simp, ?_, hnoDol, Nat.le_refl _, ?_⟩
                    · simp only [List.cons_append, mathTokLoop, hrb, ↓reduceIte]
                    · intro x hx; exact (hacc x (List.mem_reverse.mp hx)).1
                    · simp only [List.map_cons, lexGo, hms, Bool.false_eq_true, ↓reduceIte,
                        hleft, hrc, Bool.or_true, List.map_reverse]
                | false =>
                    rw [hrc] at hrb
                    have hacc' : ∀ x ∈ b :: a :: aTail, x ≠ 0x24 ∧ isBlankByte x = false := by
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact ⟨hbNoDol, hbf⟩
                      · exact hacc x hx
                    obtain ⟨tok, rem', hloop, htokNe, htokNoDol, hremNoDol, hlen, hlex⟩ :=
                      ih (b :: a :: aTail) ((dt b.toNat &&& 1) != 0)
                        (fun x hx => hnoDol x (List.mem_cons_of_mem _ hx))
                        hacc'
                        (fun x r heq => by cases heq; exact hlb)
                        (List.cons_ne_nil _ _)
                    refine ⟨tok, rem', ?_, htokNe, htokNoDol, hremNoDol, by simp; omega, ?_⟩
                    · simp only [List.cons_append, mathTokLoop, hrb, Bool.false_eq_true, ↓reduceIte]
                      exact hloop
                    · simp only [List.map_cons, lexGo, hms, hleft, hrc, Bool.or_self,
                        Bool.false_eq_true, ↓reduceIte]
                      exact hlex

/-- **Secondary Math Lexer Soundness Theorem:** calling `MM0Spec.module`'s `math.tok` on a
`ws.math`-trimmed byte buffer `wsMath (inner ++ 0x24 :: after)` pops the exact head token of
`Math.mathTokens left right (bytesToRawString inner)` and leaves a strictly shorter `inner'`. -/
theorem mathTok_spec {left right : List Nat} {dt : Nat → Nat}
    (hrel : DelimsRel left right dt) (inner after : List UInt8)
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24) {tokBytes rest : List UInt8}
    (htok : mathTok dt (wsMath (inner ++ 0x24 :: after)) = some (tokBytes, rest)) :
    tokBytes ≠ [] ∧
    (∀ b ∈ tokBytes, b ≠ 0x24) ∧
    ∃ inner',
      inner'.length < inner.length ∧
      (∀ b ∈ inner', b ≠ 0x24) ∧
      rest = wsMath (inner' ++ 0x24 :: after) ∧
      mathTokens left right (bytesToRawString inner) =
        bytesToRawString tokBytes :: mathTokens left right (bytesToRawString inner') := by
  obtain ⟨inner1, hlen1, hsub1, hws1, hhead1, hlex1⟩ := wsMath_split_dollar inner after
  rw [hws1] at htok
  cases inner1 with
  | nil => simp [mathTok] at htok
  | cons b rem =>
      have hbNoDol : b ≠ 0x24 := hnoDol b (hsub1 b List.mem_cons_self)
      have hbf : isBlankByte b = false := hhead1 b rem rfl
      have hms : isMathSpace b.toNat = false := (isBlankByte_iff_isMathSpace b).symm.trans hbf
      have hb36 : b.toNat ≠ 36 := fun h => hbNoDol (uint8_eq_of_toNat h)
      have hb32 : b.toNat ≠ 32 := fun h => by
        have : isMathSpace b.toNat = true := by simp [isMathSpace, h]
        rw [hms] at this; exact Bool.noConfusion this
      have hb10 : b.toNat ≠ 10 := fun h => by
        have : isMathSpace b.toNat = true := by simp [isMathSpace, h]
        rw [hms] at this; exact Bool.noConfusion this
      have hlb := (hrel.1 b.toNat hb32 hb10 hb36).1
      simp only [List.cons_append, mathTok, beq_false_of_ne hbNoDol, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at htok
      obtain ⟨tok, rem', hloop, htokNe, htokNoDol, hremNoDol, hlen', hlexLoop⟩ :=
        mathTokLoop_spec hrel after rem [b] ((dt b.toNat &&& 1) != 0)
          (fun x hx => hnoDol x (hsub1 x (List.mem_cons_of_mem _ hx)))
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hbNoDol, hbf⟩)
          (fun x r heq => by cases heq; exact hlb)
          (List.cons_ne_nil _ _)
      rw [hloop, Prod.mk.injEq] at htok
      obtain ⟨rfl, rfl⟩ := htok
      refine ⟨htokNe, htokNoDol, rem', by simp at hlen1; omega, hremNoDol, rfl, ?_⟩
      unfold mathTokens
      rw [bytesOf_bytesToRawString, bytesOf_bytesToRawString, hlex1 left right]
      simp only [List.map_cons, lexGo, hms, Bool.false_eq_true, ↓reduceIte]
      have hlexLoop' : lexGo left right [b.toNat] (rem.map UInt8.toNat) =
          tok.map UInt8.toNat :: lexGo left right [] (rem'.map UInt8.toNat) := by
        simpa using hlexLoop
      rw [hlexLoop', List.map_cons, ofBytes_map_toNat]

/-! ## Section 3: Coercion Table & Union-Find Refinement -/

/-- Exact bijection between sort names (`env.sorts`) and numeric sort IDs `0 .. nsorts - 1`. -/
def SortMapRel (env : Env) (sortIdx : List (String × Nat)) (nsorts : Nat) : Prop :=
  sortIdx.length = nsorts ∧
  (∀ nm id, sortIdx.lookup nm = some id → id < nsorts) ∧
  (∀ nm1 nm2 id, sortIdx.lookup nm1 = some id → sortIdx.lookup nm2 = some id → nm1 = nm2) ∧
  (∀ id, id < nsorts → ∃ nm, sortIdx.lookup nm = some id) ∧
  (∀ nm, (sortIdx.lookup nm).isSome = true ↔ ∃ pr, (nm, pr) ∈ env.sorts)

/-- Exact bijection between term names (`env.terms`) and numeric term IDs `0 .. nterms - 1`,
agreeing with `termSig` on arity, boundness, argument sorts, and return sort. -/
def TermMapRel (env : Env) (sortIdx termIdx : List (String × Nat))
    (termSig : TermSignature) (nterms : Nat) : Prop :=
  termIdx.length = nterms ∧
  (∀ f tid, termIdx.lookup f = some tid → tid < nterms) ∧
  (∀ f1 f2 tid, termIdx.lookup f1 = some tid → termIdx.lookup f2 = some tid → f1 = f2) ∧
  (∀ tid, tid < nterms → ∃ f, termIdx.lookup f = some tid) ∧
  (∀ f tid, termIdx.lookup f = some tid →
    ∃ ts decl, env.term? f = some ts ∧ termSig tid = some decl ∧
      decl.arguments.length = ts.args.length ∧
      (∀ i (hi : i < ts.args.length),
        let (aName, aBnd) := ts.args[i]
        match decl.arguments[i]? with
        | some (.bound s) => aBnd = true ∧ sortIdx.lookup aName = some s
        | some (.regular s _) => aBnd = false ∧ sortIdx.lookup aName = some s
        | none => False) ∧
      sortIdx.lookup ts.ret = some decl.resultSort) ∧
  (∀ f, (env.term? f).isSome = true → (termIdx.lookup f).isSome = true)

/-- Union-find parent map `comp` is a directed forest on `< nsorts`, so `ufFind (nsorts + 1)`
always terminates at a root. -/
def CompForest (nsorts : Nat) (comp : List (Nat × Nat)) : Prop :=
  (∀ x p, comp.lookup x = some p → x < nsorts ∧ p < nsorts ∧ p ≠ x) ∧
  (∀ x, x < nsorts → ∃ k ≤ nsorts,
    let r := ufFind k comp x
    comp.lookup r = none ∧ ∀ fuel, k ≤ fuel → ufFind fuel comp x = r)

/-- Exact refinement between `RuleModuleSpecSoundness.CoeState` and `Math.Env.coercions` / `sorts`. -/
structure CoeStateRel (env : Env) (sortIdx termIdx : List (String × Nat))
    (nsorts : Nat) (st : CoeState) : Prop where
  coeInRange : ∀ s1 s2 c, st.getCoe s1 s2 = some c → s1 < nsorts ∧ s2 < nsorts
  provInRange : ∀ s ps, st.getProv s = some ps → s < nsorts ∧ ps < nsorts
  coeOne : ∀ s1 s2 tid, st.getCoe s1 s2 = some (.one tid) →
    ∃ a b f, sortIdx.lookup a = some s1 ∧ sortIdx.lookup b = some s2 ∧
      termIdx.lookup f = some tid ∧ ⟨f, a, b⟩ ∈ env.coercions
  reachesIff : ∀ a b s1 s2,
    sortIdx.lookup a = some s1 → sortIdx.lookup b = some s2 →
    (st.reaches s1 s2 = true ↔ DirReach env.coercions a b)
  compForest : CompForest nsorts st.comp
  compIff : ∀ a b s1 s2,
    sortIdx.lookup a = some s1 → sortIdx.lookup b = some s2 →
    (ufFind (nsorts + 1) st.comp s1 = ufFind (nsorts + 1) st.comp s2 ↔
      UndirReach env.coercions a b)
  provSome : ∀ a s1 ps, sortIdx.lookup a = some s1 →
    (st.getProv s1 = some ps ↔ ∃ pName, sortIdx.lookup pName = some ps ∧ env.provableReach a = [pName])
  provNone : ∀ a s1, sortIdx.lookup a = some s1 →
    (st.getProv s1 = none ↔ env.provableReach a = [])

theorem coeStateRel_empty : CoeStateRel {} [] [] 0 {} where
  coeInRange := fun _ _ _ h => by simp [CoeState.getCoe] at h
  provInRange := fun _ _ h => by simp [CoeState.getProv] at h
  coeOne := fun _ _ _ h => by simp [CoeState.getCoe] at h
  reachesIff := fun _ _ _ _ ha => by simp at ha
  compForest := ⟨fun _ _ h => by simp at h, fun _ h => by omega⟩
  compIff := fun _ _ _ _ ha => by simp at ha
  provSome := fun _ _ _ ha => by simp at ha
  provNone := fun _ _ ha => by simp at ha

/-- `coerce.expr` matching `MM0Spec.module` lines 2051–2054. -/
def coerceExpr (fuel : Nat) (st : CoeState) (termSig : TermSignature)
    (e : SExpr) (s : Nat) (target : Option Nat) : Option SExpr :=
  match target with
  | some t => coerceTo fuel st termSig e s t t
  | none =>
      match st.getProv s with
      | none => none
      | some ps => coerceTo fuel st termSig e s ps ps

theorem term_find_eq_of_mem {env : Env} (hwf : EnvWF env) {t : TermSig}
    (ht : t ∈ env.terms) : env.term? t.name = some t := by
  unfold Env.term?
  cases h : env.terms.find? (·.name == t.name) with
  | none =>
      have hff := List.find?_eq_none.mp h t ht
      simp at hff
  | some t' =>
      have hm' := List.mem_of_find?_eq_some h
      have heq : t'.name = t.name := eq_of_beq (List.find?_some (p := fun x : TermSig => x.name == t.name) h)
      exact congrArg some (eq_of_map_nodup hwf.terms_nodup hm' ht heq)

/-- `coerceTo` produces a directed coercion path in `env.coercions` matching `applyPath` under
`eexprToSExpr`. -/
private theorem coerceTo_produces_coePath
    {env : Env} (hwf : EnvWF env)
    {sortIdx termIdx varIdx : List (String × Nat)}
    {termSig : TermSignature} {nsorts nterms : Nat} {st : CoeState}
    (hsmap : SortMapRel env sortIdx nsorts)
    (htmap : TermMapRel env sortIdx termIdx termSig nterms)
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st) :
    ∀ (fuel : Nat) (e e' : SExpr) (ee : EExpr) (s next target : Nat) (sName tName : String),
      sortIdx.lookup sName = some s →
      sortIdx.lookup tName = some target →
      eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some e →
      coerceTo fuel st termSig e s next target = some e' →
      ∃ path, CoePath env.coercions sName tName path ∧
        eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k)
          (applyPath ee path) = some e' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [coerceTo] at h
  | succ fuel ih =>
      intro e e' ee s next target sName tName hs ht hee hrun
      unfold coerceTo at hrun
      split at hrun
      · next heq =>
          have hst : s = target := eq_of_beq heq
          subst hst
          have hnm : sName = tName := hsmap.2.2.1 sName tName s hs ht
          subst hnm
          cases Option.some.inj hrun
          exact ⟨[], .nil sName, hee⟩
      · cases hcell : st.getCoe s next with
        | none => simp [hcell] at hrun
        | some cell =>
            simp only [hcell] at hrun
            cases cell with
            | trans via => exact ih e e' ee s via target sName tName hs ht hee hrun
            | one tid =>
                cases htsig : termSig tid with
                | none => simp [htsig] at hrun
                | some decl =>
                    simp only [htsig] at hrun
                    obtain ⟨a, b, f, ha, hb, hf, hmem⟩ := hcoe.coeOne s next tid hcell
                    have haEq : a = sName := hsmap.2.2.1 a sName s ha hs
                    subst haEq
                    obtain ⟨ts, decl', htf, htsig', _, _, hret⟩ := htmap.2.2.2.2.1 f tid hf
                    rw [htsig] at htsig'; cases Option.some.inj htsig'
                    obtain ⟨tc, htcMem, htcNm, _, htcRet⟩ := hwf.coe_sigs ⟨f, a, b⟩ hmem
                    have htcNm' : tc.name = f := htcNm
                    have htcRet' : tc.ret = b := htcRet
                    have htcFind : env.term? f = some tc := by
                      rw [← htcNm']; exact term_find_eq_of_mem hwf htcMem
                    rw [htf] at htcFind; cases Option.some.inj htcFind
                    rw [htcRet'] at hret
                    have hstepE : eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k)
                        (.app f [ee]) = some (.app tid [e]) := by
                      simp [eexprToSExpr, eexprToSExpr.eexprListToSExpr, hf, hee]
                    obtain ⟨restPath, hrestPath, hrestE⟩ :=
                      ih (.app tid [e]) e' (.app f [ee]) decl.resultSort target target b tName
                        hret ht hstepE hrun
                    exact ⟨f :: restPath, .cons hmem hrestPath, hrestE⟩

/-- **Coercion-to-Target Refinement:** any accepted `coerceTo` matches `Math.Env.coerce` exactly
under `eexprToSExpr`. -/
theorem coerceTo_refines_env_coerce
    {env : Env} (hwf : EnvWF env)
    {sortIdx termIdx varIdx : List (String × Nat)}
    {termSig : TermSignature} {nsorts nterms : Nat} {st : CoeState}
    (hsmap : SortMapRel env sortIdx nsorts)
    (htmap : TermMapRel env sortIdx termIdx termSig nterms)
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st)
    {fuel : Nat} {e e' : SExpr} {ee : EExpr} {s target : Nat} {sName tName : String}
    (hs : sortIdx.lookup sName = some s)
    (ht : sortIdx.lookup tName = some target)
    (hee : eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some e)
    (hrun : coerceTo fuel st termSig e s target target = some e') :
    ∃ ee', env.coerce ee sName tName = .ok ee' ∧
      eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee' = some e' := by
  obtain ⟨path, hpath, he'⟩ :=
    coerceTo_produces_coePath hwf hsmap htmap hcoe fuel e e' ee s target target sName tName hs ht hee hrun
  have hcp := (coePath_eq_some_iff hwf.coe_forest sName tName path).mpr hpath
  exact ⟨applyPath ee path, by simp [Env.coerce, hcp], he'⟩

/-- **Coercion-to-Provable Refinement:** any accepted `coerceExpr ... none` matches
`Math.Env.toProvable` exactly under `eexprToSExpr`. -/
theorem coerceExpr_none_refines_env_toProvable
    {env : Env} (hwf : EnvWF env)
    {sortIdx termIdx varIdx : List (String × Nat)}
    {termSig : TermSignature} {nsorts nterms : Nat} {st : CoeState}
    (hsmap : SortMapRel env sortIdx nsorts)
    (htmap : TermMapRel env sortIdx termIdx termSig nterms)
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st)
    {fuel : Nat} {e e' : SExpr} {ee : EExpr} {s : Nat} {sName : String}
    (hs : sortIdx.lookup sName = some s)
    (hee : eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some e)
    (hrun : coerceExpr fuel st termSig e s none = some e') :
    ∃ ee', env.toProvable ee sName = .ok ee' ∧
      eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee' = some e' := by
  unfold coerceExpr at hrun
  cases hp : st.getProv s with
  | none => simp [hp] at hrun
  | some ps =>
      simp only [hp] at hrun
      obtain ⟨pName, hpLook, hreach⟩ := (hcoe.provSome sName s ps hs).mp hp
      obtain ⟨ee', hce, he'⟩ := coerceTo_refines_env_coerce hwf hsmap htmap hcoe hs hpLook hee hrun
      exact ⟨ee', by simp [Env.toProvable, hreach, hce], he'⟩

/-! ## Section 3b: Coercion DAG & Union-Find Preservation (`addSort`, `addTerm`, `addCoercion`) -/

theorem lookup_append_single {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) (v : β) (x : α) :
    (xs ++ [(k, v)]).lookup x =
      match xs.lookup x with
      | some y => some y
      | none => if x == k then some v else none := by
  rw [List.lookup_append]
  cases xs.lookup x <;> cases h : x == k <;> simp [List.lookup_cons, h]

private theorem coePath_append {cs : List Coercion} {a b c : String} {p1 p2 : List String}
    (h1 : CoePath cs a b p1) (h2 : CoePath cs b c p2) : CoePath cs a c (p1 ++ p2) := by
  induction h1 with
  | nil _ => exact h2
  | cons hc _ ih => exact .cons hc (ih h2)

private theorem coePath_mono {cs1 cs2 : List Coercion} {a b : String} {p : List String}
    (hsub : ∀ c ∈ cs1, c ∈ cs2) (h : CoePath cs1 a b p) : CoePath cs2 a b p := by
  induction h with
  | nil x => exact .nil x
  | cons hc _ ih => exact .cons (hsub _ hc) ih

private theorem undirWalk_mono {cs : List Coercion} {extra : List Coercion} {a b : String}
    {w : List UndirStep} (h : UndirWalk cs a b w) : UndirWalk (cs ++ extra) a b w := by
  induction h with
  | nil x => exact .nil x
  | @fwd i c _ _ hi _ ih =>
      have hlt : i < cs.length := by
        cases hlt' : Nat.lt_or_ge i cs.length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
      exact .fwd (by rw [List.getElem?_append_left hlt]; exact hi) ih
  | @bwd i c _ _ hi _ ih =>
      have hlt : i < cs.length := by
        cases hlt' : Nat.lt_or_ge i cs.length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
      exact .bwd (by rw [List.getElem?_append_left hlt]; exact hi) ih

private theorem dirReach_to_undirReach {cs : List Coercion} {a b : String}
    (h : DirReach cs a b) : UndirReach cs a b := by
  rcases h with ⟨p, hp⟩
  induction hp with
  | nil x => exact ⟨[], .nil x⟩
  | @cons c tgt rest hc _ ih =>
      rcases ih with ⟨w, hw⟩
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, true⟩ :: w, .fwd (by rw [List.getElem?_eq_getElem hi, heq]) hw⟩

private theorem undirReach_refl (cs : List Coercion) (a : String) : UndirReach cs a a :=
  ⟨[], .nil a⟩

private theorem undirReach_symm {cs : List Coercion} {a b : String}
    (h : UndirReach cs a b) : UndirReach cs b a := by
  rcases h with ⟨w, hw⟩
  exact ⟨_, undirWalk_reverse hw⟩

private theorem undirReach_trans {cs : List Coercion} {a b c : String}
    (h1 : UndirReach cs a b) (h2 : UndirReach cs b c) : UndirReach cs a c := by
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  exact ⟨w1 ++ w2, undirWalk_append hw1 hw2⟩

private theorem connected_sound {cs : List Coercion} :
    ∀ fuel seen a b, connected cs fuel seen a b = true → UndirReach cs a b
  | 0, _, a, b, h => by
      simp only [connected, beq_iff_eq] at h; subst h; exact undirReach_refl cs a
  | fuel + 1, seen, a, b, h => by
      unfold connected at h
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with rfl | ⟨c, hcMem, hstep⟩
      · exact undirReach_refl cs a
      · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hcMem
        have hget : cs[i]? = some c := by rw [List.getElem?_eq_getElem hi, heq]
        rcases hstep with ⟨⟨hsrc, _⟩, hrec⟩ | ⟨⟨htgt, _⟩, hrec⟩
        · subst hsrc
          rcases connected_sound fuel (c.src :: seen) c.tgt b hrec with ⟨w, hw⟩
          exact ⟨⟨i, true⟩ :: w, .fwd hget hw⟩
        · subst htgt
          rcases connected_sound fuel (c.tgt :: seen) c.src b hrec with ⟨w, hw⟩
          exact ⟨⟨i, false⟩ :: w, .bwd hget hw⟩

private theorem dirReach_append_single {cs : List Coercion} {f a b x y : String} :
    DirReach (cs ++ [⟨f, a, b⟩]) x y ↔
      DirReach cs x y ∨ (DirReach cs x a ∧ DirReach cs b y) := by
  constructor
  · rintro ⟨p, hp⟩
    induction hp with
    | nil u => exact Or.inl ⟨[], .nil u⟩
    | @cons c tgt rest hc _ ih =>
        rcases List.mem_append.mp hc with hcs | hnew
        · rcases ih with ⟨p', hp'⟩ | ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
          · exact Or.inl ⟨c.term :: p', .cons hcs hp'⟩
          · exact Or.inr ⟨⟨c.term :: p1, .cons hcs hp1⟩, ⟨p2, hp2⟩⟩
        · simp only [List.mem_singleton] at hnew
          subst hnew
          rcases ih with hby | ⟨_, hby⟩
          · exact Or.inr ⟨⟨[], .nil a⟩, hby⟩
          · exact Or.inr ⟨⟨[], .nil a⟩, hby⟩
  · intro h
    rcases h with ⟨p, hp⟩ | ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
    · exact ⟨p, coePath_mono (fun _ hc => List.mem_append_left _ hc) hp⟩
    · have hp1' := coePath_mono (cs2 := cs ++ [⟨f, a, b⟩]) (fun _ hc => List.mem_append_left _ hc) hp1
      have hp2' := coePath_mono (cs2 := cs ++ [⟨f, a, b⟩]) (fun _ hc => List.mem_append_left _ hc) hp2
      exact ⟨p1 ++ f :: p2, coePath_append hp1' (.cons (List.mem_append_right _ List.mem_cons_self) hp2')⟩

private theorem undirReach_append_single {cs : List Coercion} {f a b x y : String} :
    UndirReach (cs ++ [⟨f, a, b⟩]) x y ↔
      UndirReach cs x y ∨ (UndirReach cs x a ∧ UndirReach cs b y) ∨
        (UndirReach cs x b ∧ UndirReach cs a y) := by
  constructor
  · rintro ⟨w, hw⟩
    induction hw with
    | nil u => exact Or.inl (undirReach_refl cs u)
    | @fwd i c tgt rest hi _ ih =>
        by_cases hlt : i < cs.length
        · rw [List.getElem?_append_left hlt] at hi
          have hedge : UndirReach cs c.src c.tgt := ⟨[⟨i, true⟩], .fwd hi (.nil _)⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (undirReach_trans hedge h1)
          · exact Or.inr (Or.inl ⟨undirReach_trans hedge h1, h2⟩)
          · exact Or.inr (Or.inr ⟨undirReach_trans hedge h1, h2⟩)
        · have hge : cs.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at hi
          cases hsub : i - cs.length with
          | zero =>
              rw [hsub] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              rcases ih with hby | ⟨_, hby⟩ | ⟨hba, hay⟩
              · exact Or.inr (Or.inl ⟨undirReach_refl cs a, hby⟩)
              · exact Or.inr (Or.inl ⟨undirReach_refl cs a, hby⟩)
              · exact Or.inl hay
          | succ k => rw [hsub] at hi; simp at hi
    | @bwd i c tgt rest hi _ ih =>
        by_cases hlt : i < cs.length
        · rw [List.getElem?_append_left hlt] at hi
          have hedge : UndirReach cs c.tgt c.src := ⟨[⟨i, false⟩], .bwd hi (.nil _)⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (undirReach_trans hedge h1)
          · exact Or.inr (Or.inl ⟨undirReach_trans hedge h1, h2⟩)
          · exact Or.inr (Or.inr ⟨undirReach_trans hedge h1, h2⟩)
        · have hge : cs.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at hi
          cases hsub : i - cs.length with
          | zero =>
              rw [hsub] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              rcases ih with hay | ⟨haa, hby⟩ | ⟨_, hay⟩
              · exact Or.inr (Or.inr ⟨undirReach_refl cs b, hay⟩)
              · exact Or.inl hby
              · exact Or.inr (Or.inr ⟨undirReach_refl cs b, hay⟩)
          | succ k => rw [hsub] at hi; simp at hi
  · intro h
    have hnewF : UndirReach (cs ++ [⟨f, a, b⟩]) a b :=
      ⟨[⟨cs.length, true⟩], UndirWalk.fwd (c := ⟨f, a, b⟩)
        (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) (.nil _)⟩
    have hnewB : UndirReach (cs ++ [⟨f, a, b⟩]) b a := undirReach_symm hnewF
    rcases h with ⟨w, hw⟩ | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact ⟨w, undirWalk_mono hw⟩
    · exact undirReach_trans ⟨w1, undirWalk_mono hw1⟩ (undirReach_trans hnewF ⟨w2, undirWalk_mono hw2⟩)
    · exact undirReach_trans ⟨w1, undirWalk_mono hw1⟩ (undirReach_trans hnewB ⟨w2, undirWalk_mono hw2⟩)

private theorem ufFind_root_fixed {comp : List (Nat × Nat)} {r : Nat}
    (hr : comp.lookup r = none) (fuel : Nat) : ufFind fuel comp r = r := by
  induction fuel with
  | zero => rfl
  | succ f _ => simp [ufFind, hr]

private theorem ufFind_self_fixed {comp : List (Nat × Nat)} {r p : Nat}
    (hr : comp.lookup r = some p) (hpx : (p == r) = true) (fuel : Nat) : ufFind fuel comp r = r := by
  induction fuel with
  | zero => rfl
  | succ f _ => simp [ufFind, hr, hpx]

private theorem ufFind_add (comp : List (Nat × Nat)) (a b x : Nat) :
    ufFind (a + b) comp x = ufFind b comp (ufFind a comp x) := by
  induction a generalizing x with
  | zero => simp [ufFind]
  | succ a ih =>
      rw [Nat.succ_add]
      conv_lhs => unfold ufFind
      conv_rhs => arg 3; unfold ufFind
      cases h : comp.lookup x with
      | none =>
          exact (ufFind_root_fixed h b).symm
      | some p =>
          by_cases hpx : (p == x) = true
          · simp only [hpx, ↓reduceIte]
            exact (ufFind_self_fixed h hpx b).symm
          · simp only [hpx]
            exact ih p

private theorem ufFind_lt {n : Nat} {comp : List (Nat × Nat)}
    (hp : ∀ x p, comp.lookup x = some p → x < n ∧ p < n ∧ p ≠ x) :
    ∀ k x, x < n → ufFind k comp x < n
  | 0, x, hx => hx
  | k + 1, x, hx => by
      unfold ufFind
      cases h : comp.lookup x with
      | none => exact hx
      | some p =>
          have ⟨_, hpn, hne⟩ := hp x p h
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact ufFind_lt hp k p hpn

private theorem ufFind_min_steps {n : Nat} {comp : List (Nat × Nat)}
    (hp : ∀ x p, comp.lookup x = some p → x < n ∧ p < n ∧ p ≠ x) :
    ∀ k x, comp.lookup (ufFind k comp x) = none →
      ∃ k' ≤ k, ufFind k' comp x = ufFind k comp x ∧
        comp.lookup (ufFind k' comp x) = none ∧
        ∀ i < k', (comp.lookup (ufFind i comp x)).isSome = true
  | 0, x, hk => ⟨0, Nat.le_refl _, rfl, hk, fun _ hi => by omega⟩
  | k + 1, x, hk => by
      cases hx : comp.lookup x with
      | none =>
          have hfix : ufFind (k + 1) comp x = x := ufFind_root_fixed hx (k + 1)
          exact ⟨0, Nat.zero_le _, hfix.symm, hx, fun _ hi => by omega⟩
      | some p =>
          have hne := (hp x p hx).2.2
          have hstep : ufFind (k + 1) comp x = ufFind k comp p := by
            simp [ufFind, hx, beq_false_of_ne hne]
          rw [hstep] at hk
          obtain ⟨k', hle, heq, hnone, hsome⟩ := ufFind_min_steps hp k p hk
          refine ⟨k' + 1, Nat.succ_le_succ hle, ?_, ?_, ?_⟩
          · rw [hstep, ← heq]; simp [ufFind, hx, beq_false_of_ne hne]
          · have : ufFind (k' + 1) comp x = ufFind k' comp p := by
              simp [ufFind, hx, beq_false_of_ne hne]
            rw [this]; exact hnone
          · intro i hi
            cases i with
            | zero => simp [ufFind, hx]
            | succ i' =>
                have : ufFind (i' + 1) comp x = ufFind i' comp p := by
                  simp [ufFind, hx, beq_false_of_ne hne]
                rw [this]
                exact hsome i' (by omega)

private theorem ufFind_cycle_fixed {comp : List (Nat × Nat)} {y d : Nat}
    (hcyc : ufFind d comp y = y) : ∀ m, ufFind (m * d) comp y = y
  | 0 => by simp [ufFind]
  | m + 1 => by
      rw [Nat.succ_mul, ufFind_add, ufFind_cycle_fixed hcyc m, hcyc]

private theorem compForest_of_terminating {n : Nat} {comp : List (Nat × Nat)}
    (hp : ∀ x p, comp.lookup x = some p → x < n ∧ p < n ∧ p ≠ x)
    (hterm : ∀ x, x < n → ∃ k, comp.lookup (ufFind k comp x) = none) :
    CompForest n comp := by
  refine ⟨hp, fun x hx => ?_⟩
  obtain ⟨k0, hk0⟩ := hterm x hx
  obtain ⟨k, _, _, hnone, hsome⟩ := ufFind_min_steps hp k0 x hk0
  have hnodup : ((List.range (k + 1)).map (fun i => ufFind i comp x)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
    have hdiff_pos : 0 < j - i := by omega
    have hcyc : ufFind (j - i) comp (ufFind i comp x) = ufFind i comp x := by
      rw [← ufFind_add, show i + (j - i) = j by omega]; exact hij.symm
    let q := (k - i) / (j - i)
    let r := (k - i) % (j - i)
    have hr_lt : r < j - i := Nat.mod_lt _ hdiff_pos
    have hdiv : q * (j - i) + r = k - i := by
      have h := Nat.div_add_mod (k - i) (j - i)
      rw [Nat.mul_comm] at h
      exact h
    have hkEq : ufFind k comp x = ufFind (i + r) comp x := by
      have h1 : k = i + (q * (j - i) + r) := by omega
      rw [h1, ufFind_add, ufFind_add, ufFind_cycle_fixed hcyc q, ← ufFind_add]
    have hs := hsome (i + r) (by omega)
    rw [← hkEq, hnone] at hs
    simp at hs
  have hsub : ((List.range (k + 1)).map (fun i => ufFind i comp x)).toFinset ⊆ Finset.range n := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (ufFind_lt hp i x hx)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range, Finset.card_range] at hcard
  refine ⟨k, by omega, hnone, fun fuel hge => ?_⟩
  have hf : fuel = k + (fuel - k) := by omega
  rw [hf, ufFind_add, ufFind_root_fixed hnone (fuel - k)]

private theorem ufFind_stable {n : Nat} {comp : List (Nat × Nat)}
    (hf : CompForest n comp) {x : Nat} (hx : x < n) {fuel : Nat} (hge : n ≤ fuel) :
    comp.lookup (ufFind fuel comp x) = none ∧ ufFind fuel comp x = ufFind n comp x := by
  obtain ⟨k, hkn, hnone, hfix⟩ := hf.2 x hx
  have h1 := hfix fuel (Nat.le_trans hkn hge)
  have h2 := hfix n hkn
  rw [h1, h2]
  exact ⟨hnone, rfl⟩

private theorem ufFind_union_roots {n : Nat} {comp : List (Nat × Nat)}
    (hf : CompForest n comp) {r1 r2 : Nat}
    (hr1lt : r1 < n) (hr2lt : r2 < n) (hne : r1 ≠ r2)
    (hr1 : comp.lookup r1 = none) (hr2 : comp.lookup r2 = none) :
    CompForest n ((r1, r2) :: comp) ∧
    ∀ x, x < n →
      ufFind (n + 1) ((r1, r2) :: comp) x =
        if ufFind (n + 1) comp x == r1 then r2 else ufFind (n + 1) comp x := by
  have hp' : ∀ x p, ((r1, r2) :: comp).lookup x = some p → x < n ∧ p < n ∧ p ≠ x := by
    intro x p hl
    simp only [List.lookup_cons] at hl
    by_cases hxr : (x == r1) = true
    · simp only [hxr, Option.some.injEq] at hl
      subst hl; have := eq_of_beq hxr; subst this; exact ⟨hr1lt, hr2lt, Ne.symm hne⟩
    · simp only [hxr] at hl
      exact hf.1 x p hl
  have hpath : ∀ k x,
      (∀ i < k, ufFind i comp x ≠ r1) →
      ufFind k ((r1, r2) :: comp) x = ufFind k comp x := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro x havoid
        have hxr1 : x ≠ r1 := havoid 0 (Nat.zero_lt_succ _)
        have hlook : ((r1, r2) :: comp).lookup x = comp.lookup x := by
          simp [List.lookup_cons, beq_false_of_ne hxr1]
        unfold ufFind
        rw [hlook]
        cases h : comp.lookup x with
        | none => rfl
        | some p =>
            by_cases hpx : p == x
            · simp [hpx]
            · simp only [hpx]
              apply ih p
              intro i hi
              have := havoid (i + 1) (Nat.succ_lt_succ hi)
              simpa [ufFind, h, hpx] using this
  have hterm_val : ∀ x, x < n →
      ∃ k, ((r1, r2) :: comp).lookup (ufFind k ((r1, r2) :: comp) x) = none ∧
        ufFind k ((r1, r2) :: comp) x =
          if ufFind (n + 1) comp x == r1 then r2 else ufFind (n + 1) comp x := by
    intro x hx
    obtain ⟨k0, hk0n, hr0, hfix0⟩ := hf.2 x hx
    obtain ⟨k, hkk0, heqk, hnonek, hsomek⟩ := ufFind_min_steps hf.1 k0 x hr0
    have hrootEq : ufFind k comp x = ufFind (n + 1) comp x := by
      rw [heqk, ← hfix0 (n + 1) (by omega)]
    have havoid : ∀ i < k, ufFind i comp x ≠ r1 := by
      intro i hi heq
      have hs := hsomek i hi
      rw [heq, hr1] at hs; simp at hs
    have hsame := hpath k x havoid
    have hr2' : ((r1, r2) :: comp).lookup r2 = none := by
      simp [List.lookup_cons, beq_false_of_ne (Ne.symm hne), hr2]
    by_cases hhit : ufFind (n + 1) comp x = r1
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [ufFind_add, hsame, hrootEq, hhit]
        have hstep : ufFind 1 ((r1, r2) :: comp) r1 = r2 := by
          simp [ufFind, beq_false_of_ne (Ne.symm hne)]
        rw [hstep]; exact hr2'
      · rw [ufFind_add, hsame, hrootEq, hhit]
        have hstep : ufFind 1 ((r1, r2) :: comp) r1 = r2 := by
          simp [ufFind, beq_false_of_ne (Ne.symm hne)]
        simp [hstep]
    · refine ⟨k, ?_, ?_⟩
      · have hlook : ((r1, r2) :: comp).lookup (ufFind (n + 1) comp x) =
            comp.lookup (ufFind (n + 1) comp x) := by
          simp [List.lookup_cons, beq_false_of_ne hhit]
        rw [hsame, hrootEq, hlook, ← hrootEq, hnonek]
      · rw [hsame, hrootEq, beq_false_of_ne hhit]; rfl
  have hcf' : CompForest n ((r1, r2) :: comp) :=
    compForest_of_terminating hp' (fun x hx => let ⟨k, hnone, _⟩ := hterm_val x hx; ⟨k, hnone⟩)
  refine ⟨hcf', fun x hx => ?_⟩
  obtain ⟨k, hnone, hval⟩ := hterm_val x hx
  obtain ⟨k', hk'n, hnone', hfix'⟩ := hcf'.2 x hx
  have hboth : ufFind (max k k') ((r1, r2) :: comp) x = ufFind k ((r1, r2) :: comp) x := by
    have hm : max k k' = k + (max k k' - k) := by omega
    rw [hm, ufFind_add, ufFind_root_fixed hnone]
  have hboth2 := hfix' (max k k') (Nat.le_max_right _ _)
  have hboth3 := hfix' (n + 1) (by omega)
  rw [hboth3, ← hboth2, hboth, hval]

private theorem closeR_spec (l nsorts tid s1 s2 : Nat)
    (hlLt : l < nsorts) (_hs1Lt : s1 < nsorts) (_hs2Lt : s2 < nsorts)
    (st0 : CoeState)
    (hdisj : ∀ u v, u < nsorts → v < nsorts →
      st0.reaches u s1 = true → st0.reaches s2 v = true →
      st0.reaches u v = false ∧ u ≠ s2 ∧ v ≠ s1)
    (hlReach : st0.reaches l s1 = true) :
    ∀ (rem : Nat), rem ≤ nsorts → ∀ (st : CoeState),
      st.prov = st0.prov →
      st.comp = st0.comp →
      (∀ u v c, st.getCoe u v = some c → u < nsorts ∧ v < nsorts) →
      (∀ v, v < nsorts → st.reaches s2 v = st0.reaches s2 v) →
      (∀ u, u < nsorts → st.reaches u s1 = st0.reaches u s1) →
      let st' := CoeState.closeR l rem nsorts tid s1 s2 st
      st'.prov = st0.prov ∧
      st'.comp = st0.comp ∧
      (∀ u v c, st'.getCoe u v = some c → u < nsorts ∧ v < nsorts) ∧
      (∀ v, v < nsorts → st'.reaches s2 v = st0.reaches s2 v) ∧
      (∀ u, u < nsorts → st'.reaches u s1 = st0.reaches u s1) ∧
      (∀ u v,
        (u = l ∧ nsorts - rem ≤ v ∧ v < nsorts ∧ st0.reaches s2 v = true →
          st'.getCoe u v = some (if l == s1 && v == s2 then .one tid
                                 else if l == s1 then .trans s2 else .trans s1)) ∧
        (¬ (u = l ∧ nsorts - rem ≤ v ∧ v < nsorts ∧ st0.reaches s2 v = true) →
          st'.getCoe u v = st.getCoe u v)) := by
  intro rem
  induction rem with
  | zero =>
      intro _ st hprov hcomp hrng hs2r hs1r
      refine ⟨hprov, hcomp, hrng, hs2r, hs1r, fun u v => ⟨fun ⟨_, h1, h2, _⟩ => by omega, fun _ => rfl⟩⟩
  | succ r' ih =>
      intro hrem st hprov hcomp hrng hs2r hs1r
      unfold CoeState.closeR
      dsimp only
      set idx := nsorts - (r' + 1)
      have hidxLt : idx < nsorts := by omega
      have hreachEq : st.reaches s2 idx = st0.reaches s2 idx := hs2r idx hidxLt
      by_cases hsr : st0.reaches s2 idx = true
      · have ⟨_, hlNeS2, hidxNeS1⟩ := hdisj l idx hlLt hidxLt hlReach hsr
        let cell := if l == s1 && idx == s2 then CoeCell.one tid
                    else if l == s1 then .trans s2 else .trans s1
        have hst1Eq : (if st.reaches s2 idx then
            if l == s1 && idx == s2 then st.setCoe l idx (.one tid)
            else if l == s1 then st.setCoe l idx (.trans s2)
            else st.setCoe l idx (.trans s1)
          else st) = st.setCoe l idx cell := by
          rw [hreachEq, hsr]; simp only [↓reduceIte, cell]
          split <;> [rfl; (split <;> rfl)]
        rw [hst1Eq]
        have hrng1 : ∀ u v c, (st.setCoe l idx cell).getCoe u v = some c → u < nsorts ∧ v < nsorts := by
          intro u v c hc
          simp only [CoeState.getCoe, CoeState.setCoe, List.lookup_cons] at hc
          by_cases huv : ((u, v) == (l, idx)) = true
          · have hpair : (u, v) = (l, idx) := eq_of_beq huv
            cases hpair; exact ⟨hlLt, hidxLt⟩
          · simp only [huv] at hc
            exact hrng u v c hc
        have hs2r1 : ∀ v, v < nsorts → (st.setCoe l idx cell).reaches s2 v = st0.reaches s2 v := by
          intro v hv
          have hne : ((s2, v) == (l, idx)) = false :=
            beq_false_of_ne (fun h => hlNeS2 (Prod.mk.inj h).1.symm)
          simp only [CoeState.reaches, CoeState.getCoe, CoeState.setCoe, List.lookup_cons, hne]
          exact hs2r v hv
        have hs1r1 : ∀ u, u < nsorts → (st.setCoe l idx cell).reaches u s1 = st0.reaches u s1 := by
          intro u hu
          have hne : ((u, s1) == (l, idx)) = false :=
            beq_false_of_ne (fun h => hidxNeS1 (Prod.mk.inj h).2.symm)
          simp only [CoeState.reaches, CoeState.getCoe, CoeState.setCoe, List.lookup_cons, hne]
          exact hs1r u hu
        obtain ⟨hp2, hc2, hr2, hs22, hs12, hget2⟩ :=
          ih (by omega) (st.setCoe l idx cell) hprov hcomp hrng1 hs2r1 hs1r1
        refine ⟨hp2, hc2, hr2, hs22, hs12, fun u v => ⟨?_, ?_⟩⟩
        · rintro ⟨hu, hge, hvlt, hvr⟩
          subst u
          by_cases hvidx : v = idx
          · subst v
            have hnotIn : ¬ (l = l ∧ nsorts - r' ≤ idx ∧ idx < nsorts ∧ st0.reaches s2 idx = true) := by
              intro ⟨_, h1, _, _⟩; omega
            rw [(hget2 l idx).2 hnotIn]
            simp [CoeState.getCoe, CoeState.setCoe, cell]
          · exact (hget2 l v).1 ⟨rfl, by omega, hvlt, hvr⟩
        · intro hnot
          have hnotTail : ¬ (u = l ∧ nsorts - r' ≤ v ∧ v < nsorts ∧ st0.reaches s2 v = true) := by
            intro ⟨hu, h1, h2, h3⟩; exact hnot ⟨hu, by omega, h2, h3⟩
          rw [(hget2 u v).2 hnotTail]
          have hnePair : (u, v) ≠ (l, idx) := by
            intro hpair; cases hpair
            exact hnot ⟨rfl, Nat.le_refl _, hidxLt, hsr⟩
          simp only [CoeState.getCoe, CoeState.setCoe, List.lookup_cons, beq_false_of_ne hnePair]
      · have hsrf : st0.reaches s2 idx = false := by cases h : st0.reaches s2 idx <;> simp_all
        rw [hreachEq, hsrf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hp2, hc2, hr2, hs22, hs12, hget2⟩ := ih (by omega) st hprov hcomp hrng hs2r hs1r
        refine ⟨hp2, hc2, hr2, hs22, hs12, fun u v => ⟨?_, ?_⟩⟩
        · rintro ⟨hu, hge, hvlt, hvr⟩
          subst u
          have hvne : v ≠ idx := fun h => by subst v; rw [hsrf] at hvr; exact Bool.noConfusion hvr
          exact (hget2 l v).1 ⟨rfl, by omega, hvlt, hvr⟩
        · intro hnot
          have hnotTail : ¬ (u = l ∧ nsorts - r' ≤ v ∧ v < nsorts ∧ st0.reaches s2 v = true) := by
            intro ⟨hu, h1, h2, h3⟩; exact hnot ⟨hu, by omega, h2, h3⟩
          exact (hget2 u v).2 hnotTail

private theorem closeL_spec (nsorts tid s1 s2 : Nat)
    (hs1Lt : s1 < nsorts) (hs2Lt : s2 < nsorts)
    (st0 : CoeState)
    (hdisj : ∀ u v, u < nsorts → v < nsorts →
      st0.reaches u s1 = true → st0.reaches s2 v = true →
      st0.reaches u v = false ∧ u ≠ s2 ∧ v ≠ s1) :
    ∀ (rem : Nat), rem ≤ nsorts → ∀ (st : CoeState),
      st.prov = st0.prov →
      st.comp = st0.comp →
      (∀ u v c, st.getCoe u v = some c → u < nsorts ∧ v < nsorts) →
      (∀ v, v < nsorts → st.reaches s2 v = st0.reaches s2 v) →
      (∀ u, u < nsorts → st.reaches u s1 = st0.reaches u s1) →
      let st' := CoeState.closeL rem nsorts tid s1 s2 st
      st'.prov = st0.prov ∧
      st'.comp = st0.comp ∧
      (∀ u v c, st'.getCoe u v = some c → u < nsorts ∧ v < nsorts) ∧
      (∀ v, v < nsorts → st'.reaches s2 v = st0.reaches s2 v) ∧
      (∀ u, u < nsorts → st'.reaches u s1 = st0.reaches u s1) ∧
      (∀ u v,
        (nsorts - rem ≤ u ∧ u < nsorts ∧ v < nsorts ∧
            st0.reaches u s1 = true ∧ st0.reaches s2 v = true →
          st'.getCoe u v = some (if u == s1 && v == s2 then .one tid
                                 else if u == s1 then .trans s2 else .trans s1)) ∧
        (¬ (nsorts - rem ≤ u ∧ u < nsorts ∧ v < nsorts ∧
            st0.reaches u s1 = true ∧ st0.reaches s2 v = true) →
          st'.getCoe u v = st.getCoe u v)) := by
  intro rem
  induction rem with
  | zero =>
      intro _ st hprov hcomp hrng hs2r hs1r
      refine ⟨hprov, hcomp, hrng, hs2r, hs1r, fun u v => ⟨fun ⟨h1, h2, _⟩ => by omega, fun _ => rfl⟩⟩
  | succ r' ih =>
      intro hrem st hprov hcomp hrng hs2r hs1r
      unfold CoeState.closeL
      dsimp only
      set l := nsorts - (r' + 1)
      have hlLt : l < nsorts := by omega
      have hlEq : st.reaches l s1 = st0.reaches l s1 := hs1r l hlLt
      by_cases hlr : st0.reaches l s1 = true
      · rw [hlEq, hlr]; simp only [↓reduceIte]
        obtain ⟨hp1, hc1, hr1, hs21, hs11, hget1⟩ :=
          closeR_spec l nsorts tid s1 s2 hlLt hs1Lt hs2Lt st0 hdisj hlr
            nsorts (Nat.le_refl _) st hprov hcomp hrng hs2r hs1r
        obtain ⟨hp2, hc2, hr2, hs22, hs12, hget2⟩ :=
          ih (by omega) _ hp1 hc1 hr1 hs21 hs11
        refine ⟨hp2, hc2, hr2, hs22, hs12, fun u v => ⟨?_, ?_⟩⟩
        · rintro ⟨hge, hult, hvlt, hur, hvr⟩
          by_cases hul : u = l
          · subst hul
            have hnotTail : ¬ (nsorts - r' ≤ l ∧ l < nsorts ∧ v < nsorts ∧
                st0.reaches l s1 = true ∧ st0.reaches s2 v = true) := by
              intro ⟨h1, _⟩; omega
            rw [(hget2 l v).2 hnotTail]
            exact (hget1 l v).1 ⟨rfl, by omega, hvlt, hvr⟩
          · exact (hget2 u v).1 ⟨by omega, hult, hvlt, hur, hvr⟩
        · intro hnot
          have hnotTail : ¬ (nsorts - r' ≤ u ∧ u < nsorts ∧ v < nsorts ∧
              st0.reaches u s1 = true ∧ st0.reaches s2 v = true) := by
            intro ⟨h1, h2, h3, h4, h5⟩; exact hnot ⟨by omega, h2, h3, h4, h5⟩
          rw [(hget2 u v).2 hnotTail]
          have hnotR : ¬ (u = l ∧ nsorts - nsorts ≤ v ∧ v < nsorts ∧ st0.reaches s2 v = true) := by
            rintro ⟨rfl, _, hvlt, hvr⟩; exact hnot ⟨Nat.le_refl _, hlLt, hvlt, hlr, hvr⟩
          exact (hget1 u v).2 hnotR
      · have hlrf : st0.reaches l s1 = false := by cases h : st0.reaches l s1 <;> simp_all
        rw [hlEq, hlrf]; simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hp2, hc2, hr2, hs22, hs12, hget2⟩ := ih (by omega) st hprov hcomp hrng hs2r hs1r
        refine ⟨hp2, hc2, hr2, hs22, hs12, fun u v => ⟨?_, ?_⟩⟩
        · rintro ⟨hge, hult, hvlt, hur, hvr⟩
          have hune : u ≠ l := fun h => by subst h; rw [hlrf] at hur; exact Bool.noConfusion hur
          exact (hget2 u v).1 ⟨by omega, hult, hvlt, hur, hvr⟩
        · intro hnot
          have hnotTail : ¬ (nsorts - r' ≤ u ∧ u < nsorts ∧ v < nsorts ∧
              st0.reaches u s1 = true ∧ st0.reaches s2 v = true) := by
            intro ⟨h1, h2, h3, h4, h5⟩; exact hnot ⟨by omega, h2, h3, h4, h5⟩
          exact (hget2 u v).2 hnotTail

private theorem checkProvLoop_sound (nsorts s1 : Nat) (st : CoeState) :
    ∀ rem, rem ≤ nsorts → CoeState.checkProvLoop rem nsorts s1 st = true →
      ∀ l, nsorts - rem ≤ l → l < nsorts → st.reaches l s1 = true → st.getProv l = none := by
  intro rem
  induction rem with
  | zero => intro _ _ l h1 h2; omega
  | succ r' ih =>
      intro hrem hchk l hge hlt hreach
      unfold CoeState.checkProvLoop at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhead, htail⟩
      by_cases hl : l = nsorts - (r' + 1)
      · subst hl
        simp only [hreach, ↓reduceIte, Option.isNone_iff_eq_none] at hhead
        exact hhead
      · exact ih (by omega) htail l (by omega) hlt hreach

private theorem setProvLoop_spec (nsorts s1 ps : Nat) :
    ∀ rem, rem ≤ nsorts → ∀ (st : CoeState),
      let st' := CoeState.setProvLoop rem nsorts s1 ps st
      st'.coe = st.coe ∧
      st'.comp = st.comp ∧
      ∀ l, st'.getProv l =
        if nsorts - rem ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true then some ps else st.getProv l := by
  intro rem
  induction rem with
  | zero =>
      intro _ st
      refine ⟨rfl, rfl, fun l => ?_⟩
      have h : ¬ (nsorts - 0 ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true) := fun ⟨h1, h2, _⟩ => by omega
      simp only [CoeState.setProvLoop, h, ↓reduceIte]
  | succ r' ih =>
      intro hrem st
      unfold CoeState.setProvLoop
      dsimp only
      set idx := nsorts - (r' + 1)
      have hidxLt : idx < nsorts := by omega
      let st1 := if st.reaches idx s1 then st.setProv idx ps else st
      have hcoe1 : st1.coe = st.coe := by dsimp only [st1]; split <;> rfl
      have hcomp1 : st1.comp = st.comp := by dsimp only [st1]; split <;> rfl
      have hreach1 : ∀ u, st1.reaches u s1 = st.reaches u s1 := fun u => by
        simp [CoeState.reaches, CoeState.getCoe, hcoe1]
      obtain ⟨hcoe2, hcomp2, hget2⟩ := ih (by omega) st1
      refine ⟨hcoe2.trans hcoe1, hcomp2.trans hcomp1, fun l => ?_⟩
      rw [hget2 l, hreach1 l]
      by_cases hl : l = idx
      · subst hl
        have hnotTail : ¬ (nsorts - r' ≤ idx ∧ idx < nsorts ∧ st.reaches idx s1 = true) :=
          fun ⟨h1, _⟩ => by omega
        simp only [hnotTail, ↓reduceIte]
        by_cases hr : st.reaches idx s1 = true
        · simp [st1, hr, CoeState.getProv, CoeState.setProv, hidxLt]
        · have hrf : st.reaches idx s1 = false := by cases h : st.reaches idx s1 <;> simp_all
          simp [st1, hrf]
      · have hcond : (nsorts - r' ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true) ↔
            (nsorts - (r' + 1) ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true) := by
          have hidxDef : nsorts - (r' + 1) = idx := rfl
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        by_cases hc : idx ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true
        · have hc' : nsorts - r' ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true := hcond.mpr hc
          simp only [hc, hc', and_self, ↓reduceIte]
        · have hc' : ¬ (nsorts - r' ≤ l ∧ l < nsorts ∧ st.reaches l s1 = true) := fun h => hc (hcond.mp h)
          simp only [hc, hc', ↓reduceIte]
          dsimp only [st1]
          split
          · simp only [CoeState.getProv, CoeState.setProv, List.lookup_cons,
              beq_false_of_ne hl]
          · rfl

private theorem provableReach_iff_filter (env : Env) (s : String) :
    env.provableReach s =
      (env.sorts.filter fun (t, p) => p && (coePath env.coercions env.coercions.length s t).isSome).map (·.1) :=
  rfl

private theorem coePath_isSome_iff_dirReach {cs : List Coercion} (hf : CoeForest cs) (a b : String) :
    (coePath cs cs.length a b).isSome = true ↔ DirReach cs a b := by
  constructor
  · intro h
    cases hp : coePath cs cs.length a b with
    | none => simp [hp] at h
    | some p => exact ⟨p, (coePath_eq_some_iff hf a b p).mp hp⟩
  · rintro ⟨p, hp⟩
    rw [(coePath_eq_some_iff hf a b p).mpr hp]; rfl

private theorem filter_sorts_eq_singleton {sorts : List (String × Bool)}
    (hnodup : (sorts.map (·.1)).Nodup) {P : String × Bool → Bool} {t : String} {b : Bool}
    (hmem : (t, b) ∈ sorts) (hPt : P (t, b) = true)
    (huniq : ∀ x ∈ sorts, P x = true → x.1 = t) :
    (sorts.filter P).map (·.1) = [t] := by
  induction sorts with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hnotIn, htlNd⟩
      rcases List.mem_cons.mp hmem with rfl | hmemTl
      · simp only [List.filter_cons, hPt, ↓reduceIte, List.map_cons, List.cons.injEq, true_and]
        have hempty : tl.filter P = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hPx
          have hxt : x.1 = t := huniq x (List.mem_cons_of_mem _ hx) hPx
          exact hnotIn (hxt ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [hempty]; rfl
      · have hhdF : P hd = false := by
          cases hP : P hd with
          | false => rfl
          | true =>
              have h1 := huniq hd List.mem_cons_self hP
              have hm : hd.1 ∈ tl.map Prod.fst := h1.symm ▸ List.mem_map_of_mem (f := Prod.fst) hmemTl
              exact absurd hm hnotIn
        simp only [List.filter_cons, hhdF, Bool.false_eq_true, ↓reduceIte]
        exact ih htlNd hmemTl (fun x hx => huniq x (List.mem_cons_of_mem _ hx))

private theorem filter_sorts_eq_nil {sorts : List (String × Bool)} {P : String × Bool → Bool}
    (hnone : ∀ x ∈ sorts, P x = false) :
    (sorts.filter P).map (·.1) = [] := by
  have hf : sorts.filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hPx; rw [hnone x hx] at hPx; exact Bool.noConfusion hPx
  rw [hf]; rfl

/-- Adding a fresh sort preserves `SortMapRel` and `CoeStateRel`. -/
theorem coeStateRel_addSort
    {env env' : Env} {sortIdx termIdx : List (String × Nat)} {nsorts : Nat} {st : CoeState}
    {name : String} {isProv : Bool}
    (hwf : EnvWF env)
    (hsmap : SortMapRel env sortIdx nsorts)
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st)
    (hadd : envAddSort env name isProv = .ok env') :
    let st' := if isProv then st.setProv nsorts nsorts else st
    SortMapRel env' (sortIdx ++ [(name, nsorts)]) (nsorts + 1) ∧
    CoeStateRel env' (sortIdx ++ [(name, nsorts)]) termIdx (nsorts + 1) st' := by
  have hwf' : EnvWF env' := envWF_addSort hwf hadd
  unfold envAddSort at hadd
  by_cases hex : env.sorts.any (·.1 == name) = true
  · simp [hex] at hadd
  · simp only [hex, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hadd
    subst env'
    have hfreshSort : ∀ x ∈ env.sorts, x.1 ≠ name := by
      intro x hx heq
      exact hex (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr heq⟩)
    have hfreshLook : sortIdx.lookup name = none := by
      cases hl : sortIdx.lookup name with
      | none => rfl
      | some sid =>
          have ⟨p, hpMem⟩ := (hsmap.2.2.2.2 name).mp (by simp [hl])
          exact absurd rfl (hfreshSort (name, p) hpMem)
    have hlookNew : ∀ s, (sortIdx ++ [(name, nsorts)]).lookup s =
        if s == name then some nsorts else sortIdx.lookup s := by
      intro s
      rw [lookup_append_single]
      by_cases hsn : s = name
      · subst s; simp [hfreshLook]
      · cases hl : sortIdx.lookup s <;> simp [beq_false_of_ne hsn]
    have hsmap' : SortMapRel { env with sorts := env.sorts ++ [(name, isProv)] }
        (sortIdx ++ [(name, nsorts)]) (nsorts + 1) := by
      refine ⟨by simp [hsmap.1], ?_, ?_, ?_, ?_⟩
      · intro s sid hl
        rw [hlookNew] at hl
        by_cases hsn : (s == name) = true
        · simp only [hsn, ↓reduceIte, Option.some.injEq] at hl; omega
        · simp only [hsn] at hl
          have := hsmap.2.1 s sid hl; omega
      · intro s1 s2 sid h1 h2
        rw [hlookNew] at h1 h2
        by_cases hs1 : (s1 == name) = true <;> by_cases hs2 : (s2 == name) = true
        · exact (eq_of_beq hs1).trans (eq_of_beq hs2).symm
        · simp only [hs1, hs2, ↓reduceIte, Option.some.injEq] at h1 h2
          have := hsmap.2.1 s2 sid h2; omega
        · simp only [hs1, hs2, ↓reduceIte, Option.some.injEq] at h1 h2
          have := hsmap.2.1 s1 sid h1; omega
        · simp only [hs1, hs2] at h1 h2
          exact hsmap.2.2.1 s1 s2 sid h1 h2
      · intro sid hlt
        by_cases heq : sid = nsorts
        · subst sid; exact ⟨name, by rw [hlookNew]; simp⟩
        · obtain ⟨s, hs⟩ := hsmap.2.2.2.1 sid (by omega)
          have hsn : s ≠ name := fun h => by subst s; rw [hfreshLook] at hs; cases hs
          exact ⟨s, by rw [hlookNew, beq_false_of_ne hsn]; exact hs⟩
      · intro s
        rw [hlookNew]
        by_cases hsn : s = name
        · subst s
          simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
          exact ⟨isProv, List.mem_append_right _ List.mem_cons_self⟩
        · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte]
          rw [hsmap.2.2.2.2 s]
          constructor
          · rintro ⟨p, hp⟩; exact ⟨p, List.mem_append_left _ hp⟩
          · rintro ⟨p, hp⟩
            rcases List.mem_append.mp hp with hold | hnew
            · exact ⟨p, hold⟩
            · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
              exact absurd hnew.1 hsn
    have hnoEdge : ∀ c ∈ env.coercions, c.src ≠ name ∧ c.tgt ≠ name := by
      intro c hc
      obtain ⟨t, htMem, _, htArgs, htRet⟩ := hwf.coe_sigs c hc
      obtain ⟨hretS, hargS⟩ := hwf.term_sorts t htMem
      have hsrcMem : c.src ∈ env.sorts.map Prod.fst := by
        have h0 := hargS (c.src, false) (by rw [htArgs]; exact List.mem_cons_self)
        exact h0
      have htgtMem : c.tgt ∈ env.sorts.map Prod.fst := htRet ▸ hretS
      rw [List.mem_map] at hsrcMem htgtMem
      rcases hsrcMem with ⟨x1, hx1, hx1Eq⟩
      rcases htgtMem with ⟨x2, hx2, hx2Eq⟩
      exact ⟨hx1Eq ▸ hfreshSort x1 hx1, hx2Eq ▸ hfreshSort x2 hx2⟩
    have hdirNew : ∀ x y, (x = name ∨ y = name) → (DirReach env.coercions x y ↔ x = y) := by
      have hnil : ∀ u v, CoePath env.coercions u v [] → u = v := by
        intro u v h; generalize hq : ([] : List String) = q at h
        cases h with | nil _ => rfl | cons _ _ => cases hq
      intro x y hxy
      constructor
      · rintro ⟨p, hp⟩
        have hlast : ∀ u v q, CoePath env.coercions u v q → q ≠ [] → u ≠ name ∧ v ≠ name := by
          intro u v q hq
          induction hq with
          | nil _ => intro hne; exact absurd rfl hne
          | @cons c' tgt' rest' hc' hq' ih' =>
              intro _
              refine ⟨(hnoEdge c' hc').1, ?_⟩
              cases rest' with
              | nil =>
                  have heq := hnil _ _ hq'
                  exact heq ▸ (hnoEdge c' hc').2
              | cons _ _ => exact (ih' (List.cons_ne_nil _ _)).2
        cases p with
        | nil => exact hnil _ _ hp
        | cons _ _ =>
            have ⟨hx, hy⟩ := hlast x y _ hp (List.cons_ne_nil _ _)
            rcases hxy with h | h
            · exact absurd h hx
            · exact absurd h hy
      · rintro rfl; exact ⟨[], .nil _⟩
    have hundirNew : ∀ x y, (x = name ∨ y = name) → (UndirReach env.coercions x y ↔ x = y) := by
      have hnilW : ∀ u v, UndirWalk env.coercions u v [] → u = v := by
        intro u v h; generalize hq : ([] : List UndirStep) = q at h
        cases h with | nil _ => rfl | fwd _ _ => cases hq | bwd _ _ => cases hq
      intro x y hxy
      constructor
      · rintro ⟨w, hw⟩
        have hends : ∀ u v ww, UndirWalk env.coercions u v ww → ww ≠ [] → u ≠ name ∧ v ≠ name := by
          intro u v ww hww
          induction hww with
          | nil _ => intro hne; exact absurd rfl hne
          | @fwd i' c' tgt' rest' hi' hw' ih' =>
              intro _
              have hc' := List.mem_of_getElem? hi'
              refine ⟨(hnoEdge c' hc').1, ?_⟩
              cases rest' with
              | nil => exact (hnilW _ _ hw') ▸ (hnoEdge c' hc').2
              | cons _ _ => exact (ih' (List.cons_ne_nil _ _)).2
          | @bwd i' c' tgt' rest' hi' hw' ih' =>
              intro _
              have hc' := List.mem_of_getElem? hi'
              refine ⟨(hnoEdge c' hc').2, ?_⟩
              cases rest' with
              | nil => exact (hnilW _ _ hw') ▸ (hnoEdge c' hc').1
              | cons _ _ => exact (ih' (List.cons_ne_nil _ _)).2
        cases w with
        | nil => exact hnilW _ _ hw
        | cons _ _ =>
            have ⟨hx, hy⟩ := hends x y _ hw (List.cons_ne_nil _ _)
            rcases hxy with h | h
            · exact absurd h hx
            · exact absurd h hy
      · rintro rfl; exact undirReach_refl _ _
    have hcompNs : st.comp.lookup nsorts = none := by
      cases hl : st.comp.lookup nsorts with
      | none => rfl
      | some p => have := (hcoe.compForest.1 nsorts p hl).1; omega
    have hcf' : CompForest (nsorts + 1) st.comp := by
      refine ⟨fun x p hl => let ⟨h1, h2, h3⟩ := hcoe.compForest.1 x p hl; ⟨by omega, by omega, h3⟩,
        fun x hx => ?_⟩
      by_cases hxn : x = nsorts
      · subst x
        exact ⟨0, Nat.zero_le _, hcompNs, fun f _ => ufFind_root_fixed hcompNs f⟩
      · obtain ⟨k, hkn, hnone, hfix⟩ := hcoe.compForest.2 x (by omega)
        exact ⟨k, by omega, hnone, hfix⟩
    have hst'Coe : (if isProv then st.setProv nsorts nsorts else st).coe = st.coe := by
      cases isProv <;> rfl
    have hst'Comp : (if isProv then st.setProv nsorts nsorts else st).comp = st.comp := by
      cases isProv <;> rfl
    have hst'GetCoe : ∀ u v, (if isProv then st.setProv nsorts nsorts else st).getCoe u v = st.getCoe u v :=
      fun u v => by simp [CoeState.getCoe, hst'Coe]
    have hst'Reaches : ∀ u v, (if isProv then st.setProv nsorts nsorts else st).reaches u v = st.reaches u v :=
      fun u v => by simp [CoeState.reaches, hst'GetCoe]
    have hst'Prov : ∀ u, (if isProv then st.setProv nsorts nsorts else st).getProv u =
        if u == nsorts then (if isProv then some nsorts else none) else st.getProv u := by
      intro u
      by_cases hun : u = nsorts
      · subst u
        cases isProv with
        | true => simp [CoeState.getProv, CoeState.setProv]
        | false =>
            simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            cases hp : st.getProv nsorts with
            | none => rfl
            | some ps => have := (hcoe.provInRange nsorts ps hp).1; omega
      · cases isProv <;> simp [CoeState.getProv, CoeState.setProv, List.lookup_cons, beq_false_of_ne hun]
    have hprNew : ∀ a, a ≠ name →
        Env.provableReach { env with sorts := env.sorts ++ [(name, isProv)] } a =
          env.provableReach a := by
      intro a hane
      unfold Env.provableReach
      simp only [List.filter_append, List.map_append]
      have hnil : [(name, isProv)].filter
          (fun (t, p) => p && (coePath env.coercions env.coercions.length a t).isSome) = [] := by
        simp only [List.filter_cons, List.filter_nil]
        have hfalse : (coePath env.coercions env.coercions.length a name).isSome = false := by
          cases h : (coePath env.coercions env.coercions.length a name).isSome with
          | false => rfl
          | true =>
              have hdr := (coePath_isSome_iff_dirReach hwf.coe_forest a name).mp h
              exact absurd ((hdirNew a name (Or.inr rfl)).mp hdr) hane
        simp [hfalse]
      rw [hnil]; simp
    have hprSelf : Env.provableReach { env with sorts := env.sorts ++ [(name, isProv)] } name =
        if isProv then [name] else [] := by
      unfold Env.provableReach
      simp only [List.filter_append, List.map_append]
      have hnil : env.sorts.filter
          (fun (t, p) => p && (coePath env.coercions env.coercions.length name t).isSome) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx htrue
        simp only [Bool.and_eq_true] at htrue
        have hdr := (coePath_isSome_iff_dirReach hwf.coe_forest name x.1).mp htrue.2
        have hEq := (hdirNew name x.1 (Or.inl rfl)).mp hdr
        exact hfreshSort x hx hEq.symm
      have hself : (coePath env.coercions env.coercions.length name name).isSome = true :=
        (coePath_isSome_iff_dirReach hwf.coe_forest name name).mpr ⟨[], .nil name⟩
      rw [hnil]; cases isProv <;> simp [hself]
    refine ⟨hsmap', ?_⟩
    exact
      { coeInRange := fun u v c hc => by
          rw [hst'GetCoe] at hc
          have ⟨h1, h2⟩ := hcoe.coeInRange u v c hc
          exact ⟨by omega, by omega⟩
        provInRange := fun u ps hp => by
          rw [hst'Prov] at hp
          by_cases hun : (u == nsorts) = true
          · simp only [hun, ↓reduceIte] at hp
            cases isProv with
            | false => cases hp
            | true =>
                simp only [↓reduceIte, Option.some.injEq] at hp
                have huEq : u = nsorts := eq_of_beq hun
                exact ⟨by omega, by omega⟩
          · simp only [hun] at hp
            have ⟨h1, h2⟩ := hcoe.provInRange u ps hp; exact ⟨by omega, by omega⟩
        coeOne := fun u v tid hc => by
          rw [hst'GetCoe] at hc
          obtain ⟨a, b, f, ha, hb, hf, hmem⟩ := hcoe.coeOne u v tid hc
          have han : a ≠ name := fun h => by subst a; rw [hfreshLook] at ha; cases ha
          have hbn : b ≠ name := fun h => by subst b; rw [hfreshLook] at hb; cases hb
          exact ⟨a, b, f, by rw [hlookNew, beq_false_of_ne han]; exact ha,
            by rw [hlookNew, beq_false_of_ne hbn]; exact hb, hf, hmem⟩
        reachesIff := fun a b u v ha hb => by
          rw [hst'Reaches, hlookNew] at *
          by_cases han : a = name <;> by_cases hbn : b = name
          · subst a; subst b
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ha hb
            subst u; subst v
            simp [CoeState.reaches, hdirNew name name (Or.inl rfl)]
          · subst a
            simp only [beq_self_eq_true, beq_false_of_ne hbn, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at ha hb
            subst u
            have hvlt : v < nsorts := hsmap.2.1 b v hb
            have hgetN : st.getCoe nsorts v = none := by
              cases hg : st.getCoe nsorts v with
              | none => rfl
              | some c => have := (hcoe.coeInRange nsorts v c hg).1; omega
            simp [CoeState.reaches, beq_false_of_ne (by omega : nsorts ≠ v), hgetN,
              hdirNew name b (Or.inl rfl), Ne.symm hbn]
          · subst b
            simp only [beq_self_eq_true, beq_false_of_ne han, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at ha hb
            subst v
            have hult : u < nsorts := hsmap.2.1 a u ha
            have hgetN : st.getCoe u nsorts = none := by
              cases hg : st.getCoe u nsorts with
              | none => rfl
              | some c => have := (hcoe.coeInRange u nsorts c hg).2; omega
            simp [CoeState.reaches, beq_false_of_ne (by omega : u ≠ nsorts), hgetN,
              hdirNew a name (Or.inr rfl), han]
          · simp only [beq_false_of_ne han, beq_false_of_ne hbn, Bool.false_eq_true, ↓reduceIte] at ha hb
            exact hcoe.reachesIff a b u v ha hb
        compForest := hst'Comp ▸ hcf'
        compIff := fun a b u v ha hb => by
          rw [hst'Comp]
          rw [hlookNew] at ha hb
          by_cases han : a = name <;> by_cases hbn : b = name
          · subst a; subst b
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ha hb
            subst u; subst v
            simp [hundirNew name name (Or.inl rfl)]
          · subst a
            simp only [beq_self_eq_true, beq_false_of_ne hbn, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at ha hb
            subst u
            have hvlt : v < nsorts := hsmap.2.1 b v hb
            have h1 : ufFind (nsorts + 1 + 1) st.comp nsorts = nsorts :=
              ufFind_root_fixed hcompNs _
            have h2 : ufFind (nsorts + 1 + 1) st.comp v < nsorts :=
              ufFind_lt hcoe.compForest.1 _ v hvlt
            rw [h1, hundirNew name b (Or.inl rfl)]
            exact ⟨fun h => by omega, fun h => absurd h.symm hbn⟩
          · subst b
            simp only [beq_self_eq_true, beq_false_of_ne han, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at ha hb
            subst v
            have hult : u < nsorts := hsmap.2.1 a u ha
            have h1 : ufFind (nsorts + 1 + 1) st.comp nsorts = nsorts :=
              ufFind_root_fixed hcompNs _
            have h2 : ufFind (nsorts + 1 + 1) st.comp u < nsorts :=
              ufFind_lt hcoe.compForest.1 _ u hult
            rw [h1, hundirNew a name (Or.inr rfl)]
            exact ⟨fun h => by omega, fun h => absurd h han⟩
          · simp only [beq_false_of_ne han, beq_false_of_ne hbn, Bool.false_eq_true, ↓reduceIte] at ha hb
            have hult : u < nsorts := hsmap.2.1 a u ha
            have hvlt : v < nsorts := hsmap.2.1 b v hb
            have hu1 := (ufFind_stable hcoe.compForest hult (by omega : nsorts ≤ nsorts + 1 + 1)).2
            have hu2 := (ufFind_stable hcoe.compForest hult (by omega : nsorts ≤ nsorts + 1)).2
            have hv1 := (ufFind_stable hcoe.compForest hvlt (by omega : nsorts ≤ nsorts + 1 + 1)).2
            have hv2 := (ufFind_stable hcoe.compForest hvlt (by omega : nsorts ≤ nsorts + 1)).2
            rw [hu1, ← hu2, hv1, ← hv2]
            exact hcoe.compIff a b u v ha hb
        provSome := fun a u ps ha => by
          rw [hst'Prov, hlookNew] at *
          by_cases han : a = name
          · subst a
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ha
            subst u
            simp only [beq_self_eq_true, ↓reduceIte, hprSelf]
            cases isProv with
            | true =>
                simp only [↓reduceIte, Option.some.injEq]
                constructor
                · intro hps; subst ps; exact ⟨name, by rw [hlookNew]; simp, rfl⟩
                · rintro ⟨pName, hpL, hpEq⟩
                  have hpN : pName = name := (List.cons.inj hpEq).1.symm
                  subst pName; rw [hlookNew] at hpL; simp at hpL; exact hpL
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
                rintro ⟨_, _, hbad⟩; cases hbad
          · simp only [beq_false_of_ne han, Bool.false_eq_true, ↓reduceIte] at ha
            have hult : u < nsorts := hsmap.2.1 a u ha
            simp only [beq_false_of_ne (by omega : u ≠ nsorts), Bool.false_eq_true, ↓reduceIte,
              hprNew a han]
            constructor
            · intro hp
              obtain ⟨pName, hpL, hpr⟩ := (hcoe.provSome a u ps ha).mp hp
              have hpn : pName ≠ name := fun h => by subst pName; rw [hfreshLook] at hpL; cases hpL
              exact ⟨pName, by rw [hlookNew, beq_false_of_ne hpn]; exact hpL, hpr⟩
            · rintro ⟨pName, hpL, hpr⟩
              have hpn : pName ≠ name := by
                intro h; subst pName
                have hmem : name ∈ env.provableReach a := hpr ▸ List.mem_cons_self
                unfold Env.provableReach at hmem
                rw [List.mem_map] at hmem
                rcases hmem with ⟨x, hx, hxe⟩
                exact hfreshSort x (List.mem_of_mem_filter hx) hxe
              rw [hlookNew] at hpL
              simp only [beq_false_of_ne hpn, Bool.false_eq_true, ↓reduceIte] at hpL
              exact (hcoe.provSome a u ps ha).mpr ⟨pName, hpL, hpr⟩
        provNone := fun a u ha => by
          rw [hst'Prov, hlookNew] at *
          by_cases han : a = name
          · subst a
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ha
            subst u
            simp only [beq_self_eq_true, ↓reduceIte, hprSelf]
            cases isProv <;> simp
          · simp only [beq_false_of_ne han, Bool.false_eq_true, ↓reduceIte] at ha
            have hult : u < nsorts := hsmap.2.1 a u ha
            simp only [beq_false_of_ne (by omega : u ≠ nsorts), Bool.false_eq_true, ↓reduceIte,
              hprNew a han]
            exact hcoe.provNone a u ha }

/-- Adding a fresh term preserves `CoeStateRel`. -/
theorem coeStateRel_addTerm
    {env env' : Env} {sortIdx termIdx : List (String × Nat)} {nsorts nterms : Nat} {st : CoeState}
    {ts : TermSig}
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st)
    (hadd : envAddTerm env ts = .ok env') :
    CoeStateRel env' sortIdx (termIdx ++ [(ts.name, nterms)]) nsorts st := by
  unfold envAddTerm at hadd
  split at hadd
  · cases hadd
  · split at hadd
    · cases hadd
    · simp only [Except.ok.injEq] at hadd
      subst env'
      exact
        { coeInRange := hcoe.coeInRange
          provInRange := hcoe.provInRange
          coeOne := fun u v tid hc => by
            obtain ⟨a, b, f, ha, hb, hf, hmem⟩ := hcoe.coeOne u v tid hc
            exact ⟨a, b, f, ha, hb, by rw [lookup_append_single, hf], hmem⟩
          reachesIff := hcoe.reachesIff
          compForest := hcoe.compForest
          compIff := hcoe.compIff
          provSome := hcoe.provSome
          provNone := hcoe.provNone }

private theorem coeStateRel_addCoercion_provSome
    {env : Env} {sortIdx termIdx : List (String × Nat)} {nsorts : Nat}
    {st stClosed : CoeState} {f a b : String} {s1 s2 r1 r2 ps : Nat}
    (hwf : EnvWF env)
    (hsmap : SortMapRel env sortIdx nsorts)
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st)
    (ha : sortIdx.lookup a = some s1)
    (hb : sortIdx.lookup b = some s2)
    (hp2 : st.getProv s2 = some ps)
    (hclProv : stClosed.prov = st.prov)
    (hclComp : stClosed.comp = st.comp)
    (hclS1 : ∀ u < nsorts, stClosed.reaches u s1 = st.reaches u s1)
    (hforest1 : CoeForest ({ env with coercions := env.coercions ++ [⟨f, a, b⟩] } : Env).coercions)
    (hchk : CoeState.checkProvLoop nsorts nsorts s1 stClosed = true) :
    let env1 : Env := { env with coercions := env.coercions ++ [⟨f, a, b⟩] }
    let st' := CoeState.setProvLoop nsorts nsorts s1 ps { stClosed with comp := (r1, r2) :: stClosed.comp }
    (∀ s ∈ env.sorts, (env1.provableReach s.1).length ≤ 1) ∧
    (∀ s ps0, st'.getProv s = some ps0 → s < nsorts ∧ ps0 < nsorts) ∧
    st'.coe = stClosed.coe ∧
    st'.comp = (r1, r2) :: st.comp ∧
    (∀ x u ps0, sortIdx.lookup x = some u →
      (st'.getProv u = some ps0 ↔ ∃ pName, sortIdx.lookup pName = some ps0 ∧ env1.provableReach x = [pName])) ∧
    (∀ x u, sortIdx.lookup x = some u →
      (st'.getProv u = none ↔ env1.provableReach x = [])) := by
  dsimp only
  set env1 : Env := { env with coercions := env.coercions ++ [⟨f, a, b⟩] }
  have hpsLt : ps < nsorts := (hcoe.provInRange s2 ps hp2).2
  obtain ⟨pName, hpLook, hprB⟩ := (hcoe.provSome b s2 ps hb).mp hp2
  have hpMemSorts : (pName, true) ∈ env.sorts ∧ DirReach env.coercions b pName := by
    have hm : pName ∈ env.provableReach b := hprB ▸ List.mem_cons_self
    unfold Env.provableReach at hm
    rw [List.mem_map] at hm
    rcases hm with ⟨⟨y, py⟩, hfilt, rfl⟩
    rcases List.mem_filter.mp hfilt with ⟨hyS, hcond⟩
    simp only [Bool.and_eq_true] at hcond
    rcases hcond with ⟨rfl, hcp⟩
    exact ⟨hyS, (coePath_isSome_iff_dirReach hwf.coe_forest b y).mp hcp⟩
  have hpUniqB : ∀ y, (y, true) ∈ env.sorts → DirReach env.coercions b y → y = pName := by
    intro y hy hdr
    have hm : y ∈ env.provableReach b := by
      unfold Env.provableReach
      exact List.mem_map.mpr ⟨(y, true), List.mem_filter.mpr ⟨hy, by
        simp [(coePath_isSome_iff_dirReach hwf.coe_forest b y).mpr hdr]⟩, rfl⟩
    rw [hprB, List.mem_singleton] at hm; exact hm
  obtain ⟨hspCoe, hspComp, hspGet⟩ :=
    setProvLoop_spec nsorts s1 ps nsorts (Nat.le_refl _)
      { stClosed with comp := (r1, r2) :: stClosed.comp }
  have hchkAll : ∀ x u, sortIdx.lookup x = some u →
      DirReach env.coercions x a → env.provableReach x = [] := by
    intro x u hx hdr
    have hult := hsmap.2.1 x u hx
    have hreach1 : stClosed.reaches u s1 = true := by
      rw [hclS1 u hult]
      exact (hcoe.reachesIff x a u s1 hx ha).mpr hdr
    have hgp := checkProvLoop_sound nsorts s1 stClosed nsorts (Nat.le_refl _)
      hchk u (by omega) hult hreach1
    have hgp0 : st.getProv u = none := by
      simpa [CoeState.getProv, hclProv] using hgp
    exact (hcoe.provNone x u hx).mp hgp0
  have hprCase : ∀ x u, sortIdx.lookup x = some u →
      env1.provableReach x =
        if st.reaches u s1 then [pName] else env.provableReach x := by
    intro x u hx
    by_cases hreach : st.reaches u s1 = true
    · simp only [hreach, ↓reduceIte]
      have hdra := (hcoe.reachesIff x a u s1 hx ha).mp hreach
      have hnoneX := hchkAll x u hx hdra
      have hnoOld : ∀ y, (y, true) ∈ env.sorts → ¬ DirReach env.coercions x y := by
        intro y hy hdr
        have hm : y ∈ env.provableReach x := by
          unfold Env.provableReach
          exact List.mem_map.mpr ⟨(y, true), List.mem_filter.mpr ⟨hy, by
            simp [(coePath_isSome_iff_dirReach hwf.coe_forest x y).mpr hdr]⟩, rfl⟩
        rw [hnoneX] at hm; cases hm
      unfold Env.provableReach
      apply filter_sorts_eq_singleton hwf.sorts_nodup hpMemSorts.1
      · simp only [Bool.true_and]
        exact (coePath_isSome_iff_dirReach hforest1 x pName).mpr
          (dirReach_append_single.mpr (Or.inr ⟨hdra, hpMemSorts.2⟩))
      · intro pair hpair hcond
        rcases pair with ⟨y, py⟩
        cases py with
        | false => simp at hcond
        | true =>
            simp only [Bool.true_and] at hcond
            have hdr1 := (coePath_isSome_iff_dirReach hforest1 x y).mp hcond
            rcases dirReach_append_single.mp hdr1 with hold | ⟨_, hby⟩
            · exact absurd hold (hnoOld y hpair)
            · exact hpUniqB y hpair hby
    · have hrf : st.reaches u s1 = false := by cases h : st.reaches u s1 <;> simp_all
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hnoa : ¬ DirReach env.coercions x a := fun h => by
        rw [(hcoe.reachesIff x a u s1 hx ha).mpr h] at hrf; exact Bool.noConfusion hrf
      unfold Env.provableReach
      congr 1
      apply List.filter_congr
      intro pair _
      rcases pair with ⟨y, py⟩
      cases py with
      | false => simp
      | true =>
          simp only [Bool.true_and]
          rw [Bool.eq_iff_iff, coePath_isSome_iff_dirReach hforest1,
            coePath_isSome_iff_dirReach hwf.coe_forest, dirReach_append_single]
          exact ⟨fun h => h.elim id (fun ⟨hxa, _⟩ => absurd hxa hnoa), Or.inl⟩
  have hreachComp : ∀ u, ({ stClosed with comp := (r1, r2) :: stClosed.comp } : CoeState).reaches u s1 =
      stClosed.reaches u s1 := fun _ => rfl
  have hgpComp : ∀ u, ({ stClosed with comp := (r1, r2) :: stClosed.comp } : CoeState).getProv u =
      st.getProv u := fun u => by simp only [CoeState.getProv, hclProv]
  refine ⟨?_, ?_, hspCoe, by rw [hspComp]; exact congrArg ((r1, r2) :: ·) hclComp, ?_, ?_⟩
  · intro s hs
    have hsSome := (hsmap.2.2.2.2 s.1).mpr ⟨s.2, hs⟩
    cases hlu : sortIdx.lookup s.1 with
    | none => simp [hlu] at hsSome
    | some u =>
        rw [hprCase s.1 u hlu]
        by_cases hr : st.reaches u s1 = true
        · simp [hr]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          cases hgp : st.getProv u with
          | none => rw [(hcoe.provNone s.1 u hlu).mp hgp]; simp
          | some ps0 =>
              obtain ⟨_, _, hpr⟩ := (hcoe.provSome s.1 u ps0 hlu).mp hgp
              rw [hpr]; simp
  · intro s ps0 hp
    rw [hspGet s, hreachComp s, hgpComp s] at hp
    by_cases hc : nsorts - nsorts ≤ s ∧ s < nsorts ∧ stClosed.reaches s s1 = true
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hp
      exact ⟨hc.2.1, hp ▸ hpsLt⟩
    · simp only [hc, ↓reduceIte] at hp
      exact hcoe.provInRange s ps0 hp
  · intro x u ps0 hx
    have hult := hsmap.2.1 x u hx
    rw [hspGet u, hreachComp u, hgpComp u, hclS1 u hult, hprCase x u hx]
    by_cases hr : st.reaches u s1 = true
    · have hcond : nsorts - nsorts ≤ u ∧ u < nsorts ∧ st.reaches u s1 = true := ⟨by omega, hult, hr⟩
      simp only [hcond, and_self, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hEq; subst hEq; exact ⟨pName, hpLook, rfl⟩
      · rintro ⟨pn, hpn, hEq⟩
        have hpnEq : pn = pName := (List.cons.inj hEq).1.symm
        subst pn; rw [hpLook] at hpn; exact Option.some.inj hpn
    · have hrf : st.reaches u s1 = false := by cases h : st.reaches u s1 <;> simp_all
      simp only [hrf, Bool.false_eq_true, and_false, ↓reduceIte]
      exact hcoe.provSome x u ps0 hx
  · intro x u hx
    have hult := hsmap.2.1 x u hx
    rw [hspGet u, hreachComp u, hgpComp u, hclS1 u hult, hprCase x u hx]
    by_cases hr : st.reaches u s1 = true
    · have hcond : nsorts - nsorts ≤ u ∧ u < nsorts ∧ st.reaches u s1 = true := ⟨by omega, hult, hr⟩
      simp only [hcond, and_self, ↓reduceIte, reduceCtorEq]
    · have hrf : st.reaches u s1 = false := by cases h : st.reaches u s1 <;> simp_all
      simp only [hrf, Bool.false_eq_true, and_false, ↓reduceIte]
      exact hcoe.provNone x u hx

/-- **Coercion Addition Soundness (`RuleModuleSpecSoundness.addCoercion` refines `Math.Env.addCoercion`):**
if `addCoercion nsorts termSig st tid s1 s2 = some st'`, then `env.addCoercion f a b` succeeds with
`env' = { env with coercions := env.coercions ++ [⟨f, a, b⟩] }` and `CoeStateRel env' ... st'` holds. -/
theorem coeStateRel_addCoercion
    {env : Env} {sortIdx termIdx : List (String × Nat)} {termSig : TermSignature}
    {nsorts nterms : Nat} {st st' : CoeState}
    {f a b : String} {tid s1 s2 : Nat}
    (hwf : EnvWF env)
    (hsmap : SortMapRel env sortIdx nsorts)
    (htmap : TermMapRel env sortIdx termIdx termSig nterms)
    (hcoe : CoeStateRel env sortIdx termIdx nsorts st)
    (hf : termIdx.lookup f = some tid)
    (ha : sortIdx.lookup a = some s1)
    (hb : sortIdx.lookup b = some s2)
    (hrun : addCoercion nsorts termSig st tid s1 s2 = some st') :
    env.addCoercion f a b = .ok { env with coercions := env.coercions ++ [⟨f, a, b⟩] } ∧
    CoeStateRel { env with coercions := env.coercions ++ [⟨f, a, b⟩] }
      sortIdx termIdx nsorts st' := by
  have hs1Lt : s1 < nsorts := hsmap.2.1 a s1 ha
  have hs2Lt : s2 < nsorts := hsmap.2.1 b s2 hb
  obtain ⟨ts, decl, htsFind, hdeclSig, hlenEq, hargsRel, hretRel⟩ := htmap.2.2.2.2.1 f tid hf
  unfold addCoercion at hrun
  simp only [hdeclSig] at hrun
  cases hda : decl.arguments with
  | nil => simp [hda] at hrun
  | cons a0 arest =>
      cases a0 with
      | bound _ => simp [hda] at hrun
      | regular a0s a0d =>
          cases arest with
          | cons _ _ => simp [hda] at hrun
          | nil =>
              simp only [hda] at hrun
              by_cases hty : (a0s == s1 && decl.resultSort == s2) = true
              · simp only [hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                simp only [Bool.and_eq_true, beq_iff_eq] at hty
                rcases hty with ⟨ha0sEq, hresEq⟩
                subst a0s
                by_cases hcyc : (s1 == s2 || (st.getCoe s2 s1).isSome) = true
                · simp [hcyc] at hrun
                · simp only [hcyc, Bool.false_eq_true, ↓reduceIte] at hrun
                  set r1 := ufFind (nsorts + 1) st.comp s1
                  set r2 := ufFind (nsorts + 1) st.comp s2
                  by_cases hdiam : (r1 == r2) = true
                  · simp [hdiam] at hrun
                  · simp only [hdiam, Bool.false_eq_true, ↓reduceIte] at hrun
                    have hrNe : r1 ≠ r2 := beq_eq_false_iff_ne.mp (by cases h : (r1 == r2) <;> simp_all)
                    have hnotUndir : ¬ UndirReach env.coercions a b := by
                      intro hu
                      exact hrNe ((hcoe.compIff a b s1 s2 ha hb).mpr hu)
                    have hnotConn : connected env.coercions (env.coercions.length + 1) [] a b = false := by
                      cases hc : connected env.coercions (env.coercions.length + 1) [] a b with
                      | false => rfl
                      | true => exact absurd (connected_sound _ _ _ _ hc) hnotUndir
                    have htsArgs : ts.args = [(a, false)] ∧ ts.ret = b := by
                      have hlen1 : ts.args.length = 1 := by rw [← hlenEq, hda]; rfl
                      cases hta : ts.args with
                      | nil => simp [hta] at hlen1
                      | cons p tl =>
                          cases tl with
                          | cons _ _ => simp [hta] at hlen1
                          | nil =>
                              have h0 := hargsRel 0 (by simp [hta])
                              simp only [hta, hda, List.getElem_cons_zero, List.getElem?_cons_zero] at h0
                              rcases p with ⟨an, ab⟩
                              rcases h0 with ⟨rfl, han⟩
                              have haEq : an = a := hsmap.2.2.1 an a s1 han ha
                              have hbEq : ts.ret = b := hsmap.2.2.1 ts.ret b s2 (hresEq ▸ hretRel) hb
                              subst haEq; exact ⟨rfl, hbEq⟩
                    have hdisj : ∀ u v, u < nsorts → v < nsorts →
                        st.reaches u s1 = true → st.reaches s2 v = true →
                        st.reaches u v = false ∧ u ≠ s2 ∧ v ≠ s1 := by
                      intro u v hu hv hur hvr
                      obtain ⟨un, hun⟩ := hsmap.2.2.2.1 u hu
                      obtain ⟨vn, hvn⟩ := hsmap.2.2.2.1 v hv
                      have hd1 : DirReach env.coercions un a := (hcoe.reachesIff un a u s1 hun ha).mp hur
                      have hd2 : DirReach env.coercions b vn := (hcoe.reachesIff b vn s2 v hb hvn).mp hvr
                      have hu1 : UndirReach env.coercions a un := undirReach_symm (dirReach_to_undirReach hd1)
                      have hu2 : UndirReach env.coercions b vn := dirReach_to_undirReach hd2
                      refine ⟨?_, ?_, ?_⟩
                      · cases hrv : st.reaches u v with
                        | false => rfl
                        | true =>
                            have hd3 := (hcoe.reachesIff un vn u v hun hvn).mp hrv
                            exact absurd (undirReach_trans hu1 (undirReach_trans (dirReach_to_undirReach hd3) (undirReach_symm hu2))) hnotUndir
                      · intro hEq; subst u
                        have hunB : un = b := hsmap.2.2.1 un b s2 hun hb
                        subst un; exact hnotUndir (undirReach_symm (dirReach_to_undirReach hd1))
                      · intro hEq; subst v
                        have hvnA : vn = a := hsmap.2.2.1 vn a s1 hvn ha
                        subst vn; exact hnotUndir (undirReach_symm (dirReach_to_undirReach hd2))
                    set stClosed := CoeState.closeL nsorts nsorts tid s1 s2 st
                    obtain ⟨hclProv, hclComp, hclRng, hclS2, hclS1, hclGet⟩ :=
                      closeL_spec nsorts tid s1 s2 hs1Lt hs2Lt st hdisj nsorts (Nat.le_refl _) st
                        rfl rfl hcoe.coeInRange (fun _ _ => rfl) (fun _ _ => rfl)
                    have hclProv' : stClosed.prov = st.prov := hclProv
                    have hclComp' : stClosed.comp = st.comp := hclComp
                    have hclS1' : ∀ u < nsorts, stClosed.reaches u s1 = st.reaches u s1 := hclS1
                    set env1 : Env := { env with coercions := env.coercions ++ [⟨f, a, b⟩] }
                    have hforest1 : CoeForest env1.coercions := coeForest_add hwf.coe_forest hnotUndir
                    have hr1Stab := ufFind_stable hcoe.compForest hs1Lt (by omega : nsorts ≤ nsorts + 1)
                    have hr2Stab := ufFind_stable hcoe.compForest hs2Lt (by omega : nsorts ≤ nsorts + 1)
                    have hr1Lt : r1 < nsorts := ufFind_lt hcoe.compForest.1 (nsorts + 1) s1 hs1Lt
                    have hr2Lt : r2 < nsorts := ufFind_lt hcoe.compForest.1 (nsorts + 1) s2 hs2Lt
                    obtain ⟨hcf1, huf1⟩ := ufFind_union_roots hcoe.compForest hr1Lt hr2Lt hrNe hr1Stab.1 hr2Stab.1
                    have hclCoeOne : ∀ u v t, stClosed.getCoe u v = some (.one t) →
                        ∃ x y g, sortIdx.lookup x = some u ∧ sortIdx.lookup y = some v ∧
                          termIdx.lookup g = some t ∧ ⟨g, x, y⟩ ∈ env1.coercions := by
                      intro u v t hc
                      by_cases hcond : nsorts - nsorts ≤ u ∧ u < nsorts ∧ v < nsorts ∧
                          st.reaches u s1 = true ∧ st.reaches s2 v = true
                      · rw [(hclGet u v).1 hcond] at hc
                        by_cases hpair : (u == s1 && v == s2) = true
                        · simp only [hpair, ↓reduceIte, Option.some.injEq, CoeCell.one.injEq] at hc
                          subst hc
                          simp only [Bool.and_eq_true, beq_iff_eq] at hpair
                          rcases hpair with ⟨rfl, rfl⟩
                          exact ⟨a, b, f, ha, hb, hf, List.mem_append_right _ List.mem_cons_self⟩
                        · simp only [hpair, Bool.false_eq_true, ↓reduceIte] at hc
                          split at hc <;> cases hc
                      · rw [(hclGet u v).2 hcond] at hc
                        obtain ⟨x, y, g, hx, hy, hg, hmem⟩ := hcoe.coeOne u v t hc
                        exact ⟨x, y, g, hx, hy, hg, List.mem_append_left _ hmem⟩
                    have hclReaches : ∀ x y u v, sortIdx.lookup x = some u → sortIdx.lookup y = some v →
                        (stClosed.reaches u v = true ↔ DirReach env1.coercions x y) := by
                      intro x y u v hx hy
                      have hult : u < nsorts := hsmap.2.1 x u hx
                      have hvlt : v < nsorts := hsmap.2.1 y v hy
                      rw [dirReach_append_single, ← hcoe.reachesIff x y u v hx hy,
                        ← hcoe.reachesIff x a u s1 hx ha, ← hcoe.reachesIff b y s2 v hb hy]
                      by_cases hpair : st.reaches u s1 = true ∧ st.reaches s2 v = true
                      · have hcond : nsorts - nsorts ≤ u ∧ u < nsorts ∧ v < nsorts ∧
                            st.reaches u s1 = true ∧ st.reaches s2 v = true :=
                          ⟨by omega, hult, hvlt, hpair.1, hpair.2⟩
                        have hg : stClosed.getCoe u v =
                            some (if u == s1 && v == s2 then .one tid
                                  else if u == s1 then .trans s2 else .trans s1) :=
                          (hclGet u v).1 hcond
                        have hre : stClosed.reaches u v = true := by simp [CoeState.reaches, hg]
                        rw [hre]
                        exact ⟨fun _ => Or.inr hpair, fun _ => rfl⟩
                      · have hnotCond : ¬ (nsorts - nsorts ≤ u ∧ u < nsorts ∧ v < nsorts ∧
                            st.reaches u s1 = true ∧ st.reaches s2 v = true) :=
                          fun ⟨_, _, _, h1, h2⟩ => hpair ⟨h1, h2⟩
                        have hg : stClosed.getCoe u v = st.getCoe u v := (hclGet u v).2 hnotCond
                        have hre : stClosed.reaches u v = st.reaches u v := by
                          simp only [CoeState.reaches, hg]
                        rw [hre]
                        exact ⟨Or.inl, fun h => h.elim id (fun hp => absurd hp hpair)⟩
                    have hcompIff1 : ∀ x y u v, sortIdx.lookup x = some u → sortIdx.lookup y = some v →
                        (ufFind (nsorts + 1) ((r1, r2) :: st.comp) u =
                         ufFind (nsorts + 1) ((r1, r2) :: st.comp) v ↔
                          UndirReach env1.coercions x y) := by
                      intro x y u v hx hy
                      have hult : u < nsorts := hsmap.2.1 x u hx
                      have hvlt : v < nsorts := hsmap.2.1 y v hy
                      rw [huf1 u hult, huf1 v hvlt, undirReach_append_single,
                        ← hcoe.compIff x y u v hx hy,
                        ← hcoe.compIff x a u s1 hx ha, ← hcoe.compIff b y s2 v hb hy,
                        ← hcoe.compIff x b u s2 hx hb, ← hcoe.compIff a y s1 v ha hy]
                      by_cases hu1 : ufFind (nsorts + 1) st.comp u = r1 <;>
                      by_cases hv1 : ufFind (nsorts + 1) st.comp v = r1
                      · simp [hu1, hv1]
                      · simp only [hu1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hv1, Bool.false_eq_true]
                        constructor
                        · intro hEq; exact Or.inr (Or.inl ⟨rfl, hEq⟩)
                        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
                          · exact absurd h.symm hv1
                          · exact h
                          · exact absurd h hrNe
                      · simp only [beq_false_of_ne hu1, hv1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                        constructor
                        · intro hEq; exact Or.inr (Or.inr ⟨hEq, rfl⟩)
                        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
                          · exact absurd h hu1
                          · exact absurd h.symm hrNe
                          · exact h
                      · simp only [beq_false_of_ne hu1, beq_false_of_ne hv1, Bool.false_eq_true, ↓reduceIte]
                        constructor
                        · intro hEq; exact Or.inl hEq
                        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
                          · exact h
                          · exact absurd h hu1
                          · exact absurd h.symm hv1
                    have hprovRun :
                        (∀ s ∈ env.sorts, (env1.provableReach s.1).length ≤ 1) ∧
                        (∀ s ps, st'.getProv s = some ps → s < nsorts ∧ ps < nsorts) ∧
                        st'.coe = stClosed.coe ∧
                        st'.comp = (r1, r2) :: st.comp ∧
                        (∀ x u ps, sortIdx.lookup x = some u →
                          (st'.getProv u = some ps ↔ ∃ pName, sortIdx.lookup pName = some ps ∧ env1.provableReach x = [pName])) ∧
                        (∀ x u, sortIdx.lookup x = some u →
                          (st'.getProv u = none ↔ env1.provableReach x = [])) := by
                      cases hp2 : st.getProv s2 with
                      | none =>
                          simp only [hp2, Option.some.injEq] at hrun
                          subst st'
                          have hprB : env.provableReach b = [] := (hcoe.provNone b s2 hb).mp hp2
                          have hnoB : ∀ y, (y, true) ∈ env.sorts → ¬ DirReach env.coercions b y := by
                            intro y hy hdr
                            have hmem : y ∈ env.provableReach b := by
                              unfold Env.provableReach
                              exact List.mem_map.mpr ⟨(y, true), List.mem_filter.mpr ⟨hy, by
                                simp [(coePath_isSome_iff_dirReach hwf.coe_forest b y).mpr hdr]⟩, rfl⟩
                            rw [hprB] at hmem; cases hmem
                          have hprEq : ∀ x, env1.provableReach x = env.provableReach x := by
                            intro x
                            unfold Env.provableReach
                            congr 1
                            apply List.filter_congr
                            intro pair hpair
                            rcases pair with ⟨y, py⟩
                            cases py with
                            | false => simp
                            | true =>
                                simp only [Bool.true_and]
                                rw [Bool.eq_iff_iff, coePath_isSome_iff_dirReach hforest1,
                                  coePath_isSome_iff_dirReach hwf.coe_forest, dirReach_append_single]
                                exact ⟨fun h => h.elim id (fun ⟨_, hby⟩ => absurd hby (hnoB y hpair)), Or.inl⟩
                          refine ⟨?_, ?_, rfl, congrArg ((r1, r2) :: ·) hclComp', ?_, ?_⟩
                          · intro s hs
                            rw [hprEq]
                            have hsSome := (hsmap.2.2.2.2 s.1).mpr ⟨s.2, hs⟩
                            cases hlu : sortIdx.lookup s.1 with
                            | none => simp [hlu] at hsSome
                            | some u =>
                                cases hgp : st.getProv u with
                                | none => rw [(hcoe.provNone s.1 u hlu).mp hgp]; simp
                                | some ps =>
                                    obtain ⟨_, _, hpr⟩ := (hcoe.provSome s.1 u ps hlu).mp hgp
                                    rw [hpr]; simp
                          · intro s ps hp
                            simp only [CoeState.getProv] at hp
                            rw [hclProv'] at hp
                            exact hcoe.provInRange s ps hp
                          · intro x u ps hx
                            simp only [CoeState.getProv]
                            rw [hclProv', hprEq]
                            exact hcoe.provSome x u ps hx
                          · intro x u hx
                            simp only [CoeState.getProv]
                            rw [hclProv', hprEq]
                            exact hcoe.provNone x u hx
                      | some ps =>
                          simp only [hp2] at hrun
                          by_cases hchk : CoeState.checkProvLoop nsorts nsorts s1 stClosed = true
                          · simp only [hchk, ↓reduceIte, Option.some.injEq] at hrun
                            subst st'
                            exact coeStateRel_addCoercion_provSome hwf hsmap hcoe ha hb hp2
                              hclProv' hclComp' hclS1' hforest1 hchk
                          · simp [hchk] at hrun
                    rcases hprovRun with ⟨hlen1, hprovRng, hstCoeEq, hstCompEq, hprovSome, hprovNone⟩
                    have hforOk : ∀ (sorts : List (String × Bool)),
                        (∀ s ∈ sorts, (env1.provableReach s.1).length ≤ 1) →
                        (forIn sorts PUnit.unit fun x _ =>
                          if (env1.provableReach x.1).length > 1 then
                            Except.error s!"{x.1} reaches two provable sorts"
                          else Except.ok (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit := by
                      intro sorts
                      induction sorts with
                      | nil => intro _; rfl
                      | cons hd tl ih =>
                          intro hall
                          rw [List.forIn_cons]
                          have h1 : ¬ ((env1.provableReach hd.1).length > 1) := by
                            have := hall hd List.mem_cons_self; omega
                          simp only [h1, ↓reduceIte, bind, Except.bind]
                          exact ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
                    have haddOk : env.addCoercion f a b = .ok env1 := by
                      unfold Env.addCoercion
                      simp only [htsFind, htsArgs.1, htsArgs.2, List.map_cons, List.map_nil,
                        bne_self_eq_false, List.any_cons, List.any_nil, Bool.or_self,
                        Bool.false_eq_true, ↓reduceIte, hnotConn, bind, Except.bind, pure, Except.pure]
                      exact congrArg (Except.map fun _ => env1) (hforOk env.sorts hlen1)
                    refine ⟨haddOk, ?_⟩
                    exact
                      { coeInRange := fun u v c hc => by
                          simp only [CoeState.getCoe, hstCoeEq] at hc
                          exact hclRng u v c hc
                        provInRange := hprovRng
                        coeOne := fun u v t hc => by
                          simp only [CoeState.getCoe, hstCoeEq] at hc
                          exact hclCoeOne u v t hc
                        reachesIff := fun x y u v hx hy => by
                          simp only [CoeState.reaches, CoeState.getCoe, hstCoeEq]
                          exact hclReaches x y u v hx hy
                        compForest := hstCompEq ▸ hcf1
                        compIff := fun x y u v hx hy => by
                          rw [hstCompEq]
                          exact hcompIff1 x y u v hx hy
                        provSome := hprovSome
                        provNone := hprovNone }
              · simp [hty] at hrun


end Mettapedia.Languages.MM0.SpecParserSoundness

end
