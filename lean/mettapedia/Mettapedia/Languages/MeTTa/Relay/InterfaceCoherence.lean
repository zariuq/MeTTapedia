module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.FamilyRelocation

/-!
# Coherence of interface relocation

The observable maps of a link out of a scanned interface are forced.
Each position can be recovered by looking up a declaration, and every
free parameter is the interpretation of some position. A transparent
definition adds a position without adding a free parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation

open SignatureFormation TransparentComparison DependentInterface
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization

variable {Q : Rules Tower.Head} {s t v : Frame} {p : Reading s} {r : Reading t}
    {out : Reading v} {e : Entry} {entries : List Entry}

structure Rooted (p : Reading s) : Prop where
  named : ∀ i, ∃ x, resolve s.names x = some (.var i)
  parameter : ∀ j, ∃ i, p.assign i = .var j

theorem empty_rooted : Rooted (Reading.initial Frame.empty) :=
  ⟨fun i => i.elim0, fun j => j.elim0⟩

theorem Rooted.entered (h : Rooted p) (ok : enter s p e = some ⟨t,r⟩) :
    Rooted r := by
  rw [enter] at ok
  obtain ⟨_, fresh, next⟩ := Option.bind_eq_some_iff.mp ok
  have unused : resolve s.names e.name = none := by
    cases hres : resolve s.names e.name <;> simp_all
  have free : builtin e.name = none := by
    unfold resolve at unused
    split at unused <;> first | assumption | contradiction
  obtain ⟨A,_,result⟩ := Option.bind_eq_some_iff.mp next
  have all : ∀ i : Fin (s.size+1), ∃ x, resolve (push s.names e.name) x = some (.var i) := by
    intro i
    refine Fin.cases ⟨e.name,newest s.names e.name free⟩ ?_ i
    intro j
    obtain ⟨x,seen⟩ := h.named j
    exact ⟨x,Keeps.extend unused x _ seen⟩
  cases hb : e.body <;> rw [hb] at result
  · cases result
    refine ⟨all,?_⟩
    change ∀ j : Fin (p.size+1), ∃ i, liftSub p.assign i = .var j
    intro j
    refine Fin.cases ⟨0,rfl⟩ ?_ j
    intro k
    obtain ⟨i,atSlot⟩ := h.parameter k
    exact ⟨i.succ, by change rename wk (p.assign i) = _; rw [atSlot]; rfl⟩
  · obtain ⟨_,_,endAt⟩ := Option.bind_eq_some_iff.mp result
    cases endAt
    refine ⟨all,?_⟩
    intro j
    obtain ⟨i,atSlot⟩ := h.parameter j
    exact ⟨i.succ,atSlot⟩

theorem Rooted.scan (h : Rooted p)
    (ok : DependentInterface.scan ⟨s,p⟩ entries = some ⟨t,r⟩) :
    Rooted r := by
  induction entries generalizing s with
  | nil => cases ok; exact h
  | cons e es ih =>
    rw [DependentInterface.scan, List.foldlM_cons] at ok
    obtain ⟨⟨mid,view⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (h.entered first) rest

theorem Rooted.unique (h : Rooted p) (a b : Link Q p r) :
    a.pos = b.pos ∧ a.values = b.values := by
  have pos : a.pos = b.pos := by
    funext i
    obtain ⟨x,yes⟩ := h.named i
    have same := (a.names x _ yes).symm.trans (b.names x _ yes)
    exact Tm.var.inj (Option.some.inj same)
  refine ⟨pos,?_⟩
  funext j
  obtain ⟨i,atSlot⟩ := h.parameter j
  have eq := a.agrees i
  rw [pos, ← b.agrees, atSlot] at eq
  exact eq

theorem Rooted.routes (h : Rooted p) (a : Link Q p r) (b : Link Q r out) (c : Link Q p out)
    (u : ATm Tower.Head s.size) (w : Tm Tower.Head p.size) :
    ATm.rename b.pos (ATm.rename a.pos u) = ATm.rename c.pos u ∧
    subst b.values (subst a.values w) = subst c.values w := by
  obtain ⟨same,values⟩ := h.unique (a.thenLink b) c
  rw [ATm.rename_comp, subst_subComp, ← same, ← values]
  exact ⟨rfl,rfl⟩

theorem Rooted.roundtrip (h : Rooted p) (a : Link Q p r) (b : Link Q r p) :
    (∀ i, b.pos (a.pos i) = i) ∧ (∀ w, subst b.values (subst a.values w) = w) := by
  obtain ⟨positions,values⟩ := h.unique (a.thenLink b) (Link.identity Q p)
  refine ⟨fun i => congrFun positions i,?_⟩
  intro w
  rw [subst_subComp]
  exact (congrArg (fun σ => subst σ w) values).trans (subst_ids w)

/-- Read exactly what the recipient supplies: unfold transparent
definitions but never the private implementation of a parameter. -/
def publicEntry := present (fun _ => true)

theorem scanned {bs : List Binding} (ok : Admits Q s p bs t r) :
    scan ⟨s,p⟩ (bs.map publicEntry) = some ⟨t,r⟩ := by
  induction ok with
  | nil => rfl
  | @cons _ _ b _ _ _ _ _ fresh dom body _ _ _ ih =>
    change scan _ (present (fun _ => true) b :: _) = _
    rw [scan, List.foldlM_cons, enter_present _ fresh dom body]
    obtain ⟨_,_,_,opaqueBody⟩ := b
    cases opaqueBody <;> exact ih

theorem presentation {bs cs : List Binding} (first : Admits Q s p bs t r)
    (second : Admits Q s p cs v out) (same : bs.map publicEntry ⊆ cs.map publicEntry) :
    Nonempty (Link Q r out) :=
  move (fun _ => true) (scanned first) second same

theorem Link.equations (h : Link Q p r) {q : InductionClient.Request}
    (laws : InductionEquations.Respects Q s p q) :
    InductionEquations.Respects Q t r q := by
  intro i hi
  obtain ⟨eq,built,agrees⟩ := laws i hi
  exact ⟨eq,built,h.comparison agrees⟩

/-- Both libraries must actually admit their declarations. Permutation
alone implies neither formation nor successful replay within a bound. -/
theorem reversible {bs cs : List Binding} (root : Rooted p)
    (first : Admits Q s p bs t r) (second : Admits Q s p cs v out)
    (same : (bs.map publicEntry).Perm (cs.map publicEntry)) :
    ∃ (a : Link Q r out) (b : Link Q out r),
      (∀ i, b.pos (a.pos i) = i) ∧ (∀ j, a.pos (b.pos j) = j) ∧
      (∀ w, subst b.values (subst a.values w) = w) ∧
      (∀ w, subst a.values (subst b.values w) = w) := by
  obtain ⟨a⟩ := presentation first second (fun _ h => same.mem_iff.mp h)
  obtain ⟨b⟩ := presentation second first (fun _ h => same.mem_iff.mpr h)
  obtain ⟨ab,f⟩ := (root.scan (scanned first)).roundtrip a b
  obtain ⟨ba,g⟩ := (root.scan (scanned second)).roundtrip b a
  exact ⟨a,b,ab,ba,f,g⟩

namespace Controls

open DependentInterface.Controls NumbersWithIdentity

/-- Two variables available to the interpretation but absent from
the source language. Agreement at all names cannot determine them. -/
def hidden : Reading Frame.empty :=
  ⟨2,.snoc (.snoc .nil (.const TowerNumbersModel.num)) (.const TowerNumbersModel.num),Fin.elim0⟩

theorem unobserved (Q : Rules Tower.Head) :
    ¬ Rooted hidden ∧ ∃ a b : Link Q hidden hidden, a.pos = b.pos ∧ a.values ≠ b.values := by
  constructor
  · intro h
    obtain ⟨i,_⟩ := h.parameter (0 : Fin 2)
    exact i.elim0
  let crush : Sub Tower.Head 2 2 := fun _ => .var 0
  have typed : SubstMor Q hidden.target hidden.target crush := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .var (0 : Fin 2)
    refine Fin.cases ?_ (fun k => k.elim0) j
    exact .var (0 : Fin 2)
  let id := Link.identity Q hidden
  let other : Link Q hidden hidden :=
    ⟨id.pos,id.domains,id.names,crush,typed,fun i => i.elim0⟩
  refine ⟨id,other,rfl,?_⟩
  intro same
  have bad : Tm.var (1 : Fin 2) = (Tm.var 0 : Tm Tower.Head 2) := congrFun same (1 : Fin 2)
  cases bad

def sealedNumber (value : ATm Nat 0) : Binding := ⟨`input,num,value,true⟩
def one : ATm Nat 0 := .app (.const `succ) z
def first := [scalar,sealedNumber z,report (.const `input)]
def second := [sealedNumber one,scalar,report (.const `input)]

theorem ordered :
    (install levels 96 base first).isSome = true ∧
    (install levels 96 base second).isSome = true ∧
    (first.map publicEntry).Perm (second.map publicEntry) := by
  refine ⟨?_,?_,List.Perm.swap _ _ _⟩ <;> decide +kernel

theorem sealed_roundtrip :
    ∃ (s t : Frame) (p : Reading s) (r : Reading t),
      install levels 96 base first = some ⟨s,p⟩ ∧
      install levels 96 base second = some ⟨t,r⟩ ∧
      ∃ (a : Link (rules levels) p r) (b : Link (rules levels) r p),
        (∀ w, subst b.values (subst a.values w) = w) ∧
        (∀ w, subst a.values (subst b.values w) = w) := by
  obtain ⟨yes,yes',perm⟩ := ordered
  obtain ⟨⟨s,p⟩,left⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨⟨t,r⟩,right⟩ := Option.isSome_iff_exists.mp yes'
  obtain ⟨a,b,_,_,one,two⟩ :=
    reversible empty_rooted (install_sound left) (install_sound right) perm
  exact ⟨s,t,p,r,left,right,a,b,one,two⟩

/-- Revealing an implementation can establish the equation for
the first definition; the second has the same type, not the same value. -/
theorem exposed_change :
    let q : Claim := ⟨.id num (.const `report) z,.refl z⟩
    assess levels 96 base [publicEntry (report z)] q = true ∧
    assess levels 96 base [publicEntry (report one)] q = false ∧
    assess levels 96 base [present (fun _ => false) (report z)] q = false := by
  decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation
