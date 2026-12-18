module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofRequests
public import Mettapedia.GSLT.Compilation.Correctness.LocalMaps

/-!
# Transporting typed proof occurrences between growing presentations

Each request names a source stage and an occurrence in its checked
table. A finite family can repeat an occurrence, use different stages,
or ask for two proofs with the same boundary. Each stage has its own
syntax and reading. Only the chosen legs of the interpretation need
to be read to compute the receiving positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table

open _root_.CategoryTheory
open PresentedRoutes (NamedGraph DiagramReader assemble assemble_iff)
open PresentedRoutes.NamedGraph.Selection (LocalMaps)
open IndexedOperational.EventSpan (Test)

variable {V W U S T F E D R : Type}
    {source : DiagramReader S E equality} {target : DiagramReader T D equality}
    {after : DiagramReader F R equality}
    {G : NamedGraph V E} {H : NamedGraph W D} {K : NamedGraph U R}
    {s : G.Selection source} {t : H.Selection target} {r : K.Selection after}
    (a : LocalMaps s t)

def positionAt {A B : Object} (f : A ⟶ B) (slot : Nat) : Option Nat :=
  if h : slot < A.size then some (value f ⟨slot,h⟩).val else none

theorem positionAt_ok {A B : Object} (f : A ⟶ B) (x : Fin A.size) :
    positionAt f x.val = some (value f x).val := dite_eq_left x.isLt

theorem positionAt_comp {A B C : Object} (f : A ⟶ B) (g : B ⟶ C) (slot : Nat) :
    positionAt (f ≫ g) slot = (positionAt f slot).bind (positionAt g) := by
  by_cases h : slot < A.size
  · let x : Fin A.size := ⟨slot,h⟩
    change positionAt (f ≫ g) x.val = (positionAt f x.val).bind (positionAt g)
    rw [positionAt_ok,positionAt_ok,Option.bind_some,positionAt_ok]
    rfl
  · simp [positionAt,h]

def transfer (i : G.Index) (slot : Nat) :=
  (a.inspect i).bind fun leg => positionAt leg.arrow.1 slot

theorem transfer_comp (b : LocalMaps t r) (i : G.Index) (slot : Nat) :
    transfer (a.comp b) i slot =
      (transfer a i slot).bind (transfer b (a.destination i)) := by
  change (((a.inspect i).bind fun l =>
      (b.inspect (a.destination i)).bind fun j => some (l.comp j)).bind fun u =>
        positionAt u.arrow.1 slot) =
    ((a.inspect i).bind fun l => positionAt l.arrow.1 slot).bind (fun j =>
      (b.inspect (a.destination i)).bind fun u => positionAt u.arrow.1 j)
  cases a.inspect i with
  | none => rfl
  | some l =>
    cases b.inspect (a.destination i) with
    | none =>
      rw [Option.bind_some]
      simp only [Option.bind_some,Option.bind_none]
      cases positionAt l.arrow.1 slot <;> rfl
    | some j => exact positionAt_comp l.arrow.1 j.arrow.1 slot

variable {n : Nat} (origin : Fin n → G.Index) (slots : Fin n → Nat)

def transferAll := assemble (fun i => transfer a (origin i) (slots i))

theorem transferAll_iff (ys : Fin n → Nat) :
    transferAll a origin slots = some ys ↔
      ∀ i, transfer a (origin i) (slots i) = some (ys i) :=
  assemble_iff _ _

/-- Intermediate slots belong to the objects chosen by the first
representative. Even when two requests name the same slot, their
positions in the family are retained. The equality includes failure
when any inspected slot or representative is missing. -/
theorem transferAll_comp (b : LocalMaps t r) :
    transferAll (a.comp b) origin slots =
      (transferAll a origin slots).bind (transferAll b (a.destination ∘ origin)) := by
  apply Option.ext
  intro zs
  rw [transferAll_iff,Option.bind_eq_some_iff]
  constructor
  · intro composed
    have splitAt (i : Fin n) : ∃ j, transfer a (origin i) (slots i) = some j ∧
        transfer b (a.destination (origin i)) j = some (zs i) := by
      rw [← Option.bind_eq_some_iff,← transfer_comp]
      exact composed i
    choose ys first second using splitAt
    exact ⟨ys,(transferAll_iff ..).mpr first,(transferAll_iff ..).mpr second⟩
  · rintro ⟨ys,first,second⟩ i
    rw [transfer_comp,(transferAll_iff ..).mp first i,Option.bind_some]
    exact (transferAll_iff ..).mp second i

variable [DecidableEq V] [DecidableEq W] (X : s.Accepted) (Y : t.Accepted)

noncomputable abbrev eventAt (i : G.Index) (slot : Fin (X.system.obj i).size) :=
  events.atStage X.diagram (G.presentation.project.obj i) (named _ slot)

theorem deliver (f : X.diagram.value ⟶ Y.diagram.value) (certified : a.realizes X Y f)
    (xs : ∀ i, Fin (X.system.obj (origin i)).size) :
    ∃ ys : ∀ i, Fin (Y.system.obj (a.destination (origin i))).size,
      transferAll a origin (fun i => (xs i).val) = some (fun i => (ys i).val) ∧
      ∀ i, eventAt Y _ (ys i) = events.carry f (eventAt X _ (xs i)) := by
  choose legs reads acts using fun i => certified (origin i)
  refine ⟨fun i => value (legs i).arrow.1 (xs i),
    (transferAll_iff ..).mpr (fun i => ?_),fun i => ?_⟩
  · exact Option.bind_eq_some_iff.mpr ⟨legs i,reads i,positionAt_ok _ _⟩
  · exact (events.carry_at (acts i) (named _ (xs i))).symm

/-- The empty route fixes the actual index. Equality of the proof
trees stored at two indices cannot substitute one index for another. -/
theorem transferAll_id (xs : ∀ i, Fin (X.system.obj (origin i)).size) :
    transferAll (LocalMaps.identity s) origin (fun i => (xs i).val) =
      some (fun i => (xs i).val) := by
  apply (transferAll_iff ..).mpr
  intro i
  simp only [transfer,LocalMaps.identity,dite_eq_left (X.active.vertices _),Option.bind_some]
  exact positionAt_ok (𝟙 (X.system.obj (origin i))) (xs i)

theorem deliver_comp [DecidableEq U] (Z : r.Accepted) (b : LocalMaps t r)
    {f : X.diagram.value ⟶ Y.diagram.value} {g : Y.diagram.value ⟶ Z.diagram.value}
    (first : a.realizes X Y f) (second : b.realizes Y Z g)
    (xs : ∀ i, Fin (X.system.obj (origin i)).size) :
    ∃ ys : ∀ i, Fin (Y.system.obj (a.destination (origin i))).size,
    ∃ zs : ∀ i, Fin (Z.system.obj (b.destination (a.destination (origin i)))).size,
      transferAll a origin (fun i => (xs i).val) = some (fun i => (ys i).val) ∧
      transferAll b (a.destination ∘ origin) (fun i => (ys i).val) = some (fun i => (zs i).val) ∧
      transferAll (a.comp b) origin (fun i => (xs i).val) = some (fun i => (zs i).val) ∧
      ∀ i, eventAt Z _ (zs i) = events.carry (f ≫ g) (eventAt X _ (xs i)) := by
  obtain ⟨ys,hx,hy⟩ := deliver a origin X Y f first xs
  obtain ⟨zs,hm,hz⟩ := deliver b (a.destination ∘ origin) Y Z g second ys
  refine ⟨ys,zs,hx,hm,?_,fun i => ?_⟩
  · rw [transferAll_comp,hx,Option.bind_some,hm]
  · rw [events.carry_comp,← hy i]
    exact hz i

#print axioms transfer_comp
#print axioms transferAll_id
#print axioms transferAll_comp
#print axioms deliver
#print axioms deliver_comp

variable (sites : List H.Index) (nonempty : sites ≠ []) (links : List Nat)
    (inside : ∀ i, a.destination (origin i) ∈ sites.toFinset)
    {m : Nat} (src dst : Fin m → Fin n) (query : Fin m → Test)

def forward (rank : Nat) :=
  (transferAll a origin slots).bind fun ys =>
    answer t sites nonempty links (a.destination ∘ origin) inside ys src dst query rank

def present (words : PresentedRoutes.Words H.Index links) :=
  (transferAll a origin slots).bind fun ys =>
    submit t sites nonempty links (a.destination ∘ origin) inside ys src dst query words 0

variable (good : H.presentation.Inside sites.toFinset links)
    (xs : ∀ i, Fin (X.system.obj (origin i)).size)
    (f : X.diagram.value ⟶ Y.diagram.value) (certified : a.realizes X Y f)

include good certified in
theorem forwards_iff :
    (∃ k, (forward a origin (fun i => (xs i).val) sites nonempty links inside src dst query k).isSome) ↔
      ∀ p, (query p).holds events
        (events.carry f (eventAt X _ (xs (src p))))
        (events.carry f (eventAt X _ (xs (dst p)))) := by
  obtain ⟨ys,sent,acts⟩ := deliver a origin X Y f certified xs
  simp only [forward,sent,Option.bind_some,← acts]
  exact complete t sites nonempty links (a.destination ∘ origin) inside src dst query Y ys good

include good certified in
theorem presents_iff :
    (∃ w, (present a origin (fun i => (xs i).val) sites nonempty links inside src dst query w).isSome) ↔
      ∀ p, (query p).holds events
        (events.carry f (eventAt X _ (xs (src p))))
        (events.carry f (eventAt X _ (xs (dst p)))) := by
  obtain ⟨ys,sent,acts⟩ := deliver a origin X Y f certified xs
  simp only [present,sent,Option.bind_some,← acts]
  exact presented t sites nonempty links (a.destination ∘ origin) inside src dst query Y ys good

include good certified in
theorem preserves (h : ∀ p, (query p).holds events (eventAt X _ (xs (src p))) (eventAt X _ (xs (dst p)))) :
    ∃ k, (forward a origin (fun i => (xs i).val) sites nonempty links inside src dst query k).isSome :=
  (forwards_iff a origin X Y sites nonempty links inside src dst query good xs f certified).mpr
    (fun p => (query p).sent events f (h p))

include good in
theorem reflects (e : X.diagram.value ≅ Y.diagram.value) (rep : a.realizes X Y e.hom) :
    (∃ k, (forward a origin (fun i => (xs i).val) sites nonempty links inside src dst query k).isSome) ↔
      ∀ p, (query p).holds events (eventAt X _ (xs (src p))) (eventAt X _ (xs (dst p))) := by
  rw [forwards_iff a origin X Y sites nonempty links inside src dst query good xs e.hom rep]
  exact forall_congr' fun p => (query p).reflects events e _ _

#print axioms forwards_iff
#print axioms presents_iff
#print axioms preserves
#print axioms reflects

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table
