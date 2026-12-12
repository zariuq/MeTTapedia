module

public import Mettapedia.GSLT.Causality.DoCalculus.Adjustment
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DSeparation

/-!
# Regime variables for the do-calculus

Every vertex `v` of an intervention set `Z` gains a parent `F_v`, a regime
node (`AugV.regime v`). The only new edge is `F_v → v`. Rule 2 asks for
`Y ⫫ F_Z | X, Z, W` in the augmented graph `G^a` with the arrows into `X`
deleted; Rule 3 asks for `Y ⫫ F_Z | X, W` in that same augmented graph. Both
independences are read off Pearl's mutilated-graph separation premises by the
transfer theorems `dsep_regime_rule2` and `dsep_regime_rule3`.

## Literature
* J. Pearl (1995), *Causal diagrams for empirical research*, Biometrika
  82(4):669–688, Theorem 3 (mutilated-graph rules of do-calculus).
* J. Pearl (2009), *Causality: Models, Reasoning, and Inference* (2nd ed.),
  Section 3.4 (*The Rules of Action Calculus*).
* A. P. Dawid (2002), *Influence diagrams for causal modelling and inference*,
  International Statistical Review 70(2):161–189; and A. P. Dawid (2021),
  *Decision-theoretic foundations for statistical causality*, Journal of Causal
  Inference 9(1):39–77 (regime / intervention indicator variables `F_v → v`
  reducing do-calculus Rules 2 and 3 to ordinary d-separation).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.DoCalculus

open Mettapedia.ProbabilityTheory.BayesianNetworks
open DirectedGraph
open DSeparation

variable {V : Type} [DecidableEq V]

/-- An observed vertex, or the regime parent of an observed vertex. -/
inductive AugV (V : Type) where
  | obs (v : V)
  | regime (v : V)
  deriving DecidableEq

instance augV_fintype [Fintype V] : Fintype (AugV V) where
  elems := Finset.univ.image AugV.obs ∪ Finset.univ.image AugV.regime
  complete := fun node => by cases node <;> simp

variable (graph : DirectedGraph V)

/-- `G` plus one regime parent for every vertex of `Z`. -/
def regimeGraph (Z : Finset V) : DirectedGraph (AugV V) where
  edges
    | .obs u, .obs v => graph.edges u v
    | .regime u, .obs v => u ∈ Z ∧ u = v
    | _, _ => False

/-- The original graph with the arrows into `X` deleted. -/
def gx (X : Finset V) : DirectedGraph V := deleteIncoming graph X

/-- The rule 2 premise graph: arrows into `X` and out of `Z` deleted. -/
def gout (X Z : Finset V) : DirectedGraph V := deleteOutgoing (gx graph X) Z

/-- The augmented graph with the arrows into `X` deleted. -/
def ga (X Z : Finset V) : DirectedGraph (AugV V) :=
  deleteIncoming (regimeGraph graph Z) (Finset.image AugV.obs X)

/-- Delete arrows into a set that is not presented as a finset. -/
def deleteIncomingSet (G : DirectedGraph V) (forbidden : Set V) : DirectedGraph V where
  edges u v := G.edges u v ∧ v ∉ forbidden

omit [DecidableEq V] in
lemma regimeGraph_obs_edge (Z : Finset V) {u v : V} :
    (regimeGraph graph Z).edges (.obs u) (.obs v) ↔ graph.edges u v := Iff.rfl

omit [DecidableEq V] in
lemma regimeGraph_regime_edge (Z : Finset V) {u v : V} :
    (regimeGraph graph Z).edges (.regime u) (.obs v) ↔ u ∈ Z ∧ u = v := Iff.rfl

omit [DecidableEq V] in
lemma regimeGraph_no_edge_to_regime (Z : Finset V) (a : AugV V) (v : V) :
    ¬ (regimeGraph graph Z).edges a (.regime v) := by
  cases a <;> simp [regimeGraph]

lemma obs_mem_image {S : Finset V} {v : V} :
    AugV.obs v ∈ Finset.image AugV.obs S ↔ v ∈ S := by
  simp [AugV.obs.injEq]

omit [DecidableEq V] in
lemma mem_obs_image {S : Set V} {v : V} :
    AugV.obs v ∈ AugV.obs '' S ↔ v ∈ S := by
  simp [AugV.obs.injEq]

/-- Observed vertices that land in an augmented conditioning set. -/
def obsPreimage (C : Set (AugV V)) : Set V := {v | AugV.obs v ∈ C}

omit [DecidableEq V] in
lemma obsPreimage_image (S : Set V) : obsPreimage (AugV.obs '' S) = S := by
  ext v; simp [obsPreimage]

lemma ga_obs_edge (X Z : Finset V) {u v : V} :
    (ga graph X Z).edges (.obs u) (.obs v) ↔ (gx graph X).edges u v := by
  show (regimeGraph graph Z).edges (.obs u) (.obs v) ∧
      AugV.obs v ∉ Finset.image AugV.obs X ↔ graph.edges u v ∧ v ∉ X
  rw [regimeGraph_obs_edge, obs_mem_image]

lemma ga_regime_edge (X Z : Finset V) {u v : V} :
    (ga graph X Z).edges (.regime u) (.obs v) ↔ u ∈ Z ∧ u = v ∧ v ∉ X := by
  show (regimeGraph graph Z).edges (.regime u) (.obs v) ∧
      AugV.obs v ∉ Finset.image AugV.obs X ↔ u ∈ Z ∧ u = v ∧ v ∉ X
  rw [regimeGraph_regime_edge, obs_mem_image, and_assoc]

lemma ga_no_edge_to_regime (X Z : Finset V) (a : AugV V) (v : V) :
    ¬ (ga graph X Z).edges a (.regime v) :=
  fun hedge => regimeGraph_no_edge_to_regime graph Z a v hedge.1

lemma ga_regime_at (X Z : Finset V) {b : V} (hb : b ∈ Z) (hbX : b ∉ X) :
    (ga graph X Z).edges (.regime b) (.obs b) :=
  (ga_regime_edge graph X Z).2 ⟨hb, rfl, hbX⟩

lemma undirected_ga_obs (X Z : Finset V) {u v : V} :
    UndirectedEdge (ga graph X Z) (.obs u) (.obs v) ↔ UndirectedEdge (gx graph X) u v :=
  or_congr (ga_obs_edge graph X Z) (ga_obs_edge graph X Z)

omit [DecidableEq V] in
private lemma obs_reachable_proj {G : DirectedGraph (AugV V)} {H : DirectedGraph V}
    (hnoReg : ∀ a r, ¬ G.edges a (.regime r))
    (hobs : ∀ {x y}, G.edges (.obs x) (.obs y) → H.edges x y)
    {u : V} {a : AugV V} (hreach : G.Reachable (.obs u) a) :
    ∃ v : V, a = .obs v ∧ H.Reachable u v :=
  DirectedGraph.Path.rec (motive := fun src tgt _ =>
      ∀ s : V, src = .obs s → ∃ t : V, tgt = .obs t ∧ H.Reachable s t)
    (fun _ s hs => by subst hs; exact ⟨s, rfl, reachable_refl H s⟩)
    (fun {src mid tgt} hedge _ ih s hs => by
      subst hs
      cases mid with
      | regime r => exact absurd hedge (hnoReg (.obs s) r)
      | obs m =>
          obtain ⟨t, ht, hmid⟩ := ih m rfl
          exact ⟨t, ht, DirectedGraph.Path.step (hobs hedge) hmid⟩)
    hreach u rfl

omit [DecidableEq V] in
lemma reachable_obs_proj (Z : Finset V) {u : V} {a : AugV V}
    (hreach : (regimeGraph graph Z).Reachable (.obs u) a) :
    ∃ v : V, a = .obs v ∧ graph.Reachable u v :=
  obs_reachable_proj (regimeGraph_no_edge_to_regime graph Z)
    (fun h => (regimeGraph_obs_edge graph Z).1 h) hreach

omit [DecidableEq V] in
lemma reachable_regime_eq (Z : Finset V) {a : AugV V} {v : V}
    (hreach : (regimeGraph graph Z).Reachable a (.regime v)) : a = .regime v :=
  DirectedGraph.Path.rec (motive := fun src tgt _ => tgt = .regime v → src = .regime v)
    (fun _ h => h)
    (fun {src mid _} hedge _ ih htgt => by
      have hmid := ih htgt; subst hmid
      exact absurd hedge (regimeGraph_no_edge_to_regime graph Z src v))
    hreach rfl

omit [DecidableEq V] in
lemma regimeGraph_acyclic (hAcyclic : graph.IsAcyclic) (Z : Finset V) :
    (regimeGraph graph Z).IsAcyclic := by
  intro vertex ⟨next, hedge, hreach⟩
  cases vertex with
  | regime r =>
      cases next with
      | regime s => exact absurd hedge (regimeGraph_no_edge_to_regime graph Z (.regime r) s)
      | obs o =>
          rcases (regimeGraph_regime_edge graph Z).1 hedge with ⟨_, rfl⟩
          cases reachable_regime_eq graph Z hreach
  | obs o =>
      cases next with
      | regime s => exact absurd hedge (regimeGraph_no_edge_to_regime graph Z (.obs o) s)
      | obs p =>
          obtain ⟨_, ht, hreachG⟩ := reachable_obs_proj graph Z hreach
          cases ht
          exact hAcyclic o ⟨p, (regimeGraph_obs_edge graph Z).1 hedge, hreachG⟩

lemma ga_acyclic (hAcyclic : graph.IsAcyclic) (X Z : Finset V) :
    (ga graph X Z).IsAcyclic :=
  deleteIncoming_acyclic (regimeGraph graph Z)
    (regimeGraph_acyclic graph hAcyclic Z) (Finset.image AugV.obs X)

omit [DecidableEq V] in
lemma gx_acyclic (hAcyclic : graph.IsAcyclic) (X : Finset V) :
    (gx graph X).IsAcyclic := deleteIncoming_acyclic graph hAcyclic X

omit [DecidableEq V] in
lemma gout_acyclic (hAcyclic : graph.IsAcyclic) (X Z : Finset V) :
    (gout graph X Z).IsAcyclic :=
  deleteOutgoing_acyclic (gx graph X) (gx_acyclic graph hAcyclic X) Z

lemma ga_reachable_of_gx (X Z : Finset V) {u v : V}
    (hreach : (gx graph X).Reachable u v) :
    (ga graph X Z).Reachable (.obs u) (.obs v) := by
  induction hreach with
  | refl => exact DirectedGraph.Path.refl _
  | step hedge _ ih => exact DirectedGraph.Path.step ((ga_obs_edge graph X Z).2 hedge) ih

lemma gx_reachable_of_ga (X Z : Finset V) {u : V} {a : AugV V}
    (hreach : (ga graph X Z).Reachable (.obs u) a) :
    ∃ v : V, a = .obs v ∧ (gx graph X).Reachable u v :=
  obs_reachable_proj (ga_no_edge_to_regime graph X Z)
    (fun h => (ga_obs_edge graph X Z).1 h) hreach

lemma ga_descendants_obs (X Z : Finset V) {m d : V} :
    .obs d ∈ (ga graph X Z).descendants (.obs m) ↔ d ∈ (gx graph X).descendants m := by
  constructor
  · rintro ⟨hreach, hne⟩
    obtain ⟨v, hv, hreachG⟩ := gx_reachable_of_ga graph X Z hreach
    cases hv
    exact ⟨hreachG, fun h => hne (congrArg AugV.obs h)⟩
  · rintro ⟨hreach, hne⟩
    exact ⟨ga_reachable_of_gx graph X Z hreach, fun h => hne (AugV.obs.inj h)⟩

lemma ga_obs_not_reach_regime (X Z : Finset V) {u v : V} :
    ¬ (ga graph X Z).Reachable (.obs u) (.regime v) := fun hreach => by
  have hbig := reachable_of_edge_subset (regimeGraph graph Z) (fun _ _ h => And.left h) hreach
  cases reachable_regime_eq graph Z hbig

omit [DecidableEq V] in
lemma gx_only_self_reaches_forbidden (X : Finset V) {u v : V}
    (hv : v ∈ X) (hreach : (gx graph X).Reachable u v) : u = v :=
  DirectedGraph.Path.rec (motive := fun src tgt _ => tgt ∈ X → src = tgt)
    (fun _ _ => rfl)
    (fun {_ mid _} hedge _ ih hmem => by
      have hmid := ih hmem; subst hmid; exact absurd hmem hedge.2)
    hreach hv

omit [DecidableEq V] in
lemma gx_not_ancestor_of_forbidden (X : Finset V) {x z : V} (hx : x ∈ X) :
    z ∉ (gx graph X).ancestors x := fun ⟨hreach, hne⟩ =>
  hne (gx_only_self_reaches_forbidden graph X hx hreach)

/-! ## Trail prefixes and endpoints -/

omit [DecidableEq V] in
private lemma augEndpointsOfCons {a b c : V} {rest : List V} {s e : V}
    (h : PathEndpoints (a :: b :: c :: rest) = some (s, e)) :
    s = a ∧ PathEndpoints (b :: c :: rest) = some (b, e) := by
  simp only [PathEndpoints] at h
  injection h with hpair
  refine ⟨((Prod.ext_iff.mp hpair).1).symm, ?_⟩
  have he : e = (b :: c :: rest).getLast (by simp) := ((Prod.ext_iff.mp hpair).2).symm
  simp [PathEndpoints, he, List.getLast_cons]

omit [DecidableEq V] in
lemma activeTrail_take {G : DirectedGraph V} {C : Set V} {p : List V}
    (hact : ActiveTrail G C p) :
    ∀ n, 0 < n → n ≤ p.length → ActiveTrail G C (p.take n) :=
  ActiveTrail.rec
    (motive := fun p _ => ∀ n, 0 < n → n ≤ p.length → ActiveTrail G C (p.take n))
    (fun vtx n hn hle => by
      have h1 : n = 1 := by simp at hle; omega
      subst h1; exact ActiveTrail.single vtx)
    (fun {u v} hedge n hn hle => by
      simp at hle
      rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact ActiveTrail.single u
      · exact ActiveTrail.two hedge)
    (fun {a b c} {rest} hab hbc hac hAct _ ih n hn hle => by
      match n with
      | 0 => omega
      | 1 => exact ActiveTrail.single a
      | 2 => exact ActiveTrail.two hab
      | k + 3 =>
          have htail := ih (k + 2) (by omega) (by simp at hle ⊢; omega)
          exact ActiveTrail.cons hab hbc hac hAct htail)
    hact

/-- The first vertex of a list that lies in `Z`. -/
def firstHit (Z : Finset V) : List V → Option (List V × V × List V)
  | [] => none
  | v :: rest =>
      if v ∈ Z then some ([], v, rest)
      else
        match firstHit Z rest with
        | none => none
        | some (front, hit, back) => some (v :: front, hit, back)

lemma firstHit_spec (Z : Finset V) (p : List V) :
    match firstHit Z p with
    | none => ∀ v ∈ p, v ∉ Z
    | some (front, hit, back) =>
        p = front ++ [hit] ++ back ∧ hit ∈ Z ∧ ∀ v ∈ front, v ∉ Z := by
  induction p with
  | nil => simp [firstHit]
  | cons head tail ih =>
      unfold firstHit
      by_cases hhead : head ∈ Z
      · simp [hhead]
      · simp only [hhead, ite_false]
        cases htail : firstHit Z tail with
        | none =>
            simp only [htail] at ih
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hhead
            · exact ih v hv
        | some triple =>
            rcases triple with ⟨front, hit, back⟩
            simp only [htail] at ih
            refine ⟨by simp [ih.1], ih.2.1, fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hhead
            · exact ih.2.2 v hv

lemma firstHit_of_mem (Z : Finset V) {p : List V} {b : V}
    (hb : b ∈ p) (hbZ : b ∈ Z) :
    ∃ front hit back, firstHit Z p = some (front, hit, back) := by
  induction p with
  | nil => cases hb
  | cons head tail ih =>
      unfold firstHit
      by_cases hhead : head ∈ Z
      · exact ⟨[], head, tail, by simp [hhead]⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd hbZ hhead
        · obtain ⟨front, hit, back, hsome⟩ := ih hb
          exact ⟨head :: front, hit, back, by simp [hhead, hsome]⟩

omit [DecidableEq V] in
private lemma take_append_succ (front : List V) (hit : V) (back : List V) :
    (front ++ [hit] ++ back).take (front.length + 1) = front ++ [hit] := by
  induction front with
  | nil => simp
  | cons head tail ih => simpa [List.take_succ_cons] using congrArg (head :: ·) ih

lemma take_firstHit {Z : Finset V} {p front : List V} {hit : V} {back : List V}
    (h : firstHit Z p = some (front, hit, back)) :
    p.take (front.length + 1) = front ++ [hit] := by
  have hspec := firstHit_spec Z p
  simp only [h] at hspec
  rcases hspec with ⟨rfl, _, _⟩
  exact take_append_succ front hit back

omit [DecidableEq V] in
lemma endpoint_last {q : List V} {s e : V} (hq : q ≠ [])
    (h : PathEndpoints q = some (s, e)) : q.getLast hq = e := by
  match q with
  | [] => exact absurd rfl hq
  | [v] => simp only [PathEndpoints] at h; injection h with hp; exact (Prod.ext_iff.mp hp).2
  | v :: w :: rest =>
      simp only [PathEndpoints] at h; injection h with hp
      simpa [List.getLast_cons] using (Prod.ext_iff.mp hp).2

omit [DecidableEq V] in
lemma endpoints_cons_last {a : V} {q : List V} {e : V}
    (hq : q ≠ []) (h : q.getLast hq = e) : PathEndpoints (a :: q) = some (a, e) := by
  match q with
  | [] => exact absurd rfl hq
  | [_] => simp [PathEndpoints, h]
  | _ :: _ :: _ => simp [PathEndpoints, h]

omit [DecidableEq V] in
lemma pathEndpoints_head_last {p : List V} (hp : p ≠ []) :
    PathEndpoints p = some (p.head hp, p.getLast hp) := by
  match p with
  | [] => exact absurd rfl hp
  | [_] => simp [PathEndpoints]
  | _ :: _ :: _ => simp [PathEndpoints, List.getLast_cons]

omit [DecidableEq V] in
lemma active_cons_of_long {G : DirectedGraph V} {C : Set V} {p : List V}
    (hact : ActiveTrail G C p) (hlen : 3 ≤ p.length) :
    ∃ (a b c : V) (rest : List V) (hab : UndirectedEdge G a b)
      (hbc : UndirectedEdge G b c) (hac : a ≠ c),
      p = a :: b :: c :: rest ∧
      IsActive G C ⟨a, b, c, hab, hbc, hac⟩ ∧
      ActiveTrail G C (b :: c :: rest) :=
  ActiveTrail.rec
    (motive := fun trail _ => 3 ≤ trail.length →
      ∃ (a b c : V) (rest : List V) (hab : UndirectedEdge G a b)
        (hbc : UndirectedEdge G b c) (hac : a ≠ c),
        trail = a :: b :: c :: rest ∧
        IsActive G C ⟨a, b, c, hab, hbc, hac⟩ ∧
        ActiveTrail G C (b :: c :: rest))
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    (fun {a b c} {rest} hab hbc hac hAct hTail _ _ =>
      ⟨a, b, c, rest, hab, hbc, hac, rfl, hAct, hTail⟩)
    hact hlen

omit [DecidableEq V] in
lemma trail_cons_parts {G : DirectedGraph V} {C : Set V} {a b c : V} {rest : List V}
    (hact : ActiveTrail G C (a :: b :: c :: rest)) :
    ∃ (hab : UndirectedEdge G a b) (hbc : UndirectedEdge G b c) (hac : a ≠ c),
      IsActive G C ⟨a, b, c, hab, hbc, hac⟩ ∧ ActiveTrail G C (b :: c :: rest) := by
  obtain ⟨_, _, _, _, hab, hbc, hac, hlist, hAct, hTail⟩ := active_cons_of_long hact (by simp)
  injection hlist with h1 h2; subst h1
  injection h2 with h3 h4; subst h3
  injection h4 with h5 h6; subst h5; subst h6
  exact ⟨hab, hbc, hac, hAct, hTail⟩

omit [DecidableEq V] in
/-- Dropping an arbitrary prefix of an active trail leaves an active trail whenever
the remaining suffix has at least two vertices. -/
private lemma activeTrail_drop_prefix {α : Type} {G : DirectedGraph α} {C : Set α}
    (front : List α) {tail : List α} (htail : 2 ≤ tail.length)
    (hact : ActiveTrail G C (front ++ tail)) : ActiveTrail G C tail := by
  induction front with
  | nil => exact hact
  | cons head rest ih =>
      have hlen : 3 ≤ ((head :: rest) ++ tail).length := by simp; omega
      obtain ⟨_, _, _, _, _, _, _, hlist, _, hTail⟩ := active_cons_of_long hact hlen
      have hshape : (head :: rest) ++ tail = head :: (rest ++ tail) := rfl
      injection hshape.symm.trans hlist with _ hsuf
      rw [← hsuf] at hTail
      exact ih hTail

/-! ## Regime transfer -/

/-- Vertices of `Z` that are not ancestors of any vertex of `W` once the
arrows into `X` have been deleted. This is Pearl's set `Z(W)`. -/
def zWitness (X Z W : Finset V) : Set V :=
  {z | z ∈ (Z : Set V) ∧ ∀ w ∈ (W : Set V), z ∉ (gx graph X).ancestors w}

/-- Rule 3's premise graph: arrows into `X` and into `Z(W)` deleted. -/
def g3 (X Z W : Finset V) : DirectedGraph V :=
  deleteIncomingSet (gx graph X) (zWitness graph X Z W)

omit [DecidableEq V] in
lemma g3_edge_of_gx {X Z W : Finset V} {u v : V}
    (hv : v ∉ zWitness graph X Z W) (hedge : (gx graph X).edges u v) :
    (g3 graph X Z W).edges u v := ⟨hedge, hv⟩

omit [DecidableEq V] in
lemma g3_acyclic (hAcyclic : graph.IsAcyclic) (X Z W : Finset V) :
    (g3 graph X Z W).IsAcyclic := fun vertex ⟨nxt, hedge, hreach⟩ =>
  gx_acyclic graph hAcyclic X vertex
    ⟨nxt, hedge.1, reachable_of_edge_subset (gx graph X) (fun _ _ h => And.left h) hreach⟩

/-- A vertex is sterile for `C` when neither it nor any descendant lies in `C`. -/
def Sterile (G : DirectedGraph V) (C : Set V) (s : V) : Prop :=
  s ∉ C ∧ ∀ d ∈ G.descendants s, d ∉ C

lemma zWitness_outside {X Z W : Finset V} {z : V}
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z) (hz : z ∈ zWitness graph X Z W) :
    z ∉ ((X ∪ W : Finset V) : Set V) := by
  intro hzXW
  have hzZ : z ∈ Z := Finset.mem_coe.mp hz.1
  rw [Finset.coe_union] at hzXW
  rcases hzXW with hzX | hzW
  · exact Finset.disjoint_left.mp hXZ (Finset.mem_coe.mp hzX) hzZ
  · exact Finset.disjoint_left.mp hWZ (Finset.mem_coe.mp hzW) hzZ

lemma zWitness_sterile {X Z W : Finset V} {z : V}
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z) (hz : z ∈ zWitness graph X Z W) :
    Sterile (ga graph X Z) (AugV.obs '' ((X ∪ W : Finset V) : Set V)) (.obs z) := by
  refine ⟨fun hzC => zWitness_outside graph hXZ hWZ hz (mem_obs_image.1 hzC), ?_⟩
  rintro dNode ⟨hreach, hne⟩ hdC
  obtain ⟨d, rfl, hreachG⟩ := gx_reachable_of_ga graph X Z hreach
  have hdSet : d ∈ ((X ∪ W : Finset V) : Set V) := mem_obs_image.1 hdC
  have hdne : d ≠ z := fun h => hne (congrArg AugV.obs h)
  rw [Finset.coe_union] at hdSet
  rcases hdSet with hdX | hdW
  · exact hdne (gx_only_self_reaches_forbidden graph X (Finset.mem_coe.mp hdX) hreachG).symm
  · exact hz.2 d hdW ⟨hreachG, hdne.symm⟩

/-- The first step of an augmented trail leaves its observed start. -/
def firstLeaves (G : DirectedGraph (AugV V)) : List (AugV V) → Prop
  | .obs s :: m :: _ => G.edges (.obs s) m
  | _ => False

lemma sterile_of_outgoing (hAcyclic : graph.IsAcyclic) (X Z : Finset V)
    {C : Set (AugV V)} {s : V} {m : AugV V}
    (hsterile : Sterile (ga graph X Z) C (.obs s))
    (hedge : (ga graph X Z).edges (.obs s) m) (hmC : m ∉ C) :
    ∃ t : V, m = .obs t ∧ Sterile (ga graph X Z) C (.obs t) := by
  cases m with
  | regime r => exact absurd hedge (ga_no_edge_to_regime graph X Z (.obs s) r)
  | obs t =>
      refine ⟨t, rfl, hmC, fun d ⟨hreach, _⟩ => ?_⟩
      have hfrom := reachable_trans (ga graph X Z) (edge_reachable (ga graph X Z) hedge) hreach
      have hneS : d ≠ .obs s := fun heq =>
        ga_acyclic graph hAcyclic X Z (.obs s) ⟨.obs t, hedge, heq ▸ hreach⟩
      exact hsterile.2 d ⟨hfrom, hneS⟩

/-- An active trail that leaves a sterile observed vertex cannot reach a regime
vertex. A chain of outgoing steps ends at the regime attachment, and that
attachment is a collider whose activating descendant would also descend from
the sterile start. -/
lemma no_leaving_trail_to_regime (hAcyclic : graph.IsAcyclic) (X Z : Finset V)
    {C : Set (AugV V)} {p : List (AugV V)} (hact : ActiveTrail (ga graph X Z) C p) :
    ∀ {s b : V}, PathEndpoints p = some (.obs s, .regime b) →
      Sterile (ga graph X Z) C (.obs s) → firstLeaves (ga graph X Z) p → False :=
  ActiveTrail.rec
    (motive := fun trail _ =>
      ∀ {s b : V}, PathEndpoints trail = some (.obs s, .regime b) →
        Sterile (ga graph X Z) C (.obs s) → firstLeaves (ga graph X Z) trail → False)
    (fun vtx {s b} hpe _ _ => by
      simp only [PathEndpoints] at hpe; injection hpe with hp
      have h1 : .obs s = vtx := ((Prod.ext_iff.mp hp).1).symm
      have h2 : .regime b = vtx := ((Prod.ext_iff.mp hp).2).symm
      cases h1.trans h2.symm)
    (fun {_u _v} _ {s b} hpe _ hleave => by
      simp only [PathEndpoints, List.getLast_singleton] at hpe; injection hpe with hp
      have h1 : .obs s = _u := ((Prod.ext_iff.mp hp).1).symm
      have h2 : .regime b = _v := ((Prod.ext_iff.mp hp).2).symm
      subst h1; subst h2
      exact ga_no_edge_to_regime graph X Z (.obs s) b (by simpa [firstLeaves] using hleave))
    (fun {a mid nxt} {rest} hab hbc hac hAct _ ih {s _bend} hpe hsterile hleave => by
      have hsplit := augEndpointsOfCons (V := AugV V) hpe
      have ha : a = .obs s := hsplit.1.symm; subst ha
      have hleaveEdge : (ga graph X Z).edges (.obs s) mid := by simpa [firstLeaves] using hleave
      rcases hab with habOut | habIn
      · rcases hbc with hbcOut | hbcIn
        · have hnon : IsNonCollider (ga graph X Z) ⟨.obs s, mid, nxt, Or.inl habOut, Or.inl hbcOut, hac⟩ :=
            fun hcol => (ga graph X Z).isAcyclic_no_two_cycle (ga_acyclic graph hAcyclic X Z) mid nxt hbcOut hcol.2
          have hmidC := active_nonCollider_not_in_Z (ga graph X Z) C
            ⟨.obs s, mid, nxt, Or.inl habOut, Or.inl hbcOut, hac⟩ hAct hnon
          obtain ⟨t, rfl, hsterileT⟩ := sterile_of_outgoing graph hAcyclic X Z hsterile hleaveEdge hmidC
          exact ih hsplit.2 hsterileT (by simpa [firstLeaves] using hbcOut)
        · rcases active_collider_desc_in_Z (ga graph X Z) C
              ⟨.obs s, mid, nxt, Or.inl habOut, Or.inr hbcIn, hac⟩ hAct ⟨habOut, hbcIn⟩ with
            hmidC | ⟨d, ⟨hreach, _⟩, hdC⟩
          · exact hsterile.2 mid ⟨edge_reachable _ habOut, fun heq =>
              (ga graph X Z).isAcyclic_irrefl (ga_acyclic graph hAcyclic X Z) mid (heq ▸ habOut)⟩ hmidC
          · exact hsterile.2 d ⟨reachable_trans _ (edge_reachable _ habOut) hreach, fun heq =>
              ga_acyclic graph hAcyclic X Z (.obs s) ⟨mid, habOut, heq ▸ hreach⟩⟩ hdC
      · exact (ga graph X Z).isAcyclic_no_two_cycle (ga_acyclic graph hAcyclic X Z) (.obs s) mid
          hleaveEdge habIn)
    hact

/-- An all-observed triple is active in the augmented graph exactly when the
same triple is active in the graph with the arrows into `X` deleted. -/
lemma isActive_obs_iff (X Z : Finset V) {C : Set (AugV V)} {u v w : V}
    (hab : UndirectedEdge (ga graph X Z) (.obs u) (.obs v))
    (hbc : UndirectedEdge (ga graph X Z) (.obs v) (.obs w))
    (hac : AugV.obs u ≠ AugV.obs w) :
    IsActive (ga graph X Z) C ⟨.obs u, .obs v, .obs w, hab, hbc, hac⟩ ↔
      IsActive (gx graph X) (obsPreimage C)
        ⟨u, v, w, (undirected_ga_obs graph X Z).1 hab,
          (undirected_ga_obs graph X Z).1 hbc,
          fun h => hac (congrArg AugV.obs h)⟩ := by
  let tA : PathTriple (ga graph X Z) := ⟨.obs u, .obs v, .obs w, hab, hbc, hac⟩
  let tG : PathTriple (gx graph X) :=
    ⟨u, v, w, (undirected_ga_obs graph X Z).1 hab,
      (undirected_ga_obs graph X Z).1 hbc, fun h => hac (congrArg AugV.obs h)⟩
  have hcol : IsCollider (ga graph X Z) tA ↔ IsCollider (gx graph X) tG :=
    and_congr (ga_obs_edge graph X Z) (ga_obs_edge graph X Z)
  constructor
  · intro hAct hblocked
    rcases hblocked with ⟨hnon, hvS⟩ | ⟨hcolG, hvS, hdesc⟩
    · exact hAct (Or.inl ⟨fun h => hnon (hcol.1 h), hvS⟩)
    · refine hAct (Or.inr ⟨hcol.2 hcolG, hvS, fun d ⟨hreachA, hneA⟩ hdC => ?_⟩)
      obtain ⟨d0, rfl, hreach⟩ := gx_reachable_of_ga graph X Z hreachA
      exact hdesc d0 ⟨hreach, fun h => hneA (congrArg AugV.obs h)⟩ hdC
  · intro hAct hblocked
    rcases hblocked with ⟨hnon, hvA⟩ | ⟨hcolA, hvA, hdescA⟩
    · exact hAct (Or.inl ⟨fun h => hnon (hcol.2 h), hvA⟩)
    · exact hAct (Or.inr ⟨hcol.1 hcolA, hvA, fun d hd =>
        hdescA (.obs d) ⟨ga_reachable_of_gx graph X Z hd.1, fun h => hd.2 (AugV.obs.inj h)⟩⟩)

/-- An active augmented trail from an observed vertex to a regime vertex is an
observed trail followed by the regime edge `F_b → b`. -/
lemma augTrail_project (X Z : Finset V) {C : Set (AugV V)} {p : List (AugV V)}
    (hact : ActiveTrail (ga graph X Z) C p) :
    ∀ {s b : V}, PathEndpoints p = some (.obs s, .regime b) →
      ∃ q : List V, q ≠ [] ∧
        p = q.map AugV.obs ++ [.regime b] ∧
        PathEndpoints q = some (s, b) ∧
        ActiveTrail (gx graph X) (obsPreimage C) q :=
  ActiveTrail.rec
    (motive := fun trail _ =>
      ∀ {s b : V}, PathEndpoints trail = some (.obs s, .regime b) →
        ∃ q : List V, q ≠ [] ∧ trail = q.map AugV.obs ++ [.regime b] ∧
          PathEndpoints q = some (s, b) ∧ ActiveTrail (gx graph X) (obsPreimage C) q)
    (fun vtx {s b} hpe => by
      simp only [PathEndpoints] at hpe; injection hpe with hp
      have h1 : .obs s = vtx := ((Prod.ext_iff.mp hp).1).symm
      have h2 : .regime b = vtx := ((Prod.ext_iff.mp hp).2).symm
      cases h1.trans h2.symm)
    (fun {u v} hedge {s b} hpe => by
      simp only [PathEndpoints, List.getLast_singleton] at hpe; injection hpe with hp
      have h1 : .obs s = u := ((Prod.ext_iff.mp hp).1).symm
      have h2 : .regime b = v := ((Prod.ext_iff.mp hp).2).symm
      subst h1; subst h2
      rcases hedge with hdir | hrev
      · exact absurd hdir (ga_no_edge_to_regime graph X Z (.obs s) b)
      · rcases (ga_regime_edge graph X Z).1 hrev with ⟨_, rfl, _⟩
        exact ⟨[b], by simp, rfl, rfl, ActiveTrail.single b⟩)
    (fun {a mid nxt} {rest} hab hbc hac hAct _ ih {s bend} hpe => by
      have hsplit := augEndpointsOfCons (V := AugV V) hpe
      have ha : a = .obs s := hsplit.1.symm; subst ha
      have hmidObs : ∃ sMid : V, mid = .obs sMid := by
        cases mid with
        | obs sMid => exact ⟨sMid, rfl⟩
        | regime r =>
            rcases hab with hdir | hrev
            · exact absurd hdir (ga_no_edge_to_regime graph X Z (.obs s) r)
            · rcases (ga_regime_edge graph X Z).1 hrev with ⟨_, rfl, _⟩
              rcases hbc with hfwd | hback
              · cases nxt with
                | regime r2 => exact absurd hfwd (ga_no_edge_to_regime graph X Z (.regime r) r2)
                | obs o =>
                    rcases (ga_regime_edge graph X Z).1 hfwd with ⟨_, rfl, _⟩
                    exact absurd rfl hac
              · exact absurd hback (ga_no_edge_to_regime graph X Z nxt r)
      obtain ⟨sMid, rfl⟩ := hmidObs
      obtain ⟨qTail, hqNe, hpTail, hpeQ, hactQ⟩ := ih hsplit.2
      refine ⟨s :: qTail, by simp, by simp [hpTail],
        endpoints_cons_last (a := s) hqNe (endpoint_last hqNe hpeQ), ?_⟩
      cases qTail with
      | nil => exact absurd rfl hqNe
      | cons head tail2 =>
          cases tail2 with
          | nil =>
              have hlist : .obs sMid :: nxt :: rest = [.obs head, .regime bend] := by
                simpa using hpTail
              injection hlist with hsEq hrest
              cases AugV.obs.inj hsEq
              injection hrest with hnxt _
              subst hnxt
              exact ActiveTrail.two ((undirected_ga_obs graph X Z).1 hab)
          | cons nxtV tail3 =>
              have hlist : .obs sMid :: nxt :: rest =
                  .obs head :: .obs nxtV :: (tail3.map AugV.obs ++ [.regime bend]) := by
                simpa using hpTail
              injection hlist with hsEq hrest
              cases AugV.obs.inj hsEq
              injection hrest with hnxt _
              subst hnxt
              exact ActiveTrail.cons ((undirected_ga_obs graph X Z).1 hab)
                ((undirected_ga_obs graph X Z).1 hbc) (fun h => hac (congrArg AugV.obs h))
                ((isActive_obs_iff graph X Z hab hbc hac).1 hAct) hactQ)
    hact

omit [DecidableEq V] in
/-- A collider at a sterile vertex is blocked. -/
lemma sterile_blocks_collider {G : DirectedGraph V} {C : Set V} {a b c : V}
    {hab : UndirectedEdge G a b} {hbc : UndirectedEdge G b c} {hac : a ≠ c}
    (hsterile : Sterile G C b)
    (hcol : IsCollider G ⟨a, b, c, hab, hbc, hac⟩)
    (hAct : IsActive G C ⟨a, b, c, hab, hbc, hac⟩) : False := by
  rcases active_collider_desc_in_Z G C ⟨a, b, c, hab, hbc, hac⟩ hAct hcol with
    hmem | ⟨d, hd, hdC⟩
  · exact hsterile.1 hmem
  · exact hsterile.2 d hd hdC

lemma g3_reachable_of_reaches_TW {X Z W : Finset V} {u v : V}
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z)
    (hv : v ∈ ((X ∪ W : Finset V) : Set V)) (hreach : (gx graph X).Reachable u v) :
    (g3 graph X Z W).Reachable u v :=
  DirectedGraph.Path.rec
    (motive := fun src tgt _ => tgt ∈ ((X ∪ W : Finset V) : Set V) →
      (g3 graph X Z W).Reachable src tgt)
    (fun _ _ => DirectedGraph.Path.refl _)
    (fun {_ mid tgt} hedge tail ih hmem => by
      have hmid : mid ∉ zWitness graph X Z W := fun hzw => by
        by_cases hEq : mid = tgt
        · exact zWitness_outside graph hXZ hWZ hzw (hEq ▸ hmem)
        · rw [Finset.coe_union] at hmem
          rcases hmem with hX | hW
          · exact hEq (gx_only_self_reaches_forbidden graph X (Finset.mem_coe.mp hX) tail)
          · exact hzw.2 tgt hW ⟨tail, hEq⟩
      exact DirectedGraph.Path.step (g3_edge_of_gx graph hmid hedge) (ih hmem))
    hreach hv

/-! ## Rule 3 separation -/

omit [DecidableEq V] in
/-- Every vertex of `p` except possibly the last lies outside `forbidden`. -/
def exceptLastOutside (forbidden : Set V) : List V → Prop
  | [] => True
  | [_] => True
  | head :: tail => head ∉ forbidden ∧ exceptLastOutside forbidden tail

omit [DecidableEq V] in
lemma exceptLast_snoc {forbidden : Set V} {front : List V} {hit : V}
    (h : ∀ v ∈ front, v ∉ forbidden) :
    exceptLastOutside forbidden (front ++ [hit]) := by
  induction front with
  | nil => trivial
  | cons head tail ih =>
      cases tail with
      | nil => exact ⟨h head List.mem_cons_self, trivial⟩
      | cons _ _ =>
          exact ⟨h head List.mem_cons_self, ih (fun v hv => h v (List.mem_cons_of_mem head hv))⟩

omit [DecidableEq V] in
/-- If the last vertex of `p` lies in `forbidden`, the final edge leaves it. -/
def LastLeaves (G : DirectedGraph V) (forbidden : Set V) (p : List V) : Prop :=
  ∀ pred hit front, p = front ++ [pred, hit] → hit ∈ forbidden → G.edges hit pred

omit [DecidableEq V] in
lemma lastLeaves_tail {G : DirectedGraph V} {forbidden : Set V} {head : V}
    {tail : List V} (h : LastLeaves G forbidden (head :: tail)) :
    LastLeaves G forbidden tail :=
  fun pred hit front heq hmem => h pred hit (head :: front) (by rw [heq]; rfl) hmem

/-- A triple active in `gx` given `X ∪ W` stays active after the arrows into
`Z(W)` are deleted, when its middle vertex lies outside `Z(W)`. -/
lemma isActive_g3_of_gx {X Z W : Finset V} {a b c : V}
    {hab : UndirectedEdge (gx graph X) a b} {hbc : UndirectedEdge (gx graph X) b c} {hac : a ≠ c}
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z) (hb : b ∉ zWitness graph X Z W)
    (hab3 : UndirectedEdge (g3 graph X Z W) a b) (hbc3 : UndirectedEdge (g3 graph X Z W) b c)
    (hAct : IsActive (gx graph X) ((X ∪ W : Finset V) : Set V) ⟨a, b, c, hab, hbc, hac⟩) :
    IsActive (g3 graph X Z W) ((X ∪ W : Finset V) : Set V) ⟨a, b, c, hab3, hbc3, hac⟩ := by
  intro hblocked
  rcases hblocked with ⟨hnon, hbT⟩ | ⟨hcol, hbOut, hdesc⟩
  · exact hAct (Or.inl ⟨fun h => hnon ⟨g3_edge_of_gx graph hb h.1, g3_edge_of_gx graph hb h.2⟩, hbT⟩)
  · exact hAct (Or.inr ⟨⟨hcol.1.1, hcol.2.1⟩, hbOut, fun d ⟨hreach, hne⟩ hdT =>
      hdesc d ⟨g3_reachable_of_reaches_TW graph hXZ hWZ hdT hreach, hne⟩ hdT⟩)

/-- Activity in `gx` given `X ∪ W` survives deletion of the arrows into `Z(W)`
when every vertex but the last lies outside `Z(W)` and a final vertex in
`Z(W)` is left by the last edge. -/
lemma activeTrail_g3_except_last (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z) {p : List V}
    (hact : ActiveTrail (gx graph X) ((X ∪ W : Finset V) : Set V) p)
    (hout : exceptLastOutside (zWitness graph X Z W) p)
    (hlast : LastLeaves (gx graph X) (zWitness graph X Z W) p) :
    ActiveTrail (g3 graph X Z W) ((X ∪ W : Finset V) : Set V) p :=
  ActiveTrail.rec
    (motive := fun trail _ =>
      exceptLastOutside (zWitness graph X Z W) trail →
      LastLeaves (gx graph X) (zWitness graph X Z W) trail →
      ActiveTrail (g3 graph X Z W) ((X ∪ W : Finset V) : Set V) trail)
    (fun vtx _ _ => ActiveTrail.single vtx)
    (fun {u v} hedge hout hlast => by
      rcases hedge with hdir | hrev
      · have hv : v ∉ zWitness graph X Z W := fun hvMem =>
          (gx graph X).isAcyclic_no_two_cycle (gx_acyclic graph hAcyclic X) u v hdir
            (hlast u v [] rfl hvMem)
        exact ActiveTrail.two (Or.inl (g3_edge_of_gx graph hv hdir))
      · exact ActiveTrail.two (Or.inr (g3_edge_of_gx graph hout.1 hrev)))
    (fun {a b c} {rest} hab hbc hac hAct _ ih hout hlast => by
      have ha := hout.1
      have hb := hout.2.1
      have hab3 : UndirectedEdge (g3 graph X Z W) a b :=
        hab.imp (g3_edge_of_gx graph hb) (g3_edge_of_gx graph ha)
      have hbc3 : UndirectedEdge (g3 graph X Z W) b c := by
        rcases hbc with hdir | hrev
        · have hc : c ∉ zWitness graph X Z W := fun hcMem => by
            cases rest with
            | nil =>
                exact (gx graph X).isAcyclic_no_two_cycle (gx_acyclic graph hAcyclic X) b c hdir
                  (hlast b c [a] rfl hcMem)
            | cons _ _ => exact hout.2.2.1 hcMem
          exact Or.inl (g3_edge_of_gx graph hc hdir)
        · exact Or.inr (g3_edge_of_gx graph hb hrev)
      exact ActiveTrail.cons hab3 hbc3 hac (isActive_g3_of_gx graph hXZ hWZ hb hab3 hbc3 hAct)
        (ih hout.2 (lastLeaves_tail hlast)))
    hact hout hlast

/-- The edge from the predecessor of a `Z(W)` vertex toward the outcome leaves
that vertex. Entering it would be a sterile collider or the start of a leaving
trail to a regime node. -/
lemma aug_boundary_leaves (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z) {pred hit b : V} {back : List V}
    (hact : ActiveTrail (ga graph X Z) (AugV.obs '' ((X ∪ W : Finset V) : Set V))
        ((([] ++ [pred]) ++ [hit] ++ back).map AugV.obs ++ [.regime b]))
    (hhit : hit ∈ zWitness graph X Z W) :
    (gx graph X).edges hit pred := by
  cases back with
  | nil =>
      obtain ⟨hab, hbc, _, hAct, _⟩ := trail_cons_parts hact
      rcases hab with hdir | hrev
      · rcases hbc with hfwd | hbackE
        · exact absurd hfwd (ga_no_edge_to_regime graph X Z (.obs hit) b)
        · exact False.elim (sterile_blocks_collider (V := AugV V) (G := ga graph X Z)
            (zWitness_sterile graph hXZ hWZ hhit) ⟨hdir, hbackE⟩ hAct)
      · exact (ga_obs_edge graph X Z).1 hrev
  | cons nxt back' =>
      obtain ⟨hab, hbc, _, hAct, hTail⟩ := trail_cons_parts hact
      rcases hab with hdir | hrev
      · rcases hbc with hbcOut | hbcIn
        · have hpeS : PathEndpoints (.obs hit :: .obs nxt :: (back'.map AugV.obs ++ [.regime b])) =
              some (.obs hit, .regime b) := by
            have hne : (.obs hit :: .obs nxt :: (back'.map AugV.obs ++ [.regime b])) ≠ [] := by simp
            simpa using pathEndpoints_head_last (V := AugV V) hne
          exact False.elim (no_leaving_trail_to_regime graph hAcyclic X Z hTail hpeS
            (zWitness_sterile graph hXZ hWZ hhit) hbcOut)
        · exact False.elim (sterile_blocks_collider (V := AugV V) (G := ga graph X Z)
            (zWitness_sterile graph hXZ hWZ hhit) ⟨hdir, hbcIn⟩ hAct)
      · exact (ga_obs_edge graph X Z).1 hrev

/-- Along an active augmented trail, the edge that first reaches a vertex of
`Z(W)` leaves that vertex toward the outcome. -/
lemma aug_hit_leaves (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    (hXZ : Disjoint X Z) (hWZ : Disjoint W Z)
    {front : List V} {pred hit b : V} {back : List V}
    (hact : ActiveTrail (ga graph X Z) (AugV.obs '' ((X ∪ W : Finset V) : Set V))
        (((front ++ [pred]) ++ [hit] ++ back).map AugV.obs ++ [.regime b]))
    (hhit : hit ∈ zWitness graph X Z W) :
    (gx graph X).edges hit pred := by
  have hact' : ActiveTrail (ga graph X Z) (AugV.obs '' ((X ∪ W : Finset V) : Set V))
      (front.map AugV.obs ++ ((([] ++ [pred]) ++ [hit] ++ back).map AugV.obs ++ [.regime b])) := by
    simpa [List.map_append, List.append_assoc] using hact
  exact aug_boundary_leaves graph hAcyclic X Z W hXZ hWZ
    (activeTrail_drop_prefix (front.map AugV.obs) (by simp) hact') hhit

omit [DecidableEq V] in
private lemma append_pair_eq {α : Type} {front frontV : List α} {hit pred hitV : α}
    (h : front ++ [hit] = frontV ++ [pred, hitV]) :
    hit = hitV ∧ front = frontV ++ [pred] := by
  have h' : front ++ [hit] = (frontV ++ [pred]) ++ [hitV] := by simpa [List.append_assoc] using h
  rcases List.append_inj' h' rfl with ⟨hfront, hlast⟩
  injection hlast with hhit
  exact ⟨hhit, hfront⟩

/-- Shared projection and first-`Z`-hit prefix extraction for both do-calculus
regime-transfer theorems (`dsep_regime_rule2` and `dsep_regime_rule3`). -/
private lemma firstHit_prefix_of_augTrail {X Y Z : Finset V} {S : Set V}
    (hYZ : Disjoint Y Z) {y0 zv : V} (hy0 : y0 ∈ (Y : Set V)) (hzv : zv ∈ (Z : Set V))
    {p : List (AugV V)} (hpe : PathEndpoints p = some (.obs y0, .regime zv))
    (hact : ActiveTrail (ga graph X Z) (AugV.obs '' S) p) :
    ∃ (q front back : List V) (hit : V) (hqNe : q ≠ []),
      p = q.map AugV.obs ++ [.regime zv] ∧
      q = front ++ [hit] ++ back ∧
      front ≠ [] ∧
      hit ∈ Z ∧
      y0 ∉ Z ∧
      q.head hqNe = y0 ∧
      q.getLast hqNe = zv ∧
      (∀ v ∈ front, v ∉ Z) ∧
      ActiveTrail (gx graph X) S q ∧
      ActiveTrail (gx graph X) S (front ++ [hit]) := by
  obtain ⟨q, hqNe, hqEq, hpeq, hactQ⟩ := augTrail_project graph X Z hact hpe
  rw [obsPreimage_image] at hactQ
  have hzLast : q.getLast hqNe = zv := endpoint_last hqNe hpeq
  have hzMem : zv ∈ q := hzLast ▸ List.getLast_mem hqNe
  obtain ⟨front, hit, back, hfh⟩ := firstHit_of_mem Z hzMem (Finset.mem_coe.mp hzv)
  have hspec := firstHit_spec Z q; simp only [hfh] at hspec
  obtain ⟨hqSplit, hhitZ, hfrontOut⟩ := hspec
  have hyNot : y0 ∉ Z := Finset.disjoint_left.mp hYZ (Finset.mem_coe.mp hy0)
  have hheadEq : q.head hqNe = y0 := by
    have hjoin : some (q.head hqNe, q.getLast hqNe) = some (y0, zv) := by
      rw [← pathEndpoints_head_last hqNe, hpeq]
    injection hjoin with hp; exact (Prod.ext_iff.mp hp).1
  have hfrontNe : front ≠ [] := fun hnil => by
    rw [hnil] at hqSplit
    have hhd : q.head hqNe = hit := by simp [hqSplit]
    exact hyNot (hheadEq.symm.trans hhd ▸ hhitZ)
  have htake := activeTrail_take hactQ (front.length + 1) (by omega) (by
    have : q.length = front.length + back.length + 1 := by simp [hqSplit]; omega
    omega)
  rw [take_firstHit hfh] at htake
  exact ⟨q, front, back, hit, hqNe, hqEq, hqSplit, hfrontNe, hhitZ, hyNot, hheadEq, hzLast,
    hfrontOut, hactQ, htake⟩

/-- Rule 3, separation half. Separation of `Y` from `Z` given `X ∪ W` in the
graph with the arrows into `X` and into `Z(W)` deleted yields separation of
the observed copy of `Y` from the regime parents of `Z` given the observed
copy of `X ∪ W`. -/
theorem dsep_regime_rule3 (hAcyclic : graph.IsAcyclic) {X Y Z W : Finset V}
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (hsep : DSeparatedFull (g3 graph X Z W) (Y : Set V) (Z : Set V) ((X ∪ W : Finset V) : Set V)) :
    DSeparatedFull (ga graph X Z) (AugV.obs '' (Y : Set V)) (AugV.regime '' (Z : Set V))
      (AugV.obs '' ((X ∪ W : Finset V) : Set V)) := by
  rintro _ ⟨y0, hy0, rfl⟩ _ ⟨zv, hzv, rfl⟩ _ ⟨p, _, hpe, hact⟩
  obtain ⟨q, front, back, hit, hqNe, hqEq, hqSplit, hfrontNe, hhitZ, hyNot, hheadEq, _,
    hfrontOut, _, htake⟩ := firstHit_prefix_of_augTrail graph hYZ hy0 hzv hpe hact
  have hpNe : front ++ [hit] ≠ [] := by simp
  have hpeP : PathEndpoints (front ++ [hit]) = some (y0, hit) := by
    cases front with
    | nil => exact absurd rfl hfrontNe
    | cons a tail =>
        have hqa : q.head hqNe = a := by simp [hqSplit]
        simpa [hqa.symm.trans hheadEq] using pathEndpoints_head_last hpNe
  have hout : exceptLastOutside (zWitness graph X Z W) (front ++ [hit]) :=
    exceptLast_snoc (fun v hv hz => hfrontOut v hv (Finset.mem_coe.mp hz.1))
  have hlast : LastLeaves (gx graph X) (zWitness graph X Z W) (front ++ [hit]) := by
    intro pred hitV frontV heq hmem
    rcases append_pair_eq heq with ⟨rfl, hfrontEq⟩
    have hactA : ActiveTrail (ga graph X Z) (AugV.obs '' ((X ∪ W : Finset V) : Set V))
        (((frontV ++ [pred]) ++ [hit] ++ back).map AugV.obs ++ [.regime zv]) := by
      rwa [hqEq, hqSplit, hfrontEq] at hact
    exact aug_hit_leaves graph hAcyclic X Z W hXZ hWZ hactA hmem
  exact hsep y0 hy0 hit (Finset.mem_coe.mpr hhitZ) (fun h => hyNot (h ▸ hhitZ))
    ⟨front ++ [hit], hpNe, hpeP, activeTrail_g3_except_last graph hAcyclic X Z W hXZ hWZ htake hout hlast⟩

/-! ## Rule 2 separation -/

/-- A directed path whose vertices before the end lie outside `avoid`. -/
inductive ChainOut (G : DirectedGraph V) (avoid : Finset V) : V → V → Prop where
  | edge {u v : V} (huv : G.edges u v) (hu : u ∉ avoid) : ChainOut G avoid u v
  | step {u v w : V} (huv : G.edges u v) (hu : u ∉ avoid) (hv : v ∉ avoid)
      (tail : ChainOut G avoid v w) : ChainOut G avoid u w

/-- The final edge of `p` points into the final vertex. -/
def Enters (G : DirectedGraph V) (p : List V) : Prop :=
  ∀ pred last front, p = front ++ [pred, last] → G.edges pred last

omit [DecidableEq V] in
lemma enters_tail {G : DirectedGraph V} {head : V} {tail : List V}
    (h : Enters G (head :: tail)) : Enters G tail :=
  fun pred last front heq => h pred last (head :: front) (by rw [heq]; rfl)

/-- Reachability into `avoid` yields a directed path that first meets `avoid` at its end. -/
lemma chainOut_first {G : DirectedGraph V} {avoid : Finset V} {u v : V}
    (hreach : G.Reachable u v) (hv : v ∈ avoid) (hu : u ∉ avoid) :
    ∃ w, w ∈ avoid ∧ ChainOut G avoid u w :=
  DirectedGraph.Path.rec
    (motive := fun src tgt _ => tgt ∈ avoid → src ∉ avoid → ∃ w, w ∈ avoid ∧ ChainOut G avoid src w)
    (fun _ htgt hsrc => absurd htgt hsrc)
    (fun {_ mid _} hedge _ ih htgt hsrc => by
      by_cases hmid : mid ∈ avoid
      · exact ⟨mid, hmid, ChainOut.edge hedge hsrc⟩
      · obtain ⟨w, hw, hchain⟩ := ih htgt hmid
        exact ⟨w, hw, ChainOut.step hedge hsrc hmid hchain⟩)
    hreach hv hu

omit [DecidableEq V] in
lemma gout_edge_outside {X Z : Finset V} {u v : V}
    (hu : u ∉ Z) (hedge : (gx graph X).edges u v) : (gout graph X Z).edges u v :=
  ⟨hedge, hu⟩

omit [DecidableEq V] in
lemma chain_reachable_gout (X Z : Finset V) {avoid : Finset V} {u w : V}
    (hZ : ∀ v ∈ Z, v ∈ avoid) (h : ChainOut (gx graph X) avoid u w) :
    (gout graph X Z).Reachable u w :=
  ChainOut.rec (motive := fun src tgt _ => (gout graph X Z).Reachable src tgt)
    (fun huv hu => edge_reachable _ (gout_edge_outside graph (fun h => hu (hZ _ h)) huv))
    (fun huv hu _ _ ih => reachable_trans _
      (edge_reachable _ (gout_edge_outside graph (fun h => hu (hZ _ h)) huv)) ih)
    h

omit [DecidableEq V] in
/-- An outgoing edge at the middle vertex rules out a collider. -/
lemma noncollider_of_out {G : DirectedGraph V} (hAcyclic : G.IsAcyclic)
    {a b c : V} {hab : UndirectedEdge G a b} {hbc : UndirectedEdge G b c}
    {hac : a ≠ c} (hout : G.edges b a ∨ G.edges b c) :
    IsNonCollider G ⟨a, b, c, hab, hbc, hac⟩ := fun hcol => by
  rcases hout with hba | hbcOut
  · exact G.isAcyclic_no_two_cycle hAcyclic b a hba hcol.1
  · exact G.isAcyclic_no_two_cycle hAcyclic b c hbcOut hcol.2

omit [DecidableEq V] in
lemma active_noncollider_outside {G : DirectedGraph V} {T : Set V} {a b c : V}
    {hab : UndirectedEdge G a b} {hbc : UndirectedEdge G b c} {hac : a ≠ c}
    (hnon : IsNonCollider G ⟨a, b, c, hab, hbc, hac⟩) (hb : b ∉ T) :
    IsActive G T ⟨a, b, c, hab, hbc, hac⟩ := by
  rintro (⟨_, hbMem⟩ | ⟨hcol, _, _⟩); exacts [hb hbMem, hnon hcol]

omit [DecidableEq V] in
lemma active_collider_in_set {G : DirectedGraph V} {T : Set V} {a b c : V}
    {hab : UndirectedEdge G a b} {hbc : UndirectedEdge G b c} {hac : a ≠ c}
    (hcol : IsCollider G ⟨a, b, c, hab, hbc, hac⟩) (hb : b ∈ T) :
    IsActive G T ⟨a, b, c, hab, hbc, hac⟩ := by
  rintro (⟨hnon, _⟩ | ⟨_, hbNot, _⟩); exacts [hnon hcol, hbNot hb]

omit [DecidableEq V] in
lemma active_collider_via_desc {G : DirectedGraph V} {T : Set V} {a b c : V}
    {hab : UndirectedEdge G a b} {hbc : UndirectedEdge G b c} {hac : a ≠ c}
    (hcol : IsCollider G ⟨a, b, c, hab, hbc, hac⟩) (hd : ∃ d ∈ G.descendants b, d ∈ T) :
    IsActive G T ⟨a, b, c, hab, hbc, hac⟩ := by
  rintro (⟨hnon, _⟩ | ⟨_, _, hno⟩)
  · exact hnon hcol
  · obtain ⟨d, hdDesc, hdT⟩ := hd; exact hno d hdDesc hdT

/-- `X ∪ Z ∪ W` and `X ∪ W ∪ Z` contain the same vertices. -/
lemma mem_XWZ_of_XZW {X Z W : Finset V} {a : V}
    (h : a ∈ X ∪ Z ∪ W) : a ∈ X ∪ W ∪ Z := by
  simp only [Finset.mem_union] at h ⊢; tauto

omit [DecidableEq V] in
lemma gout_undirected_outside {X Z : Finset V} {u v : V}
    (hu : u ∉ Z) (hv : v ∉ Z) (h : UndirectedEdge (gx graph X) u v) :
    UndirectedEdge (gout graph X Z) u v :=
  h.imp (gout_edge_outside graph hu) (gout_edge_outside graph hv)

omit [DecidableEq V] in
lemma exceptLast_dropLast {forbidden : Set V} :
    ∀ {p : List V}, exceptLastOutside forbidden p → ∀ v ∈ p.dropLast, v ∉ forbidden
  | [], _, _, hv => by simp at hv
  | [_], _, _, hv => by simp at hv
  | a :: b :: rest, h, v, hv => by
      rw [List.dropLast_cons_of_ne_nil (by simp)] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.1
      · exact exceptLast_dropLast h.2 v hv

/-- An active trail in the outgoing-deleted graph. The vertex after `src` is
`nxt`, so an outer step can reuse the triple it already has. -/
structure GoutHit (X Z W : Finset V) (src nxt : V) where
  z : V
  tail : List V
  hz : z ∈ Z
  hpe : PathEndpoints (src :: nxt :: tail) = some (src, z)
  hact : ActiveTrail (gout graph X Z) ((X ∪ W : Finset V) : Set V) (src :: nxt :: tail)

/-- Add one vertex in front of an active outgoing-deleted trail. -/
lemma extend_gout {X Z W : Finset V} {a b c : V}
    (hit : GoutHit (graph := graph) X Z W b c)
    (hab : UndirectedEdge (gout graph X Z) a b) (hbc : UndirectedEdge (gout graph X Z) b c)
    (hac : a ≠ c)
    (hAct : IsActive (gout graph X Z) ((X ∪ W : Finset V) : Set V) ⟨a, b, c, hab, hbc, hac⟩) :
    ∃ hit' : GoutHit (graph := graph) X Z W a b, hit'.z = hit.z :=
  let hq : (b :: c :: hit.tail) ≠ [] := List.cons_ne_nil _ _
  ⟨⟨hit.z, c :: hit.tail, hit.hz, endpoints_cons_last hq (endpoint_last hq hit.hpe),
    ActiveTrail.cons hab hbc hac hAct hit.hact⟩, rfl⟩

/-- A directed path that first meets `X ∪ W ∪ Z` at a vertex of `Z` is an
active trail after the arrows out of `Z` are deleted. -/
lemma goutHit_of_chain (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    {u w : V} (hw : w ∈ Z) (h : ChainOut (gx graph X) (X ∪ W ∪ Z) u w) :
    ∃ nxt, ∃ hit : GoutHit (graph := graph) X Z W u nxt,
      hit.z = w ∧ (gout graph X Z).edges u nxt :=
  ChainOut.rec
    (motive := fun src tgt _ => tgt ∈ Z →
      ∃ nxt, ∃ hit : GoutHit (graph := graph) X Z W src nxt,
        hit.z = tgt ∧ (gout graph X Z).edges src nxt)
    (fun {src tgt} huv hu htgt =>
      have hdir := gout_edge_outside graph (fun hz => hu (Finset.mem_union_right _ hz)) huv
      ⟨tgt, ⟨tgt, [], htgt, by simp [PathEndpoints], ActiveTrail.two (Or.inl hdir)⟩, rfl, hdir⟩)
    (fun {src mid tgt} huv hu hmid _ ih htgt => by
      obtain ⟨nxt, hit, hzEq, hleave⟩ := ih htgt
      have hdir := gout_edge_outside graph (fun hz => hu (Finset.mem_union_right _ hz)) huv
      have hmidT : mid ∉ ((X ∪ W : Finset V) : Set V) := fun hm =>
        hmid (Finset.mem_union_left Z (Finset.mem_coe.mp hm))
      have hac : src ≠ nxt := fun heq => by
        subst heq
        exact (gout graph X Z).isAcyclic_no_two_cycle (gout_acyclic graph hAcyclic X Z) src mid hdir hleave
      have hnon := noncollider_of_out (gout_acyclic graph hAcyclic X Z)
        (hab := Or.inl hdir) (hbc := Or.inl hleave) (hac := hac) (Or.inr hleave)
      obtain ⟨hit', hz'⟩ := extend_gout graph hit (Or.inl hdir) (Or.inl hleave) hac
        (active_noncollider_outside hnon hmidT)
      exact ⟨mid, hit', hz'.trans hzEq, hdir⟩)
    h hw

omit [DecidableEq V] in
lemma enters_snoc {G : DirectedGraph V} {front : List V} {hit : V}
    (hne : front ≠ []) (hedge : G.edges (front.getLast hne) hit) :
    Enters G (front ++ [hit]) := fun _ _ _ heq => by
  rcases append_pair_eq heq with ⟨rfl, hfront⟩
  simpa [hfront, List.getLast_append, List.getLast_singleton] using hedge

omit [DecidableEq V] in
lemma prefix_with_succ {front : List V} {hit nxt : V} {back : List V} (hne : front ≠ []) :
    front.dropLast ++ [front.getLast hne, hit, nxt] ++ back = front ++ [hit] ++ (nxt :: back) := by
  have hfront := List.dropLast_concat_getLast (l := front) hne
  simpa [List.append_assoc] using congrArg (· ++ [hit, nxt] ++ back) hfront

omit [DecidableEq V] in
/-- In an acyclic graph, the first edge of an active triple whose middle vertex
is conditioned must point into that middle vertex. -/
private lemma edge_into_conditioned_mid {α : Type} {G : DirectedGraph α} {C : Set α}
    (hAcyclic : G.IsAcyclic) {a b c : α} {rest : List α} (hbC : b ∈ C)
    (hact : ActiveTrail G C (a :: b :: c :: rest)) : G.edges a b := by
  obtain ⟨hab, hbc, hac, hAct, _⟩ := trail_cons_parts hact
  rcases hab with hdir | hrev
  · exact hdir
  · exact absurd hbC (active_nonCollider_not_in_Z G C ⟨a, b, c, Or.inr hrev, hbc, hac⟩ hAct
      (noncollider_of_out hAcyclic (hab := Or.inr hrev) (hbc := hbc) (hac := hac) (Or.inl hrev)))

/-- The observed edge in front of a regime parent points into that observed
vertex: the other direction is a non-collider at a conditioned vertex. -/
lemma gx_enters_before_regime (hAcyclic : graph.IsAcyclic) (X Z : Finset V)
    {C : Set (AugV V)} {pred b : V} (hbC : AugV.obs b ∈ C) :
    ∀ front,
      ActiveTrail (ga graph X Z) C (((front ++ [pred]) ++ [b]).map AugV.obs ++ [AugV.regime b]) →
      (gx graph X).edges pred b := fun front hact => by
  have hact' : ActiveTrail (ga graph X Z) C
      (front.map AugV.obs ++ [AugV.obs pred, AugV.obs b, AugV.regime b]) := by
    simpa [List.map_append, List.append_assoc] using hact
  exact (ga_obs_edge graph X Z).1 (edge_into_conditioned_mid (ga_acyclic graph hAcyclic X Z) hbC
    (activeTrail_drop_prefix (front.map AugV.obs) (by simp) hact'))

/-- At a conditioned vertex the active triple is a collider, so the preceding
edge points in. -/
lemma gx_junction_enters (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    {pred hit nxt : V} {back : List V} (hhit : hit ∈ ((X ∪ Z ∪ W : Finset V) : Set V)) :
    ∀ front,
      ActiveTrail (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V)
        (front ++ [pred, hit, nxt] ++ back) →
      (gx graph X).edges pred hit := fun front hact => by
  have hact' : ActiveTrail (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V)
      (front ++ (pred :: hit :: nxt :: back)) := by
    simpa [List.append_assoc] using hact
  exact edge_into_conditioned_mid (gx_acyclic graph hAcyclic X) hhit
    (activeTrail_drop_prefix front (by simp) hact')

/-- The edge that first reaches `Z` points into `Z`. -/
lemma enters_of_first_hit (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    {q front : List V} {hit b : V} {back : List V}
    (hqNe : q ≠ []) (hfrontNe : front ≠ []) (hhit : hit ∈ Z)
    (hqSplit : q = front ++ [hit] ++ back) (hlast : q.getLast hqNe = b)
    (hactG : ActiveTrail (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V) q)
    (hactA : ActiveTrail (ga graph X Z) (AugV.obs '' ((X ∪ Z ∪ W : Finset V) : Set V))
        (q.map AugV.obs ++ [AugV.regime b])) :
    Enters (gx graph X) (front ++ [hit]) := by
  have hhitS : hit ∈ ((X ∪ Z ∪ W : Finset V) : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_union_left W (Finset.mem_union_right X hhit))
  refine enters_snoc hfrontNe ?_
  cases hback : back with
  | nil =>
      have hqEq : q = front ++ [hit] := by simpa [hback] using hqSplit
      have hbHit : hit = b := (by simp [hqEq] : q.getLast hqNe = hit).symm.trans hlast
      subst hbHit
      rw [hqEq, ← List.dropLast_concat_getLast hfrontNe] at hactA
      have hbC : AugV.obs hit ∈ AugV.obs '' ((X ∪ Z ∪ W : Finset V) : Set V) := ⟨hit, hhitS, rfl⟩
      exact gx_enters_before_regime graph hAcyclic X Z hbC front.dropLast hactA
  | cons nxt back' =>
      rw [hqSplit, hback, ← prefix_with_succ hfrontNe] at hactG
      exact gx_junction_enters graph hAcyclic X Z W hhitS front.dropLast hactG

omit [DecidableEq V] in
private lemma third_not_mem_Z_of_rev (hAcyclic : graph.IsAcyclic) {X Z : Finset V}
    {a b c : V} {rest : List V} (hrev : (gx graph X).edges c b)
    (hent : Enters (gx graph X) (a :: b :: c :: rest))
    (hout : exceptLastOutside ((Z : Finset V) : Set V) (a :: b :: c :: rest)) : c ∉ Z := fun hcMem => by
  cases rest with
  | nil =>
      exact (gx graph X).isAcyclic_no_two_cycle (gx_acyclic graph hAcyclic X) b c (hent b c [a] rfl) hrev
  | cons d rest' =>
      exact exceptLast_dropLast hout c (by simp [List.dropLast]) (Finset.mem_coe.mpr hcMem)

/-- Keep an active non-collider when passing to the outgoing-deleted graph.
The vertex after the middle may lie in `Z`; the entering hypothesis supplies
the direction of that final edge. -/
lemma finish_from_gx_noncollider (hAcyclic : graph.IsAcyclic) (X Z W : Finset V)
    {a b c : V} {rest : List V} (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (hab : UndirectedEdge (gx graph X) a b) (hbc : UndirectedEdge (gx graph X) b c) (hac : a ≠ c)
    (hAct : IsActive (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V) ⟨a, b, c, hab, hbc, hac⟩)
    (hnon : IsNonCollider (gx graph X) ⟨a, b, c, hab, hbc, hac⟩)
    (hent : Enters (gx graph X) (a :: b :: c :: rest))
    (hout : exceptLastOutside ((Z : Finset V) : Set V) (a :: b :: c :: rest))
    (hitT : GoutHit (graph := graph) X Z W b c) :
    Nonempty (GoutHit (graph := graph) X Z W a b) := by
  have hbS := active_nonCollider_not_in_Z (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V)
    ⟨a, b, c, hab, hbc, hac⟩ hAct hnon
  have hbT : b ∉ ((X ∪ W : Finset V) : Set V) := fun hm => hbS (by
    simp only [Finset.coe_union, Set.mem_union] at hm ⊢; tauto)
  have habG := gout_undirected_outside graph haZ hbZ hab
  have hbcG : UndirectedEdge (gout graph X Z) b c := by
    rcases hbc with hdir | hrev
    · exact Or.inl (gout_edge_outside graph hbZ hdir)
    · exact Or.inr (gout_edge_outside graph (third_not_mem_Z_of_rev graph hAcyclic hrev hent hout) hrev)
  have hnonG : IsNonCollider (gout graph X Z) ⟨a, b, c, habG, hbcG, hac⟩ :=
    fun hcol => hnon ⟨hcol.1.1, hcol.2.1⟩
  obtain ⟨hit', _⟩ := extend_gout graph hitT habG hbcG hac (active_noncollider_outside hnonG hbT)
  exact ⟨hit'⟩

/-- An active trail in `gx`, given `X ∪ Z ∪ W`, that starts outside `Z`, ends
inside `Z`, and enters its final vertex, yields an active trail in the graph
with the arrows out of `Z` deleted. A collider activated only by a descendant
in `Z` is replaced by the directed path to the first vertex of `Z`. -/
lemma prefix_hit (hAcyclic : graph.IsAcyclic) (X Z W : Finset V) {a : V} :
    ∀ (suf : List V),
      ActiveTrail (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V) (a :: suf) →
      exceptLastOutside ((Z : Finset V) : Set V) (a :: suf) →
      Enters (gx graph X) (a :: suf) →
      (a :: suf).getLast (List.cons_ne_nil a suf) ∈ Z →
      a ∉ Z →
      (hne : suf ≠ []) →
      Nonempty (GoutHit (graph := graph) X Z W a (suf.head hne)) := by
  intro suf
  induction suf generalizing a with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
      intro hact hout hent hlast haZ _
      cases rest with
      | nil =>
          have hgo := gout_edge_outside graph haZ (hent a b [] rfl)
          have hbZ : b ∈ Z := by simpa using hlast
          exact ⟨⟨b, [], hbZ, by simp [PathEndpoints], ActiveTrail.two (Or.inl hgo)⟩⟩
      | cons c rest2 =>
          obtain ⟨hab, hbc, hac, hAct, hTail⟩ := trail_cons_parts hact
          have hbZ : b ∉ Z := by simpa [Finset.mem_coe] using hout.2.1
          obtain ⟨hitT⟩ := ih (a := b) hTail hout.2 (enters_tail hent) (by simpa using hlast) hbZ (by simp)
          rcases hab with habAB | habBA
          · rcases hbc with hbcBC | hbcCB
            · have hnon := noncollider_of_out (gx_acyclic graph hAcyclic X)
                (hab := Or.inl habAB) (hbc := Or.inl hbcBC) (hac := hac) (Or.inr hbcBC)
              exact finish_from_gx_noncollider graph hAcyclic X Z W haZ hbZ
                (Or.inl habAB) (Or.inl hbcBC) hac hAct hnon hent hout hitT
            · have hcol : IsCollider (gx graph X) ⟨a, b, c, Or.inl habAB, Or.inr hbcCB, hac⟩ := ⟨habAB, hbcCB⟩
              have hcZ := third_not_mem_Z_of_rev graph hAcyclic hbcCB hent hout
              have habG : UndirectedEdge (gout graph X Z) a b := Or.inl (gout_edge_outside graph haZ habAB)
              have hbcG : UndirectedEdge (gout graph X Z) b c := Or.inr (gout_edge_outside graph hcZ hbcCB)
              have hcolG : IsCollider (gout graph X Z) ⟨a, b, c, habG, hbcG, hac⟩ :=
                ⟨gout_edge_outside graph haZ habAB, gout_edge_outside graph hcZ hbcCB⟩
              by_cases hbAvoid : b ∈ X ∪ W ∪ Z
              · have hbTW : b ∈ X ∪ W := by
                  rcases Finset.mem_union.mp hbAvoid with h | h; exacts [h, absurd h hbZ]
                obtain ⟨hit', _⟩ := extend_gout graph hitT habG hbcG hac
                  (active_collider_in_set hcolG (Finset.mem_coe.mpr hbTW))
                exact ⟨hit'⟩
              · rcases active_collider_desc_in_Z (gx graph X) ((X ∪ Z ∪ W : Finset V) : Set V)
                    ⟨a, b, c, Or.inl habAB, Or.inr hbcCB, hac⟩ hAct hcol with
                  hbS | ⟨d, ⟨hreach, _⟩, hdS⟩
                · exact absurd (mem_XWZ_of_XZW (Finset.mem_coe.mp hbS)) hbAvoid
                · obtain ⟨w, hwAvoid, hchain⟩ :=
                    chainOut_first hreach (mem_XWZ_of_XZW (Finset.mem_coe.mp hdS)) hbAvoid
                  by_cases hwTW : w ∈ X ∪ W
                  · have hreachG := chain_reachable_gout graph X Z
                      (fun v hv => Finset.mem_union_right (X ∪ W) hv) hchain
                    obtain ⟨hit', _⟩ := extend_gout graph hitT habG hbcG hac
                      (active_collider_via_desc hcolG
                        ⟨w, ⟨hreachG, fun h => hbAvoid (h.symm ▸ hwAvoid)⟩, Finset.mem_coe.mpr hwTW⟩)
                    exact ⟨hit'⟩
                  · have hwZ : w ∈ Z := by
                      rcases Finset.mem_union.mp hwAvoid with h | h; exacts [absurd h hwTW, h]
                    obtain ⟨nxt, hitB, _, hleave⟩ := goutHit_of_chain graph hAcyclic X Z W hwZ hchain
                    have hac2 : a ≠ nxt := fun heq => by
                      subst heq
                      exact (gout graph X Z).isAcyclic_no_two_cycle (gout_acyclic graph hAcyclic X Z)
                        a b (gout_edge_outside graph haZ habAB) hleave
                    have hnonD := noncollider_of_out (gout_acyclic graph hAcyclic X Z)
                      (hab := habG) (hbc := Or.inl hleave) (hac := hac2) (Or.inr hleave)
                    have hbT : b ∉ ((X ∪ W : Finset V) : Set V) := fun hm =>
                      hbAvoid (Finset.mem_union_left Z (Finset.mem_coe.mp hm))
                    obtain ⟨hit', _⟩ := extend_gout graph hitB habG (Or.inl hleave) hac2
                      (active_noncollider_outside hnonD hbT)
                    exact ⟨hit'⟩
          · have hnon := noncollider_of_out (gx_acyclic graph hAcyclic X)
              (hab := Or.inr habBA) (hbc := hbc) (hac := hac) (Or.inl habBA)
            exact finish_from_gx_noncollider graph hAcyclic X Z W haZ hbZ
              (Or.inr habBA) hbc hac hAct hnon hent hout hitT

/-- Rule 2, separation half. Separation of `Y` from `Z` given `X ∪ W` in the
graph with the arrows into `X` and out of `Z` deleted yields separation of the
observed copy of `Y` from the regime parents of `Z` given the observed copy of
`X ∪ Z ∪ W`. -/
theorem dsep_regime_rule2 (hAcyclic : graph.IsAcyclic) {X Y Z W : Finset V}
    (hYZ : Disjoint Y Z)
    (hsep : DSeparatedFull (gout graph X Z) (Y : Set V) (Z : Set V) ((X ∪ W : Finset V) : Set V)) :
    DSeparatedFull (ga graph X Z) (AugV.obs '' (Y : Set V)) (AugV.regime '' (Z : Set V))
      (AugV.obs '' ((X ∪ Z ∪ W : Finset V) : Set V)) := by
  rintro _ ⟨y0, hy0, rfl⟩ _ ⟨zv, hzv, rfl⟩ _ ⟨p, _, hpe, hact⟩
  obtain ⟨q, front, back, hit, hqNe, hqEq, hqSplit, hfrontNe, hhitZ, hyNot, hheadEq, hzLast,
    hfrontOut, hactQ, htake⟩ := firstHit_prefix_of_augTrail graph hYZ hy0 hzv hpe hact
  have hent := enters_of_first_hit graph hAcyclic X Z W hqNe hfrontNe hhitZ hqSplit hzLast hactQ
    (by rwa [hqEq] at hact)
  have hout : exceptLastOutside ((Z : Finset V) : Set V) (front ++ [hit]) :=
    exceptLast_snoc (fun v hv hz => hfrontOut v hv (Finset.mem_coe.mp hz))
  cases front with
  | nil => exact absurd rfl hfrontNe
  | cons head suf =>
      have hqa : q.head hqNe = head := by simp [hqSplit]
      have hheadY : y0 = head := (hqa.symm.trans hheadEq).symm
      subst hheadY
      have hsufNe : suf ++ [hit] ≠ [] := by simp
      obtain ⟨hitG⟩ := prefix_hit graph hAcyclic X Z W (suf ++ [hit]) htake hout hent
        (by simpa using hhitZ) hyNot hsufNe
      exact hsep y0 hy0 hitG.z (Finset.mem_coe.mpr hitG.hz) (fun h => hyNot (h ▸ hitG.hz))
        ⟨y0 :: (suf ++ [hit]).head hsufNe :: hitG.tail, by simp, hitG.hpe, hitG.hact⟩

end Mettapedia.GSLT.Causality.DoCalculus
