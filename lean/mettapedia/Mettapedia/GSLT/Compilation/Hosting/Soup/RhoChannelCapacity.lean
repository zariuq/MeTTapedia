module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoChannelMembers

/-! # Exact snapshot round capacity of a ρ channel

Offering every possible match and committing a compatible round are
different operations. The two sides of one channel form a complete
bipartite graph. Zipping any orders of the two participant lists
attains the maximum. This need not choose the same pairings or the same
continuations as another maximum matching. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def endpoints (e : Event) := (e.receiver,e.sender)

structure ChannelRound (s : State) (v : ReadValue) (c : Pattern) (es : List Event) : Prop where
  separate : es.Pairwise Apart
  site : ∀ e ∈ es, canonicalize e.rule.inputChannel = c ∧ Ready s v e

variable {s : State} {P : RhoProcess} {v : ReadValue} {c : Pattern}

private theorem length_bound (f : Event → ℕ) {es : List Event} (readers : Finset ℕ)
    (sep : es.Pairwise Apart) (in_ports : ∀ e, f e ∈ ports e)
    (live : ∀ e ∈ es, f e ∈ readers) : es.length ≤ readers.card := by
  have sep' : es.Pairwise (fun a b => f a ≠ f b) := sep.imp (fun {a b} h (eq : f a = f b) =>
    Finset.disjoint_left.mp h (in_ports a) (eq ▸ in_ports b))
  have nd : (es.map f).Nodup := List.pairwise_map.mpr sep'
  have sub : (es.map f).toFinset ⊆ readers := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact live e he
  simpa only [List.toFinset_card_of_nodup nd,List.length_map] using Finset.card_le_card sub

theorem upper_bound (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    {es : List Event} (plan : ChannelRound s v c es) :
    es.length ≤ min (receivers s v c).card (senders s v c).card := by
  have elig : ∀ e ∈ es, e.receiver ∈ receivers s v c ∧ e.sender ∈ senders s v c := by
    intro e mem
    exact (partners rep hot).mpr ⟨e.rule,plan.site e mem⟩
  exact le_min (length_bound Event.receiver _ plan.separate (by simp [ports]) (fun e h => (elig e h).1))
    (length_bound Event.sender _ plan.separate (by simp [ports]) (fun e h => (elig e h).2))

/-- The order on either list may be chosen by the provider. The theorem
does not postulate a realisable matching: it constructs all its rules. -/
theorem zip_plan (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (xs ys : List ℕ) (nx : xs.Nodup) (ny : ys.Nodup)
    (rx : ∀ i ∈ xs, i ∈ receivers s v c) (sy : ∀ j ∈ ys, j ∈ senders s v c) :
    ∃ es : List Event, es.map endpoints = xs.zip ys ∧ ChannelRound s v c es := by
  induction xs generalizing ys with
  | nil => exact ⟨[],rfl,.mk .nil (by simp)⟩
  | cons i xs ih =>
    cases ys with
    | nil => exact ⟨[],rfl,.mk .nil (by simp)⟩
    | cons j ys =>
      obtain ⟨r,chan,rd⟩ := (partners rep hot).mp ⟨rx i (.head _),sy j (.head _)⟩
      obtain ⟨es,placed,tail_⟩ := ih ys (List.nodup_cons.mp nx).2 (List.nodup_cons.mp ny).2
        (fun k hk => rx k (.tail _ hk)) (fun k hk => sy k (.tail _ hk))
      let e : Event := ⟨i,j,r⟩
      refine ⟨e::es,by simp [placed,e,endpoints,List.zip_cons_cons],.mk
        (List.pairwise_cons.mpr ⟨?_,tail_.separate⟩) ?_⟩
      · intro d hd
        have loc : endpoints d ∈ xs.zip ys := placed ▸ List.mem_map_of_mem hd
        obtain ⟨dx,dy⟩ := List.of_mem_zip (a := d.receiver) (b := d.sender) loc
        have apart := Finset.disjoint_left.mp (roles_disjoint s v c c)
        apply Finset.disjoint_left.mpr
        intro o hi hj
        simp only [ports,e,Finset.mem_insert,Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with eq | eq
        · exact (List.nodup_cons.mp nx).1 (eq ▸ dx)
        · exact apart (rx _ (.head _)) (eq ▸ sy _ (.tail _ dy))
        · exact apart (rx _ (.tail _ dx)) (eq ▸ sy _ (.head _))
        · exact (List.nodup_cons.mp ny).1 (eq ▸ dy)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨chan,rd⟩
        · exact tail_.site d hd

/-- An optimum with respect to the number of entry participants used,
with an actual run for every order of that matching and exact readback. -/
theorem optimum (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (c : Pattern) :
    ∃ es : List Event, ChannelRound s v c es ∧
      es.length = min (receivers s v c).card (senders s v c).card ∧
      ∀ ds, es.Perm ds → (∃ t, Round s ds t) ∧ ∀ t, Round s ds t →
        ∃ Q, Represents t Q ∧ (fromProcess Q).1 = resultInventory s v es := by
  let R := receivers s v c
  let T := senders s v c
  obtain ⟨es,eq,plan⟩ := zip_plan rep hot R.toList T.toList R.nodup_toList T.nodup_toList
    (fun _ x => Finset.mem_toList.mp x) (fun _ x => Finset.mem_toList.mp x)
  refine ⟨es,plan,?_,fun ds p => permutation_round rep es plan.separate (fun e h => (plan.site e h).2) p⟩
  simpa only [List.length_map,List.length_zip,Finset.length_toList] using congrArg List.length eq

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
