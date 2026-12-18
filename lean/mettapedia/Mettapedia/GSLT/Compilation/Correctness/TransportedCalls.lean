module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.GSLT.Compilation.Correctness.ReturnReplayCompleteness

/-!
# Transporting requests before entering a rule

A partial translation of requests is presented by its finite witnesses.
A call can be read under any finite chain of translations. The rule and
its body then have exactly their original type and identity. In the least
model this construction adds closure under the authorized translations.
It adds no proof of a predicate with only circular support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.Transport

universe u

variable {Q V T R K D : Type u} (move : Q → D → Option Q)

def edge (a b : Q) : Prop := ∃ d, move a d = some b

def follow (a : Q) (keys : List D) : Option Q := keys.foldlM move a

theorem reached (a b : Q) :
    (∃ keys, follow move a keys = some b) ↔ Relation.ReflTransGen (edge move) a b := by
  constructor
  · rintro ⟨keys,run⟩
    induction keys generalizing a with
    | nil =>
      obtain rfl := Option.some.inj run
      exact .refl
    | cons d keys ih =>
      rw [follow,List.foldlM_cons] at run
      obtain ⟨next,h,tail⟩ := Option.bind_eq_some_iff.mp run
      exact .head ⟨d,h⟩ (ih next tail)
  · intro path
    induction path with
    | refl => exact ⟨[],rfl⟩
    | tail _ h ih =>
      obtain ⟨ds,read⟩ := ih
      obtain ⟨k,step⟩ := h
      exact ⟨ds ++ [k],by rw [follow,List.foldlM_append]; rw [follow] at read; simp [read,step]⟩

variable (P : Program Q V T R)

def program : Program Q V T R where
  entry q r b := ∃ a, Relation.ReflTransGen (edge move) q a ∧ P.entry a r b
  holds := P.holds
  opensNames := P.opensNames

def Stable (answers : Answers Q V) :=
  ∀ q q', edge move q q' → ∀ v, answers q' v → answers q v

theorem stable : Stable move (program move P).leastModel := by
  intro q q' edgeAt v truth
  rw [← Program.consequence_leastModel] at truth ⊢
  obtain ⟨r,b,⟨a,path,rule⟩,satisfied⟩ := truth
  exact ⟨r,b,⟨a,.head edgeAt path,rule⟩,satisfied⟩

theorem original {ans : Answers Q V} (closed : (program move P).consequence ans ≤ ans) :
    P.consequence ans ≤ ans := by
  rintro q v ⟨r,b,rule,yes⟩
  exact closed q v ⟨r,b,⟨q,.refl,rule⟩,yes⟩

theorem lifted {ans : Answers Q V} (closed : P.consequence ans ≤ ans)
    (compatible : Stable move ans) : (program move P).consequence ans ≤ ans := by
  rintro q v ⟨r,b,⟨a,path,rule⟩,yes⟩
  have final := closed a v ⟨r,b,rule,yes⟩
  clear rule yes
  induction path with
  | refl => exact final
  | tail _ step ih => exact ih (compatible _ _ step v final)

def Admits (q : Q) (v : V) :=
  ∀ answers, P.consequence answers ≤ answers → Stable move answers → answers q v

theorem preserves (q : Q) (v : V) : P.leastModel q v → (program move P).leastModel q v :=
  P.leastModel_le (original move P (program move P).consequence_leastModel.le) q v

theorem correct (q : Q) (v : V) : (program move P).leastModel q v ↔ Admits move P q v := by
  constructor
  · intro answer answers closed compatible
    exact (program move P).leastModel_le (lifted move P closed compatible) q v answer
  · intro h
    exact h _ (original move P (program move P).consequence_leastModel.le) (stable move P)

theorem execution (q : Q) (v : V) :
    (∃ trace, Evaluation (program move P) (.call q) v trace) ↔ Admits move P q v :=
  ((program move P).leastModel_iff_derivable q v).symm.trans (correct move P q v)

namespace Replay

open ReturnReplay (Move Reader Complete Results)

variable [DecidableEq Q] (base : Reader P K)

abbrev Ticket (D K : Type u) := List D × K

def reader : Reader (program move P) (Ticket D K) where
  clause q ticket := (follow move q ticket.1).bind fun here => base.clause here ticket.2
  entered := by
    rintro q ⟨ds,k⟩ r b yes
    obtain ⟨here,arrived,allowed⟩ := Option.bind_eq_some_iff.mp yes
    exact ⟨here,(reached ..).mp ⟨ds,arrived⟩,base.entered allowed⟩
  test := base.test
  checked := base.checked
  sameRequest q r := decide (q = r)
  transport := by
    intro q r v same proof
    exact (of_decide_eq_true same).symm ▸ proof

theorem complete (all : Complete base) : Complete (reader move P base) where
  localScopes := all.localScopes
  names := by
    rintro q r b ⟨a,path,entry⟩
    obtain ⟨ds,route⟩ := (reached ..).mpr path
    obtain ⟨k,checked⟩ := all.names _ _ _ entry
    exact ⟨(ds,k),by simp [reader,route,checked]⟩
  tests := all.tests
  reflexive := by intro q; simp [reader]

variable [DecidableEq V]

def check (q : Q) (v : V) (instructions : List (Move Q V (Ticket D K))) :=
  match ReturnReplay.replay (reader move P base) #[] (fun _ _ => 1) instructions ⟨.call q,[]⟩ with
  | some (⟨.returned w,[]⟩,_) => decide (w = v)
  | _ => false

theorem check_iff (all : Complete base) (q : Q) (v : V) :
    (∃ steps,check move P base q v steps) ↔ Admits move P q v := by
  have empty : Results.Valid (program move P) #[] := by intro i q v h; simp at h
  refine Iff.trans ?_ (((complete move P base all).answer empty (fun _ _ => 1) q v).trans
    (execution move P q v))
  apply exists_congr
  intro steps
  constructor
  · intro yes
    unfold check at yes
    split at yes
    · rename_i w total ok
      obtain rfl := of_decide_eq_true yes
      exact ⟨_,ok⟩
    · contradiction
  · rintro ⟨n,h⟩
    simp [check,h]

end Replay

#print axioms correct
#print axioms execution
#print axioms Replay.check_iff

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.Transport
