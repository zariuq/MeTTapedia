module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentUnits

/-!
# Interfaces for proof readers with different key languages

The keys may be syntax, proof trees or schedules. A comparison on
single firings determines the full translation at the observation
that retains histories and forgets the keys. A separate theorem
characterizes the unique regrouping of prescribed keys.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory

structure Program (K L : Language) where
  keys : Type
  term : State K.stage → State L.stage
  apply : Reader term keys

namespace Program

variable {K L M : Language} (a : Program K L) (b : Program L M)

def view : K ⟶ L := lift (Reader.permits a.apply)

def run := Reader.play a.apply

theorem correct (p : History K.stage) (q : History L.stage) :
    a.view.carries p q ↔ ∃ keys, a.run p keys = some q :=
  (Reader.exact a.apply p q).symm

def identity (K : Language) : Program K K := ⟨Unit,id,Reader.unit K.stage⟩

def comp : Program K M := ⟨a.keys × List b.keys,b.term ∘ a.term,Reader.chain a.apply b.apply⟩

theorem view_identity (K : Language) : (identity K).view = 𝟙 K := by
  change lift (Reader.permits (Reader.unit K.stage)) = _
  rw [Reader.unit_policy]
  exact Independent.identity _

theorem view_comp : (a.comp b).view = a.view ≫ b.view :=
  Reader.lifted a.apply b.apply

theorem factors : Factors a.view := Independent.factors _

/-- This comparison allows different key types, orders and numbers of
ways of reaching a given image. The visible branch records the whole
receiving history. -/
def Agree (c : Program K L) :=
  a.term = c.term ∧ ∀ (e : Firing K.stage) (q : History L.stage),
    (∃ ks, a.run (Exchange.unit e) ks = some q) ↔
      ∃ ls, c.run (Exchange.unit e) ls = some q

theorem agree_iff (c : Program K L) : a.Agree c ↔ a.view = c.view := by
  unfold Agree
  simp only [← correct]
  constructor
  · rintro ⟨terms,seen⟩
    refine Arrow.ext terms ?_
    funext p q
    exact propext (Factors.determine _ _ a.factors c.factors seen p q)
  · intro eq
    exact ⟨congrArg Arrow.term eq,fun e q => by rw [eq]⟩

theorem all_choices : Online.Sustainable a.view := a.factors.sustainable

theorem service :
    Online.Service a.view ↔ ∀ e : Firing K.stage, ∃ k, (a.apply e k).isSome := by
  refine (service_iff (Reader.permits a.apply)).trans ?_
  simp only [Reader.permits,Option.isSome_iff_exists]
  exact forall_congr' (fun _ => exists_comm)

/-- If both routes agree on single events, composing them before or
after other independent readers preserves agreement. -/
theorem whisker {c : Program K L} {d : Program L M} (x : a.Agree c) (y : b.Agree d) :
    (a.comp b).Agree (c.comp d) := by
  rw [agree_iff,view_comp,view_comp,(a.agree_iff _).mp x,(b.agree_iff _).mp y]

theorem regroup (p : History K.stage) (ks : List a.keys) (ls : List b.keys) (q : History M.stage) :
    (∃ h, a.run p ks = some h ∧ b.run h ls = some q) ↔
      ∃! us : List (a.keys × List b.keys), us.map Prod.fst = ks ∧
        us.flatMap Prod.snd = ls ∧ (a.comp b).run p us = some q :=
  Reader.serial_iff a.apply b.apply p ks ls q

end Program

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
