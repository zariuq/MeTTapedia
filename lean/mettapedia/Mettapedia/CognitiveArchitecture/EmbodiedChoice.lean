module

public import Mettapedia.Ethics.ContingentChoicePolicy

/-! # Transporting a contingent agent policy from a model to its environment

The agent observes reply labels; its actual state and its model state may
belong to different types. Sound commitments require the model to cover
the actual interventions and replies. A locally unmodeled reply falsifies
that coverage claim. It does not by itself identify a replacement model.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.EmbodiedChoice
open Mettapedia.Ethics.ContingentChoice
variable {X Y Z A Q B : Type*}

structure Covers (world : Problem X A Q B) (model : Problem Y A Q B) (R : X → Y → Prop) : Prop where
  commit : ∀ {x y}, R x y → ∀ a ∈ model.actions, model.acceptable y a = true →
    a ∈ world.actions ∧ world.acceptable x a = true
  inquire : ∀ {x y}, R x y → ∀ q ∈ model.inquiries, model.usable y q = true →
    q ∈ world.inquiries ∧ world.usable x q = true
  reply : ∀ {x y}, R x y → ∀ q ∈ model.inquiries, model.usable y q = true →
    ∀ o ∈ world.respond x q, ∃ v, (o.1,v) ∈ model.respond y q ∧ R o.2 v

variable {world : Problem X A Q B} {model : Problem Y A Q B} {abstract : Problem Z A Q B}
  {R : X → Y → Prop} {T : Y → Z → Prop}

theorem Covers.identity (p : Problem X A Q B) : Covers p p Eq where
  commit := by rintro x _ rfl a mem ok; exact ⟨mem,ok⟩
  inquire := by rintro x _ rfl q mem ok; exact ⟨mem,ok⟩
  reply := by rintro x _ rfl q _ _ ⟨b,v⟩ taken; exact ⟨v,taken,rfl⟩

theorem Covers.comp (first : Covers world model R) (second : Covers model abstract T) :
    Covers world abstract (fun x z => ∃ y, R x y ∧ T y z) where
  commit := by
    rintro x z ⟨y,h,k⟩ a mem ok
    obtain ⟨m,v⟩ := second.commit k a mem ok
    exact first.commit h a m v
  inquire := by
    rintro x z ⟨y,h,k⟩ q mem ok
    obtain ⟨m,v⟩ := second.inquire k q mem ok
    exact first.inquire h q m v
  reply := by
    rintro x z ⟨y,h,k⟩ q mem ok o real
    obtain ⟨m,v⟩ := second.inquire k q mem ok
    obtain ⟨y',modeled,again⟩ := first.reply h q m v o real
    obtain ⟨z',later,related⟩ := second.reply k q mem ok (o.1,y') modeled
    exact ⟨z',later,y',again,related⟩

theorem Covers.transfer (bridge : Covers world model R) {n : ℕ} (plan : Plan A Q B n)
    {x : X} {y : Y} (related : R x y) (works : model.works plan y) : world.works plan x := by
  induction plan generalizing x y with
  | suspend => exact works.elim
  | commit a => exact bridge.commit related a works.1 works.2
  | ask q k ih =>
    obtain ⟨listed,usable⟩ := bridge.inquire related q works.1 works.2.1
    refine ⟨listed,usable,?_⟩
    intro o taken
    obtain ⟨v,reply,next⟩ := bridge.reply related q works.1 works.2.1 o taken
    exact ih o.1 next (works.2.2 _ reply)

theorem Covers.realize [DecidableEq B] (bridge : Covers world model R)
    (pick : Pick (Move A Q)) {n : ℕ} {cell : List Y} (solves : model.solvable n cell = true)
    {x : X} (covered : ∃ y ∈ cell, R x y) : world.works (model.realize pick n cell) x := by
  obtain ⟨y,mem,related⟩ := covered
  exact bridge.transfer _ related (model.realize_works pick n cell solves y mem)

theorem unexpected_reply_refutes_cover [DecidableEq B] {q : Q} {cell : List Y} {x : X}
    (covered : ∃ y ∈ cell, R x y) (listed : q ∈ model.inquiries)
    (usable : ∀ y ∈ cell, model.usable y q = true) {o : B × X} (real : o ∈ world.respond x q)
    (surprise : model.posterior cell q o.1 = []) : ¬ Covers world model R := by
  intro bridge
  obtain ⟨y,mem,related⟩ := covered
  obtain ⟨v,predicted,_⟩ := bridge.reply related q listed (usable y mem) o real
  have inside := model.mem_posterior.mpr ⟨y,mem,predicted⟩
  rw [surprise] at inside
  exact List.not_mem_nil inside

end Mettapedia.CognitiveArchitecture.EmbodiedChoice
