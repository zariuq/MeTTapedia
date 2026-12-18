module

public import Mettapedia.GSLT.Memo.OccurrenceInformation

/-!
# Exact supplementary memory with a retained observation

Both writer and reader know the report. The writer also sees the
actual history once, and the reader must reconstruct the requested
observation on every history, without rereading the store. A uniform
alphabet can be reused across reports, not within a report that hides
different results. This is a fixed-width, zero-error question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.ConditionalInformation

variable {H A B : Type*} (report : H → A) (target : H → B)

def supplements (C : Type*) :=
  ∃ (extra : H → C) (decode : A → C → Option B),
    ∀ h, decode (report h) (extra h) = some (target h)

abbrev Compatible (a : A) := {h : H // report h = a}

variable [Fintype H] [DecidableEq A]

theorem alphabet (C : Type*) [Fintype C] [DecidableEq B] :
    supplements report target C ↔
      ∀ a, (Finset.univ.image (fun h : Compatible report a => target h.val)).card ≤
        Fintype.card C := by
  constructor
  · rintro ⟨extra,d,eq⟩ a
    apply (OccurrenceInformation.exact_alphabet _).mp
    refine ⟨fun h => extra h.val,fun x y same => ?_⟩
    apply Option.some.inj
    rw [← eq,← eq,x.property,y.property]
    exact congrArg (d a) same
  intro enough
  classical
  choose encode sound using fun a => (OccurrenceInformation.exact_alphabet _).mpr (enough a)
  let d (a : A) (c : C) : Option B :=
    if h : ∃ x, encode a x = c then some (target h.choose.val) else none
  refine ⟨fun h => encode (report h) ⟨h,rfl⟩,d,fun h => ?_⟩
  let x : Compatible report (report h) := ⟨h,rfl⟩
  have found : ∃ y, encode (report h) y = encode (report h) x := ⟨x,rfl⟩
  change d (report h) (encode (report h) x) = _
  rw [show d (report h) (encode (report h) x) = some (target found.choose.val) from
    dite_eq_left found]
  exact congrArg some (sound _ _ x found.choose_spec)

theorem reconstruct (C : Type*) [Fintype C] :
    supplements report id C ↔
      ∀ a, Fintype.card (Compatible report a) ≤ Fintype.card C := by
  classical
  rw [alphabet]
  apply forall_congr'
  intro a
  simp only [id_eq]
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]

theorem bits (b : ℕ) :
    supplements report id (Fin b → Bool) ↔
      ∀ a, Fintype.card (Compatible report a) ≤ 2 ^ b := by
  simpa using reconstruct report (Fin b → Bool)

namespace Controls

theorem one_more : supplements (@Prod.fst Bool Bool) id Bool :=
  ⟨Prod.snd,fun a b => some (a,b),fun _ => rfl⟩

theorem cannot_forget : ¬ supplements (@Prod.fst Bool Bool) id Unit := by
  rintro ⟨_,d,ok⟩
  have a : d false () = some (false,false) := ok (false,false)
  have b : d false () = some (false,true) := ok (false,true)
  rw [a] at b
  cases b

end Controls

end Mettapedia.GSLT.Memo.ConditionalInformation
