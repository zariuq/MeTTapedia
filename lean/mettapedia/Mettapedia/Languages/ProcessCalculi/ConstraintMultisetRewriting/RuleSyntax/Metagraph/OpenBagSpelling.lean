module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagAlignment

/-! # Complete spellings for a relative open-bag state key
A full anchor list numbers every private name, while leaving protected
names rigid. The public spelling contains its private-name count and a
bag of terms. Sharing one spelling implies an actual global bijection,
even when the variable carrier is empty. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagSpelling
open Mettapedia.Logic.LP UnificationRenaming NameAlignment OpenBagVariants OpenBagProfiles
variable {σ : LPSignature} [DecidableEq σ.vars]

abbrev Key (σ : LPSignature) := Nat × Multiset (Term (σ.withVars (σ.vars ⊕ Nat)))

def spell (F : Finset σ.vars) (xs : List (Term σ)) (as_ : List σ.vars) : Key σ :=
  (as_.length,(view F as_ xs : Multiset _))

theorem spell_transport {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) (as_ : List σ.vars) : spell F xs as_ = spell F ys (as_.map e) :=
  Prod.ext (by simp [spell]) (Quot.sound (view_transport h rfl))

/-- Total only to avoid inventing an inhabitant of the source variable
type. The default is unreachable in a complete spelling. -/
def decode (d : Term σ) (bs : List σ.vars) : Term (σ.withVars (σ.vars ⊕ Nat)) → Term σ
  | .var (.inl v) => .var v
  | .var (.inr i) => (bs[i]?.map Term.var).getD d
  | .const c => .const c
  | .app f args => .app f (fun j => decode d bs (args j))

private theorem first_at {V : Type} [DecidableEq V] (as_ : List V) (x : V) (h : x ∈ as_) :
    as_[as_.idxOf x]? = some x := by
  induction as_ with
  | nil => simp at h
  | cons y ys ih =>
    by_cases same : y=x
    · subst y; simp
    · simpa [same] using ih ((List.mem_cons.mp h).resolve_left (Ne.symm same))

theorem decode_term (F : Finset σ.vars) (d t : Term σ) (bs : List σ.vars)
    (all : ∀ v ∈ t.freeVars, v ∈ F ∨ v ∈ bs) :
    decode d bs (t.renameVars (tag F bs)) = t := by
  induction t with
  | var v =>
    have h := all v (by simp [Term.freeVars])
    by_cases fixed : v ∈ F
    · simp [tag,fixed,decode]
    · simp [tag,fixed,decode,first_at _ _ (h.resolve_left fixed)]
  | const => rfl
  | app f args ih =>
    change Term.app f _ = Term.app f _
    congr 1; funext j
    exact ih j (fun v hv => all v (by simp [Term.freeVars]; exact ⟨j,hv⟩))

theorem decode_all (F : Finset σ.vars) (d : Term σ) (xs : List (Term σ)) (bs : List σ.vars)
    (all : ∀ v ∈ names F xs, v ∈ bs) :
    (view F bs xs).map (decode d bs) = xs := by
  rw [view,List.map_map]
  conv_rhs => rw [← List.map_id (l := xs)]
  apply List.map_congr_left
  intro t m
  apply decode_term
  intro v hv; by_cases rig : v ∈ F
  · exact Or.inl rig
  · exact Or.inr (all v ((mem_names ..).mpr ⟨⟨t,m,hv⟩,rig⟩))

theorem common {F : Finset σ.vars} {xs ys : List (Term σ)} {as_ bs : List σ.vars}
    (left : as_.Perm (names F xs)) (right : bs.Perm (names F ys))
    (key : spell F xs as_ = spell F ys bs) : Same F xs ys := by
  have length_ : as_.length = bs.length := congrArg Prod.fst key
  have coloured : (view F as_ xs).Perm (view F bs ys) := Quotient.exact (congrArg Prod.snd key)
  have nonpublic {v : σ.vars} {ts : List (Term σ)} (h : v ∈ names F ts) := (mem_names ..).mp h |>.2
  obtain ⟨ms,good⟩ := Option.isSome_iff_exists.mp (fresh F as_ bs
    (left.symm.nodup_iff.mp (names_nodup F xs)) (right.symm.nodup_iff.mp (names_nodup F ys)) length_
    (fun _ m => nonpublic (left.mem_iff.mp m)) (fun _ m => nonpublic (right.mem_iff.mp m)))
  obtain ⟨same,fixed⟩ := NameAlignment.sound _ _ _ good
  let e := perm ms
  let renamed := xs.map (rename e)
  have move : Transports F xs renamed e := ⟨fixed,.refl _⟩
  have seen := (view_transport move same).symm.trans coloured
  refine ⟨e,fixed,?_⟩
  change renamed.Perm ys
  cases ys with
  | nil => simpa [view] using seen
  | cons d tail =>
    have allLeft (v : σ.vars) (h : v ∈ names F renamed) : v ∈ bs := by
      have m := (names_transport move).mem_iff.mpr h
      rw [← same]
      exact (left.map e).mem_iff.mpr m
    have read := seen.map (decode d bs)
    rwa [decode_all F d renamed bs allLeft,decode_all F d _ bs (fun _ m => right.mem_iff.mpr m)] at read

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagSpelling
