module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSetStore
public import Mettapedia.Languages.ProcessCalculi.MORK.InvertibleHead

/-! # Executable joins on finite ground Transform stores

A read can reuse an occurrence. All reads share the same first-order
assignment. The join enumerates every valuation relevant to a rule whose
output and checks use only variables introduced by the reads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.GroundJoin
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open Frames (substitute)

def env (σ : Subst) (k : String) : Atom := (σ.lookup k).getD (.var k)

theorem sub_expr (θ : String → Atom) (xs : List Atom) :
    substitute θ (.expression xs) = .expression (xs.map (substitute θ)) := by
  rw [substitute]; simp

theorem listVars (xs : List Atom) : atomFreeVars.atomFreeVarsList xs = xs.flatMap atomFreeVars := by
  induction xs with | nil => rfl | cons x xs ih => simp [atomFreeVars.atomFreeVarsList,ih]

theorem sub_ext (a : Atom) (θ φ : String → Atom) (agreement : ∀ k ∈ atomFreeVars a, θ k = φ k) :
    substitute θ a = substitute φ a := by
  cases a with
  | var k => simpa using agreement k (List.mem_singleton_self _)
  | symbol | grounded => simp [substitute]
  | expression xs =>
    rw [sub_expr,sub_expr]
    apply congrArg Atom.expression (List.map_congr_left ?_)
    intro x h
    exact sub_ext x θ φ (fun k v => agreement k (by simpa only [atomFreeVars,listVars] using List.mem_flatMap.mpr ⟨x,h,v⟩))
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem h; simp_wf; omega

private theorem substList (σ : Subst) (xs : List Atom) : applySubst.applySubstList σ xs = xs.map (applySubst σ) := by
  induction xs with | nil => rfl | cons x xs ih => simp [applySubst.applySubstList,ih]

theorem sub_env (σ : Subst) (a : Atom) : substitute (env σ) a = applySubst σ a := by
  cases a with
  | var k => simp [env,applySubst]
  | symbol | grounded => simp [substitute,applySubst]
  | expression xs =>
    rw [sub_expr,applySubst,substList]
    apply congrArg Atom.expression (List.map_congr_left ?_)
    intro x h; exact sub_env σ x
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem h; simp_wf; omega

def solutions (rows : List Atom) (σ : Subst) : List Atom → List Subst
  | [] => [σ]
  | p :: ps => rows.flatMap fun x => (matchAtom σ p x).toList.flatMap fun after => solutions rows after ps

theorem solutions_iff {rows σ ps result} : result ∈ solutions rows σ ps ↔
    ∃ xs : List Atom, (∀ x ∈ xs, x ∈ rows) ∧ matchAtom.matchAtomList σ ps xs = some result := by
  induction ps generalizing σ with
  | nil =>
    constructor
    · intro h; obtain rfl := List.mem_singleton.mp h; exact ⟨[],by simp,rfl⟩
    · rintro ⟨xs,_,matched⟩; cases xs <;> cases matched; exact List.mem_singleton_self _
  | cons p ps ih =>
    constructor
    · intro h
      obtain ⟨x,inside,rest⟩ := List.mem_flatMap.mp h
      obtain ⟨middle,captured,more⟩ := List.mem_flatMap.mp rest
      obtain ⟨xs,within,matched⟩ := ih.mp more
      have first : matchAtom σ p x = some middle := Option.mem_toList.mp captured
      exact ⟨x :: xs,by simpa using And.intro inside within,by simp [matchAtom.matchAtomList,first,matched]⟩
    · rintro ⟨ys,within,matched⟩
      cases ys with
      | nil => contradiction
      | cons x xs =>
        cases captured : matchAtom σ p x with
        | none => simp [matchAtom.matchAtomList,captured] at matched
        | some middle =>
          have tail := ih.mpr ⟨xs,fun a h => within a (List.mem_cons_of_mem _ h),by simpa [matchAtom.matchAtomList,captured] using matched⟩
          exact List.mem_flatMap.mpr ⟨x,within _ List.mem_cons_self,List.mem_flatMap.mpr ⟨middle,Option.mem_toList.mpr captured,tail⟩⟩

private def restrict (θ : String → Atom) (names : List String) : Subst := names.map fun k => (k,θ k)

private theorem assigned (θ : String → Atom) {names k} (h : k ∈ names) : (restrict θ names).lookup k = some (θ k) := by
  induction names with
  | nil => cases h
  | cons n ns ih =>
    by_cases same : n = k
    · subst n; simp [restrict,Subst.lookup]
    · have tail : k ∈ ns := (List.mem_cons.mp h).resolve_left (Ne.symm same)
      simpa [restrict,Subst.lookup,beq_eq_false_iff_ne.mpr same] using ih tail

private theorem ground_list {xs : List Atom} (ground : ∀ a ∈ xs, isGroundAtom a = true) :
    isGroundAtom (.expression xs) = true := by
  change isGroundAtom.isGroundList xs = true
  induction xs with
  | nil => rfl
  | cons x xs ih => exact by simp only [isGroundAtom.isGroundList,ground x List.mem_cons_self,ih (fun a h => ground a (List.mem_cons_of_mem _ h)),Bool.and_self]

theorem sound {rows ps σ} (allGround : ∀ x ∈ rows, isGroundAtom x = true) (chosen : σ ∈ solutions rows [] ps) :
    ∀ p ∈ ps, substitute (env σ) p ∈ rows := by
  obtain ⟨xs,within,matched⟩ := solutions_iff.mp chosen
  have full : matchAtom [] (.expression ps) (.expression xs) = some σ := matched
  have same := matchAtom_applySubst_ground [] (.expression ps) (.expression xs) σ full
    (ground_list (fun x h => allGround x (within x h)))
  rw [←sub_env,sub_expr] at same
  obtain rfl := Atom.expression.inj same
  exact fun p h => within _ (List.mem_map_of_mem h)

/-- Matching the actual ground read tuple recovers every register on which
that tuple depends. No enumeration of alternative store joins is required. -/
theorem match_instance (ps : List Atom) (θ : String → Atom)
    (ground : ∀ a ∈ ps.map (substitute θ), isGroundAtom a = true) :
    ∃ σ, matchAtom.matchAtomList [] ps (ps.map (substitute θ)) = some σ ∧
      ∀ k ∈ atomFreeVars (.expression ps), env σ k = θ k := by
  let names := atomFreeVars (.expression ps)
  let original := restrict θ names
  have agrees (k) (hk : k ∈ names) : env original k = θ k := by simp [env,original,assigned θ hk]
  have target : applySubst original (.expression ps) = .expression (ps.map (substitute θ)) := by
    rw [←sub_env,sub_ext _ _ θ agrees,sub_expr]
  obtain ⟨σ,matched,compatible,_⟩ := matchAtom_self_ground (.expression ps) original (by rw [target]; exact ground_list ground)
  rw [target] at matched
  refine ⟨σ,matched,?_⟩
  intro k hk
  obtain ⟨v,val⟩ := (matchAtom_sound matched).lookup_covered k hk
  have fromOriginal := compatible k v val
  simpa only [env,val,Option.getD_some] using (fromOriginal.symm.trans (agrees k hk))

theorem complete {rows ps} (allGround : ∀ x ∈ rows, isGroundAtom x = true) (θ : String → Atom)
    (present : ∀ p ∈ ps, substitute θ p ∈ rows) :
    ∃ σ ∈ solutions rows [] ps, ∀ k ∈ atomFreeVars (.expression ps), env σ k = θ k := by
  have within : ∀ x ∈ ps.map (substitute θ), x ∈ rows := by
    intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact present p hp
  obtain ⟨σ,matched,agrees⟩ := match_instance ps θ (fun x h => allGround x (within x h))
  exact ⟨σ,solutions_iff.mpr ⟨_,within,matched⟩,agrees⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.GroundJoin
