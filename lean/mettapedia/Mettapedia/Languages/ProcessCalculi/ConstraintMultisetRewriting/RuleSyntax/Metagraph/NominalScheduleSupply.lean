module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleOpenings
public import Mettapedia.Logic.LP.VariantMatchingEquivalence

/-! # A stronger optional observer: never reissue an observed private name
Fixing a name in a comparison is not the same as excluding it from the
allocator. Clients that keep a name after its final store occurrence
can reserve it explicitly. Ordinary state-local freshness is unchanged.
Only names in the actual opened rule are charged to the supply. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleSupply
open Mettapedia.Logic.LP
open NominalScheduleOpenings (Request History Earlier Fits oldFields newFields)
open OneFrame (Terms)
variable {V : Type} [DecidableEq V]

def spend (held : Finset V) : List (Finset V) → Bool
  | [] => true
  | b::bs => decide (Disjoint held b) && spend (held ∪ b) bs

theorem spend_exact (held : Finset V) (blocks : List (Finset V)) :
    spend held blocks = true ↔ (∀ b ∈ blocks, Disjoint held b) ∧ blocks.Pairwise Disjoint := by
  induction blocks generalizing held with
  | nil => simp [spend]
  | cons b bs ih =>
    simp only [spend,Bool.and_eq_true_iff,decide_eq_true_eq,ih,Finset.disjoint_union_left,List.pairwise_cons,
      List.forall_mem_cons]
    constructor
    · rintro ⟨hb,tail,pairs⟩
      exact ⟨⟨hb,fun t ht => (tail t ht).1⟩,fun t ht => (tail t ht).2,pairs⟩
    · rintro ⟨⟨hb,tail⟩,next,pairs⟩
      exact ⟨hb,⟨fun t ht => ⟨tail t ht,next t ht⟩,pairs⟩⟩

theorem reorder (held : Finset V) {l r : List (Finset V)} (perm : l.Perm r) :
    spend held l = spend held r := by
  apply Bool.eq_iff_iff.mpr
  rw [spend_exact,spend_exact,perm.pairwise_iff (fun h => h.symm)]
  simp only [perm.mem_iff]

theorem reindex (p : Equiv.Perm V) (held : Finset V) (bs : List (Finset V)) :
    spend (held.image p) (bs.map (Finset.image p)) = spend held bs := by
  induction bs generalizing held with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,spend,Finset.disjoint_image p.injective,← Finset.image_union,ih]

variable {σ : LPSignature} [DecidableEq σ.vars] {O I : Type} {P : Program (Terms (Term σ))}
variable (events : I → FiniteOpeningObservation.Event σ O P)

def sourceBlock (i : I) := Scope.termsUnknowns (FiniteOpeningObservation.image (events i) (events i).opening)
def targetBlock (r : Request σ I) := Scope.termsUnknowns (newFields events r)

theorem block_image (p : Equiv.Perm σ.vars) (rs : List (Request σ I)) (fits : Fits events p rs) :
    rs.map (targetBlock events) = (rs.map (fun r => sourceBlock events r.1)).map (Finset.image p) := by
  rw [List.map_map]; apply List.map_congr_left
  intro r member
  ext x
  simp only [targetBlock,Function.comp_apply,Finset.mem_image,sourceBlock,Scope.mem_termsUnknowns]
  rw [← fits r member]
  exact VariantMatching.occurs_renamed_iff _ _ _

/-- Left and right reserved interfaces may have different private spellings;
caller/state names are fixed, historical names only need to correspond. -/
def reserve (F : Finset σ.vars) (old : History σ) := F ∪ (old.map Prod.fst).toFinset

theorem reserve_image (p : Equiv.Perm σ.vars) (F : Finset σ.vars) (old : History σ)
    (fix_ : NameAlignment.Fixes p F) (hist : Earlier p old) :
    (reserve F old).image p = reserve F (old.map Prod.swap) := by
  have fixed : F.image p = F := by
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y,mem,rfl⟩; rwa [fix_ y mem]
    · intro mem; exact ⟨x,mem,fix_ x mem⟩
  have equal : (old.map Prod.fst).map p = old.map Prod.snd := by
    rw [List.map_map,List.map_inj_left]; exact hist
  simp only [reserve,Finset.image_union,fixed,List.map_map,Function.comp_def]
  congr 1
  change Finset.image p (List.map Prod.fst old).toFinset = (List.map Prod.snd old).toFinset
  rw [← equal]
  ext n; simp

variable [DecidableEq O] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq I]

theorem preserves_supply {s : FiniteOpeningObservation.World σ O} {caller old source swaps target ms}
    (ok : NominalScheduleOpenings.verify events s caller old source swaps target = some ms) :
    let F := ProtectedTermVariants.protectedNames s caller
    spend (reserve F old) (source.map (sourceBlock events)) =
      spend (reserve F (old.map Prod.swap)) (target.map (targetBlock events)) := by
  rw [NominalScheduleOpenings.verify_spec] at ok; split at ok
  · rename_i checks
    obtain ⟨fix_,hist,fit⟩ := NominalScheduleOpenings.observes events ok
    have path := (PrefixExchange.certificate_exact ..).mp ⟨swaps,of_decide_eq_true (Bool.and_eq_true_iff.mp checks).2⟩
    have permutes {xs ys} (r : PrefixExchange.Reach (NominalScheduleExchange.test events s) xs ys) : xs.Perm ys := by
      induction r with
      | refl => exact .refl _
      | tail _ e ih => exact ih.trans e.perm
    have perm := permutes path
    intro F
    rw [← reserve_image (NameAlignment.perm ms) F old fix_ hist,block_image events _ target fit,reindex]
    exact reorder _ (by simpa [List.map_map,Function.comp_def] using perm.map (sourceBlock events))
  · cases ok

/-- For clients whose whole-run contract forbids reissuing any observed
opening name, charge the source schedule once. The target's corresponding
check is a theorem. Never install this stricter observer as a space law. -/
def verifyReserved (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars) (old : History σ)
    (source : List I) (swaps : List Nat) (target : List (Request σ I)) :=
  if spend (reserve (ProtectedTermVariants.protectedNames s caller) old) (source.map (sourceBlock events)) then
    NominalScheduleOpenings.verify events s caller old source swaps target else none

theorem reserved_exact {s : FiniteOpeningObservation.World σ O} {caller old source swaps target ms} :
    verifyReserved events s caller old source swaps target = some ms ↔
      NominalScheduleOpenings.verify events s caller old source swaps target = some ms ∧
        spend (reserve (ProtectedTermVariants.protectedNames s caller) (old.map Prod.swap))
          (target.map (targetBlock events)) = true := by
  constructor
  · intro yes
    unfold verifyReserved at yes; split at yes
    · rename_i used
      exact ⟨yes,(preserves_supply events yes).symm.trans used⟩
    · cases yes
  · rintro ⟨checked,targetOK⟩
    have left := (preserves_supply events checked).trans targetOK
    simp [verifyReserved,left,checked]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleSupply

