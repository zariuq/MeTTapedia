module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionNameAction
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment

/-! # The restriction observer under a simultaneous renaming
Move process payloads and equation terms as well as the ledger. A physical
occurrence in this host is a process paired with a copy number: the number
stays fixed while the process moves. Residue includes names mentioned by
reflexive historical equations, not just free names of surviving atoms. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerAction
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Restriction
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ naming Enumerates)
open RestrictionNameAction (act occurrences free)
abbrev World := Mettapedia.GSLT.Compilation.Hosting.Restriction.State

def moved (e : Equiv.Perm Name) (s : World) : World :=
  (⟨s.1.equations.map (fun p => (act e p.1,act e p.2)),s.1.present.map (occurrences e).toEmbedding⟩,e '' s.2)

theorem present (e : Equiv.Perm Name) (s : World) (o : Occ Process) :
    occurrences e o ∈ (moved e s).1.present ↔ o ∈ s.1.present := by simp [moved]

theorem issued (e : Equiv.Perm Name) (s : World) (n : Name) :
    e n ∈ (moved e s).2 ↔ n ∈ s.2 := by simp [moved]

theorem public_fixed (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F) (n : Name) :
    e n ∈ F ↔ n ∈ F := by
  constructor
  · intro hm; have eq := e.injective (fix (e n) hm); exact eq ▸ hm
  · intro hm; rw [fix n hm]; exact hm

theorem hidden_exact (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F) (n : Name) (p : Process) :
    e n ∈ hidden F (act e p) ↔ n ∈ hidden F p := and_congr (free e p n) (not_congr (public_fixed e F fix n))

theorem mentioned (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F) (s : World) (n : Name) :
    e n ∈ (naming (hidden F)).state (moved e s).1 ↔ n ∈ (naming (hidden F)).state s.1 := by
  change ((∃ pair ∈ (moved e s).1.equations, e n ∈ hidden F pair.1 ∨ e n ∈ hidden F pair.2) ∨
      ∃ o ∈ (moved e s).1.present, e n ∈ hidden F o.1) ↔
    ((∃ pair ∈ s.1.equations, n ∈ hidden F pair.1 ∨ n ∈ hidden F pair.2) ∨ ∃ o ∈ s.1.present, n ∈ hidden F o.1)
  simp only [moved,List.mem_map,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro (⟨_,⟨p,h,rfl⟩,l|r⟩|⟨_,⟨o,h,rfl⟩,use_⟩)
    · exact Or.inl ⟨p,h,Or.inl ((hidden_exact e F fix n _).mp l)⟩
    · exact Or.inl ⟨p,h,Or.inr ((hidden_exact e F fix n _).mp r)⟩
    · exact Or.inr ⟨o,h,(hidden_exact e F fix n _).mp use_⟩
  · rintro (⟨p,h,l|r⟩|⟨o,h,use_⟩)
    · exact Or.inl ⟨_,⟨p,h,rfl⟩,Or.inl ((hidden_exact e F fix n _).mpr l)⟩
    · exact Or.inl ⟨_,⟨p,h,rfl⟩,Or.inr ((hidden_exact e F fix n _).mpr r)⟩
    · exact Or.inr ⟨_,⟨o,h,rfl⟩,(hidden_exact e F fix n _).mpr use_⟩

theorem sound (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F) {s : World} (old : Sound F s) :
    Sound F (moved e s) := by
  constructor
  · rintro _ h; obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h; exact congrArg (act e) (old.trivialEquations p mem)
  · intro moved_ h; obtain ⟨o,mem,rfl⟩ := Finset.mem_map.mp h
    exact (RestrictionNameAction.replication e o.1).trans (old.unreplicated o mem)
  · intro n h
    obtain ⟨a,rfl⟩ := e.surjective n
    exact (issued e s a).mpr (old.issued ((mentioned e F fix s a).mp h))
  · intro n h
    obtain ⟨a,rfl⟩ := e.surjective n
    exact fun pub_ => old.issuedHidden a ((issued e s a).mp h) ((public_fixed e F fix a).mp pub_)

theorem enumerates (e : Equiv.Perm Name) {s : World} {ns : List Name} {os : List (Occ Process)}
    (ls : Enumerates s ns os) :
    Enumerates (moved e s) (ns.map e) (os.map (occurrences e)) := by
  refine ⟨ls.names_nodup.map e.injective,?_,ls.occurrences_nodup.map (occurrences e).injective,?_⟩
  · intro n; obtain ⟨a,rfl⟩ := e.surjective n; simp [issued,ls.mem_names]
  · intro o; obtain ⟨a,rfl⟩ := (occurrences e).surjective o; simp [present,ls.mem_occurrences]

theorem related (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F) {s : World} {a : Pattern}
    (old : Related F a s) : Related F a (moved e s) := by
  obtain ⟨ns,os,listed,observed⟩ := old.shows
  have public_ : ∀ n ∈ (readback ns os).freeNames, n ∈ F := by
    intro n h; change n ∈ (nuList ns (parList (os.map Prod.fst))).freeNames at h
    rw [freeNames_nuList] at h
    obtain ⟨used,out⟩ := Finset.mem_sdiff.mp h
    obtain ⟨_,mem,part⟩ := mem_freeNames_parList.mp used
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp mem
    exact (public_or_issued old.sound.issued ((listed.mem_occurrences o).mp ho) part).resolve_right
      (fun hi => out (List.mem_toFinset.mpr ((listed.mem_names n).mpr hi)))
  exact ⟨sound e F fix old.sound,_,_,enumerates e listed,
    (congrArg key (RestrictionNameAction.read e ns os)).trans
      ((RestrictionNameAction.key_fixed e _ (fun n h => fix n (public_ n h))).trans observed)⟩

theorem residue (e : Equiv.Perm Name) (F : Finset Name) (fix : NameAlignment.Fixes e F) {s : World} {a : Pattern}
    (old : Related F a s) :
    HoldsResidue (Related F) LedgerPart a (moved e s) ↔ HoldsResidue (Related F) LedgerPart a s := by
  rw [ledger_residue_iff (related e F fix old),ledger_residue_iff old]
  constructor
  · rintro ⟨n,allocated,unused⟩; obtain ⟨k,rfl⟩ := e.surjective n
    exact ⟨k,(issued e s k).mp allocated,fun h => unused ((mentioned e F fix s k).mpr h)⟩
  · rintro ⟨n,allocated,unused⟩
    exact ⟨e n,(issued e s n).mpr allocated,fun h => unused ((mentioned e F fix s n).mp h)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerAction
