module

public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Measures
public import Mettapedia.OSLF.MeTTaIL.FreeNameMaps
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BindingAgreement

/-! # Simultaneous name transport for the restriction host
Both binders and their occurrences are transported. The locally nameless
translation therefore changes only free object names. No equivariance of
a particular algorithm for choosing a fresh string is needed here. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionNameAction
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.Compilation.Hosting.Restriction (readback key replicationFree)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ)

def act (e : Equiv.Perm Name) : Process → Process
  | .nil => .nil
  | .par p q => .par (act e p) (act e q)
  | .input a x p => .input (e a) (e x) (act e p)
  | .output a x => .output (e a) (e x)
  | .nu x p => .nu (e x) (act e p)
  | .replicate a x p => .replicate (e a) (e x) (act e p)

theorem undo (e : Equiv.Perm Name) (p : Process) : act e.symm (act e p) = p := by
  induction p <;> simp_all [act]

def processes (e : Equiv.Perm Name) : Equiv.Perm Process := ⟨act e,act e.symm,undo e,undo e.symm⟩
def occurrences (e : Equiv.Perm Name) : Equiv.Perm (Occ Process) := (processes e).prodCongr (Equiv.refl Nat)

theorem free (e : Equiv.Perm Name) (p : Process) (a : Name) : e a ∈ (act e p).freeNames ↔ a ∈ p.freeNames := by
  induction p <;> simp_all [act,Process.freeNames]

theorem replication (e : Equiv.Perm Name) (p : Process) : replicationFree (act e p) = replicationFree p := by
  induction p <;> simp_all [act,replicationFree]

theorem closing (e : Equiv.Perm Name) (p : Pattern) (k : Nat) (x : Name) :
    mapFVars e (closeFVar k x p) = closeFVar k (e x) (mapFVars e p) := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar => simp [mapFVars,closeFVar]
  | hfvar y => by_cases same : y = x <;> simp [closeFVar,mapFVars,same]
  | happly c args ih =>
    simp only [mapFVars,closeFVar,List.map_map]; congr 1; apply List.map_congr_left; exact fun t ht => ih t ht k
  | hlambda nm body ih => simp only [mapFVars,closeFVar,ih]
  | hmultiLambda n nms body ih => simp only [mapFVars,closeFVar,ih]
  | hsubst l r il ir => simp only [mapFVars,closeFVar,il,ir]
  | hcollection kind ps rest ih =>
    simp only [mapFVars,closeFVar,List.map_map]; congr 1; apply List.map_congr_left; exact fun t ht => ih t ht k

private theorem components (e : Equiv.Perm Name) (p : Pattern) :
    piComponents (mapFVars e p) = (piComponents p).map (mapFVars e) := by
  cases p <;> try solve | simp [mapFVars,piComponents]
  case collection k xs rest => cases k <;> cases rest <;> simp [mapFVars,piComponents]

theorem translation (e : Equiv.Perm Name) (p : Process) : piToPattern (act e p) = mapFVars e (piToPattern p) := by
  induction p with
  | nil | output => simp [act,piToPattern,mapFVars]
  | par p q l r =>
    simp only [act,piToPattern,piPar_components,mapFVars,List.map_append,l,r,components]
  | input a x p ih | replicate a x p ih =>
    simp only [act,piToPattern,mapFVars,List.map_cons,List.map_nil,closing,ih]
  | nu x p ih => simp only [act,piToPattern,mapFVars,List.map_cons,List.map_nil,closing,ih]

theorem par (e : Equiv.Perm Name) (ps : List Process) : act e (parList ps) = parList (ps.map (act e)) := by
  induction ps <;> simp_all [parList,act]

theorem nu (e : Equiv.Perm Name) (ns : List Name) (p : Process) :
    act e (nuList ns p) = nuList (ns.map e) (act e p) := by
  induction ns <;> simp_all [nuList,act]

theorem read (e : Equiv.Perm Name) (ns : List Name) (os : List (Occ Process)) :
    readback (ns.map e) (os.map (occurrences e)) = act e (readback ns os) := by
  simp only [readback,nu,par,List.map_map]; rfl

theorem key_fixed (e : Equiv.Perm Name) (p : Process) (fix : ∀ a ∈ p.freeNames, e a = a) : key (act e p) = key p := by
  have pat : piToPattern (act e p) = piToPattern p := by
    rw [translation]
    exact (mapFVars_congr (g := id) (piToPattern p) (fun n h => fix n ((freeVars_piToPattern ..).mp h))).trans (mapFVars_id _)
  unfold key; rw [pat]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionNameAction
