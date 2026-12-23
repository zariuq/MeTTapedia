module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericReplay
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceSteps

/-!
# Primitive requests of an inference receipt

A site is located by its path of premise indices, its declaration
occurrence and the ordinal of its primitive condition. Sites at two
uses of one rule retain their own assignments. Reading a receipt after
successful replay recovers every condition at its original scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Numeric (Table Test schema table)
open Family (assign)

abbrev Site := List Nat × Nat × Values
abbrev Request := List Nat × Nat × Nat × Test

mutual
def sites (path : List Nat) : Receipt → List Site
  | .hyp _ => []
  | .rule i vs ds => (path,i,vs) :: below path 0 ds

def below (path : List Nat) (n : Nat) : List Receipt → List Site
  | [] => []
  | d :: ds => sites (path ++ [n]) d ++ below path (n+1) ds
end

def instantiate (vs : Values) (c : Test) : Option Test := do
  let x ← Numeric.read (c.2.1,vs) c.2.2.1.2
  let y ← Numeric.read (c.2.1,vs) c.2.2.2.2
  return (c.1,c.2.1,(c.2.2.1.1,x),(c.2.2.2.1,y))

def accepted (g : Gate) (c : Test) :=
  g.check c.1 c.2.2.1.1 c.2.2.2.1 c.2.2.1.2 c.2.2.2.2 c.2.1

def atSite (rs : Table) (s : Site) : Option (List Request) := do
  let r ← rs[s.2.1]?
  let tests ← r.2.2.2.mapM (instantiate s.2.2)
  return tests.zipIdx.map fun entry => (s.1,s.2.1,entry.2,entry.1)

def requests (rs : Table) (p : Receipt) : Option (List Request) :=
  ((sites [] p).mapM (atSite rs)).map List.flatten

theorem read_iff (vs : Values) (g : Gate) (c : Test) :
    Numeric.permit g vs c ↔ ∃ t, instantiate vs c = some t ∧ accepted g t := by
  unfold Numeric.permit instantiate
  cases Numeric.read (c.2.1,vs) c.2.2.1.2 <;> cases Numeric.read (c.2.1,vs) c.2.2.2.2 <;>
    simp [accepted]

private theorem read_list {α β : Type} {fn : α → Option β} {P : β → Prop}
    (xs : List α) (each : ∀ x ∈ xs, ∃ y, fn x = some y ∧ P y) :
    ∃ ys, xs.mapM fn = some ys ∧ ∀ y ∈ ys, P y := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,h,ok⟩ := each _ List.mem_cons_self
    obtain ⟨ys,e,all⟩ := ih (fun x hx => each _ (List.mem_cons_of_mem _ hx))
    exact ⟨y :: ys,by rw [List.mapM_cons,h,e]; rfl,List.forall_mem_cons.mpr ⟨ok,all⟩⟩

theorem atSite_iff (rs : Table) (s : Site) (out : List Request) :
    atSite rs s = some out ↔ ∃ r tests, rs[s.2.1]? = some r ∧
      r.2.2.2.mapM (instantiate s.2.2) = some tests ∧
      out = tests.zipIdx.map fun entry => (s.1,s.2.1,entry.2,entry.1) := by
  simp only [atSite,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  exact exists_congr fun _ =>
    (exists_and_left.symm.trans (exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => eq_comm))

theorem occurrence {rs : Table} {s : Site} {out : List Request} {r : Numeric.Schema}
    (read : atSite rs s = some out) (found : rs[s.2.1]? = some r) :
    out.length = r.2.2.2.length ∧
    ∀ (i : Nat) c, r.2.2.2[i]? = some c →
      ∃ t, instantiate s.2.2 c = some t ∧ out[i]? = some (s.1,s.2.1,i,t) := by
  obtain ⟨r',tests,hit,done,rfl⟩ := (atSite_iff ..).mp read
  obtain rfl := Option.some.inj (hit.symm.trans found)
  generalize r'.2.2.2 = xs at done ⊢
  suffices ∀ {xs : List Test} {ts : List Test}, xs.mapM (instantiate s.2.2) = some ts →
      xs.length = ts.length ∧ ∀ (i : Nat) c, xs[i]? = some c →
        ∃ t, instantiate s.2.2 c = some t ∧ ts[i]? = some t by
    obtain ⟨len,atIndex⟩ := this done
    refine ⟨by simp [len],fun i c hc => ?_⟩
    obtain ⟨t,ok,seen⟩ := atIndex i c hc
    exact ⟨t,ok,by rw [List.getElem?_map,List.getElem?_zipIdx,seen,Nat.zero_add]; rfl⟩
  intro xs
  induction xs with
  | nil =>
    intro ts h
    change some [] = some ts at h
    obtain rfl := Option.some.inj h
    simp
  | cons x xs ih =>
    intro ts h
    rw [List.mapM_cons] at h
    obtain ⟨y,hit,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,seen,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq
    obtain ⟨len,here⟩ := ih seen
    refine ⟨by simp [len],fun i c h => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj h
      exact ⟨y,hit,rfl⟩
    | succ i => exact here i c h

variable (f : Family)

def Supported (s : Site) := ∃ xs, atSite (table f) s = some xs ∧
    ∀ x ∈ xs, accepted f.gate x.2.2.2

theorem active (path : List Nat) {q : f.Question} {i : Fin f.rules.length} {vs : Values}
    {d : Instance f.object f.headers (f.rules.get i) q.concl}
    (h : f.activate q i vs = some d) : Supported f (path,i.val,vs) := by
  obtain ⟨_,_,eq,ok⟩ := (f.activate_iff _ d).mp h
  rw [eq] at ok
  have all : ∀ c ∈ (schema f.headers (f.rules.get i)).2.2.2, ∃ t,
      instantiate vs c = some t ∧ accepted f.gate t := by
    simp only [schema,List.forall_mem_map,← read_iff,Numeric.condition]
    exact ok
  obtain ⟨tests,read,valid⟩ := read_list _ all
  refine ⟨_,(atSite_iff ..).mpr ⟨schema f.headers (f.rules.get i),tests,?_,read,rfl⟩,?_⟩
  · simp [table,i.isLt]
  · intro x hx
    obtain ⟨⟨t,j⟩,mem,rfl⟩ := List.mem_map.mp hx
    exact valid t (List.fst_mem_of_mem_zipIdx mem)

mutual
theorem support (path : List Nat) (p : Receipt) {q : f.Question}
    (h : (f.replay q p).isSome) : ∀ s ∈ sites path p, Supported f s := by
  cases p with
  | hyp => simp [sites]
  | rule i vs ds =>
    rw [Family.replay] at h
    split at h
    · obtain ⟨_,done⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨d,yes,rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp rest
      rw [sites,List.forall_mem_cons]
      exact ⟨active f path yes,supportBelow path 0 ds (Option.isSome_of_eq_some hit)⟩
    · contradiction
termination_by structural p

theorem supportBelow (path : List Nat) (i : Nat) (ds : List Receipt) {qs : List f.Question}
    (h : (f.forest qs ds).isSome) : ∀ s ∈ below path i ds, Supported f s := by
  cases ds with
  | nil => simp [below]
  | cons d ds =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [Family.forest] at h
      obtain ⟨_,done⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨_,yes,rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp rest
      rw [below,List.forall_mem_append]
      exact ⟨support _ d (Option.isSome_of_eq_some yes),
        supportBelow path (i+1) ds (Option.isSome_of_eq_some hit)⟩
termination_by structural ds
end

theorem all_sites {q : f.Question} {p : Receipt} (h : (f.replay q p).isSome) :
    ∃ xs, requests (table f) p = some xs ∧ ∀ x ∈ xs, accepted f.gate x.2.2.2 := by
  obtain ⟨xs,read,ok⟩ := read_list (P := fun ys => ∀ x ∈ ys, accepted f.gate x.2.2.2)
    (fn := atSite (table f)) _ (support f [] p h)
  refine ⟨xs.flatten,by rw [requests,read]; rfl,?_⟩
  intro x mem
  obtain ⟨ys,hit,inside⟩ := List.mem_flatten.mp mem
  exact ok ys hit x inside

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
