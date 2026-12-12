module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextRealization

/-! # Value transitions and interchange on persistent shared spaces
The value transition stages immutable storage for a replacement and commits a
single retargeting at a live root. It does not expose helper occurrences.
Equality of visible values is a bisimulation of these position-labelled
transitions, not equality of heaps, schedules or resource bounds.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

structure World (O : Type*) where
  heap : Heap
  values : List Tree
  layout : Layout heap values
  roots : Roots O Nat
  valid : ∀ o ∈ roots.live, roots.target o < values.length

variable {O : Type*} [DecidableEq O]
def World.sees (w : World O) (o : O) := w.roots.read w.values o

def Alike (w v : World O) : Prop := w.roots.live = v.roots.live ∧ ∀ o, w.sees o = v.sees o

/-- All fresh allocations precede publication; a staged prefix cannot
change the values of any old nodes. Physical root identity is explicit. -/
def Changes (w : World O) (o : O) (p : Path) (u : Tree) (v : World O) : Prop :=
  ∃ (more : Heap) (vals : List Tree) (dst : Nat),
    Layout (w.heap++more) (w.values++vals) ∧ (w.values++vals)[dst]? = some u ∧
    replaceRoot? (w.heap++more) w.roots o p dst = some (v.heap,v.roots)

theorem realize_edit {w : World O} {o : O} {p : Path} {t u v : Tree}
    (read : w.sees o = some t) (edit : Edit t p u v) :
    ∃ out : World O, Changes w o p u out ∧ out.roots.live = w.roots.live ∧
      ∀ q, out.sees q = if q = o then some v else w.sees q := by
  by_cases mem : o ∈ w.roots.live
  · have entry : w.values[w.roots.target o]? = some t := by simpa [World.sees,Roots.read,mem] using read
    obtain ⟨more,vs,dst,layout,rep⟩ := allocate_value u w.layout
    have old : (w.values++vs)[w.roots.target o]? = some t := by
      rwa [List.getElem?_append_left (w.valid o mem)]
    obtain ⟨h,roots,vals,commit,valid,obs⟩ := edit_observation layout w.roots mem old rep edit
      (fun q hq => lt_of_lt_of_le (w.valid q hq) (by simp))
    have same := no_auxiliary_occurrences _ _ _ _ _ commit
    have kept (q : O) : w.roots.read (w.values++vs) q = w.sees q := by
      by_cases inside : q ∈ w.roots.live <;> simp [World.sees,Roots.read,inside,List.getElem?_append_left,w.valid]
    have agrees (q : O) := (obs q).trans (congrArg (fun x => if q = o then some v else x) (kept q))
    have total (q : O) (hq : q ∈ roots.live) : roots.target q < vals.length := by
      have eq := agrees q
      simp only [Roots.read,hq,ite_true] at eq
      by_cases selected : q = o
      · simp only [selected,ite_true] at eq
        exact selected ▸ (List.getElem?_eq_some_iff.mp eq).choose
      · have inside := same ▸ hq
        have prev := List.getElem?_eq_getElem (l := w.values) (w.valid q inside)
        simp only [selected,ite_false,World.sees,Roots.read,inside,ite_true,prev] at eq
        exact (List.getElem?_eq_some_iff.mp eq).choose
    exact ⟨⟨h,vals,valid,roots,total⟩,⟨more,vs,dst,layout,rep,commit⟩,same,agrees⟩
  · simp [World.sees,Roots.read,mem] at read

theorem reflect_edit {w out : World O} {o : O} {p : Path} {u : Tree} (step : Changes w o p u out) :
    ∃ t v, w.sees o = some t ∧ Edit t p u v ∧ out.roots.live = w.roots.live ∧
      ∀ q, out.sees q = if q = o then some v else w.sees q := by
  obtain ⟨more,vals,dst,layout,rep,commit⟩ := step
  by_cases mem : o ∈ w.roots.live
  · have old := List.getElem?_eq_getElem (l := w.values) (w.valid o mem)
    have entry := (List.getElem?_append_left (l₂ := vals) (w.valid o mem)).trans old
    have sim := copy_exact layout entry rep p
    cases run : copy? (w.heap++more) (w.roots.target o) p dst with
    | none => simp [replaceRoot?,mem,run] at commit
    | some pair =>
      rcases pair with ⟨h,j⟩
      simp only [replaceRoot?,mem,not_true_eq_false,ite_false,run,Option.some.injEq,Prod.mk.injEq] at commit
      obtain ⟨eqH,eqR⟩ := commit
      cases put : replace? (w.values[w.roots.target o]'(w.valid o mem)) p u with
      | none => simp [put,run] at sim
      | some v =>
        simp only [put,run] at sim
        obtain ⟨_,extra,_,_,cert,atJ⟩ := sim
        have canon := cert.unfolds
        rw [eqH,out.layout.unfolds,Option.some.injEq] at canon
        refine ⟨_,v,by simp [World.sees,Roots.read,mem],(replace_exact ..).mp put,?_,?_⟩
        · rw [← eqR]; rfl
        · intro q
          rw [World.sees,← eqR,canon]
          by_cases sel : q = o
          · subst q; simpa [Roots.retarget,Roots.read,mem,List.append_assoc] using atJ
          · by_cases inside : q ∈ w.roots.live
            · have bound := w.valid q inside
              simp [Roots.retarget,Roots.read,World.sees,inside,sel,Function.update_of_ne,
                List.append_assoc,List.getElem?_append_left bound]
            · simp [Roots.retarget,Roots.read,World.sees,inside,sel]
  · simp [replaceRoot?,mem] at commit

theorem sharing_bisimulation {w w' other : World O} (same : Alike w other)
    {o : O} {p : Path} {u : Tree} (step : Changes w o p u w') :
    ∃ other', Changes other o p u other' ∧ Alike w' other' := by
  obtain ⟨_,_,r,e,m,obs⟩ := reflect_edit step
  obtain ⟨out,s,n,next⟩ := realize_edit ((same.2 o).symm.trans r) e
  exact ⟨out,s,m.trans (same.1.trans n.symm),by intro q; rw [obs,next,same.2 q]⟩

theorem disjoint_commits {w a b : World O} {o : O} {p q : Path} {x y : Tree} (apart : Apart p q)
    (left : Changes w o p x a) (right : Changes w o q y b) :
    ∃ a' b', Changes a o q y a' ∧ Changes b o p x b' ∧ Alike a' b' := by
  obtain ⟨t,ta,rt,la,al,oa⟩ := reflect_edit left
  obtain ⟨_,tb,ru,lb,bl,ob⟩ := reflect_edit right
  obtain rfl := Option.some.inj (rt.symm.trans ru)
  obtain ⟨c,ea,eb⟩ := edit_diamond apart la lb
  obtain ⟨a',sa,ma,va⟩ := realize_edit (by simpa using oa o) ea
  obtain ⟨b',sb,mb,vb⟩ := realize_edit (by simpa using ob o) eb
  refine ⟨a',b',sa,sb,ma.trans (al.trans (bl.symm.trans mb.symm)),?_⟩
  intro i
  rw [va,vb,oa,ob]
  split <;> rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
