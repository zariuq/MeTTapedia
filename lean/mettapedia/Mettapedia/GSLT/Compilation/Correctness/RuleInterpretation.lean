module

public import Mettapedia.GSLT.Compilation.Correctness.TypedTemplate
public import Mettapedia.GSLT.Compilation.Correctness.DirectResultBuild
public import Mettapedia.GSLT.LanguageDef.AppliedBindings

/-!
# Reading a typed binding through a compiled template

The contextual reader acts on the body. An occurrence reader acts on
the stored instance, either directly or through the compiler's closures.
Ordinary and remainder slots use the same underlying action. A request
may keep a symbolic remainder when a sequence is unavailable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedTemplate

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep OccurrenceDependencies
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open CollectionRun (Run raw resolved)
open ScopedPatterns

variable {α : Type} {l : LanguageDef.Source} {f δ : FreeTypeContext} {A Γ : List TypeExpr}
    {s : TypeExpr} {p v : Pattern} {x : String} {path : List ℕ} {d : ℕ} {k : CollType}
    {bs : Bindings} {values : ScopedRuleMatching.Assignment} {fields : Operands} {routes : Routes}

def Reader.evaluate (r : Reader) (path : List ℕ) (d : ℕ) (p : Pattern) :=
  build r.write (lowerAt r.mark path d p)

structure Presents (w : Writer α) (slot : α) (v : Pattern) : Prop where
  value : w.value slot = some v
  members : ∀ k xs, v = .collection k xs none → w.rest k slot = some (xs,none)

def Follows (r : Reader) (bs : Bindings) (routes : Routes) : Prop :=
  ∀ x path d p v, bs.lookup x = some p → ready (routes x path d) →
    (routes x path d).act p = some v → Presents r.write (r.mark x path d) v

def contextual (ambient : ℕ) (values : ScopedRuleMatching.Assignment) (fields : Operands) : Reader :=
  ⟨Option Pattern, useValues id, instanceAt ambient values fields⟩

theorem contextual_written (ambient : ℕ) (values : ScopedRuleMatching.Assignment)
    (r : RewriteRule) (b : RuleBindingSpec) (site : RulePatternSite) (path : List ℕ) (d : ℕ)
    (p : Pattern) :
    (contextual ambient values (written r b site)).evaluate path d p =
      ScopedRuleMatching.instantiateAt? r b ambient site path d values p :=
  build_resolved r b ambient (instanceAt ambient values (written r b site)) id values
    (site := site) (fun _ _ _ => rfl) path d p

theorem values_present {slot : α} {resolve : α → Option Pattern} (read : resolve slot = some v) :
    Presents (useValues resolve) slot v := by
  refine ⟨read,?_⟩
  rintro k xs rfl
  simp [useValues,read]

theorem strict {mark : Annotate α} {resolve : α → Option Pattern}
    (read : ResultDependencies.Reads bs routes mark resolve) :
    Follows ⟨α,useValues resolve,mark⟩ bs routes := by
  intro x path d p v found _ act
  apply values_present
  change resolve (mark x path d) = _
  rw [read, found, Option.bind_some, act]

theorem resolved_some {o : Option (List Pattern × Option String)} {vs : List Pattern}
    (h : o.bind resolved = some vs) : o = some (vs,none) := by
  rcases o with _ | ⟨xs,_ | y⟩ <;> simp [resolved] at h ⊢
  exact h

theorem binding {op : Passage} {cap : Capture}
    (found : bs.lookup x = some p) (admitted : ready op)
    (equiv : cap.read = op.act) (act : op.act p = some v) :
    Presents (useBindings bs) ⟨x,cap⟩ v := by
  obtain ⟨⟨key,w⟩, got, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨?_,?_⟩
  · simp only [useBindings, got, equiv, act]
  · rintro k xs rfl
    simp only [useBindings, got, equiv]
    apply resolved_some
    rw [CollectionRun.contribution_exact op admitted, act]
    simp [closedElements]

def sending (frame : Frame) (port : ℕ) (bs : Bindings) : Reader :=
  ⟨ReadSlot,supply bs,sendAt frame port⟩

theorem follows_send (frame : Frame) (port : ℕ) (bs : Bindings) :
    Follows (sending frame port bs) bs (frame.sending bs port) := by
  intro x path d p v found allowed act
  let cap := (operand frame (frame.forward port x path d)).ready bs
  have eq : cap.read = (frame.sending bs port x path d).act := by
    rw [show cap = action (frame.sending bs port x path d) from ready_exact _ _ _, action_exact]
  have ok := binding found allowed eq act
  exact ⟨ok.value,ok.members⟩

def movement (sites : Pattern) : Routes :=
  fun x _ d => .move ((captureDepth x 0 sites).getD d) d

def moving (sites : Pattern) (bs : Bindings) : Reader :=
  ⟨Port,useBindings bs,moved sites⟩

theorem follows_move (sites : Pattern) (bs : Bindings) :
    Follows (moving sites bs) bs (movement sites) := by
  intro x path d p v found allowed act
  have eq : (displacement (captureDepth x 0 sites) d).read = (movement sites x path d).act := by
    rw [movement]
    cases captureDepth x 0 sites with
    | some n => exact displacement_act n d
    | none =>
      funext t
      simp [Passage.act, moveBVars, Substitution.liftBVars_zero, displacement, Capture.read]
  exact binding found allowed eq act

variable {r : Reader}

def together (r : Reader) (ambient : ℕ) (values : ScopedRuleMatching.Assignment)
    (fields : Operands) : Bool → Reader
  | false => contextual ambient values fields
  | true => r

theorem paired {kind : Option CollType} {c : Cell l f A Γ s}
    (hit : c.At bs values fields routes x path) (shape : c.Exposes kind)
    (second : Presents r.write (r.mark x path Γ.length) c.output.val) :
    Supplies l f A (together r A.length values fields) x path Γ s kind := by
  have first : Presents (contextual A.length values fields).write
      ((contextual A.length values fields).mark x path Γ.length) c.output.val :=
    values_present (resolve := id) (slot := instanceAt A.length values fields x path Γ.length) hit.direct
  cases kind with
  | none =>
    refine ⟨c.output,?_⟩
    rintro (_|_)
    · exact first.value
    · exact second.value
  | some k =>
    obtain ⟨t,eq,vs,form⟩ := shape k rfl
    refine ⟨t,eq,vs,?_⟩
    rintro (_|_)
    · exact first.members k _ form
    · exact second.members k _ form

theorem supplied (follows : Follows r bs routes) {kind : Option CollType}
    (ok : Applies l f A bs values fields routes x path Γ s kind) :
    Supplies l f A (together r A.length values fields) x path Γ s kind := by
  obtain ⟨c,hit,shape⟩ := ok
  exact paired hit shape (follows x path Γ.length c.captured.val c.output.val hit.found hit.ready
    (by simpa only [hit.found, Option.bind_some] using hit.applied))

theorem agree (follows : Follows r bs routes)
    (typed : RestAwareTyping.HasType l δ Γ p s) (canon : p.hasCanonicalBinderMetadata)
    (ok : Covers l δ (Applies l f A bs values fields routes) path Γ p s) :
    ∃ v : OpenPattern l f (Γ ++ A) s,
      (contextual A.length values fields).evaluate path Γ.length p = some v.val ∧
        r.evaluate path Γ.length p = some v.val := by
  have full : Covers l δ (Supplies l f A (together r A.length values fields)) path Γ p s := ok.map
    (fun _ _ _ _ _ h => supplied follows h)
  obtain ⟨v,read⟩ := realize typed canon full
  exact ⟨v, read false, read true⟩

end Mettapedia.GSLT.Compilation.Correctness.TypedTemplate
