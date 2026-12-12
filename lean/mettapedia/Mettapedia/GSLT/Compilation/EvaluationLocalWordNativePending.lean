module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeReturns

/-! # Exact budget cuts in the parsed Transform store

Within a finite source evaluation, any smaller beta budget stops at its
corresponding occurrence. The store publishes the pending redex and every
previous redex in order, even when the cut falls inside a subsidiary call.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open SestoftAgreement (recorded witness)
open Control.Sestoft (Term Derives)
open PortRules (str)
open Payload (publicObject nat)
open RootExecution (eval)
open SetExecution (rounds consequence)
open Publication (form)

/-- Starting with the public load, the pending observation records exactly the
source prefix of the given length, followed by its next unapplied redex. -/
theorem source_pending {m text} (image : Frames.CheckedReading m text) {t v w}
    (typed : Term image.functionLast t) (source : Derives image.functionLast (witness image.functionLast) m t w v)
    (fuel : Nat) (short : fuel < w.length) :
    let start := eval (str m.key) (publicObject t) (.symbol "halt") (nat fuel) (.symbol "nil")
    ∃ (before : List Witness) (next : Witness) (after_ : List Witness) (events : List Atom) (redex : Atom),
      w = before ++ next :: after_ ∧ before.length = fuel ∧ before.mapM (recorded image.functionLast) = some events ∧
      recorded image.functionLast next = some redex ∧ ∃ j,
      form "w-pending" [redex,PortRules.cells events.reverse] ∈ rounds (consequence (code := image.installed.rows)) {start} j := by
  let before := w.take fuel
  let next := w[fuel]
  let after_ := w.drop (fuel+1)
  have split : w = before ++ next :: after_ := by
    simpa only [before,next,after_,← List.drop_eq_getElem_cons short] using (List.take_append_drop fuel w).symm
  have count : before.length = fuel := by simp [before,Nat.min_eq_left short.le]
  have source' := split ▸ source
  obtain ⟨red,cut⟩ := SetExecution.budget_cut image typed before next after_ v source'
  rw [count] at cut
  obtain ⟨events,history,event,pending⟩ := Runs.budget_publication image typed cut
  exact ⟨before,next,after_,events,publicObject red,split,count,history,event,pending⟩

/-- The nonreturning by-name input G G, with G = λx. (x x) x, publishes
the exact same pending redex at every fuel. Its saved stack grows on each
contraction, and its history retains every contracted occurrence. -/
theorem growing_pending {text} (image : Frames.CheckedReading .byName text) (fuel : Nat) :
    let s := image.functionLast
    let g := SestoftAgreement.grower s
    let t := Control.Sestoft.app s g g
    let start := eval (str "ByName") (publicObject t) (.symbol "halt") (nat fuel) (.symbol "nil")
    ∃ j, form "w-pending" [publicObject t,PortRules.cells (List.replicate fuel (publicObject t))] ∈
      rounds (consequence (code := image.installed.rows)) {start} j := by
  intro s g t start
  let body := Control.Sestoft.app s (Control.Sestoft.app s (.bvar 0) (.bvar 0)) (.bvar 0)
  let extra := Control.Sestoft.app s t g
  let e := witness s none body g
  let mode := Control.Sestoft.Reading.key .byName
  let l := image.source.program.interface
  let f : Control.LocalStrategy.Frame Pattern String String := ⟨fun u => Control.Sestoft.app s u g,[.root]⟩
  let K := Control.LocalStrategy.Stack Pattern String String Witness mode mode
  let law := image.source.laws
  have allowed := image.source.availableKey
  have sub : Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar g body = extra := by
    dsimp [extra,t,g,body,SestoftAgreement.grower]
    cases s <;> simp [Control.Sestoft.app,Substitution.instantiateBVar,Substitution.instantiateBVarAt,Substitution.liftBVars_zero]
  have roots : l.roots t = [(e,extra)] := (law.scan t).trans ((SestoftAgreement.root_abs s none body g).trans (sub ▸ rfl))
  have appSelect (u : Pattern) : Control.LocalStrategy.inspect l mode (Control.Sestoft.app s u g)
      (l.word mode (Control.Sestoft.app s u g)) = .child mode ⟨u,fun x => Control.Sestoft.app s x g⟩ [.root] := by
    rw [show l.word mode (Control.Sestoft.app s u g) = _ from law.appWord allowed u g]
    exact (Control.LocalStrategy.inspect_iff ..).mpr (.child (m := none) (law.funPlace u g))
  have fnSelect : Control.LocalStrategy.inspect l mode g (l.word mode g) = .value := by
    rw [show l.word mode g = _ from law.absWord allowed none body]
    exact (Control.LocalStrategy.inspect_iff ..).mpr (.pass ((law.scan g).trans (SestoftAgreement.root_lam s none body)) rfl (.value (law.accepts allowed g)))
  have rootSelect := (Control.LocalStrategy.inspect_iff l mode t [.root] _).mpr (Control.LocalStrategy.Offers.fire roots)
  have down (k : K) (u : Pattern) :
      (.search (.eval (kind := mode) u (k.cons f))) ∈ ((Control.LocalStrategy.machine l).machine mode).step (.search (.eval (Control.Sestoft.app s u g) k)) := by
    change _ ∈ [Mettapedia.Machines.Refocusing.Configuration.dispatch k ((Control.LocalStrategy.inspect l mode _ _).decision mode _)]
    rw [appSelect]; exact List.mem_singleton_self _
  have focus (k : K) : Control.LocalStrategy.Path l (.search (.eval t k)) [] (.attempt k (t,(e,extra),[]) (e,extra)) := by
    apply Control.LocalStrategy.Path.cons (down k g)
    apply Control.LocalStrategy.Path.cons (r := .search (.ret (kind := mode) g (k.cons f)))
    · change _ ∈ [Mettapedia.Machines.Refocusing.Configuration.dispatch (k.cons f) ((Control.LocalStrategy.inspect l mode _ _).decision mode _)]
      rw [fnSelect]; exact List.mem_singleton_self _
    apply Control.LocalStrategy.Path.cons (r := .focus k (t,(e,extra),[]))
    · change _ ∈ [Mettapedia.Machines.Refocusing.Configuration.dispatch k ((Control.LocalStrategy.inspect l mode t [.root]).decision mode t)]
      rw [rootSelect]; exact List.mem_singleton_self _
    exact .cons List.mem_cons_self .nil
  have past (n : Nat) (k : K) : ∃ k' : K, Control.LocalStrategy.Path l (.search (.eval t k)) (List.replicate n e)
      (.attempt k' (t,(e,extra),[]) (e,extra)) := by
    induction n generalizing k with
    | zero => exact ⟨k,focus k⟩
    | succ n ih =>
      obtain ⟨k',tail⟩ := ih (k.cons f)
      have next : Control.LocalStrategy.Path l (.attempt k (t,(e,extra),[]) (e,extra)) (e :: List.replicate n e)
          (.attempt k' (t,(e,extra),[]) (e,extra)) :=
        .cons (r := .search (.eval extra k)) List.mem_cons_self (.cons (down k t) tail)
      exact ⟨k',by simpa [List.replicate_succ] using (focus k).append next⟩
  obtain ⟨k,steps⟩ := past fuel .nil
  have cut := (Control.LocalStrategy.Budget.pending_iff (l := l) fuel (.search (.eval (kind := mode) t .nil)) (List.replicate fuel e) t e).mpr
    ⟨List.length_replicate ..,mode,k,(e,extra),[],extra,steps⟩
  have b : Term s (.bvar 0) := .bound 0
  have good : Term s g := .abs none (.apply (.apply b b) b)
  obtain ⟨events,history,event,pending⟩ := Runs.budget_publication image (.apply good good) cut
  change recorded s e = some (publicObject t) at event
  have log_eq (n : Nat) : (List.replicate n e).mapM (recorded s) = some (List.replicate n (publicObject t)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,event,ih]
  obtain rfl := Option.some.inj (history.symm.trans (log_eq fuel))
  change ∃ j, form "w-pending" [publicObject t,PortRules.cells (List.replicate fuel (publicObject t)).reverse] ∈ rounds (consequence (code := image.installed.rows)) {start} j at pending
  simpa using pending

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
