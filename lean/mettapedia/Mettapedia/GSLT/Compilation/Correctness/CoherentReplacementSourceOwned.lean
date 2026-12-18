module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementSourceEntries
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AnnotatedModules

/-!
# Constructor keys in applications with attached judgments

Attached declarations have their own owners, imports and substitution
checks. Their object component is built by the same primitive operations
as in ordinary assembly. The invariant holds before the final comparison
with the ordinary reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource.Attached

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Owned (Family Action Placement)
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport (checkTermLabelsCoherent)

variable {A : Type} [Action A]

def Origin (s : Family A) := Built s.objects

private theorem mapped {v : Except Error Value} {p : Value → Prop}
    (h : Returns v p) : Returns (v.mapError reprStr) p := by
  cases v with
  | error e => exact error _
  | ok x => exact done (h x rfl)

theorem publish (inst : Nat) (s : Family A) (h : Origin s) (e : Export) :
    Returns (Family.publish inst s e) Origin := by
  unfold Family.publish
  refine next (mapped (p := Built) (fun _ ok => .publish h ok)) fun _ prior => ?_
  split <;> exact done prior

theorem substitute (s : Family A) (h : Origin s) (e : Edit) :
    Returns (Family.substitute s e) Origin := by
  unfold Family.substitute
  split
  · split
    · split
      · dsimp only
        split
        · exact error _
        · exact next (mapped (p := Built) (fun _ ok => .change h ok)) fun _ prior => done prior
      · exact error _
    · exact error _
  · exact error _

theorem applyOne (inst : Nat) (s : Family A) (h : Origin s) (b : Block) :
    Returns (Family.act inst s b) Origin := by
  cases b with
  | exports xs => exact fold h (publish inst) xs
  | replacements xs => exact fold h substitute xs
  | _ => exact next (mapped (Built.one h inst _)) fun _ prior => done prior

theorem extend (s : Family A) (h : Origin s) (inst : Nat) (owner : String)
    (items : List (Placement A)) (bs : List Block) :
    Returns (s.extend inst owner items bs) Origin := by
  unfold Family.extend
  split
  · refine next (P := Origin) (loop (P := Origin) (x := s.attach inst owner items 0) h _ ?_)
      fun _ prior => done prior
    rintro ⟨b,i⟩ current prior
    exact next (applyOne inst current prior b) fun _ ok => done ok
  · exact error _

theorem before {s t u : Family A} (h : Origin s) {inst : Nat} {owner : String}
    {items : List (Placement A)} {bs : List Block} {rs : List Edit}
    (priorBlocks : s.extend inst owner items bs = .ok t)
    (priorRows : rs.foldlM Family.substitute t = .ok u) :
    Built u.objects ∧ checkTermLabelsCoherent u.objects := by
  have seen := fold (extend s h inst owner items bs _ priorBlocks) substitute rs _ priorRows
  exact ⟨seen,Built.keys seen⟩

variable [DecidableEq A]

theorem merge (s t : Family A) (left : Origin s) (right : Origin t) :
    Returns (s.join t) Origin := by
  unfold Family.join
  refine next (mapped (p := Built) (fun _ ok => .join left right ok)) fun _ h => ?_
  split
  · exact done h
  · exact error _

def Safe (c : Owned.Closure A) :=
  ∀ args, (∀ a ∈ args, Origin a) → Produces (c.run args) Origin

def Environment (fs : Owned.Functions A) := ∀ p ∈ fs, Safe p.2
def Bound (locals : Owned.Bindings A) := ∀ p ∈ locals, Origin p.2

private theorem member {X Y : Type} [BEq X] [LawfulBEq X] {xs : List (X × Y)}
    {x : X} {y : Y} (ok : xs.lookup x = some y) : (x,y) ∈ xs := by
  obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp ok
  exact eq ▸ List.mem_append_right _ List.mem_cons_self

variable {fs : Owned.Functions A} {locals : Owned.Bindings A}

mutual
theorem value {locals : Owned.Bindings A} (env : Environment fs) (bound : Bound locals)
    (inst : Nat) (e : Expr) :
    Produces (Owned.value fs inst locals e) Origin := by
  cases e with
  | ref =>
    rw [Owned.value]
    split
    · rename_i _ hit
      exact pureRun (bound _ (member hit))
    · intro _
      exact error _
  | apply f args =>
    rw [Owned.value]
    split
    · rename_i _ hit
      exact thenRun (values env bound inst args) (env _ (member hit))
    · intro _
      exact error _
  | join l r =>
    rw [Owned.value]
    exact thenRun (value env bound inst l) fun x hx =>
      thenRun (value env bound inst r) fun y hy => lift (merge x y hx hy)
  | letIn name rhs body =>
    rw [Owned.value]
    refine thenRun (value env bound inst rhs) fun x h =>
      value (locals := (name,x)::locals) env ?_ inst body
    intro p hp
    rcases List.mem_cons.mp hp with rfl | prior
    · exact h
    · exact bound _ prior
  | extend base bs =>
    cases base with
    | none =>
      rw [Owned.value]
      exact thenRun (pureRun (P := Origin) Built.start) fun s h => lift (extend s h inst "" [] bs)
    | some e =>
      rw [Owned.value]
      exact thenRun (value env bound inst e) fun s h => lift (extend s h inst "" [] bs)
termination_by sizeOf e

theorem values {locals : Owned.Bindings A} (env : Environment fs) (bound : Bound locals)
    (inst : Nat) (es : List Expr) :
    Produces (Owned.values fs inst locals es) (fun xs => ∀ x ∈ xs, Origin x) := by
  cases es with
  | nil => rw [Owned.values]; exact pureRun (fun _ h => nomatch h)
  | cons e es =>
    rw [Owned.values]
    refine thenRun (value env bound inst e) fun _ head =>
      thenRun (values env bound inst es) fun _ tail => pureRun ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | prior
    · exact head
    · exact tail _ prior
termination_by sizeOf es
end

theorem body (env : Environment fs) (bound : Bound locals) (inst : Nat) (owner : String)
    (items : List (Placement A)) (e : Expr) :
    Produces (Owned.body fs inst owner items locals e) Origin := by
  cases e with
  | extend base bs =>
    cases base with
    | none =>
      exact thenRun (pureRun (P := Origin) Built.start) fun s h =>
        lift (extend s h inst owner items bs)
    | some e => exact thenRun (value env bound inst e) fun s h => lift (extend s h inst owner items bs)
  | _ => exact thenRun (value env bound inst _) fun s h => lift (extend s h inst owner items [])

theorem abstraction (env : Environment fs) (owner : String) (t : Theory) (extra : List (Placement A)) :
    Returns (Owned.abstraction fs owner t extra) Safe := by
  unfold Owned.abstraction
  refine after fun formals => done ?_
  intro args supplied
  dsimp only
  split
  · refine afterRun fun _ => afterRun fun i => afterRun fun _ => ?_
    refine thenRun (body env ?_ i owner extra t.body) fun _ h => pureRun (Built.instanceOf h owner)
    intro p hp
    exact supplied _ (List.of_mem_zip hp).2
  · intro _
    exact error _

theorem environment (lib : Owned.Library A) (fuel : Nat) (src : Owned.Source A) :
    Returns (Owned.environment lib fuel src) Environment := by
  induction fuel generalizing src with
  | zero => exact error _
  | succ n ih =>
    rw [Owned.environment]
    dsimp only
    split
    swap
    · exact error _
    split
    swap
    · exact error _
    split
    swap
    · exact error _
    refine next (P := Environment) ?_ ?_
    · refine loop (P := Environment) (x := []) (fun _ h => nomatch h) _ ?_
      intro imported scope prior
      split
      · rename_i dep found
        refine next (ih dep) fun more hm => done ?_
        intro p hp
        rcases List.mem_append.mp hp with here | there
        · exact prior _ here
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp there
          exact hm e (List.mem_filter.mp he).1
      · exact error _
    · intro init valid
      refine next (P := Environment) (loop valid _ ?_) fun _ h => done h
      intro t scope prior
      split
      · refine next (abstraction prior _ t _) fun c hc => done ?_
        intro p hp
        rcases List.mem_append.mp hp with here | there
        · exact prior _ here
        · obtain rfl := List.mem_singleton.mp there
          exact hc
      · exact error _

theorem applied (lib : Owned.Library A) (src : Owned.Source A) :
    Returns (Owned.apply lib src) Origin := by
  unfold Owned.apply
  dsimp only
  split
  · split
    · rename_i path args _
      exact next (environment lib _ src) fun _ h =>
        result (value h (locals := []) (fun _ h => nomatch h) 0 (.apply path args)) 0
    · exact error _
  · exact error _

theorem selected {lib : Owned.Library A} {src : Owned.Source A} {v : Value} {s : Family A}
    (ok : Owned.select lib src v = .ok s) :
    Built s.objects ∧ checkTermLabelsCoherent v := by
  obtain ⟨run,rfl⟩ := (Owned.selected_iff ..).mp ok
  have h := applied lib src _ run
  exact ⟨h, Built.keys h⟩

#print axioms before
#print axioms value
#print axioms environment
#print axioms selected

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource.Attached
