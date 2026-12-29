module

public import Mettapedia.Machines.BinderDemand

/-!
# Reading only the arguments of a dependent telescope

The outer store numbers the slots by order of introduction. In each
domain the most recent slot is de Bruijn index zero. Project each
domain at its own width, then project the result at the final width.
An occurrence below another binder refers to the same external slot.

The union of the reads is exact for the list of syntactic images.
Changing a supplied term at one of these positions changes at least
one image. There is no corresponding claim about a normalized image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.ExactSupport

variable {I K V A : Type}

/-- Different formal slots can be aliases. Pulling back an assignment
along a map of slots needs no injectivity assumption. -/
theorem reindex {f : (I → V) → A} {ks : List I} (exactOn : ExactSupport f ks)
    (address : I → K) :
    ExactSupport (fun σ => f (σ ∘ address)) (ks.map address) := by
  intro σ τ
  rw [exactOn]
  simp

theorem prepend {f : (K → V) → A} {fs : (K → V) → List A} {ks more : List K}
    (head : ExactSupport f ks) (rest : ExactSupport fs more) :
    ExactSupport (fun σ => f σ :: fs σ) (ks ++ more) := by
  intro σ τ
  rw [List.cons.injEq,head,rest,List.forall_mem_append]

end Mettapedia.Machines.ReadOnlyQuery.ExactSupport

namespace Mettapedia.Machines.Delayed.BindingTrees.Telescope

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.ReadOnlyQuery (Program ExactSupport)

variable {H : Type}

def site (width i : Nat) := width - 1 - i

def uses (width : Nat) (t : Term H) :=
  (Plans.keys width (Plans.prepare 0 t)).map (site width)

def openAt (width : Nat) (t : Term H) (store : Nat → Term H) :=
  Plans.image width (Plans.prepare 0 t) (store ∘ site width)

theorem row (d : Nat) (t : Term H) : ExactSupport (openAt d t) (uses d t) :=
  (Plans.precise d (Plans.prepare 0 t)).reindex (site d)

theorem used (d j : Nat) (t : Term H) :
    j ∈ uses d t ↔ j < d ∧ freeAt t (site d j) = true := by
  rw [uses,List.mem_map]
  simp only [Plans.reads_slot,Nat.add_zero,site]
  constructor
  · rintro ⟨i,⟨lt,hit⟩,same⟩
    exact ⟨by omega,by rwa [show d-1-j = i by omega]⟩
  · rintro ⟨lt,hit⟩
    exact ⟨d-1-j,⟨by omega,hit⟩,by omega⟩

def reads (d : Nat) (domains : List (Term H)) (out : Term H) : List Nat :=
  match domains with
  | [] => uses d out
  | t :: ts => uses d t ++ reads (d+1) ts out

def images (d : Nat) (domains : List (Term H)) (out : Term H) (store : Nat → Term H) :
    List (Term H) :=
  match domains with
  | [] => [openAt d out store]
  | t :: ts => openAt d t store :: images (d+1) ts out store

theorem precise (d : Nat) (domains : List (Term H)) (out : Term H) :
    ExactSupport (images d domains out) (reads d domains out) := by
  induction domains generalizing d with
  | nil =>
    intro σ τ
    simp only [images,reads,List.cons.injEq,and_true]
    exact row d out σ τ
  | cons t ts ih => exact (row d t).prepend (ih (d+1))

def query (d : Nat) (domains : List (Term H)) (out : Term H) :=
  ExactSupport.query (images d domains out) (reads d domains out) Term.idx

theorem checked (d : Nat) (domains : List (Term H)) (out : Term H) (store : Nat → Term H) :
    (ReadOnlyQuery.run store (query d domains out)).answer = images d domains out store ∧
    (ReadOnlyQuery.run store (query d domains out)).reads.map Prod.fst =
      (reads d domains out).dedup := by
  refine ⟨(precise d domains out).correct _ _,?_⟩
  rw [query,ExactSupport.query,ReadOnlyQuery.gather_reads,ReadOnlyQuery.samples,List.map_map]
  exact List.map_id _

/-- Count reads of term values, allowing arbitrary open terms and
continuations. The plan and widths are available to both programs. -/
theorem minimal (d : Nat) (domains : List (Term H)) (out : Term H)
    (other : Program Nat (Term H) (List (Term H)))
    (faithful : ∀ σ, (ReadOnlyQuery.run σ other).answer = images d domains out σ)
    (store : Nat → Term H) :
    (ReadOnlyQuery.run store (query d domains out)).reads.length ≤
      (ReadOnlyQuery.run store other).reads.length := by
  let : Nontrivial (Term H) := ⟨.idx 0,.idx 1,by nofun⟩
  exact (precise d domains out).optimal other faithful store _

/-- Compare with opening the entire product. Only the codomain of
each product introduces a variable. -/
def product (pi : H) (domains : List (Term H)) (out : Term H) : Term H :=
  match domains with
  | [] => out
  | t :: ts => .node pi (.cons 0 t (.cons 1 (product pi ts out) .nil))

theorem outer (pi : H) {d j : Nat} (inside : j < d) (domains : List (Term H)) (out : Term H) :
    j ∈ reads d domains out ↔ freeAt (product pi domains out) (site d j) = true := by
  induction domains generalizing d with
  | nil => simp only [reads,product,used,inside,true_and]
  | cons t ts ih =>
    have shift : site (d+1) j = site d j + 1 := by unfold site; omega
    rw [reads,List.mem_append,used,ih (by omega),shift]
    simp [inside,product,fieldsFreeAt]

/-- Cutting off a prefix discards exactly the rows where the
selected declaration had not been introduced. -/
theorem later {d j : Nat} (after : d ≤ j) (domains : List (Term H)) (out : Term H) :
    j ∈ reads d domains out ↔
      j ∈ reads (j+1) (domains.drop (j+1-d)) out ∧ j < domains.length + d := by
  induction domains generalizing d with
  | nil =>
    have absent := Nat.not_lt_of_ge after
    simp [reads,used,absent]
  | cons t ts ih =>
    rw [reads,List.mem_append,used]
    have notYet := Nat.not_lt_of_ge after
    rw [show j+1-d = (j-d)+1 by omega,List.drop_succ_cons]
    by_cases start : d = j
    · subst d
      simp
    · rw [ih (by omega),show j+1-(d+1) = j-d by omega]
      simp only [notYet,false_and,false_or,List.length_cons]
      rw [show ts.length+1+d = ts.length+(d+1) by omega]

/-- The traditional comparison opens the entire remaining product
twice. The union of the demand sets gives exactly the same observation
without depending on the identities of the previous arguments. -/
theorem comparison (pi : H) (domains : List (Term H)) (out x y : Term H) (ρ : List (Term H))
    {d j : Nat} (after : d ≤ j) (fits : j < domains.length + d) (different : x ≠ y) :
    let body := product pi (domains.drop (j+1-d)) out
    j ∈ reads d domains out ↔
      Term.instantiateAt 0 x (fill ρ 1 body) ≠ Term.instantiateAt 0 y (fill ρ 1 body) := by
  dsimp only
  rw [later after,and_iff_left fits,outer pi (Nat.lt_succ_self j),← extend,← extend]
  have zero : site (j+1) j = 0 := by unfold site; omega
  rw [zero,ne_eq,Plans.reuse_iff]
  constructor
  · exact fun hit same => different (same 0 hit)
  · intro differs
    by_contra absent
    apply differs
    intro i atBody
    cases i with
    | zero => contradiction
    | succ i => simp [slots]

namespace Examples

def closed : Term Nat := .node 1 .nil
def buried : Term Nat := .node 2 (.cons 1 (.idx 2) .nil)

theorem result_only : reads 0 [closed,closed] buried = [0] ∧
    reads 0 [closed,closed] closed = [] := by decide

theorem repeated : reads 0 [closed,.idx 0] buried = [0,0] ∧
    (reads 0 [closed,.idx 0] buried).dedup = [0] := by decide

theorem shadow : reads 0 [closed] (.node 2 (.cons 1 (.idx 0) .nil)) = [] ∧
    reads 0 [closed] (.idx 0) = [0] := by decide

theorem outside : uses 1 (.idx 2 : Term Nat) = [] ∧
    site 1 2 = site 1 0 := by decide

end Examples

#print axioms comparison
#print axioms minimal
end Mettapedia.Machines.Delayed.BindingTrees.Telescope
