module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScopedRead

/-!
# Acting on a complete scoped application

An action changes terms at their recorded depths and selects rule
premises by ordinal. Both substitution and an ordered interpretation
are instances. The composition law transports the indices of selected
premises and acts on the exact candidate and every assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

structure Change where
  term : Nat → Pattern → Pattern
  site : Nat → Nat
  keep : Nat → Nat → Bool

namespace Change

def identity : Change := ⟨fun _ => id,id,fun _ _ => true⟩
def assign (σ : Assignment) : Change := ⟨fun d => substitute (lift d σ),id,fun _ _ => true⟩
def send (p : Layout) : Change := ⟨fun _ => p.image.plan.term,p.image.plan.site,p.keep⟩

def comp (f g : Change) : Change :=
  ⟨fun d => g.term d ∘ f.term d,g.site ∘ f.site,
   fun i => Layout.both (f.keep i) (g.keep (f.site i))⟩

variable (f g : Change)

def field (u : Term) : Term := ⟨u.depth,f.term u.depth u.value⟩
def fields (bs : Fields) : Fields := bs.map fun t => (t.1,f.field t.2)

mutual
def proof : Proof → Proof
  | .rule i bs ws => .rule (f.site i) (f.fields bs) (proofs (f.keep i) 0 ws)
  | .base z => .base (f.fields z)
  | .step d y ms z => .step (proof d) (f.field y) (f.fields ms) (f.fields z)
  | .group ws => .group (proofs (fun _ => true) 0 ws)

def proofs (k : Nat → Bool) : Nat → List Proof → List Proof
  | _,[] => []
  | j,w :: ws => if k j then proof w :: proofs k (j+1) ws else proofs k (j+1) ws
end

def act (a : Application) : Application :=
  ⟨a.depth,f.term a.depth a.start,f.proof a.proof,f.term a.depth a.finish⟩

theorem fields_comp (bs : Fields) : (f.comp g).fields bs = g.fields (f.fields bs) := by
  simp [fields,List.map_map,Function.comp_def,field,comp]

mutual
theorem proof_comp : ∀ w, (f.comp g).proof w = g.proof (f.proof w)
  | .rule i bs ws => by
    rw [proof,proof,proof,fields_comp]
    exact congrArg (Proof.rule _ _) (proofs_comp (f.keep i) (g.keep (f.site i)) 0 ws)
  | .base .. => by rw [proof,proof,proof,fields_comp]
  | .step .. => by rw [proof,proof,proof,proof_comp,fields_comp,fields_comp];rfl
  | .group ws => by
    rw [proof,proof,proof]
    exact congrArg Proof.group (proofs_comp (fun _ => true) (fun _ => true) 0 ws)

theorem proofs_comp : ∀ (k l : Nat → Bool) j ws,
    (f.comp g).proofs (Layout.both k l) j ws =
      g.proofs l (Layout.rank k j) (f.proofs k j ws)
  | _,_,_,[] => rfl
  | k,l,j,w :: ws => by
    rw [proofs,proofs,proof_comp,proofs_comp,Layout.rank,Layout.both]
    by_cases h : k j <;> simp [h,proofs]
end

theorem act_comp (a : Application) : (f.comp g).act a = g.act (f.act a) := by
  simp only [act,proof_comp]
  rfl

theorem fields_id (bs : Fields) : identity.fields bs = bs := by
  simp [fields,field,identity]

mutual
theorem proof_id : ∀ w, identity.proof w = w
  | .rule .. => by rw [proof,fields_id]; exact congrArg (Proof.rule _ _) (proofs_id 0 _)
  | .base .. => by rw [proof,fields_id]
  | .step .. => by rw [proof,proof_id,fields_id,fields_id];rfl
  | .group .. => by rw [proof,proofs_id]

theorem proofs_id : ∀ j ws, identity.proofs (fun _ => true) j ws = ws
  | _,[] => rfl
  | j,w :: ws => by rw [proofs,proof_id,proofs_id,ite_eq_left rfl]
end

theorem act_id (a : Application) : identity.act a = a := by
  rw [act,proof_id]
  rfl

variable (p : Layout)

theorem fields_erase (bs : Fields) :
    values ((send p).fields bs) = Expansion.values p.image.plan.term (values bs) := by
  simp [values,fields,field,send,Expansion.values,List.map_map,Function.comp_def]

mutual
theorem proof_erase : ∀ w, ((send p).proof w).erase = p.tree w.erase
  | .rule i bs ws => by
    rw [proof,Proof.erase,Proof.erase,Layout.tree,fields_erase]
    exact congrArg (Witness.rule _ _) (proofs_erase (p.keep i) 0 ws)
  | .base .. => by rw [proof,Proof.erase,Proof.erase,Layout.tree,fields_erase]
  | .step .. => by
    rw [proof,Proof.erase,Proof.erase,Layout.tree,proof_erase,fields_erase,fields_erase]
    rfl
  | .group .. => by rw [proof,Proof.erase,Proof.erase,Layout.tree,proofs_erase]

theorem proofs_erase : ∀ (k : Nat → Bool) j ws,
    eraseList ((send p).proofs k j ws) = p.trees k j (eraseList ws)
  | _,_,[] => rfl
  | k,j,w :: ws => by
    rw [proofs,eraseList,Layout.trees]
    split <;> simp [eraseList,proof_erase,proofs_erase]
end

theorem send_erase (a : Application) : ((send p).act a).erase = p.send a.erase := by
  simp only [act,Application.erase,proof_erase]
  rfl

#print axioms act_id
#print axioms act_comp
#print axioms send_erase

end Change
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
