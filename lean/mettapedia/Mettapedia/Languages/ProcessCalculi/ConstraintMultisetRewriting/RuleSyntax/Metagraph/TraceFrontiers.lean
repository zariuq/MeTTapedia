module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceProjections
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundCheck
public import Std.Data.HashSet.Lemmas

/-! # One representative per trace class at each finite frontier

Retain a real executable history and its concrete state. Only the retained
prefixes are extended at the next depth. The hash table checks full key
equality, not just a hash value. No history is identified by its endpoint.
Histories here are successful executions of the given length, not an ordered
answer stream and not all unsuccessful attempts. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
open TraceProjections

section KeyList
variable {A K : Type*}
/-- Independent list implementation for testing the table, including
the choice of the *first payload*, not just its key. -/
def listFirst [DecidableEq K] (key : A → K) (seen : List K) : List A → List A
  | [] => []
  | x::xs => if key x ∈ seen then listFirst key seen xs else x::listFirst key (key x::seen) xs

theorem list_included [DecidableEq K] (key : A → K) (l : List K) (xs : List A) :
    (listFirst key l xs).Sublist xs := by
  induction xs generalizing l with
  | nil => exact .slnil
  | cons x xs ih => rw [listFirst]; split
                    · exact (ih _).cons _
                    · exact (ih _).cons_cons _

theorem list_keys [DecidableEq K] (key : A → K) (l : List K) (xs : List A) (v : K) :
    v ∈ (listFirst key l xs).map key ↔ v ∈ xs.map key ∧ v ∉ l := by
  induction xs generalizing l with
  | nil => simp [listFirst]
  | cons x xs ih =>
    rw [listFirst]; split
    · rename_i h; rw [ih]; simp only [List.map_cons,List.mem_cons]; aesop
    · rename_i h; simp only [List.map_cons,List.mem_cons,ih]
      by_cases eq : v = key x
      · subst v; simp [h]
      · simp [eq]

theorem list_unique [DecidableEq K] (key : A → K) (l : List K) (xs : List A) :
    ((listFirst key l xs).map key).Nodup := by
  induction xs generalizing l with
  | nil => exact .nil
  | cons x xs ih =>
    rw [listFirst]; split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨fun h => ((list_keys key _ xs _).mp h).2 (.head _),ih _⟩

theorem map_listFirst [DecidableEq K] {B : Type*} (get : A → B) (code : B → K) (l : List K) (xs : List A) :
    (listFirst (fun x => code (get x)) l xs).map get = listFirst code l (xs.map get) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : code (get x) ∈ l <;> simp [listFirst,h,ih]

end KeyList

section Dedup
variable {A K : Type*} [BEq K] [Hashable K]
def firstBy (key : A → K) (seen : Std.HashSet K) : List A → List A
  | [] => []
  | x::xs => if key x ∈ seen then firstBy key seen xs else x::firstBy key (seen.insert (key x)) xs

theorem included (key : A → K) (seen : Std.HashSet K) (xs : List A) :
    (firstBy key seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => exact .slnil
  | cons x xs ih => rw [firstBy]; split
                    · exact (ih _).cons _
                    · exact (ih _).cons_cons _

variable [LawfulBEq K] [LawfulHashable K]

theorem table_exact [DecidableEq K] (key : A → K) (xs : List A)
    (h : Std.HashSet K) (l : List K) (agree : ∀ k, k ∈ h ↔ k ∈ l) :
    firstBy key h xs = listFirst key l xs := by
  induction xs generalizing h l with
  | nil => rfl
  | cons x xs ih =>
    by_cases inside : key x ∈ h
    · simpa only [firstBy,listFirst,inside,(agree _).mp inside,ite_true] using ih h l agree
    · simp only [firstBy,listFirst,ite_eq_right inside,ite_eq_right (mt (agree _).mpr inside),List.cons.injEq,true_and]
      apply ih
      intro k; rw [Std.HashSet.mem_insert,List.mem_cons,beq_iff_eq,agree]; exact or_congr eq_comm Iff.rfl

theorem empty_table [DecidableEq K] (key : A → K) (xs : List A) :
    firstBy key {} xs = listFirst key [] xs := table_exact _ _ _ _ (by simp)

theorem keys (key : A → K) (seen : Std.HashSet K) (xs : List A) (v : K) :
    v ∈ (firstBy key seen xs).map key ↔ v ∈ xs.map key ∧ v ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [firstBy]
  | cons x xs ih =>
    rw [firstBy]; split
    · rename_i h; rw [ih]; simp only [List.map_cons,List.mem_cons]; aesop
    · rename_i h
      simp only [List.map_cons,List.mem_cons,ih,Std.HashSet.mem_insert,beq_iff_eq]
      by_cases eq : v = key x
      · subst v; simp [h]
      · simp [eq,Ne.symm eq]

theorem unique_keys (key : A → K) (seen : Std.HashSet K) (xs : List A) :
    ((firstBy key seen xs).map key).Nodup := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons x xs ih =>
    rw [firstBy]; split
    · exact ih _
    · apply List.nodup_cons.mpr
      exact ⟨fun h => ((keys key _ xs _).mp h).2 Std.HashSet.mem_insert_self,ih _⟩
end Dedup

section Register
variable {I : Type} [DecidableEq I]

def pairs (d : Independence I) (alphabet : List I) :=
  (alphabet.product alphabet).filter (fun (a,b) => !d.swap a b)

def registers (ps : List (I × I)) (word : List I) := ps.map fun (a,b) => project a b word

/-- Prefixing the reversed history updates only its existing registers.
The catalogue and its pair list are shared by all nodes of the frontier. -/
def push (ps : List (I × I)) (i : I) (old : List (List I)) :=
  ps.zipWith (fun (a,b) ks => if keep a b i then i::ks else ks) old

theorem push_exact (ps : List (I × I)) (i : I) (w : List I) :
    push ps i (registers ps w) = registers ps (i::w) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [push,registers,List.zipWith_cons_cons,List.map_cons,project,List.filter_cons] at *
    rw [ih]

theorem reverse_agrees (d : Independence I) (l r : List I) :
    Agrees d l.reverse r.reverse ↔ Agrees d l r := by
  constructor <;> intro agree a b dep
  · have eq := congrArg List.reverse (agree a b dep)
    simpa [project] using eq
  · simpa [project] using congrArg List.reverse (agree a b dep)

structure Node (I S : Type) where
  history : List I
  state : S
  signature : List (List I)

variable {S : Type} (fire : S → I → Option S)
def extensions (alphabet : List I) (ps : List (I × I)) (n : Node I S) : List (Node I S) :=
  alphabet.filterMap fun i => (fire n.state i).map fun t =>
    ⟨i::n.history,t,push ps i n.signature⟩

def levels [Hashable I] (alphabet : List I) (ps : List (I × I)) (start : S) : Nat → List (Node I S)
  | 0 => [⟨[],start,registers ps []⟩]
  | k+1 => firstBy Node.signature {} ((levels alphabet ps start k).flatMap (extensions fire alphabet ps))

theorem well_formed [Hashable I] {alphabet : List I} {ps : List (I × I)} {s : S} {k} {n : Node I S}
    (mem : n ∈ levels fire alphabet ps s k) :
    n.history.length = k ∧ JointRound.run fire s n.history.reverse = some n.state ∧
      n.signature = registers ps n.history := by
  induction k generalizing n with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨p,hp,child⟩ := List.mem_flatMap.mp ((included Node.signature {} _).subset mem)
    obtain ⟨i,_,ht⟩ := List.mem_filterMap.mp child
    obtain ⟨t,step,rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨len,ran,stored⟩ := ih hp
    exact ⟨by simp [len],by simp [JointRound.run_append,ran,JointRound.run,step],
      by simpa [stored] using push_exact ps i p.history⟩

theorem nonredundant [Hashable I] [LawfulHashable I] (alphabet : List I) (ps : List (I × I)) (s : S) (k) :
    ((levels fire alphabet ps s k).map Node.signature).Nodup := by
  cases k with
  | zero => simp [levels]
  | succ k => exact unique_keys _ _ _
end Register

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
