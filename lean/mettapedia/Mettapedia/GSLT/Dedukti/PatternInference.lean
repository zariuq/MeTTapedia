module

public import Mettapedia.GSLT.Dedukti.RuleTyping

/-!
# Inferring constraints for type preservation of rewrite rules

A pattern argument need not have the type demanded by its position
for every substitution. Instead, a typed occurrence of the whole
left side entails that equation. We collect these equations together
with the demands on variables, then project equalities only through
heads known to be rigid in the final theory.

This is a sufficient criterion. Missing a comparison, failing to
read a pattern or exhausting a derivation height leaves the obligation
open. None of the three outcomes refutes the proposed rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.PatternInference

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx ctxLookup lift subst0)
open Mettapedia.Logic.Relation (Confluent)

variable (Θ : Theory)

structure Inferred (Θ : Theory) (p : Term) where
  type : Term
  facts : Assumptions
  typing : PatternType LFProfile.standardLF Θ p type facts

/-- Infer a telescope and its constraints for an algebraic
pattern with syntactically exposed products. Repeated variables
retain all their typing demands in occurrence order. -/
def infer : (p : Term) → Option (Inferred Θ p)
  | .con c =>
    match h : Θ.constType c with
    | none => none
    | some t => some ⟨t,{},.con h⟩
  | .srt .type => some ⟨.srt .kind,{},.sort rfl⟩
  | .app f a =>
    match infer f with
    | some ⟨.pi d b,h,pf⟩ =>
      match a with
      | .var n => some ⟨subst0 (.var n) b,⟨(n,d) :: h.types,h.equations⟩,.appVariable n pf⟩
      | other =>
        match infer other with
        | none => none
        | some ⟨u,h',pa⟩ =>
          some ⟨subst0 other b,⟨h.types ++ h'.types,(u,d) :: (h.equations ++ h'.equations)⟩,
            .appPattern pf pa⟩
    | _ => none
  | _ => none

abbrev Equations := List (Term × Term)

variable (fixed : String → Bool)

def rigid (t : Term) : Bool := (headConst t).any fixed

/-- Retain the original equation even when arguments cannot be
separated. Never infer injectivity from agreement on earlier inputs. -/
def project : Term → Term → Equations
  | .app f a, .app g b =>
      (.app f a,.app g b) ::
        (if rigid fixed f && rigid fixed g then project f g ++ project a b else [])
  | a,b => [(a,b)]

def consequences (h : Assumptions) : Equations :=
  h.equations.flatMap fun p => project fixed p.1 p.2

structure Rigid (Θ : Theory) (fixed : String → Bool) : Prop where
  confluent : Confluent (Step Θ)
  headed : Θ.Headed
  fixedHead : ∀ c, fixed c = true → ¬ Θ.Defines c

variable {Θ fixed} {h : Assumptions} {a b : Term} {d : Nat}

theorem Rigid.unfolds_nothing (safe : Rigid Θ fixed) (yes : rigid fixed a = true) :
    ∃ c, headConst a = some c ∧ ¬ Θ.Defines c := by
  unfold rigid at yes
  cases eq : headConst a with
  | none => rw [eq] at yes; contradiction
  | some c => exact ⟨c,rfl,safe.fixedHead c (by rwa [eq] at yes)⟩

abbrev Same (Θ : Theory) (h : Assumptions) (d : Nat) :=
  EqualUnder LFProfile.standardLF Θ h d

theorem projected (safe : Rigid Θ fixed)
    (same : Same Θ h d a b) {x y : Term}
    (mem : (x,y) ∈ project fixed a b) : Same Θ h d x y := by
  induction a generalizing b with
  | app f a ihf iha =>
    cases b with
    | app g b =>
      rw [project] at mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact same
      split at tail
      · next rigidHeads =>
        obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp rigidHeads
        obtain ⟨_,u,fixedF⟩ := safe.unfolds_nothing first
        obtain ⟨_,v,fixedG⟩ := safe.unfolds_nothing second
        obtain ⟨functions,args⟩ := EqualUnder.app_inv safe.confluent safe.headed same u fixedF v fixedG
        exact (List.mem_append.mp tail).elim (ihf functions) (iha args)
      · cases tail
    | _ => simp [project] at mem; obtain ⟨rfl,rfl⟩ := mem; exact same
  | _ => simp [project] at mem; obtain ⟨rfl,rfl⟩ := mem; exact same

theorem entailed (safe : Rigid Θ fixed) (mem : (a,b) ∈ consequences fixed h) : Same Θ h 0 a b := by
  obtain ⟨⟨x,y⟩,given,derived⟩ := List.mem_flatMap.mp mem
  exact projected safe (.of_mem given) derived

def direct (facts : Equations) (depth : Nat) (x y : Term) : Bool :=
  decide (x = y) || facts.any fun p =>
    let u := lift depth 0 p.1
    let v := lift depth 0 p.2
    decide ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

theorem lifted (closed : Θ.ClosedBodies) (known : Same Θ h 0 a b) (depth : Nat) :
    Same Θ h depth (lift depth 0 a) (lift depth 0 b) := by
  intro Γ σ holds
  have eq (z : Term) :
      instantiate σ depth (lift depth 0 z) = lift depth 0 (instantiate σ 0 z) := by
    simpa using instantiate_lift σ z depth 0 0 (Nat.le_refl _)
  rw [eq,eq]
  exact Conv.lift closed (known Γ σ holds) depth 0

theorem direct_sound (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies)
    (yes : direct (consequences fixed h) d a b = true) : Same Θ h d a b := by
  simp only [direct,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at yes
  rcases yes with rfl | ⟨⟨x,y⟩,mem,either⟩
  · exact .refl _
  have both := lifted closed (entailed safe mem) d
  rcases either with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact both
  · exact EqualUnder.symm both

/-- Apply known equations in either direction and by congruence.
Equations at the root are lifted through every new binder. -/
def compare (facts : Equations) (depth : Nat) (x y : Term) : Bool :=
  direct facts depth x y ||
    match x,y with
    | .app f u,.app g v => compare facts depth f g && compare facts depth u v
    | .pi a u,.pi b v | .lam a u,.lam b v =>
      compare facts depth a b && compare facts (depth+1) u v
    | _,_ => false

theorem compare_sound (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies)
    (yes : compare (consequences fixed h) d a b = true) : Same Θ h d a b := by
  induction a generalizing b d with
  | app f x ihf ihx =>
    rw [compare.eq_def,Bool.or_eq_true] at yes
    rcases yes with eq | both
    · exact direct_sound safe closed eq
    cases b <;> try contradiction
    exact EqualUnder.app (ihf (Bool.and_eq_true_iff.mp both).1) (ihx (Bool.and_eq_true_iff.mp both).2)
  | pi u x ihu ihx =>
    rw [compare.eq_def,Bool.or_eq_true] at yes
    rcases yes with eq | both
    · exact direct_sound safe closed eq
    cases b <;> try contradiction
    exact EqualUnder.pi (ihu (Bool.and_eq_true_iff.mp both).1) (ihx (Bool.and_eq_true_iff.mp both).2)
  | lam u x ihu ihx =>
    rw [compare.eq_def,Bool.or_eq_true] at yes
    rcases yes with eq | both
    · exact direct_sound safe closed eq
    cases b <;> try contradiction
    exact EqualUnder.lam (ihu (Bool.and_eq_true_iff.mp both).1) (ihx (Bool.and_eq_true_iff.mp both).2)
  | _ =>
    rw [compare.eq_def,Bool.or_eq_true] at yes
    cases b <;> exact direct_sound safe closed (yes.resolve_right Bool.false_ne_true)


abbrev Synthesis := Ctx → Term → Option Term

def Sound (Θ : Theory) (h : Assumptions) (s : Synthesis) : Prop :=
  ∀ Γ t u, s Γ t = some u → TypedUnder LFProfile.standardLF Θ h Γ t u

def isSort : Option Term → Bool
  | some (.srt _) => true
  | _ => false

/-- Conversion also checks formation of the target. An equation
alone can never supply the type of the proposed term. -/
def fits (facts : Equations) (s : Synthesis) (Γ : Ctx) (t u : Term) : Bool :=
  match s Γ t with
  | none => false
  | some a => decide (a = u) || (compare facts Γ.length a u && isSort (s Γ u))

theorem fits_sound (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies)
    {s : Synthesis} (ok : Sound Θ h s) {Γ : Ctx}
    (yes : fits (consequences fixed h) s Γ a b = true) :
    TypedUnder LFProfile.standardLF Θ h Γ a b := by
  unfold fits at yes
  cases value : s Γ a with
  | none => rw [value] at yes; contradiction
  | some t =>
    have typed := ok _ _ _ value
    rw [value] at yes
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at yes
    rcases yes with rfl | ⟨eq,sort⟩
    · exact typed
    have formed : ∃ k, s Γ b = some (.srt k) := by
      unfold isSort at sort
      split at sort
      · exact ⟨_,by assumption⟩
      · contradiction
    obtain ⟨_,formation⟩ := formed
    exact .conv typed (compare_sound safe closed eq) (ok _ _ _ formation)

def variableType (h : Assumptions) (Γ : Ctx) (i : Nat) : Option Term :=
  if i < Γ.length then ctxLookup Γ i
  else (h.types.lookup (i - Γ.length)).map (lift Γ.length 0)

theorem variable_sound (Γ : Ctx) (i : Nat) (found : variableType h Γ i = some a) :
    TypedUnder LFProfile.standardLF Θ h Γ (.var i) a := by
  unfold variableType at found
  split at found
  · exact .var found
  · next le =>
    obtain ⟨t,hit,eq⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨before,after,types,_⟩ := List.lookup_eq_some_iff.mp hit
    have known : (i - Γ.length,t) ∈ h.types := by rw [types]; simp
    have typed := TypedUnder.assumed (profile := LFProfile.standardLF) (theory := Θ)
      (context := Γ) known
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt le),eq] at typed
    exact typed

/-- One step of type synthesis. The smaller derivations may include
the sort of the inferred body type under a fresh binder. -/
def step (Θ : Theory) (h : Assumptions) (facts : Equations) (s : Synthesis) (Γ : Ctx) : Term → Option Term
  | .con c => Θ.constType c
  | .srt .type => some (.srt .kind)
  | .srt .kind => none
  | .var n => variableType h Γ n
  | .app f x =>
    match s Γ f with
    | some (.pi u v) => if fits facts s Γ x u then some (subst0 x v) else none
    | _ => none
  | .pi u v =>
    match s Γ u, s (u :: Γ) v with
    | some (.srt .type), some (.srt r) => some (.srt r)
    | _,_ => none
  | .lam u v =>
    match s Γ u, s (u :: Γ) v with
    | some (.srt .type), some w =>
      if isSort (s (u :: Γ) w) then some (.pi u w) else none
    | _,_ => none

theorem product (r : Srt) :
    (⟨.type,r,r⟩ : LFProfile.ProductRule) ∈ LFProfile.standardLF.products := by
  cases r <;> decide

theorem step_sound (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies)
    {s : Synthesis} (ok : Sound Θ h s) :
    Sound Θ h (step Θ h (consequences fixed h) s) := by
  intro Γ t u hit
  cases t with
  | con _ => exact .con hit
  | srt sort =>
    cases sort with
    | kind => contradiction
    | type => simp [step] at hit; subst u; exact .sort rfl
  | var i => exact variable_sound Γ i hit
  | app f x =>
    rw [step] at hit
    split at hit
    · next a b hf =>
      split at hit
      · next yes =>
        cases hit
        exact .app (ok _ _ _ hf) (fits_sound safe closed ok yes)
      · contradiction
    · contradiction
  | pi a b =>
    rw [step] at hit
    split at hit
    · next r ha hb =>
      cases hit
      exact .pi (ok _ _ _ ha) (ok _ _ _ hb) (product r)
    · contradiction
  | lam a b =>
    rw [step] at hit
    split at hit
    · next w ha hb =>
      split at hit
      · next sort =>
        cases hit
        unfold isSort at sort
        split at sort
        · next r hw =>
          exact .lam (ok _ _ _ ha) (ok _ _ _ hw) (product r) (ok _ _ _ hb)
        · contradiction
      · contradiction
    · contradiction

/-- Bound on derivation height. Synthesis recursively checks target
sorts as well as subterms, so syntactic height alone need not suffice. -/
def synth (Θ : Theory) (fixed : String → Bool) (h : Assumptions) : Nat → Synthesis
  | 0 => fun _ _ => none
  | n+1 => step Θ h (consequences fixed h) (synth Θ fixed h n)

theorem synth_sound (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies) (n : Nat) :
    Sound Θ h (synth Θ fixed h n) := by
  induction n with
  | zero => intro Γ t u; nofun
  | succ _ ih => exact step_sound safe closed ih

def check (Θ : Theory) (fixed : String → Bool) (height : Nat) (r : RewriteRule) : Bool :=
  match infer Θ r.lhs with
  | some p => fits (consequences fixed p.facts) (synth Θ fixed p.facts height) [] r.rhs p.type
  | none => false

theorem check_sound (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies)
    {height : Nat} {r : RewriteRule} (passed : check Θ fixed height r = true) :
    ∃ t h, PatternType LFProfile.standardLF Θ r.lhs t h ∧
      TypedUnder LFProfile.standardLF Θ h [] r.rhs t := by
  unfold check at passed
  split at passed
  · next p _ => exact ⟨p.type,p.facts,p.typing,fits_sound safe closed (synth_sound safe closed _) passed⟩
  · contradiction

/-- A rule known to break preservation cannot pass at any height. -/
theorem excludes (safe : Rigid Θ fixed) (closed : Θ.ClosedBodies)
    (types : Θ.ClosedTypes) (formed : Θ.FormedSignature LFProfile.standardLF)
    {r : RewriteRule} (member : Θ.rule r)
    (breaks : ¬ KeepsTypes LFProfile.standardLF Θ r) (n : Nat) :
    check Θ fixed n r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,head⟩ := safe.headed _ member
  obtain ⟨_,_,left,right⟩ := check_sound safe closed yes
  exact breaks (keepsTypes_of_typed safe.confluent safe.headed closed types formed head left right)

/-- Information ordering on successful syntheses. -/
def Extends (s t : Synthesis) : Prop :=
  ∀ Γ x u, s Γ x = some u → t Γ x = some u

variable {s t : Synthesis} {Γ : Ctx} {facts : Equations}

theorem better_sort (more : Extends s t) (yes : isSort (s Γ a) = true) :
    isSort (t Γ a) = true := by
  unfold isSort at yes
  split at yes
  · next r hr => rw [more _ _ _ hr]; rfl
  · contradiction

theorem better_fit (more : Extends s t) (yes : fits facts s Γ a b = true) :
    fits facts t Γ a b = true := by
  unfold fits at yes ⊢
  split at yes
  · contradiction
  · next u found =>
    rw [more _ _ _ found]
    simp only [Bool.or_eq_true,Bool.and_eq_true] at yes ⊢
    exact yes.imp_right fun h => ⟨h.1,better_sort more h.2⟩

theorem better_step (more : Extends s t) :
    Extends (step Θ h facts s) (step Θ h facts t) := by
  intro ctx e u found
  cases e with
  | app f a =>
    rw [step] at found ⊢
    split at found
    · next d b eq =>
      split at found
      · next yes =>
        simp only [more _ _ _ eq,better_fit more yes,ite_true]
        exact found
      · contradiction
    · contradiction
  | pi a b =>
    rw [step] at found ⊢
    split at found
    · next r first last =>
      rw [more _ _ _ first,more _ _ _ last]
      exact found
    · contradiction
  | lam a b =>
    rw [step] at found ⊢
    split at found
    · next w first last =>
      split at found
      · next valid =>
        rw [more _ _ _ first,more _ _ _ last]
        simp only [better_sort more valid,ite_true]
        exact found
      · contradiction
    · contradiction
  | srt r => cases r <;> exact found
  | con _ | var _ => exact found

theorem one_more (n : Nat) :
    Extends (synth Θ fixed h n) (synth Θ fixed h (n+1)) := by
  induction n with
  | zero => intro _ _ _; nofun
  | succ n ih => exact better_step ih

theorem monotone {n m : Nat} (le : n ≤ m) :
    Extends (synth Θ fixed h n) (synth Θ fixed h m) := by
  induction le with
  | refl => exact fun _ _ _ hit => hit
  | step _ ih => exact fun _ _ _ hit => one_more _ _ _ _ (ih _ _ _ hit)

theorem check_mono {n m : Nat} {r : RewriteRule} (le : n ≤ m)
    (yes : check Θ fixed n r = true) : check Θ fixed m r = true := by
  unfold check at yes ⊢
  cases hit : infer Θ r.lhs <;> rw [hit] at yes
  · contradiction
  · exact better_fit (monotone le) yes

namespace Examples

open VectorControls (vectors tailRule collapse nat elt vec zero succ)

def rigidData (s : String) := s == "vec" || s == "s"

/-- Extract m = n from vec (s m) = vec (s n), then type the returned
tail at vec n. Losing rigidity of s disables precisely this inference. -/
theorem dependent :
    check (vectors [tailRule]) rigidData 5 tailRule = true ∧
    check (vectors [tailRule,collapse]) (fun c => c == "vec") 5 tailRule = false := by
  decide +kernel

theorem collapse_rejected {static : String → Bool}
    (safe : Rigid (vectors [tailRule,collapse]) static) (n : Nat) :
    check (vectors [tailRule,collapse]) static n tailRule = false :=
  excludes safe VectorControls.collapse_orthogonal.closedBodies
    VectorControls.closedTypes VectorControls.formedSignature
    (show (vectors [tailRule,collapse]).rule tailRule from List.mem_cons_self)
    VectorControls.collapse_breaks n

theorem scope :
    direct [(.var 0,.con "z")] 1 (.var 1) (.con "z") = true ∧
    direct [(.var 0,.con "z")] 1 (.var 0) (.con "z") = false ∧
    compare [(.var 0,.con "z")] 0 (.lam nat (.var 1)) (.lam nat (.con "z")) = true ∧
    compare [(.var 0,.con "z")] 0 (.lam nat (.var 0)) (.lam nat (.con "z")) = false := by
  decide +kernel

theorem under_binder :
    let read := synth (vectors []) rigidData ⟨[(0,vec (.var 1)),(1,nat)],[]⟩
    read 6 [] (.lam nat (.var 1)) = some (.pi nat (vec (.var 2))) ∧
    read 6 [] (.lam nat (.var 0)) = some (.pi nat nat) ∧
    read 6 [] (.lam nat (.var 3)) = none ∧
    read 6 [] (.app (.con "s") (.con "nil")) = none := by
  decide +kernel

end Examples

end Mettapedia.GSLT.Dedukti.PatternInference
