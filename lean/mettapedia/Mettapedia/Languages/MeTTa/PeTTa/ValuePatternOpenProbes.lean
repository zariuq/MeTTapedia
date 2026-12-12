module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes
public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternCallModels

/-! # A live unknown hides every deeper observation, not just its root
A proved missing child of a closed constructor differs from an unread
child of a variable that may become a list. The one-way matcher's
literal missing-path answer is not valid at this unification boundary. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ValuePatternLanguage.Cells (eval_ actual pack pair pack_inj formal_list formal_view actual_list)
open ListView (Valuation instantiate readPattern spell)

def openObserve (v : Atom) (path : Path) : Answer :=
  match v with
  | .var _ => .pending
  | _ => match path with
    | [] => ((observedKey v).map Answer.known).getD .pending
    | a::r => ((descend v a).map (fun x => openObserve x r)).getD .absent
termination_by path.length

private structure Agrees (d e : Valuation) (p v : Atom) : Prop where
  root : ∀ k, key p=some k → observedKey v=some k
  part : ∀ a q, child p a=some q → ∃ w, descend v a=some w ∧ eval_ d q=actual e w

private theorem cells_equal {a b x y : Atom} (eq : pair a b=pair x y) : a=x ∧ b=y := by simpa [pair] using eq

private theorem aligned (d e : Valuation) (p v : Atom) (visible : ∀ n, v≠.var n)
    (equation : eval_ d p=actual e v) : Agrees d e p v := by
  cases p with
  | var n => exact ⟨(fun _ h => by cases h),(fun a q h => by cases a <;> cases h)⟩
  | grounded g => exact ⟨(fun _ h => by cases h),(fun a q h => by cases a <;> cases h)⟩
  | symbol s =>
    have eq : eval_ d (.symbol s)=.symbol s := by simp [eval_]
    rw [eq] at equation
    cases v with
    | var n => exact (visible n rfl).elim
    | symbol t => rw [ValuePatternLanguage.Cells.actual_symbol] at equation; cases equation
                  exact ⟨fun _ h => h,fun a q h => by cases a <;> cases h⟩
    | grounded g => rw [ValuePatternLanguage.Cells.actual_grounded] at equation; cases equation
    | expression vs => rw [actual_list] at equation; cases vs <;> cases equation
  | expression ps =>
    have tag : ∃ xs, eval_ d (.expression ps)=.expression xs := by
      obtain ⟨ys,hy⟩ := ListView.readPattern_expression_is_expression ps
      unfold eval_; rw [hy,ListView.instantiate_expression]; exact ⟨_,rfl⟩
    cases v with
    | var n => exact (visible n rfl).elim
    | symbol s =>
      obtain ⟨z,hz⟩ := tag; rw [hz,ValuePatternLanguage.Cells.actual_symbol] at equation; cases equation
    | grounded g =>
      obtain ⟨z,hz⟩ := tag; rw [hz,ValuePatternLanguage.Cells.actual_grounded] at equation; cases equation
    | expression vs =>
      rw [actual_list] at equation
      by_cases special : ∃ a b, ps=[.symbol "cons",a,b]
      · obtain ⟨x,y,rfl⟩ := special
        rw [formal_view] at equation
        cases vs with
        | nil => cases equation
        | cons h t =>
          obtain ⟨left,right⟩ := cells_equal equation
          refine ⟨(fun _ at_ => by cases at_),?_⟩
          intro a q hq; cases a with
          | port n => cases hq
          | first => cases hq; exact ⟨_,rfl,left⟩
          | rest => cases hq; exact ⟨_,rfl,right.trans (actual_list e t).symm⟩
      · have nc := fun a => not_exists.mp (not_exists.mp special a)
        rw [formal_list _ _ nc] at equation
        have words := pack_inj equation
        have len := congrArg List.length words
        simp only [List.length_map] at len
        refine ⟨?_,?_⟩
        · intro k hk; simp only [key,form_ordinary _ nc] at hk; simpa only [observedKey,← len] using hk
        · intro a q hq; simp only [child,form_ordinary _ nc] at hq
          cases a with
          | first | rest => cases hq
          | port i =>
            have pos := congrArg (fun (ts : List Atom) => ts[i]?) words
            simp only [List.getElem?_map,hq,Option.map_some] at pos
            cases get : vs[i]? with
            | none => simp [get] at pos
            | some z => exact ⟨z,get,by simpa [get] using pos⟩

private theorem var_free_root (v : Atom) (nv : ∀ n, v≠.var n) :
    openObserve v []=((observedKey v).map Answer.known).getD .pending := by
  cases v with | var n => exact (nv n rfl).elim | _ => rw [openObserve]; simp
private theorem var_free_step (v : Atom) (nv : ∀ n, v≠.var n) (a : Axis) (xs : Path) :
    openObserve v (a::xs)=((descend v a).map (fun w => openObserve w xs)).getD .absent := by
  cases v with | var n => exact (nv n rfl).elim | _ => rw [openObserve]; simp

theorem open_key (allow : Path → Atom → Bool) (at_ : Path) {p v : Atom} (d e : Valuation)
    (model : eval_ d p=actual e v) (path : Path) {k} (known : compile allow at_ p path=some k) :
    openObserve v path=.pending ∨ openObserve v path=.known k := by
  induction path generalizing p v at_ with
  | nil =>
    by_cases variable_ : ∃ n,v=.var n
    · obtain ⟨n,rfl⟩ := variable_; exact .inl (by rw [openObserve])
    · have nv := not_exists.mp variable_
      simp only [compile] at known; split at known
      · exact .inr (by rw [var_free_root _ nv,(aligned d e p v nv model).root _ known]; rfl)
      · cases known
  | cons a xs ih =>
    by_cases variable_ : ∃ n,v=.var n
    · obtain ⟨n,rfl⟩ := variable_; exact .inl (by rw [openObserve])
    · have nv := not_exists.mp variable_
      simp only [compile] at known; split at known
      · obtain ⟨q,hq,indexed⟩ := Option.bind_eq_some_iff.mp known
        obtain ⟨w,hw,agree⟩ := (aligned d e p v nv model).part a q hq
        rw [var_free_step _ nv,hw,Option.map_some,Option.getD_some]; exact ih _ agree indexed
      · cases known

theorem open_safe (allow : Path → Atom → Bool) {p v : Atom} (d e : Valuation)
    (model : eval_ d p=actual e v) (path : Path) (answer : Answer)
    (observed : answer=.pending ∨ answer=openObserve v path) : keep (compile allow [] p path) answer=true := by
  cases h : compile allow [] p path with
  | none => rfl
  | some k =>
    rcases observed with rfl|rfl
    · rfl
    · rcases open_key allow [] d e model path h with stop|keyed <;> simp_all [keep]

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes

