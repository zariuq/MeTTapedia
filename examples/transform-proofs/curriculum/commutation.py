"""One open commutativity proof with two independently derived arithmetic lemmas."""

from lesson import HERE, source_forms, native, roots, display
from sources import AGDA, LEAN_ROOT, run, holmake


def check(path, work):
    data = [f for f in source_forms(path) if f[0] == "lemma"]
    libs = [HERE / "structural.tcalc", HERE / "addition.tcalc"]

    def go(rows):
        f, k = native(rows, work, libs, True)
        return roots(f), k

    good, k = go(data)
    for _, name, (_, _, goal), pf in data:
        assert good[name][0] == goal
    for target in ("add-zero", "add-succ"):
        without, _ = go([x for x in data if x[1] != target])
        assert "add-comm" not in without
    z, s = good["add-zero"][1], good["add-succ"][1]
    if z != s or z != ("induct", "a", "refl", ("cong", "s", "ih")):
        raise ValueError((z, s))
    _, _, base, step = good["add-comm"][1]
    if base != ("symm", ("cite", "add-zero")) or step != (
        "trans",
        ("cong", "s", "ih"),
        ("symm", ("cite", "add-succ")),
    ):
        raise ValueError((base, step))
    # Read the same two cites back as local lemmas. Each left-recursive
    # definition below agrees with the native equations; Lean's stock +
    # is right-recursive, so the public readback also supplies its bridge.
    coq = """Lemma right0 a : a + 0 = a.
Proof. induction a as [|k ih]. exact eq_refl. exact (f_equal S ih). Qed.
Lemma rightS a b : a + S b = S (a+b).
Proof. induction a as [|k ih]. exact eq_refl. exact (f_equal S ih). Qed.
Lemma returned a b : a + b = b + a.
Proof. induction a as [|k ih]. exact (eq_sym (right0 b)).
exact (eq_trans (f_equal S ih) (eq_sym (rightS b k))). Qed.
Fail Definition wrong (a b:nat) : a+b = a := returned a b.
"""
    p = work / "Comm.v"
    p.write_text(coq)
    run(["rocq", "c", p], work)
    p = work / "Comm.agda"
    p.write_text("""{-# OPTIONS --safe --without-K #-}
module Comm where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
sym : {x y : Nat} → x ≡ y → y ≡ x
sym refl = refl
chain : {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z
chain refl p = p
cs : {x y : Nat} → x ≡ y → suc x ≡ suc y
cs refl = refl
r0 : (a : Nat) → a + 0 ≡ a
r0 zero = refl
r0 (suc k) = cs (r0 k)
rS : (a b : Nat) → a + suc b ≡ suc (a + b)
rS zero b = refl
rS (suc k) b = cs (rS k b)
ret : (a b : Nat) → a + b ≡ b + a
ret zero b = sym (r0 b)
ret (suc k) b = chain (cs (ret k b)) (sym (rS b k))
""")
    run([AGDA, "--no-libraries", "-i", work, p], work)
    p = work / "Comm.lean"
    p.write_text("""def plus : Nat → Nat → Nat
 | 0,b => b
 | a+1,b => (plus a b).succ
theorem r0 (a : Nat) : plus a 0 = a := by
 induction a with
 | zero => rfl
 | succ k ih => exact congrArg Nat.succ ih
theorem rS (a b : Nat) : plus a b.succ = (plus a b).succ := by
 induction a with
 | zero => rfl
 | succ k ih => exact congrArg Nat.succ ih
theorem comm (a b : Nat) : plus a b = plus b a := by
 induction a with
 | zero => exact (r0 b).symm
 | succ k ih => exact (congrArg Nat.succ ih).trans (rS b k).symm
theorem plus_add (a b : Nat) : plus a b = a+b := by
 induction a with
 | zero => exact (Nat.zero_add b).symm
 | succ k ih => simpa [plus, Nat.succ_add] using congrArg Nat.succ ih
theorem returned (a b : Nat) : a+b = b+a := (plus_add a b).symm.trans ((comm a b).trans (plus_add b a))
""")
    run(["lean", p], LEAN_ROOT)
    # The actual HOL curriculum imports arithmeticTheory and uses its
    # simplifier for the same right-zero and right-successor equations.
    p = work / "CommReturnScript.sml"
    p.write_text("""open HolKernel Parse boolLib bossLib arithmeticTheory;
val _=new_theory "CommReturn";
Theorem ret : !a b:num. a+b=b+a
Proof
 Induct >> simp[]
QED
val _=export_theory();
""")
    holmake([p], work / "hol-comm")
    return [
        f"add_comm: {display(good['add-comm'][1])}; two prior lemmas derived; {k} firings for three proofs"
    ]
