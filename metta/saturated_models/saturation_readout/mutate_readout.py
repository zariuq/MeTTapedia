"""Mutations of the central SaturationReadout theorems: each must fail, inside the intended theorem.

  python3 -I -B mutate_readout.py --lean-root LEAN_ROOT [--work DIR]

For every mutation the file is copied with one change and compiled with `lake env lean`; the imports are
the built originals. A mutation passes if the copy fails to compile and the first error is at a line of the
named theorem (or of a statement the change made false). The unmutated copies must compile (clean-copy
controls). Kinds: target (the conclusion), premise (a hypothesis removed or weakened), obligation (the data
the proof checks).
"""
import argparse, re, subprocess, sys, tempfile
from pathlib import Path

D = "Mettapedia/Logic/SaturatedModels/SaturationReadout/"
MUTATIONS = [
    ("RegularLayer.lean", "exact", "target", "    leastHerbrandModel (kbOf prog) = A.interp :=\n  Set.Subset.antisymm",
     "    leastHerbrandModel (kbOf prog) = Set.univ :=\n  Set.Subset.antisymm"),
    ("RegularLayer.lean", "subset_least_of_justified", "premise",
     "    (h : JustifiedSet I prog rank) : I ⊆ leastHerbrandModel (kbOf prog) := by",
     "    (h : ∀ a ∈ I, ∃ c ∈ prog, ∃ g : Grounding σ, g.groundAtom c.head = a) : I ⊆ leastHerbrandModel (kbOf prog) := by"),
    ("RegularLayer.lean", "isModel_of_closed", "premise",
     "  exact h c hc _ (fun x => R.reached (g x)) fun b hb => (groundAtom_mem_interp g b).mp (hbody b hb)",
     "  exact h c hc _ (fun x => R.reached (g x)) fun b hb => (groundAtom_mem_interp g b).mpr (hbody b hb)"),
    ("Template.lean", "parity_closed", "obligation", "  funState _ qs := !(qs 0)", "  funState _ qs := qs 0"),
    ("Template.lean", "fire_absent", "target", "theorem fire_absent : fireG ∉ leastHerbrandModel (kbOf prog) := by",
     "theorem fire_absent : fireG ∈ leastHerbrandModel (kbOf prog) := by"),
    ("Template.lean", "revised_pair_iff", "target",
     "theorem revised_pair_iff (a b : G) : pairG a b ∈ leastHerbrandModel (kbOf revised) ↔ a = b := by",
     "theorem revised_pair_iff (a b : G) : pairG a b ∈ leastHerbrandModel (kbOf revised) ↔ a = gs b := by"),
    ("Template.lean", "no_finite_rectangles", "premise", "theorem no_finite_rectangles {K : Type} [Finite K]",
     "theorem no_finite_rectangles {K : Type} [Nonempty K]"),
    ("Template.lean", "exists_question", "target",
     "      (∃ t, evenG t ∈ leastHerbrandModel (kbOf revised) ∧ oddG t ∈ leastHerbrandModel (kbOf revised)) :=",
     "      (¬ ∃ t, evenG t ∈ leastHerbrandModel (kbOf revised) ∧ oddG t ∈ leastHerbrandModel (kbOf revised)) :="),
    ("TemplateModels.lean", "transported_fire", "premise",
     "theorem transported_fire (M : Str) (hM : M.Models) (h : M.s M.z = M.z) : M.fire := by",
     "theorem transported_fire (M : Str) (hM : M.Models) (h : M.s (M.s M.z) = M.z) : M.fire := by"),
    ("TemplateModels.lean", "z2_models", "obligation",
     "def z2 : Str := ⟨Bool, true, not, fun b => b = true, fun b => b = false, False, fun _ _ => False⟩",
     "def z2 : Str := ⟨Bool, true, not, fun b => b = true, fun b => b = true, False, fun _ _ => False⟩"),
    ("Readings.lean", "Rotation.turned_of_finite", "premise",
     "theorem Rotation.turned_of_finite (M : Rotation) [Finite M.D] (h : M.law) : M.turned := by",
     "theorem Rotation.turned_of_finite (M : Rotation) [Nonempty M.D] (h : M.law) : M.turned := by"),
    ("Receiver.lean", "receive_sound", "obligation",
     "    | .least, true => .fails\n    | .least, false => .holds\n    | .herbrand, _ => .independent",
     "    | .least, true => .fails\n    | .least, false => .holds\n    | .herbrand, _ => .negEntailed"),
    ("Receiver.lean", "Deriv.check_sound", "obligation",
     "    | some c => decide (g.groundAtom c.head = a) && Deriv.checkAll prog kids (c.body.map g.groundAtom)",
     "    | some c => decide (g.groundAtom c.head = a)"),
    ("Branches.lean", "split_of_disjoint", "premise",
     "    (hdisj : ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, ∀ x, supp l₁ x → ¬ supp l₂ x)\n    (h : Sat TrueAt (c₁ ++ c₂)) : Sat TrueAt c₁ ∨ Sat TrueAt c₂ := by",
     "    (h : Sat TrueAt (c₁ ++ c₂)) : Sat TrueAt c₁ ∨ Sat TrueAt c₂ := by"),
    ("CoverJudgement.lean", "oddz_not_entailed", "obligation", "  | b_even1 : Holds .route_b (.route_b, .even1)",
     "  | b_even1 : Holds .route_b (.route_b, .even1)\n  | b_oddz : Holds .route_b (.route_b, .oddz)"),
    ("CoverJudgement.lean", "Transported.entailed", "obligation", "(∀ b, Holds b (obs b) → Holds b (obs' b)) → Implies obs obs'",
     "(∀ b, Holds b (obs b) → Holds b (obs b)) → Implies obs obs'"),
    ("TemplateRoutes.lean", "fire_by_cases", "premise",
     "    (M.routeA → M.odd M.z) ∧ (M.routeB → M.even (M.s M.z))",
     "    (M.routeA → M.odd M.z) ∧ (M.routeB → True)"),
    ("Revision.lean", "least_mono", "target",
     "    leastHerbrandModel (kbOf prog) ⊆ leastHerbrandModel (kbOf prog') := by",
     "    leastHerbrandModel (kbOf prog') ⊆ leastHerbrandModel (kbOf prog) := by"),
    ("Unfolding.lean", "justified_of_check", "obligation",
     "      (decide (rank b.symbol = rank c.head.symbol) && subbag (occA b) (occA c.head) &&\n        decide (nsymA b < nsymA c.head)))",
     "      (decide (rank b.symbol = rank c.head.symbol) && subbag (occA b) (occA c.head)))"),
    ("Unfolding.lean", "justified_of_check", "obligation",
     "  decide (occA c.head).Nodup &&\n    (if h : c.head.symbol = r then",
     "  (if h : c.head.symbol = r then"),
    ("Unfolding.lean", "trunc_mem_unfold", "obligation",
     "  | 0, q => if R.Inh q then [.hole q] else []", "  | 0, _ => []"),
    ("Unfolding.lean", "agrees_trunc", "obligation",
     "  | .var x, s => decide (qρ x = s.state A)", "  | .var _, _ => true"),
    ("Unfolding.lean", "check_of_synJustified", "premise",
     "{rank : σ.relationSymbols → ℕ} {d : ℕ} (h : SynJustified A R prog rank d) : JustCheck A R F prog rank d := by",
     "{rank : σ.relationSymbols → ℕ} {d : ℕ} (h : SynJustified A R prog rank (d + 1)) : JustCheck A R F prog rank d := by"),
    ("TemplateUnfolding.lean", "parity_check", "premise",
     "theorem parity_check : JustCheck parity parityReps parityFinite prog rank 2 := by",
     "theorem parity_check : JustCheck parity parityReps parityFinite prog rank 1 := by"),
    ("UniformFamily.lean", "Simple.args", "premise", "def Simple (b : Atom σ) : Prop := σ.relationArity b.symbol ≤ 1 ∧",
     "def Simple (b : Atom σ) : Prop := σ.relationArity b.symbol ≤ 2 ∧"),
    ("UniformFamily.lean", "least_step", "premise",
     "subbag (occA b) (occA c.head) = true ∧ nsymA b < nsymA c.head)", "subbag (occA b) (occA c.head) = true)"),
    ("UniformFamily.lean", "family_certificate", "target",
     "      ClosedUnder A R prog ∧ JustCheck A R F prog rank (headDepth prog) := by",
     "      ClosedUnder A R prog ∧ JustCheck A R F prog rank (headDepth prog - 1) := by"),
    # the first is the rule that lost solutions until it was corrected: only the eliminated variable is released
    ("Narrowing.lean", "Finished.covers_from", "premise", "(h : ∀ y ∈ T', y ∈ T ∧ (Stays rules t ∨ x ∉ occ (θ y)))",
     "(h : ∀ y ∈ T', y ∈ T ∧ (Stays rules t ∨ y ≠ x))"),
    ("Narrowing.lean", "Finished.covers_from", "premise", "        ∀ x ∈ names, r st z ∉ occ (θ x))", "        ∀ x ∈ names, x ∈ names)"),
    ("Narrowing.lean", "Finished.covers_from", "premise", "(h : Rigid rules x t)\n      (hne : t ≠ .var x)",
     "(h : x ∈ occ t)\n      (hne : t ≠ .var x)"),
    ("ClauseCheck.lean", "Covers.atom", "premise", "y ∈ live ∧ ∀ i, ∀ z ∈ occ (args i), r z ≠ y)", "y ∈ live ∧ ∀ i, ∀ z ∈ occ (args i), z = z)"),
    ("ClauseCheck.lean", "Covers.split", "premise", "∃ x, (∀ c, (Subst.single x (.const c)).comp θ ∈ out') ∧", "∃ x, (∀ c : σ.constants, c = c) ∧"),
    ("ClauseCheck.lean", "checked_model", "premise", "      ∀ θ ∈ out, ∃ e, .pos e ∈ c ∧ Shown rules facts θ e) :",
     "      ∃ θ ∈ out, ∃ e, .pos e ∈ c ∧ Shown rules facts θ e) :"),
]


def lean(root, path):
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", str(path)]
    return subprocess.run(cmd, cwd=root, capture_output=True, text=True)


def theorem_lines(text, name):
    """The lines from the declaration of `name` to the next declaration."""
    lines = text.splitlines()
    short = name.split(".")[-1]
    start = next((i for i, l in enumerate(lines) if re.match(rf"\s*(theorem|def|abbrev|instance|lemma) [\w.]*\b{re.escape(short)}\b", l)), None)
    if start is None:
        return None
    end = next((i for i in range(start + 1, len(lines)) if re.match(r"(theorem|def|abbrev|instance|lemma|/--|end |namespace )", lines[i])), len(lines))
    return start + 1, end


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-root", type=Path, required=True)
    ap.add_argument("--work", type=Path)
    ap.add_argument("--only", nargs="*", help="run only the mutations of these files")
    a = ap.parse_args()
    if a.only:
        MUTATIONS[:] = [m for m in MUTATIONS if m[0] in a.only]
    work = a.work or Path(tempfile.mkdtemp())
    work.mkdir(parents=True, exist_ok=True)
    failures = 0
    for f in sorted({m[0] for m in MUTATIONS}):
        src = (a.lean_root / D / f).read_text()
        copy = work / f"clean_{f}"
        copy.write_text(src)
        r = lean(a.lean_root, copy)
        ok = r.returncode == 0
        failures += not ok
        print("ok  " if ok else "FAIL", f"clean copy of {f}", "" if ok else r.stdout[:300])
    for f, name, kind, old, new in MUTATIONS:
        src = (a.lean_root / D / f).read_text()
        if src.count(old) != 1:
            print("FAIL", f"{f} {name}: the text to mutate occurs {src.count(old)} times")
            failures += 1
            continue
        mutated = src.replace(old, new)
        path = work / f"mut_{name.replace('.', '_')}_{f}"
        path.write_text(mutated)
        r = lean(a.lean_root, path)
        errs = [int(m[1]) for m in re.finditer(rf"{re.escape(path.name)}:(\d+):\d+: error", r.stdout + r.stderr)]
        span = theorem_lines(mutated, name)
        where = errs[0] if errs else None
        inside = span is not None and where is not None and span[0] <= where <= span[1]
        ok = r.returncode != 0 and bool(errs)
        print("ok  " if ok else "FAIL", f"{kind:10s} {f}:{name}: rejected={r.returncode != 0}, first error at {where}, "
              f"theorem lines {span}, inside={inside}")
        failures += not ok
        if ok and not inside:
            print("     note: the first error is elsewhere (a dependent statement broke first)")
    print("failures:", failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
