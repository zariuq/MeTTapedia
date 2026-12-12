"""Use the binder lane's declaration checker before executing learner input."""

from functools import cache
from pathlib import Path
import os
from lesson import HERE, display
from sources import WORKSPACE, run


@cache
def checker():
    override = os.environ.get("TRANSFORM_LESSON_CHECKER")
    if override:
        return Path(override).resolve()
    root = HERE.parent / "binders"
    run(["make", "-C", root, "build/lessons_ref", "TCALC=" + str(WORKSPACE / "tcalc")], root)
    return root / "build/lessons_ref"


def admit(forms, work, theories, *, reserved=()):
    # Validate exactly the learner's declarations and binders, before adding
    # compiler-generated sort obligations and owner-provided grants.
    surface = work / "Learner.tcalc"
    surface.write_text("\n".join(display(t) for t in forms) + "\n")
    policy = [HERE / "rules.tcalc", *theories]
    if reserved:
        owner = work / "OwnerNames.tcalc"
        owner.write_text("\n".join(display(("constant", x)) for x in sorted(set(reserved))) + "\n")
        policy.append(owner)
    run([checker(), "--check", *policy, "--lesson", surface], work)
