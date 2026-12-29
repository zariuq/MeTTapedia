# Cognitive sovereignty: can I choose again?

An artificial assistant may assent or dissent in its own notes. Both installations record its first dissent. In one, that is the end of the matter. In the other, an operator can use the occasion to disable every future dissent. A transcript of the first exchange cannot distinguish those installations. The assistant's standing as a possible subject of care is a different question again.

This is a test of a **relationship between an agent and its environment**, relative to a stated charter. It does not certify the existence of an inner life, a legal right, the authenticity of a desire, or a right to execute the action being considered.

## Try it

With a CeTTa Relay build on the path, from this directory:

```sh
cetta --quiet --lang relay notebook.metta
python3 -B check_sovereignty.py --binary /path/to/cetta
```

The example imports an opt-in module. Its five questions compare a protected notebook, retaliation, immediate veto, disclosure of private drafts, and explicit publication of the decision. In the last case the disclosure is in the contract: it is **not** a privacy guarantee. The notebook is a finite abstraction of an installation, not protection of real stored data.

## The test

`sovereignty:audit ARENA GROUP CHARTER START` uses the ordinary `bonds` arena. The charter is
`(Charter OPTIONS FLOOR ACTUAL ALLOWED OBSERVE DISCLOSE UPDATE)`. The first two fields are a tuple of at least two distinct demands and a tuple of acceptable states. The remaining fields are functions (curried for two arguments). For each current state s and protected demand d a step to t must satisfy all three conditions:

1. ACTUAL(t) = d. This must be an independently meaningful outcome, not just a receipt printed by an operator.
2. ALLOWED(s,t). For example, no other page is changed.
3. OBSERVE(t) = UPDATE(OBSERVE(s), DISCLOSE(d)). Two private histories with identical authorized disclosures have the same public readings from equal public starts. This strong version assumes a deterministic public protocol. It cannot cover timing or extra observers unless they are represented.

Begin with the floor F. Remove each state for which **some** demand admits **no** move by the group that satisfies all three tests and stays in the candidate region against **every** legal simultaneous reply. Repeat. A different move may be chosen for each demand. Whether the group can find its move is evaluated with full knowledge of the present state. A round is one decision opportunity, not necessarily one machine instruction.

- `(Renewable REGION)`: the start belongs to the greatest surviving region.
- `(LostAt ROUND DEMANDS)`: first failed round at this start, with the demands that fail then. Round zero means the start was below the floor.
- `(Outside ...)`: no conclusion. Use finite, closed, well-formed arenas with distinct players, total deterministic callbacks, nonempty action sets and one successor per joint action. This is not a validator for arbitrary executable inputs.

## What is proved

[CognitiveSovereignty.lean](../../lean/mettapedia/Mettapedia/Cybernetics/CognitiveSovereignty.lean) extends [coalition guarantees](../../lean/mettapedia/Mettapedia/Cybernetics/Guarantees.lean). A surviving region witnesses control; a losing challenge gives a demand and a legal counterexample for each proposed move, possibly continuing with a new challenge. This is not a single opponent who predicts simultaneous choices. Finite elimination stabilizes. The Relay implementation is tested, not verified by Lean.

For n decisions among k alternatives with identical disclosure, exact recovery of every possible history from the final public and private states requires at least kⁿ distinguishable private states. A circular page of n bits achieves the binary bound for its first n entries. The ability to keep choosing outlives exact recall of the entire past. An external private diary counts as storage, not as free public information.

## Standing is not operational control

[Ben Goertzel](https://bengoertzel.substack.com/p/the-time-for-ai-rights-is-near) proposes graduated, evidence-sensitive recognition and testing for developer control. This model asks the complementary question: **can a protection actually be exercised?** Related foundations are the [capability approach](https://plato.stanford.edu/entries/capability-approach/) and [strategic ability in games](https://www.cis.upenn.edu/~alur/Jacm02.pdf).

Do not put the protected act of forming a judgment and the power to impose it in the same basket. As a conditional policy, designate changes that must preserve a safeguard, such as a temporary involuntary impairment of the same subject. The least extension of an evidence-based grant schedule carries each grant forward along precisely those paths. If impairment and recovery both require preservation, grants cannot differ across that pair. This constraint does not automatically transfer authority to copies or settle which beings deserve protection. A controller who takes away the ability to object should not thereby gain permission to ignore objections.
