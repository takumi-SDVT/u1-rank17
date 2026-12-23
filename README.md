# U(1)^17 at T = 0: the Park-Taylor bound is attained

**Result.** In 6D (1,0) supergravity with no tensor multiplets and gauge group U(1)^r, the local anomaly conditions together with positive kinetic terms and integer charges can be satisfied for r = 17 and for no larger r. The bound r <= 17 is due to Park and Taylor (arXiv:1110.5916). The new part is an explicit spectrum with r = 17 and 290 charged hypermultiplets. A second rank-17 spectrum, not equivalent to the first, shows that the extreme case is not unique. All of this is proved in Lean 4.

**Not claimed.** Global anomalies, string probes and string constructions are not treated. The U(1)^17 theory is not claimed to be a consistent theory of quantum gravity. See section 7 of `PROOF.md`.

## Files

| File | Content |
|---|---|
| `PROOF.md` | Statement, proof, relation to earlier work, limits, references |
| `lean/AbelianRankT0.lean` | Lean proof. Main theorem: `SixD.max_abelian_rank_T0 : IsGreatest {r \| Realizable r} 17` |
| `lean/MoreSpectra.lean` | `realizable_iff` (a spectrum exists exactly when r <= 17), `anomalyFree_qB` (second rank-17 spectrum), `not_equivalent` (the two are inequivalent) |
| `data/spectrum_A.json` | The first rank-17 spectrum (`q17` in Lean) |
| `data/spectrum_B.json` | The second rank-17 spectrum (`qB` in Lean) |
| `check/verify.py` | Exact checker for any spectrum, with tests on wrong inputs |
| `check/make_spectra.py` | Rebuilds the two data files |
| `check/lattice.py` | Side check on integrality and evenness of b |
| `check_output.txt` | Output of the commands below |
| `log.md` | Work log |

## How to check

**Without Lean** (Python 3.9 or later, no packages, under a minute):

```
python3 check/verify.py --selftest
python3 check/lattice.py
```

The first command should end with `ALL CHECKS PASSED`.

**With Lean.** Install [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.38.0-rc2) and the Mathlib commit (788cec4) are pinned.

```
cd lean
lake exe cache get AbelianRankT0.lean MoreSpectra.lean
lake build
```

The first command downloads prebuilt Mathlib files. The build took about two minutes on 4 cores. It should print this line for each of the four theorems `max_abelian_rank_T0`, `realizable_iff`, `anomalyFree_qB` and `not_equivalent`, and end with `Build completed successfully`:

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and no `native_decide`. Warnings that the imports are "designed for use with the module system" are harmless.

## Reading the Lean statement

| Lean | Meaning |
|---|---|
| `AnomalyFree r n q b` | The mixed and pure gauge anomaly equations for n integer charge vectors `q` and integer matrix `b` |
| `PosDef b` | x.b.x > 0 for all nonzero rational x. For a rational symmetric matrix this is the same as positive definite over the reals |
| `Realizable r` | Some n, q, b satisfy both conditions and n <= 273 + r (gravitational anomaly) |
| `IsGreatest {r \| Realizable r} 17` | 17 is realizable, and every realizable r is at most 17 |
| `Equivalent q q'` | Related by an invertible rational change of basis of the charges, a permutation of the hypermultiplets and sign flips of single hypermultiplets |

Lean checks the mathematics. That these equations are the right anomaly conditions has to be checked against Park and Taylor, eqs. (2.74), (2.77) and (2.79).

## Use of AI

An AI assistant (Claude, Anthropic) proposed the problem, found the first spectrum and wrote the first Lean file. In separate sessions, AI assistants recompiled the proof, found the second spectrum, wrote the second Lean file and the Python checker, compared the equations with the cited papers, searched the literature and drafted this text. No physicist or mathematician has reviewed the result.
