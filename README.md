# Non-Compactness of Minimal Ideals in Compact Hausdorff Polytopological Semigroups (MathOverflow 428694)

Unconditional Lean 4 negative resolution of
[MathOverflow question 428694](https://mathoverflow.net/questions/428694) (*"Compactness of the
minimal ideal of a compact Hausdorff polytopological semigroup"*, posed by Taras Banakh in August
2022), together with a sharp finite-subgroup positive dichotomy and a standalone AMS LaTeX paper.

## Main Results

A semigroup $X$ equipped with a topology is *polytopological* if every unary semigroup polynomial
$x \mapsto a_0 x a_1 x \cdots x a_d$ ($d \ge 1$, $a_0, \dots, a_d \in X^1 = X \sqcup \{1\}$) is
continuous on $X$. Over the rectangular profinite base

$$M = \mathbb{N}_\infty \times \Bigl(\prod_{m=0}^{\infty} \mathbb{Z}/(m + 2)!\,\mathbb{Z}\Bigr) \times \mathbb{N}_\infty, \qquad (a_1, g_1, b_1) \star (a_2, g_2, b_2) = (a_1, g_1 + g_2, b_2),$$

splitting the unique accumulation point $p_0 = (\infty, 0, \infty)$ of the open union of clopen
slices $C = \bigcup_{n=0}^{\infty} \bigl(\{n\} \times U_n \times \{n\}\bigr)$ yields a compact
metrizable zero-dimensional Hausdorff polytopological semigroup $X$ whose unique minimal two-sided
ideal $K = X \cdot X = X \setminus \{z_*\}$ is dense and not closed while its idempotent set
$E(X) \subseteq K$ is closed. Uniformly across every universe level `Type u`, we prove:

1. **`Mathoverflow428694.mathoverflow_428694`**: There exists a nonempty compact Hausdorff
   polytopological semigroup whose unique minimal two-sided ideal is not closed.
2. **`Mathoverflow428694.isClosed_minimalIdeal_of_finite_corner`**: Conversely, if the minimal
   two-sided ideal $K$ of a nonempty compact Hausdorff polytopological semigroup $X$ contains an
   idempotent $e$ whose corner $e X e = \{e x e : x \in X\}$ is finite, then $K$ is closed in $X$
   (via continuity of the quadratic sandwich polynomial $x \mapsto x h_0 x$ for $g_0 h_0 = e$).
3. **`Mathoverflow428694.isClosed_minimalIdeal_of_idempotent`**: In particular, if every element of
   $K$ is idempotent (as in Berglund–Junghenn–Milnes *Analysis on Semigroups*, Chapter 1, Example
   5.5), then $K$ is automatically closed in $X$; thus an infinite compact maximal subgroup in $K$
   is strictly necessary.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and
only four fine-grained Mathlib imports (`Mathlib.Data.Nat.Factorial.Basic`,
`Mathlib.Data.ZMod.Basic`, `Mathlib.Topology.Compactification.OnePoint.Basic`,
`Mathlib.Topology.Instances.Discrete`).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (69 lines).
- `Solution.lean` — re-exports `Mathoverflow428694` for mechanical verification by `lake comparator`.
- `Mathoverflow428694.lean` — complete self-contained Lean 4 formalization (1,034 lines).
- `paper/mathoverflow_428694.tex`, `paper/mathoverflow_428694.pdf` — standalone 12-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
