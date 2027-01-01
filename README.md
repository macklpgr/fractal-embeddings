# Affine embeddings of self-similar sets by delayed substitutions

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/fractal-embeddings/releases/tag/v1.0.1)

Let a nonconstant affine image of a self-similar set X lie in a strongly separated self-similar set Y. We prove that some positive integer power of each defining contraction ratio of X is a product of defining ratios of Y. The dimensions and rotations are arbitrary, and X need not satisfy a separation condition. This proves the [Feng–Huang–Rao conjecture](https://arxiv.org/abs/1406.5318) for strongly separated targets. The proof arranges changes in disjoint blocks of an address so that their effects have comparable size at one later scale.

If the ratio condition fails for some generator and X is nonsingleton and satisfies the open set condition, then for every $C^1$ map $F$ and each fixed $a>0$ the set $\{x\in X:F(x)\in Y,\ \|DF(x)\|\ge a\}$ has Assouad dimension strictly below $\dim_{\rm H}X$. The derivative is taken along the affine hull of X.

## Changes since [v1.0.0](https://github.com/macklpgr/fractal-embeddings/releases/tag/v1.0.0)

Clarifies the uniform collision estimate, the simultaneous substitutions and the hypotheses for smooth intersections. Expands the comparison with earlier embedding and slicing theorems.

## Scope and verification

The relation between logarithms has **nonnegative rational coefficients**. [Feng and Xiong](https://arxiv.org/abs/1609.05784) proved this for invertible embeddings into strongly separated targets of sufficiently small Hausdorff dimension. Theorem 1 also covers singular maps nonconstant on X. General totally disconnected targets with overlaps remain outside its scope.

Lemma 4 gives a threshold uniform over prefixes at each sufficiently large fixed block length outside the exceptional neighbourhood. Section 5 uses exact agreement of block ratios and approximate agreement of orthogonal parts to justify simultaneous substitutions. Lean 4.37.1 verifies the finite selection of separated blocks within a single layer of Lemma 6, including the count with gap g. Run `cd lean && lean Packing.lean`.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean now checks the large-block collision deduction given the missing-cylinder input, and the simultaneous substitution estimates with noncommuting rotations. This first supplement leaves the geometric input to the later proof. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves Lemma 4, the uniform collision estimate, and reduces the embedding theorem to the selection of synchronized substitutions. That selection and the smooth-intersection dimension bound remain open in Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the argument and wrote the manuscript under Mack Grenfell’s direction. Independent AI checks covered the underlying line and higher-dimensional arguments. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/fractal-embeddings/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
