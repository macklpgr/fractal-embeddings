# Affine embeddings of self-similar sets by delayed substitutions

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/fractal-embeddings/releases/tag/v1.0.0)

Let a nonconstant affine image of a self-similar set X lie in a strongly separated self-similar set Y. We prove that some positive integer power of each defining contraction ratio of X is a product of defining ratios of Y. The dimensions and rotations are arbitrary, and X need not satisfy a separation condition. This proves the Feng–Huang–Rao embedding conjecture for strongly separated targets. The proof arranges changes in disjoint blocks of an address so that their effects have comparable size at one later scale. We also deduce a strict Assouad dimension bound for smooth intersections under an arithmetic obstruction.

## Scope and verification

The target satisfies strong separation. General totally disconnected targets with overlaps are outside the theorem. For review, start with the large-length bound on coincident maps in Lemma 4 and the simultaneous substitutions in Section 5. The proof relies on exact agreement of block ratios and only approximate agreement of orthogonal parts. Lean 4.37.1 verifies the finite selection of separated blocks within a single layer of Lemma 6, including the count with gap g. Run `cd lean && lean Packing.lean`. The remaining proof is written mathematics.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Provenance

OpenAI Codex developed the argument and wrote the manuscript under Mack Grenfell’s direction. Independent AI checks covered the underlying line and higher-dimensional arguments. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/fractal-embeddings/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
