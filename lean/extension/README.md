# Affine embeddings by delayed substitutions

**Lemma 4 is proved. Theorem 1 remains conditional.** In `Rigidity.lean`, `Delayed.System.reduction` shows that a counterexample to Theorem 1 would give a binary normalized tree satisfying `Tree.CollisionBounds` but failing `Tree.Synchronizes`. The latter asks for enough of Lemma 6 to force the contradiction. The formal schedule allows unequal replacement lengths and different evaluation points, and combines two lower tests into a single bound. Proving that such trees supply those substitutions is the open step in `rigidity_of_synchronization`.

## Setting

A `Delayed.System` has a nonempty compact invariant set, covered by the images of its similarities. Each generator has a ratio strictly between zero and one, a surjective real linear isometry and a translation. The reduction uses finite alphabets, a finite-dimensional real normed source and a finite-dimensional real inner-product target with pairwise disjoint first-level pieces. A `Delayed.Parent` consists of a continuous linear map and a translation. Its image of the source lies in the target and contains two distinct points. No source separation, full ambient span or invertibility of the affine map is required.

## Theorem guide

Names below are in `Delayed.System`. The two released modules `Collisions` and `Substitutions` supply the counting and simultaneous edit arguments.

| Paper | Lean result |
| --- | --- |
| §2, Lemma 2 | `normalize` removes target letters until the derivative norm returns to a fixed positive interval. `Tree.scores` and `rare` give at most `N/4 + S.card` visits to a suitable neighbourhood of any finite score set S, along every address under nonresonance. |
| Lemma 3 | `quad_avoidance` finds one depth for all nonzero symmetric quadratic, linear and constant coefficient triples. `sphere_blocks` and `sphere_count` specialize to affine sphere tests and count addresses with multiplicities, including partial final blocks. |
| Lemma 4 | `lemma_four` in `UniformCollisions.lean` starts with a full-span binary source of common ratio α, a nonzero parent linear part, containment, strong target separation and no positive power of α equal to a nonempty target product. It produces a tree and a fixed positive exponent saving for every sufficiently large length. The exceptional neighbourhood and positive threshold are uniform over prefixes. Testing the children at one fixed source point suffices. |
| Lemma 5 | `Tree.classes` labels length-n extensions using at most C(K(n+1)+1)^∣J∣ classes with equal target ratios and rotations within η in operator norm. `tail_cylinder` gives a fixed tail depth at which some whole cylinder attains at least half the maximum norm of each affine test. |
| §5 | `Tree.obstruction` in `Realization.lean` chooses positive M, h, g and η excluding every schedule of M edits passing the raw tests in `Tree.Schedule.Available`. The proof constructs a released `Plan` from words. `chain_bound` uses strong separation. `no_cube` uses the parallelogram law to separate two subset sums without choosing coordinates. |
| §6 | `binary_counterexample` concatenates separated cylinders in opposite orders and appends the repeated generator. `product_limit` needs only unboundedly many mixed exponents and clears rational denominators. `onHull_spans` handles the binary subsystem’s affine hull. |

The proof does not yet derive the expected number of available bins or the synchronized selection in Lemmas 5–6. It does not formalize the general quadric counting statement beyond the sphere tests, or the smooth intersection results in §7.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
