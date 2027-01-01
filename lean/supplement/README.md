# Simultaneous substitutions and collisions

Partial Lean 4.37.1 verification of [the tagged preprint](https://github.com/macklpgr/fractal-embeddings/blob/v1.0.0/paper/main.pdf). The source SHA-256 is `e6c3f604c26a84b4c4cb345809ef83f1243866fa75f9dcf2af0a687ac70b6949`. The two files are independent of the earlier finite packing proof. Neither file assumes the paper's conclusion.

## Replay

Run `./replay.sh /absolute/path/to/.lake/packages` for a compatible built package tree. Set `LEAN_BIN` to the Lean 4.37.1 binary if it is outside the default elan location. The script runs one Lean worker at low priority with warnings as errors. It prints the axiom dependencies of the main theorems. It does not run Lake, install dependencies or write build files.

## Theorem map

| Paper | Lean theorem | What is checked |
| --- | --- | --- |
| Lemma 3, counting step | `Delayed.Collision.Blocks.count` | A block has alphabet D of size 2^q and the unfinished tail has alphabet R. After n whole blocks at most (2^q − 1)^n · ∣R∣ addresses survive any affine sphere test. The count includes coinciding addresses. |
| Lemma 4 | `Delayed.Collision.block_multiplicity` | At the preceding cap, larger exact coincidences force identical parent linear parts. One finite set of parent scores works for all subsets and suffix assignments. For any open neighbourhood containing those scores, compactness gives a single positive diameter threshold outside the neighbourhood. Even testing all children at the one point x₀ suffices. |
| Short lengths | `short_collision`, `short_distinct` | With source maps x/4, 1−x/4 and target maps y/3, 1−y/3 the two child equations admit a family of parents of distinct slopes. This tests the exact uniqueness assertion for one letter. It does not construct a full embedding. The tagged paper correctly uses sufficiently large lengths. |
| §5, intermediate boundaries | `Delayed.Plan.exact_error`, `bounded_error`, `stays` | The actual compositions have the scaled recursive error and remain inside the target at every boundary, for every edit mask. |
| §5, simultaneous endpoint estimate | `Delayed.Plan.all_subsets` | Every subset gives a target point within budget · (angle + lip · gap) of the sum of the same reference vectors. Rotations are arbitrary real linear isometric equivalences. The proof controls the inverse perturbation and never exchanges two rotations. |

The counting input is one uniform depth at which some cylinder misses each inverse image of a sphere under a nonconstant affine map. This follows in the paper from its geometric argument about quadrics. The Lean proof starts at that input. A macro-letter's linear part includes the contraction. For Lemma 4 the compact parameter set is the family of normalized parents, the score is the norm of the derivative, and the finite suffix alphabet is fixed before choosing the threshold. Equality of suffix ratios is explicit. The target suffix rotations can differ.

For §5, index i labels a full segment, including a gap. In `Plan`, b is its target ratio, r is the product of ratios from a boundary to the final time, V is the forward rotation and t the translation. The displacement d at segment i is already divided by r(i+1). For an ordinary gap take two identical choices and zero displacement, mass and turn. At a selected block mass bounds the normalized displacement and turn bounds the operator change. Their sums are budget and angle. The following unchanged source gap gives the hypothesis `nextGap` with gap = α^g diam X. Thus budget ≤ M ρ⁻¹ α^h, angle ≤ Mη and lip = C₁ give exactly the smallness conditions used in the paper. The proof transports an incoming error in final-scale units rather than expanding it into a multiple product.

The existence of the normalized system, the geometric input to the count, the probability and packing estimates, and the final directional chain contradiction remain outside these files. This is a partial verification.

Tested with Lean 4.37.1 and mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
