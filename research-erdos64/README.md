# Erdős 64 research and proofs

Every finite nonempty simple cubic graph whose vertices all lie on pentagons contains a simple cycle of length $2^k$ for some $k\ge 2$. The pentagons can overlap, and the graph can be disconnected. The general Erdős–Gyárfás question for graphs of minimum degree at least three remains open. [Standalone Lean theorem](lean/Erdos64PentagonCoveredTheorem.lean) · [Written proof](papers/Erdos64-pentagon-covered-cubic.pdf)

| Question | Results and sources |
|---|---|
| What does symmetry imply? | A single pentagon suffices in a vertex-transitive cubic graph. [Lean corollaries](lean/Erdos64VertexTransitivePentagon.lean) |
| How long can the first power-of-two cycle be? | Replacing the vertices of a high-girth 5-regular graph with pentagons makes the first such cycle arbitrarily long. [Construction](notes/Unbounded-first-dyadic-length.md) |
| What if a cubic graph contains an uncovered vertex? | A graph can have a unique pentagon with all other cycles arbitrarily long. A separate local argument controls the third distance layer of an uncovered vertex. Both arguments have written proofs. [Uncovered vertices](notes/Vertices-outside-pentagons.md) |
| What happens in bipartite graphs with many hexagons? | The proofs treat spanning and partial packings, including configurations with two degree exceptions. [Hexagon factor](papers/Erdos64-hexagon-factor.pdf) · [Partial packings](papers/Erdos64-partial-hexagon-packing.pdf) · [Degree exceptions](papers/Erdos64-two-defects.pdf) |
| What can a minimal counterexample look like? | A six-vertex counting argument gives degree and edge bounds. The note records the overlap with earlier extremal data. [Proof and prior work](notes/Minimal-counterexample-bounds.md) · [Lean certificate](lean/Erdos64HighProjection.lean) |
| Does the finite arithmetic in a proposed general proof suffice? | A bounded family can contain a dyadic residue without attaining a power of two. [Lean certificate](lean/Erdos64PaperReview.lean) · [Duran Ballester, Lemma 7.15(b)](https://zenodo.org/records/22019344/files/erdos_64_proof.pdf#page=120) |

## Project submissions

The [submission index](Submission-index.md) identifies 30 project proofs and reductions and the parent each one imports. The external prerequisite for the vertex-transitive step is credited to Lexovian and included at its submitted revision. [Prerequisite PR #100045](https://github.com/lefttosolve2/open-math-agents/pull/100045)

| Upstream submission | Subject |
|---|---|
| [#152683](https://github.com/lefttosolve2/open-math-agents/pull/152683) | Cubic parity reduction |
| [#155992](https://github.com/lefttosolve2/open-math-agents/pull/155992) | Bounded bipartite hexagon reduction |
| [#158637](https://github.com/lefttosolve2/open-math-agents/pull/158637) | Two pentagons through a vertex |
| [#160297](https://github.com/lefttosolve2/open-math-agents/pull/160297) | Pentagon cover in the girth-five branch |

The project takes each child file after its parent reduction merges. For a local check, place the applicable files from the submissions and prerequisites directories at their corresponding paths in a clean project checkout, then run the project checker on the selected file. The primary pentagon theorem imports only Mathlib and was independently replayed using Lean 4.33.1. [Contribution rules](https://lefttosolve.com/join.txt)

## Research record

The [Lean directory](lean/) contains the standalone certificates and their working modules. The [papers](papers/) give the arguments for pentagon routing, hexagon packing, degree defects, and parity descent. The [research log](notes/Research-log.md) follows the investigation through its intermediate results. An [appendix](notes/Board-source-fragments.md) preserves the incremental Lean patches in the format used on the project board.
