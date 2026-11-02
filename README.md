# Light paths and only paths in 3-connected planar graphs in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib formalization of the two theorems of I. Fabrici and S. Jendrol',
*Subgraphs with restricted degrees of their vertices in planar 3-connected graphs*, Graphs and
Combinatorics 13 (1997) 245–250 ([doi:10.1007/BF03353001](https://doi.org/10.1007/BF03353001)).

| Lean (namespace `FabriciJendrolTheorem`) | Statement |
|---|---|
| `light_path` | **Theorem 1.** A `3`-connected planar graph that contains a path on `k ≥ 1` vertices contains such a path whose vertices all have degree at most `5 k`. |
| `only_paths_light` | **Theorem 2.** For every connected planar graph `H` that is not a path and every `m`, there is a `3`-connected planar graph `G` containing a copy of `H` such that every copy of `H` in `G` has a vertex of degree at least `m`. |

A copy of `H` is an injective map of the vertices of `H` sending edges to edges; `H` is a path
when it is isomorphic to `SimpleGraph.pathGraph` on its number of vertices. Together, the two
theorems say that the paths are exactly the connected graphs that are *light* in the class of
`3`-connected planar graphs. The bound `5 k` is best possible; the extremal example (a
dodecahedron with its faces stellated and subdivided stars inserted in every triangle) is not
formalized.

## Planarity and 3-connectivity

As in the registered entry
[Kuratowski's theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000018&version=1):
a *plane map* is a rotation system of the darts of `G` of Euler defect `0`; the definitions, from
`numClasses` to `IsPlanar`, are copied verbatim from that entry's `Challenge.lean`. `3`-connectivity
(at least four vertices, and connected after deleting any two) is the definition of the registered
entry [Kotzig's light edges](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000023&version=1).

## The proofs

**Theorem 1** (`FabriciJendrol/Light.lean`) follows the proof reproduced in the survey of
Jendrol' and Voss on light subgraphs. Call a vertex *major* if its degree exceeds `5 k`. By
induction on the number of non-edges:

- if a major vertex `u` lies on a face of length at least four, the vertex two steps along that
  face is not adjacent to `u` (`not_adj_of_four_le_fLen`, from the facial lemmas of the
  Kuratowski library for `3`-connected plane maps); adding that edge inside the face keeps the
  graph planar and `3`-connected, and a light path of the larger graph avoids it;
- otherwise every face at a major vertex is a triangle, so the neighbours of a major vertex are
  cyclically adjacent; the major vertices induce a planar graph, which has a vertex `x` with at
  most five major neighbours (Kotzig's light edges), and among the more than `5 k` neighbours of
  `x` some `k` consecutive ones are minor (`exists_window`).

**Theorem 2** (`FabriciJendrol/OnlyPaths.lean`) uses its own construction. `H` is completed to an
edge-maximal planar graph `T` on the same vertices, whose faces are all triangles
(`tri_of_maximal`; a face with four consecutive distinct vertices would let a new vertex create
`K₅`). In every face `u v w` of `T` two chains of `m + 1` new vertices are inserted by repeated
stellation: the first chain is joined to `u` and `v`, the second one to `v` and `w`
(`FabriciJendrol/Gadget.lean`). The result is a plane triangulation, hence `3`-connected
(`threeConnected_of_tri`); every vertex of `T` gets at least `m + 1` new neighbours, and two new
vertices are adjacent only at consecutive positions of the same face. A copy of `H` with all
degrees below `m` would therefore sit on such a line with consecutive positions along its edges,
and `H` would be a path (`nonempty_iso_pathGraph`). The article's construction (wheels inside the
faces) is different.

The plane maps are built with explicit rotation systems: a pendant vertex inside a corner
(`FabriciJendrol/Insert.lean`), an edge inside a face with its rotation made explicit
(`FabriciJendrol/AddEdge.lean`), and the stellation of a triangular face
(`FabriciJendrol/Stellate.lean`). Before formalizing, the stellation rule and the whole gadget
were checked on concrete triangulations with Jacobian (`graph.embedding.orientable.check`: genus
`0`, all faces triangles) and with a Certo domain sweep (Euler's formula, degrees, light paths,
`3`-connectivity for seven base triangulations and chains of length `1` to `8`).

## Files

- [`FabriciJendrolChallenge.lean`](FabriciJendrolChallenge.lean): the definitions and the
  statements; it imports only Mathlib.
- [`FabriciJendrolSolution.lean`](FabriciJendrolSolution.lean): the same definitions, the bridge
  to the Kuratowski library (`isPlanar_iff_lib`) and the theorems.
- `FabriciJendrol/`: `Basic` (`3`-connectivity and faces), `Light` (Theorem 1), `Insert`,
  `AddEdge`, `Stellate`, `TriConn`, `Fan`, `Chain`, `PathLemma`, `Gadget`, `OnlyPaths`
  (Theorem 2).
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml).

## Dependencies

- [`jtraverso/lebesgue-light-stars`](https://github.com/jtraverso/lebesgue-light-stars) @ `76c43b6`
  ([PALOMAR-2026-11-01-000025](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000025&version=1)),
  pinned, and through it the registered entries
  [Borodin's light triangles](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000024&version=1),
  [Kotzig's light edges](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000023&version=1)
  and [Kuratowski's theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000018&version=1)
  (rotation systems, Euler's formula, adding an edge in a face, the facial lemmas of
  `3`-connected plane maps, closure under minors, `K₅` is not planar).

## Not included

The extremal example for `5 k`; the article's construction for Theorem 2 is replaced by another
one.

## Checks

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```
lake exe cache get
lake build
```

No `sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for both
theorems; the elaborated statements and definitions of `FabriciJendrolChallenge.lean` and
`FabriciJendrolSolution.lean` are identical (`pp.all`).

The Lean development is AI-written under the author's direction (see `formalization.yaml`).
