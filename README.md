# Gerschgorin circle theorems in Lean 4

[中文说明](README.zh-CN.md) · [Localization proof](Gerschgorin/Proof.lean#L25) · [Counting proof](Gerschgorin/Second.lean#L68) · [Verification workflow](.github/workflows/lean.yml)

## Project Overview

This project formalizes two questions about a finite complex square matrix. Where can its eigenvalues lie? When a group of row discs is separated from all remaining discs, how many eigenvalues does it contain?

The first proof uses a single row of an eigenvector equation. The second combines that estimate with a root-counting argument for continuous families of matrices. The key intermediate result, [`count_constant`](Gerschgorin/Counting.lean), applies to any two disjoint compact sets that together contain all the roots throughout the deformation.

## Mathematical Background

Let $I$ be a finite index set and let $A=(a_{ij})_{i,j\in I}$ be a complex matrix. Each row defines a radius and a closed disc in the complex plane.

$$
r_i(A)=\sum_{j\in I,\ j\ne i}|a_{ij}|,\qquad
D_i(A)=\lbrace z\in\mathbb{C} \mid |z-a_{ii}|\le r_i(A)\rbrace.
$$

Write $\chi_A(z)=\det(zI-A)$ for the characteristic polynomial and $m_A(\lambda)$ for the multiplicity of $\lambda$ as a root of $\chi_A$. Here $I$ in the determinant denotes the identity matrix.

## First Gerschgorin Circle Theorem

Every eigenvalue of $A$ lies in at least one row disc.

$$
Av=\lambda v,\quad v\ne 0
\quad\Longrightarrow\quad
\lambda\in\bigcup_{i\in I}D_i(A).
$$

[`eigenvalue_mem_region`](Gerschgorin/Proof.lean#L25) uses Mathlib's `Module.End.HasEigenvalue` for the linear map `A.toLin'`.

## Second Gerschgorin Circle Theorem

For any $S\subseteq I$ with $|S|=k$, put $U_S=\bigcup_{i\in S}D_i(A)$. If the selected discs are disjoint from every remaining disc, their union contains exactly $k$ eigenvalues counted with algebraic multiplicity.

$$
U_S\cap U_{I\setminus S}=\varnothing
\quad\Longrightarrow\quad
\sum_{\lambda\in\sigma(A)\cap U_S}m_A(\lambda)=k.
$$

Discs within either group may overlap. For example, the first two discs of $\operatorname{diag}(2,2,7)$ coincide at the point $2$. Their union contains one distinct eigenvalue with multiplicity two. The count is therefore two. If discs from opposite groups touch, their common boundary point violates the separation hypothesis.

## Proof Strategy

### Localization by a maximum absolute component

Choose a nonzero eigenvector $v$ and an index $i$ maximizing $|v_i|$. The maximum is positive. Isolating the diagonal term in row $i$ and applying the triangle inequality gives

$$
|\lambda-a_{ii}|\,|v_i|
=\left|\sum_{j\ne i}a_{ij}v_j\right|
\le \sum_{j\ne i}|a_{ij}|\,|v_j|
\le r_i(A)|v_i|.
$$

Cancelling the positive factor proves membership in $D_i(A)$. The lemma `mem_disc_of_max` separates this estimate from the existence of a maximizing index.

### Counting along a continuous deformation

Let $D$ be the diagonal part of $A$. Scale every off-diagonal entry by the same real parameter.

$$
A(t)=D+t(A-D),\qquad 0\le t\le 1.
$$

Each disc retains its center and has radius $t r_i(A)$. By the first theorem, all roots stay in the two fixed compact sets $U_S$ and $U_{I\setminus S}$. At $t=0$ the roots are the diagonal entries, one per index. Separation puts exactly the entries indexed by $S$ in the selected region. Constancy of the count transfers this result to $A(1)=A$.

## Formalization Challenges

**Repeated roots.** `eigenCount` filters the multiset `A.charpoly.roots` by membership in a region and takes its cardinality. The lemma `list_roots` enumerates this multiset using the matrix index type. Equal values may occupy several positions. The lemma `root_eigen` connects a polynomial root to the eigenvalue hypothesis of the first theorem.

**Continuity without tracking individual roots.** For a continuous matrix family $B(t)$, fix a subset of positions in a root tuple $f$ that must lie in the first compact set. The remaining positions must lie in the second. The tuple represents the full multiset of roots precisely when

$$
\det(zI-B(t))=\prod_{i\in I}(z-f(i))
\qquad\text{for every }z\in\mathbb{C}.
$$

For each fixed $z$ this equality is a closed condition on the parameter and tuple. Intersecting these conditions inside the compact product of the interval and the allowed coordinate sets gives a compact set. Its projection onto the interval is closed (`closed_pattern`).

There are only finitely many assignments of positions. Taking a finite union shows that both the set of parameters with the initial count and its complement are closed (`closed_count`). The interval is connected, so the initial count holds throughout. This argument allows the enumeration to change with the parameter.

## Project Structure

| Module | Role |
| --- | --- |
| [Gerschgorin.lean](Gerschgorin.lean) | Library entry point importing both branches |
| [Defs](Gerschgorin/Defs.lean) | Row radii, closed discs and their union |
| [Proof](Gerschgorin/Proof.lean) | Maximum component estimate and eigenvalue localization |
| [Example](Gerschgorin/Example.lean) | Two explicit inequalities for a general two-by-two matrix |
| [Roots](Gerschgorin/Roots.lean) | Characteristic polynomial, enumeration and multiplicity |
| [Counting](Gerschgorin/Counting.lean) | Compact projections and invariance of the root count |
| [Second](Gerschgorin/Second.lean) | Deformation, endpoint calculation and both separation formulations |

## Key Lean Definitions and Theorems

All declarations are in the `Gerschgorin` namespace. The matrix type is `Matrix n n ℂ`, with `[Fintype n]` and `[DecidableEq n]`. For `s : Finset n`, `cluster A s` is the union of the selected discs.

```lean
def eigenCount (A : Matrix n n ℂ) (U : Set ℂ) : ℕ :=
  (A.charpoly.roots.filter (· ∈ U)).card
```

The definition appears in a noncomputable section with classical decidability. The project proves statements about exact root counts. It does not implement a numerical eigensolver.

| Declaration | Conclusion |
| --- | --- |
| [`eigenvalue_mem_region`](Gerschgorin/Proof.lean#L25) | An eigenvalue `z` satisfies `z ∈ region A`. |
| [`second`](Gerschgorin/Second.lean#L68) | Disjoint complementary clusters give `eigenCount A (cluster A s) = s.card`. |
| [`second_of_pairwise`](Gerschgorin/Second.lean#L100) | The same count equals `k` given `s.card = k` and pairwise separation across groups. |

## Installation and Reproduction

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a POSIX shell. Elan selects the toolchain recorded in the repository.

```sh
git clone https://github.com/zzj01110123412/lean4-gerschgorin.git
cd lean4-gerschgorin
lean --version
lake exe cache get
lake build
```

The workflow downloads only the Mathlib modules imported by this project and their dependencies. The command above fetches the full Mathlib cache. If macOS rejects the native cache executable, the following commands run the cache manager through Lean.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(awk '/^import Mathlib\./ {print $2}' Gerschgorin/*.lean | sort -u)
lake build
```

## Verification Results

The local build passed with Lean 4.19.0. The three declarations below each reported exactly `propext`, `Classical.choice` and `Quot.sound`. No proof depends on `sorryAx`. To repeat the check after building, save this block as `Axioms.lean` in the project root and run `lake env lean Axioms.lean`.

```lean
import Gerschgorin
#print axioms Gerschgorin.eigenvalue_mem_region
#print axioms Gerschgorin.second
#print axioms Gerschgorin.second_of_pairwise
```

[GitHub Actions](https://github.com/zzj01110123412/lean4-gerschgorin/actions) runs the build and axiom checks on pushes and pull requests.

## Dependencies

- [Lean 4.19.0](lean-toolchain) and the bundled Lake build tool.
- [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/v4.19.0), pinned in [lakefile.toml](lakefile.toml). The [Lake manifest](lake-manifest.json) records the exact revisions of Mathlib and its transitive dependencies.
