# Short proofs of four statements recorded as conjectures in the OEIS

Each section states the conjecture as it stood in the entry on 26 November 2026 and proves it. Run `python3 verify.py` (standard Python 3, under a second) for the exact checks listed at the end.

## 1. A013999: acyclic orientations of the complement of a path

**Conjecture (Martin Rubey, 2023).** A013999 is also the number of acyclic orientations of the complement of the path graph. [OEIS A013999](https://oeis.org/A013999)

**Theorem.** Let H_m be the complement of the path on m ≥ 1 vertices. The number of acyclic orientations of H_m is

```math
\sum_{k=0}^{\lfloor m/2\rfloor}(-1)^k\binom{m-k}{k}(m-k)!\,,
```

which is A013999(m−1) by the formula of Emanuele Munarini in the entry.

*Proof.* In a proper colouring of H_m each colour class is a set of pairwise non-adjacent vertices of H_m, that is, a set of pairwise adjacent vertices of the path: one vertex, or two consecutive ones. So a proper colouring with q colours is a division of the path into k pairs of consecutive vertices and m − 2k single vertices, together with an assignment of distinct colours to the m − k blocks. There are C(m−k, k) such divisions, hence

```math
\chi_{H_m}(q)=\sum_{k}\binom{m-k}{k}\,q(q-1)\cdots(q-m+k+1).
```

By Stanley's theorem the number of acyclic orientations of a graph on m vertices is (−1)^m χ(−1). At q = −1 the falling product with j factors equals (−1)^j j!. With j = m − k the signs combine to (−1)^k. ∎

*Remark on the definition.* The entry is named after a "rational mean" construction whose source is no longer online. The proof identifies the count with the explicit sum, equivalently with the coefficient of x^m in Σ_j j!(x(1−x))^j, the generating function given in the entry by Vladeta Jovovic. It does not re-derive those formulas from the original construction. The script confirms the sum against all 22 terms of the entry.

## 2. A192347 and A192346: reduction of ((x+d)^n + (x−d)^n)/2 with d² = x + 2

Let p(n,x) = ((x+d)^n + (x−d)^n)/2 with d = √(x+2), and reduce it by x² → x + 1 to c(n) + b(n)·x. A192346 lists c(n) and A192347 lists b(n), for n ≥ 0, with OEIS offset 1. [OEIS A192347](https://oeis.org/A192347) · [OEIS A192346](https://oeis.org/A192346)

**Conjecture (Colin Barker, 2013).** Both sequences satisfy a(n) = 2a(n−1) + 6a(n−2) − 2a(n−3) − a(n−4), with generating functions x²(x²+1)/(x⁴+2x³−6x²−2x+1) for A192347 and −x(x+1)(3x−1)/(x⁴+2x³−6x²−2x+1) for A192346.

**Theorem.** Both statements hold: the recurrence for every n for which all four earlier terms exist, and both generating functions.

*Proof.* The numbers x + d and x − d have sum 2x and product x² − x − 2, so p(n,x) = 2x·p(n−1,x) − (x² − x − 2)·p(n−2,x) for n ≥ 2, with p(0,x) = 1 and p(1,x) = x. Replacing x² by x + 1 until the degree is at most 1 gives the remainder modulo x² − x − 1, and taking remainders is a ring homomorphism onto Z[φ], where φ² = φ + 1. There x² − x − 2 becomes −1. So r(n) = c(n) + b(n)φ satisfies

```math
r(n)=2\varphi\,r(n-1)+r(n-2).
```

Write E for the shift. The operator E² − 2φE − 1 annihilates r. Multiply it by its conjugate E² − 2φ′E − 1, where φ′ = 1 − φ. Since φ + φ′ = 1 and φφ′ = −1, the product is

```math
(E^2-1)^2-2E(E^2-1)-4E^2=E^4-2E^3-6E^2+2E+1 .
```

It has integer coefficients, so it annihilates the two coordinate sequences c and b separately. This is the recurrence. Multiplying a generating function by 1 − 2x − 6x² + 2x³ + x⁴ then leaves a polynomial of degree at most 3 fixed by the first four terms: (1, 0, 3, 4) gives 1 − 2x − 3x² and (0, 1, 2, 11) gives x + x³. With the offset of the entries these are the two conjectured numerators. ∎

The same argument applies to any sequence of polynomials with a linear recurrence over Z[x]: after reduction, the coordinate sequences are annihilated by the norm of the characteristic polynomial.

## 3. A132364: a recurrence for 1/(1 − x²c(x))

Let c(x) be the generating function of the Catalan numbers and G(x) = 1/(1 − x²c(x)) = Σ a(n)xⁿ. [OEIS A132364](https://oeis.org/A132364)

**Conjecture (R. J. Mathar, 2015).** (1−n)a(n) + (5n−11)a(n−1) + 2(5−2n)a(n−2) + (1−n)a(n−3) + 2(2n−5)a(n−4) = 0.

**Theorem.** The recurrence holds for all n ≥ 4.

*Proof.* Put s = √(1−4x) and q = 1 − x + x³. Since x²c(x) = x(1−s)/2, rationalising gives 2qG = 2 − x − xs, the formula of Philippe Deléham in the entry. Differentiate, using s′ = −2s/(1−4x), and eliminate s through xs = 2 − x − 2qG. The result is the first-order equation

```math
-x(1-4x)\,q\,G'-\bigl(x(1-4x)\,q'+(6x-1)\,q\bigr)G=1-6x+x^2 .
```

Expanding the polynomials,

```math
-(x-5x^2+4x^3+x^4-4x^5)\,G'+(1-6x+2x^2-2x^3+6x^4)\,G=1-6x+x^2 .
```

The coefficient of xⁿ in xʲG′ is (n−j+1)·a(n−j+1). For n ≥ 3 the right-hand side contributes nothing, and the coefficient of xⁿ on the left is

```math
(1-n)a(n)+(5n-11)a(n-1)+(10-4n)a(n-2)+(1-n)a(n-3)+(4n-10)a(n-4),
```

with a(−1) = 0 when n = 3. ∎

## Verification

`verify.py` checks, in exact integer arithmetic:

- A013999: the number of acyclic orientations of H_m by enumeration of all orientations for m ≤ 7; the chromatic polynomial by enumeration of colourings for m ≤ 6 and q ≤ 4; the sum against all 22 terms of the entry and against the coefficients of the generating function;
- A192347 and A192346: the polynomials p(n,x) from the definition, reduced by literal substitution, against the terms of the entry; the recurrence for n < 60; both generating functions;
- A132364: the coefficients of 1/(1 − x²c(x)) against the 30 terms of the entry; the recurrence for 4 ≤ n < 300.

The checks are sanity tests of the statements and of the algebra. The proofs above cover all n.

## Lean

All three sections are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The file for Section 1 was added on 28 November 2026.

- [A013999.lean](lean/A013999.lean). An orientation of a graph is a set of arcs giving every edge exactly one direction; it is acyclic if the arc relation has no cycle (`IsOrient`, `Acyc`), and `numAcyclicOrientations` counts them. `numAO_pathCompl` is the Theorem of Section 1 for the graph `(SimpleGraph.pathGraph m)ᶜ`, and `oeis_A013999` states it as numAcyclicOrientations = A013999(n) for m = n + 1, where, as in Section 1, A013999 is taken in the form of Munarini's formula recorded in the entry (`A013999_data` checks the first ten terms). The formal proof does not use Stanley's theorem or chromatic polynomials: for any graph it proves an inclusion–exclusion recursion over the set of sources of an acyclic orientation (`AO_rec`), and then shows that the signed count of matchings of the path satisfies the same recursion.

- [A192347.lean](lean/A192347.lean), [A192346.lean](lean/A192346.lean). The polynomial p(n, x) is defined by a recurrence, and `p_spec` proves 2·p(n, x) = (x+d)^n + (x−d)^n in every commutative ring with d² = x + 2, which is the definition of the entry; the reduction x² → x + 1 is `Polynomial.modByMonic` by x² − x − 1 (`red`). `rec` is Barker's recurrence for n ≥ 5, and `gf` is his generating function in the form (1 − 2x − 6x² + 2x³ + x⁴)·Σ_{n≥1} a(n)xⁿ = numerator, an identity of formal power series over ℤ.
- [A132364.lean](lean/A132364.lean). a(n) is the coefficient of xⁿ in the inverse of 1 − x²c(x), with c Mathlib's `catalanSeries`; `mathar` is the recurrence for all n ≥ 4.

The comments in the files cite `PROOFS.md` §1, §2 and §3; these are Sections 1, 2 and 3 of this text. Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author (a Claude Opus 5.5 instance; two different instances wrote the files) and independently; a from-scratch `lake build` of this folder has not been run.

## Credits and scope

The conjectures are due to Martin Rubey, Colin Barker and R. J. Mathar, and the formulas quoted from the entries to Emanuele Munarini, Vladeta Jovovic and Philippe Deléham. Prepared with AI assistance (Anthropic Claude). The proofs are routine and may well be known to specialists; the entries did not record them on 26 November 2026. Not refereed.
