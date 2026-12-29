# Spherical harmonic projection norms and Chebyshev thresholds

KΛRMA Research · v1.0.0 · 2026-12-29 · MIT

For a real form of degree m ≥ 2, the sharp bound on each harmonic projection across dimensions is the absolute value of the corresponding Chebyshev coefficient. Harmonic extension explains why the bound is strict in every finite dimension for positive component degrees. The paper gives exact switching dimensions for selected components, finite quartic kernel certificates and a limiting degree formula for squared zonal kernels. The archive includes a written proof, rational data, an exact Python verifier and Lean 4 proofs of the arithmetic parts.


## Reproduce the checks

Use a fresh extraction and start in its root directory. The rational checks need Python 3.10 or later and only the standard library. They also read the Lean certificate statements to compare them with the reconstructed inputs.

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

The normal run ends with `FloatOps=0 AstDiv=0 TOTAL=16865 BAD=0 EXIT=0`. The second invocation deliberately changes the odd prefactor, a discriminant term and one separating line. It should exit with code 1 and 650 failed checks. The pivot loop stops at the first nonpositive pivot in the altered block.

With Lean 4.37.1 installed and active, run the following in the same directory. The script uses the toolchain bin directory for leanchecker, leanexport and nanoda_bin. The tested distribution includes these programs. No Mathlib, package downloads or generated objects are required.

```sh
python -I -B -X utf8 check_lean.py
```

This builds all three modules with one thread in a temporary directory. The zero-axiom result applies to the 142 explicitly listed Lean declarations (55 + 83 + 4). It excludes four automatically generated `injEq` declarations. Each module is checked from scratch, exported by name and replayed by both leanchecker and nanoda with an empty axiom allowlist. The printed object hashes are for comparison within the same toolchain and platform.

The manuscript uses pdfLaTeX, Latin Modern and the packages listed in the preamble. Run the command three times in an isolated copy to rebuild it.

```sh
pdflatex -halt-on-error -interaction=nonstopmode MANUSCRIPT.tex
```

## Proof map

| File | Scope |
| --- | --- |
| MANUSCRIPT.pdf and MANUSCRIPT.tex | Written proofs of the analytic claims, including the dimension limit, weak sign criterion, low-degree formulas, kernel degree asymptotics and convex optimization. |
| HarmonicBounds.lean | Natural-number polynomial evaluation with a proof of correctness. Cleared identities for the quartic, sextic and squared cubic formulas. DCT-I tail induction step and strict mixture inequality. The two parity reductions, integer switch brackets, finite node tests, discriminant identity and persistence inequality. |
| HarmonicCertificates.lean | Rational comparisons for eight primal eigenvalue pairs, endpoint gaps and 346 positive pivots across 24 parity blocks. |
| ReadExample.lean | Standalone consumer deriving four statements from the exported results. |
| verify.py | Exact coefficient comparisons, triangular harmonic projection, Sturm division, quadratic-field weights, forward differences, rational moment integration, dense elimination, convex bounds and table replay. |

The Python code translates the polynomial vectors to eigenvalue fractions and checks those against the Lean inputs. The harmonic analysis, identification of the polynomial inequalities with norm bounds, sign and matrix interpretation, and passage to the limit are written arguments. The Lean code covers arithmetic within those arguments. It does not formalize the full analytic theorems. The optimal degree for the inverse test gives a sufficient exponent for a sum of squares. The actual worst-case exponent is unresolved here.

## Reading a certificate

The four JSON files use dimensions 3, 8, 24 and 64. The keys `tight` and `joint` contain degree `l`, parity `par` (0 or 1) and a list `u` of rational coefficients in the monic orthogonal basis of degrees par + 2i. The dual blocks exclude degrees through l minus one. The separate comparison uses beta. The joint comparison uses a ceiling nu and a line specified by its two endpoints, slope and intercept.

For the band computation write the monic basis as P_i with squared norms H_i. The recurrence is t P_i = P_(i+1) + h_i P_(i-1), where h_i = H_i / H_(i-1) and h_0 = 0. Put g_i = h_i + h_(i+1) and l_i = h_i h_(i-1), with missing indices zero. For the multiplier a + b t² + c t⁴, divide each matrix entry by H at the larger index. Its diagonal becomes a + b g_i + c (g_i² + l_i + l_(i+2)). The first and second upper bands become b + c (g_i + g_(i+2)) and c. The Lean lists store the reduced diagonal p and first upper band q at each elimination step with the same scaling. The routine `rows` reconstructs both entries from the last two pivots, checks positive denominators and requires p > 0. Independently, Python uses dense matrices on ordinary monomials.

## Integrity

SHA256SUMS.txt covers every other file in this directory. Run `sha256sum -c SHA256SUMS.txt` where available. The release is licensed under the MIT License.

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
