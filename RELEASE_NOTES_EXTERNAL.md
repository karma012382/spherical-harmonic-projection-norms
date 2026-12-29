# Spherical harmonic projection norms and Chebyshev thresholds

KΛRMA Research · v1.0.0 · 2026-12-29 · MIT

For a real form of degree m ≥ 2, the sharp bound on each harmonic projection across dimensions is the absolute value of the corresponding Chebyshev coefficient. Harmonic extension explains why the bound is strict in every finite dimension for positive component degrees. The paper gives exact switching dimensions for selected components, finite quartic kernel certificates and a limiting degree formula for squared zonal kernels. The archive includes a written proof, rational data, an exact Python verifier and Lean 4 proofs of the arithmetic parts.


## First edition

Theorem 1 gives the harmonic extension proof. The paper distinguishes the sphere estimates from earlier results on the binary cube and attributes the monomial inverse minimum to Schubr. In dimension order 3, 8, 24 and 64, the separate quartic degree test at ratio one half gives 7, 16, 41 and 100. The joint test gives 4, 9, 23 and 55. Each minimum has a rational witness and an exclusion certificate.

The archive contains the paper in source and PDF form, the certificates and both replay scripts. The README describes the formal proof boundary and gives the expected positive and negative test results. The zero-axiom result applies to the 142 explicitly listed Lean declarations (55 + 83 + 4). It excludes four automatically generated `injEq` declarations.

The kernel guarantees are sufficient for sum-of-squares representations. They do not determine the optimal exponent among all representations.

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
