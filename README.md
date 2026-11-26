# Sharp high-rate compression in polygonal reversible two-mode designs

**Research candidate, 26 November 2026; revised scope and reproducibility edition (v1.1).** AI-assisted analytical and computational work; authorship and affiliations pending verification, no independent academic grade or peer review claimed.

Read `manuscript.pdf`, the corresponding LaTeX source, or the detailed analytical proof `fast_rate_proof.md`. This work sharpens the high-rate theorem of M. Aznagulov, arXiv:2611.27406v1 (20 November 2026), specifically C.7 and Appendix G. The limiting vertical-section LP, the original leaf mechanism and the hinge estimate are prior results, explicitly attributed. The proposed advances are the global piecewise-affine multiplier lift, the sharp O(1/rho) upper error, uniform moment-frontier approximation, six-state dictionary compression and four-state weighted compression, and the fixed-cap limit. The bounds are sharp, but some sharpness witnesses are inherited or elementary. No solution of the general finite-rate conjecture is asserted.

The nearest earlier work already attains the limiting value on six arbitrary sites (Theorem C.4), and already gives the active-plane sparsity and first-moment pairing machinery (Theorems C.2/C.4/C.5). The dictionary restriction is the new part of the six/four upper bounds. The square four-state lower bound is an elementary moment obstruction. See `NOVELTY_AND_VERIFICATION.md` for a claim-level comparison and exact verification scope.

The exact checks use 120 rational polygons, with 600 objective certificates, 401 pair structures tested at two rates (802 checks), and 120 mixed max-min structures tested at two rates (240 checks). These are overlapping checks, not 1,642 different polygons. A separate exact verifier replays the same accepted data. Theorem 1, Theorem 2 and Lemma 3 are not machine-checked end to end. Formalization is partial: the active Lean file matches the successful v3 source exactly, with 9 axiom audits and exit 0. Both earlier compile failures are retained. See `ACCEPTANCE.json`, `ADVERSARIAL_AUDIT.md`, and `REPRODUCE.md` for boundaries and reproduction commands.

## Files

- `manuscript.tex`, `manuscript.pdf`: complete standalone English analytical manuscript.
- `fast_rate_proof.md`: extended derivation and source-specific prior-art comparison.
- `verify_fast_rate.py`, `verify_six_sites.py`: exact certificate construction.
- `fast_dual_certificates.json`, `six_site_certificates.json`: machine-readable certificates, including rejected rate attempts.
- `replay_high_rate.py`: independent implementation for checking the same certificates, including exact signs and dictionary memberships.
- `FastRateAlgebra.lean`, `lean_evidence/`: active formal kernel, original source versions and raw compile logs.
- `*_v1.*`, `*_v2.*` replay files and `search_fast_limit.py`: historical experimental artifacts; not successful validation runs.
- `MANIFEST.sha256`: SHA-256 of every payload file except the manifest itself.

The earlier static-dictionary and all-trace contact investigations are preserved in separate predecessor archives. Their proof scope is distinct. They are not counted as separate completed papers.

## Public reproducibility archive

Download [FD_HIGH_RATE_PUBLIC_v1.1_2026-11-26.zip](FD_HIGH_RATE_PUBLIC_v1.1_2026-11-26.zip) and extract it into an empty directory. Follow `REPRODUCE.md`. The ZIP includes all certificates, raw logs, historical attempts and SHA-256 manifest; predecessor archive private location identifiers are omitted.

The original edition and its unmodified archive remain available in the repository history.
