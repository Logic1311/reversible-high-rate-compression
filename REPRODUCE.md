# Reproduction

Run from this directory. Use Python 3.13.5, SymPy 1.14.0 (recorded environment; other compatible versions may work). Do not use Python `-O` because the exact checkers deliberately use assertions.

```sh
# Integrity check (GNU coreutils)
sha256sum -c MANIFEST.sha256
# Read-only independent replay of the saved certificates
python replay_high_rate.py
```

Expected replay counts: 600 rational duals, 802 exact pair networks, 240 exact mixed networks; `NO_NEW_CASES: independent replay only`. Replay may take time because it verifies exact radical signs. To regenerate, make a fresh copy of the directory, then run `python verify_fast_rate.py`, `python verify_six_sites.py`, and `python replay_high_rate.py`. The two constructors write JSON data next to their sources; preserve archived inputs. No floating-point numerical tolerance is used in these three active scripts.

Lean: use Lean 4.28.0 and mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, with mathlib dependencies installed. From that mathlib checkout run `lake env lean /absolute/path/to/FastRateAlgebra.lean`. The active source equals the successful Windows v3 source. Original execution used the prebuilt mathlib search path. See `lean_evidence/environment.txt`, `compile_v3.exit.txt` and raw UTF-16 compile log. Nine axiom lines contain only `propext`, `Classical.choice`, `Quot.sound`. The two unused-variable warnings are harmless and retained. Failed v1/v2 are historical, not accepted proofs.

To regenerate the paper: `pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex` twice, then inspect the resulting PDF. Exact byte-for-byte PDF reproduction is not promised across TeX installations or compilation times.

The Lean module proves local algebra and bound ingredients only, not the assembled analytic main theorems. See `NOVELTY_AND_VERIFICATION.md` for the claim-by-claim scope.

Optional supplemental stress check: `python replay_audit_stress.py` runs in a disposable copy and checks a different set of 120 polygons. It does not replace the archived regression data.
