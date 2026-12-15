# Source analysis: "Proofs for PlasmaLean: from bounce actions to thermal and interface stability" (15 December 2026)

| Field | Value |
| --- | --- |
| Task | source analysis for `plasmalean-update-notes-from` |
| Mode | source study (no proof attempts, no explorations) |
| Assessment note | `N-220` (`notes/theory/plasmalean-proofs-assessment.md`) |
| Status | analysis complete; 71 explicit checks pass (`scripts/proofs_source/rederive.py`) |
| Date | 15 December 2026 |

## Source

1. `sources/PlasmaLean-proofs.pdf` (untracked in the repository; not committed). "Fusion /
   Mathematical research note. PlasmaLean / Proofs and limits", dated 15 December 2026, pinned to
   project revision `d7512b7`. 42 A4 pages: a 30-page main report (Q-37(a), Q-38, Q-10, N-213,
   Q-37(b) parts I–IV and three appendices) and a separately paginated 12-page paper on Q-30(b).
   No authors are named. SHA-256
   `29e49df1bb05056f639bf5e1090b5785d8a1a64d80e7ef88ddc4b3b70bc76d95`.
   Supplied by the user on 15 December 2026.
2. Read in full with `pdftotext` (2440 lines); formulas garbled by extraction were read from the
   rendered pages (for example the interface transform √2/5 in Theorem 1 of the Q-30(b) paper).
   No unreadable parts.

**Not supplied:** the archive the report refers to (the Lean modules `MirrorSublevelInverse`,
`ElectricBand`, `VoltageGraph`; the checkers `band.py`, `qa2r_residual.py` and the `heat`
directory with its integer knots and Arb checker). Nothing from the source was executed. The
claimed Lean declarations do not exist in this checkout (`rg`, 15 December 2026).

## Artifacts

- `02_literature_review.md`: extraction table (49 claims), source study per result, proof
  techniques and stress tests.
- `02_examples.md`: the explicit checks and examples, with the output of
  `scripts/proofs_source/rederive.py`.

## Outcome

49 rows extracted (46 claims, 3 scope statements). 30 claims checked: 23 correct in full, 7
correct in their checked parts; 16 unverified (external Lean, interval certificates not
supplied, long analytic proofs). No claim was found incorrect and none contradicts a compiled
declaration. Details and the verdict are in
N-220.

## Formalization (15 December 2026)

The claims not resting on unsupplied certificates or large infrastructure were formalized in
ten default-build modules. The per-claim list and the not-formalized parts are in N-220,
section "Formalization". No claim was found false. In claim 8, `AbelWell.floor_counterexample`
uses explicit half-root wells in place of the smooth perturbation t − m + εK.
