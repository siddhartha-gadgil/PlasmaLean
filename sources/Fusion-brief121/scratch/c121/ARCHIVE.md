# Private companion to Fusion-brief121.pdf

The main report stands on its own. The archive includes that PDF, the original standard and checker, the new derivations and selected earlier dependencies. All previous research and criteria remain in their original files. The user-supplied working draft is identified by digest in myreview.md. Its source and the literature PDFs are not redistributed.

## Start here

* Read REVIEW121.md and joint121.md. On the PDF the opening pages R1 to R12 are new. Pages 1 to 15 and A1 to A5 reproduce the complete frozen standard and its required audit.
* See scratch/c121/buildaudit.md for the construction and its limitations. Read obstruction121.md, stress121.md and scratch/c121/blockaudit.md for the complementary stability results. For the strongest collision bound read collision121.md including §§7–8. The numbers in §5 and on R9 use §8. Earlier thresholds in the chronological critic.md use weaker constants and are superseded for this test by §8. Keep the restrictions of the indicated earlier histories. No general physical limit on width or discharge length is inferred.
* The full fixed physical data and provenance requirements remain unresolved for an operating plant. This is a research handoff, with no claim of a verified discharge, universal exclusion or machine qualification.

## Offline verification

From the extracted directory run the following commands with assertions enabled.

    sha256sum -c BRIEF121.sha256
    python -B fixed48/tests.py
    python -B scratch/c121/cost.py
    python -B scratch/c121/verify.py

The first computations use Python's standard library. The document verification uses PyMuPDF. Rebuild from scratch/c121/front.tex with python -B scratch/c121/render.py on a working copy using XeLaTeX, TikZ, P052, Noto Sans and DejaVu Sans Mono. A different font build can change bytes and line breaks. The bundled 20-page PDF is the original appendix input. External references and consulted-copy hashes are in fixed47/sources.tsv. The 27 links were checked against that register. Source links are not a guarantee of continuing availability.

## Research storage

This is a separate private supplement. The sealed cumulative archive through 120 remains untouched at 3502027283 bytes with SHA-256 293d5fba81c8a32955d0cb8e978d6c0ccac2455dc3927a80c462c3b25930003e. The parent reproduction chain python -B scripts/traction120.py --charts requires the full research workspace. It passed before this release. Keep scratch/c119/turns.log and scratch/c118/confirm.log. Free space is very low. Check available space and all previous archive guidance and names before any further package. Do not rebuild the cumulative ZIP in place. The next staged cumulative update should preserve this supplement, its script and preflight logs, the prior baseline and all unchanged historical records. No cycle 121 append or snapshot recipe has been attempted.

