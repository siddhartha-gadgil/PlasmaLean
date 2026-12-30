# Decision after the repeated audit

**27 December 2026 · Private.** The third review found no new defect in the scope tested. All three reviewers checked the same 15 pages plus A1–A5. The physical equations, experiment, equipment, uncertainty requirements and limits remain at [version 1.0](fixed47/Standard.md). Use the [combined 20-page document](Stellarator-audited.pdf), including the [application supplement](fixed48/Application.md), and [corrected arithmetic checker](fixed48/screen.py). The older checker and its instructions remain for historical reproduction. The original 19 files were byte-compared with their release. None changed.

## What failed, what changed and when work restarted

1. **First pass.** The physical review found ambiguities about prior comparable peaks, nonempty disturbance coverage, clock correction, reaction multiplicity, stock attribution, the unit of a cooling limit, and normal versus emergency electrical ratings. A1–A3 make the readings explicit. A1 preserves arbitrary trip time, no restart, and the physical combinations of errors. At a sole active unit its loss can remove all heating. No presumption of a feasible compensating actuator is allowed. The primary heat-load reference is Boscary et al. on p. 15, the complete target element and circuit pressure drop including serial components. Qualification still has to be shown.
2. **First implementation pass.** Two opposite energy drifts passed a test that checked the pressure floor against the peak inventory but omitted it during propagation. A4 gives a reproducible contradiction. Other failures included incompatible endpoint boxes, physically impossible central volume, zero installed capacity, malformed evidence and aliasing of mutable programmatic inputs. The corrected implementation verifies original inputs, copies templates, tracks strict bounds, tests common rate boxes, requires one lifted sign and checks the submitted dossier's identity. A hash does not validate the content.
3. **Second pass.** The R loss requirement was inadvertently placed in the Q paragraph in the draft supplement. A2 now scopes it to R. A tall 10 mm enclosure exposed the missing conductor width test. Two apparent admissible joint slopes were impossible on a constant stock or saturated drift. A5 explains the correction, including backward propagation and one-sided tangency. Both rising and falling versions are tested. Requiring an arbitrary pointwise derivative to equal an unsaturated mean would be wrong.
4. **Third pass.** Separate logic, engineering and numerical reviews reported no new issue in the revised specification or the stated tests. The known counterexamples stopped. The offline suite contains 160 rejection cases, 384 exact path projections, 46,656 joint endpoint pairs, 11 command-line probes, template isolation and law replacement. Additional independent tests covered 3,125 feasible paths with jumps, 2,000 rational trajectories, four width cases and a seeded comparison of 2,550 compatible chains and 5,000 cylinders. These counts describe different tests and are not a statistical error guarantee. The original lock and the supplement manifest were verified before reopening design research.

## Reproduction and limits

Run the following from the extracted root with Python 3.10 or later and assertions enabled.

~~~sh
python -B scripts/standard48.py
python -B fixed48/screen.py --template R
python -B fixed48/screen.py --template Q
python -B fixed48/screen.py path/to/filled-case.json
~~~

Use decimal numbers in the declared units. Follow [the original data definitions](REVIEW47.md) with the following changes. Provide a printable identifying case name and the same case ID in each evidence record. Each record also needs a nonempty regular file under the case directory, a relative path in file and its lowercase SHA-256 in sha256. Reviewers must check relevance, input provenance, coverage, traces, evidence and all physical claims independently. Give lift_sign equal to +1 or −1 as a number for every cell. Bound the same sign on all realizations. Each closed cell includes all realizations and both sides of switches. Check duration, paths and dynamics independently. An unresolved conservative bound may need a sharper proof. The code cannot accept a discharge.

The frozen input manifest digest is 9fc95bf950c6186e0ea83cd2be11fae75db6baa578a8501c78e51e0a564c543a. The separate supplement and implementation manifest digest is 3df870c54785173b27f23e729979dcee77d9d4c9607e01abea1b7465c849fd6b. Both detect drift against these versions. Further findings must be recorded and the affected inference withdrawn for review. A rule change requires explicit user revision.

The rule for a missing calibration or a disputed comparator is fixed. The values remain open. There is no complete installed input deck, verified continuation, calibrated robust controller or qualifying discharge. Clearing the specification review authorizes research comparisons only. The 21 December 2026 tests remain open.

## Research after the clean pass

[Global control and winding tests](Global-control.pdf) is a separate 13-page research report. None of its numerical examples changes a rule. Use the following three results together on each proposed design.

* [R and controller information](global48.md), pp. 1–5. Signed transport of a weighted fuel moment can constrain the thermal fraction. A sharp bound on cumulative clipped source in a relaxed problem handles arbitrary switching. A synthetic pair demonstrates why a common observation history can make separate scalar successes incompatible. The difference at 100 ms can disappear if the upper fraction changes by only 0.025 percentage point. The transfer bounds, energy ceiling, fraction, loss floor and common observations must be verified on the actual realizations. [Exact arithmetic](scripts/global48.py) uses rational power series with a geometric tail and squared integer brackets. An independent check used a separate comparison proof and 192-bit ball arithmetic for switching, timing and variable ceilings.
* [Q through a trip](gain48.md), pp. 6–8. The pressure or mean power cannot establish the D–T incident pair bound. The 100 ms example needs all the joint kinetic, gross launch and every-subinterval signed reserve assumptions. The calculation retains the neutron share. A fit alone cannot qualify the actuator response. [Interval code](scripts/gain48.py) uses 180-bit precision. An independent rational Taylor check reproduced the seven numeric comparisons, including the 25.03444 kJ threshold. The terminal cap switch is optimal within the displayed comparison at zero trial margin.
* [Both routes](field48.md), pp. 9–11, and the [stronger Fourier estimate](floquet48.md), pp. 12–13. The regular, transverse axis must lie outside the winding current support, in a curl-free neighborhood of the projected coil-only field. The sign of its lift and the lab-frame rotation matter. The sharp example assumes an angle strictly below half a turn and applies only to the transverse equation. It does not realize a closed winding. The cited strain is the integral of the trace-free transverse field derivative divided by field magnitude. It has no units and does not measure mechanical deformation. Two independent reviews checked the stronger estimate. [Winding calculation](scripts/field48.py) and [complex Fourier calculation](scripts/floquet48.py) use 200-bit balls.

## Package checks

The first three commands use only the Python standard library. The next three use python-flint, tested at 0.9.0. The seeded [separate numerical comparison](scripts/oracle48.py) checks 2,550 rate chains with 1,043 passing its trace test, and 5,000 cylinder shapes. It uses exact rational geometry bounds for the generated set. Enabling or disabling real disturbances according to these examples would be invalid.

~~~sh
python -B scripts/standard48.py
python -B scripts/oracle48.py
python -B scripts/global48.py
python -B scripts/gain48.py
python -B scripts/field48.py
python -B scripts/floquet48.py
~~~

To regenerate both PDFs use python -B fixed48/render.py and python -B scripts/render48.py. Dependencies are Pandoc, XeLaTeX with TikZ, Poppler, P052, DejaVu Sans Mono and Noto Sans. The release reproducer python -B scripts/release48.py also compares hashes after extraction. The 27 public source references and version fingerprints are in the fixed standard and its TSV. No operational permission or validated plant is implied by the attached material.
