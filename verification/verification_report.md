# Verification report for version 0.1

The input revision and thirteen proof-note digests are recorded in [provenance](provenance.md). The seven baseline verification scripts ran from this independent directory using Python 3 and its standard library. The [unrounded program transcript where available](finite-checks.txt) preserves their reported precision and sample sizes.

| Program | Successful checks |
| --- | --- |
| verify_cap.py | 196 trees, 61 distinct depth/cap cases, 239,465 grid comparisons. |
| verify_depth_ranks.py | 123 rank CDFs, 42 forest counts, 88,940 marked rank/subset checks, 120 cut/mark combinations. |
| verify_growth.py | Exact growth-depth distributions and means on 6,917 Catalan trees of orders 2–10, plus 64,999 marked-tree checks. |
| verify_joint.py | At 4, 5 and 6 leaves, 48, 384 and 3,840 Yule history cases respectively; 2,055 PDA trees for addresses, inheritance, widths and ranks. |
| verify_pda_depth.py | 2,055 trees with 2–9 leaves; 13,792 grafts unique within parameter groups. |
| verify_pda_top.py | 6,917 trees, 319 size/height/profile classes, 20,751 entropy and truncation comparisons. |
| verify_yule_gibbs.py | 625 plane trees at 6 tilt parameters, exact profile and Kraft identities, 1,250 critical martingale/entropy checks. |

For the independent mean illustration with depth ratio 2, 512 real-iteration steps and grid ratio 1.0008, the [floating-point output](mean-approximation.txt) is 1.11137740 to 1.11214131. Its analytic derivation bounds discretization and truncation errors. Python double precision with ordinary rounding was used for the endpoint evaluations. These decimal values carry no directed-rounding certificate.

The manuscript was typeset by Tectonic including BibTeX; the final log reported no overfull boxes, missing characters or unresolved citations or references. The twelve pages were rendered and inspected, including the English vector plot in Figure 1. The [theorem map](theorem_mapping.md) differentiates the externally cited limit theorems, the P03 marked-tree Lean declarations and the E05-1 mathematical arguments.

Three unresolved questions concern the critical Yule law after deterministic centering alone, a closed formula for the whole-tree growth-weighted mean-depth distribution, and the approximation rate needed to center the continuum-tilt correction by a limiting excursion. Data about how mass splits among distinct clades at the same depth require further observables. None is used as a premise of a theorem here.
