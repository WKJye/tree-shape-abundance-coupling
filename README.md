# Coupling Leaf Abundance to Random Tree Shape: Attainable Laws and Changes of Scale

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727236.svg)](https://doi.org/10.5281/zenodo.24727236)

## Abstract

For a full binary tree whose leaves carry a probability distribution, the universal balance index is leaf entropy in bits divided by weighted mean depth. We characterize the joint limits of entropy and the entire abundance-weighted depth distribution when the tree has the uniform or Yule law and abundances may depend on its shape. A uniform tree permits every measure on its limiting height interval at every entropy fraction. A Yule tree imposes a strict entropy envelope determined by its depth profile. A cap on individual abundance distinguishes these models further. On uniform trees, sparse sampling near the root produces an explicit hyperbolic-secant law and the optimal capped score has a Brownian functional limit. On Yule trees, exponential depth tilts at both critical parameters give a nonzero limit after scaling the score by the square root of the logarithm of the leaf count. We also describe the effects of branch inheritance, growth-biased sampling and concentration near the deepest leaves.

**KJye Wang · Preprint — Version 0.1** · [Read the paper (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/main.tex)

## Results and materials

- Section 2 characterizes all attainable entropy fractions and depth measures under PDA, including bounded and diverging multiples of the uniform mass cap.
- Section 3 resolves the sparse root scale. The optimal depth under a cap of 1/k has order √k. The shallowest of m sparse candidate leaves has scale √(n/m). Its limiting survival function is sech²(t/2).
- Section 4 describes the Yule feasible region, the interior Gibbs corrections and both critical weights. At criticality, √log(n) times the index converges in probability to an explicit positive constant and has almost-sure lower limit zero.
- Sections 5 and 6 give the continuum and terminal-window laws for PDA depth tilts, independent branch inheritance and the Catalan leaf-growth measure.

The English proof, original scoped derivations, primary literature, related Lean inputs and finite checks are connected in the [theorem map](verification/theorem_mapping.md). The [literature note](verification/literature.md) distinguishes the project results from prior work. The [provenance record](verification/provenance.md) identifies the source revision and AI contributions. The [verification report](verification/verification_report.md) records the checks executed for this version.

## Reproduction

From the project root, use R with its base graphics device for the figure, Python 3.10 or later with its standard library for the checks, and Tectonic or a TeX Live installation with pdfLaTeX and BibTeX for the paper.

```sh
Rscript --vanilla computation/figure.R
sh manuscript/build.sh
for f in computation/verify_*.py; do
    PYTHONDONTWRITEBYTECODE=1 python3 "$f" || exit 1
done
python3 computation/pda_top_mean.py --z 2 --steps 512 --grid-ratio 1.0008
```

The last command evaluates two bounds on the limiting mean using ordinary double precision. The [recorded values](verification/mean-approximation.txt) retain that precision caveat. The [seven-program transcript](verification/finite-checks.txt) reports finite enumeration sizes and numerical comparisons. All main limit laws have written proofs. Related Lean declarations concern the uniform marked-tree inputs. Build them with `cd formalization && sh verify.sh`. [Lean audit](verification/formal-audit.md)

## Citation

KJye Wang. *Coupling Leaf Abundance to Random Tree Shape: Attainable Laws and Changes of Scale*. Preprint, version 0.1, 2026. [Citation metadata](CITATION.cff).

## Archive and rights

GitHub maintains the report and its reproducible materials. Stable editions are archived on Zenodo. Cite the version DOI for the edition used. Substantive revisions use Zenodo’s new-version feature and receive a version DOI in the same series. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Coupling Leaf Abundance to Random Tree Shape: Attainable Laws and Changes of Scale* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24727236) · [All versions](https://doi.org/10.5281/zenodo.24727235) · [Archived files](https://zenodo.org/records/24727236)
