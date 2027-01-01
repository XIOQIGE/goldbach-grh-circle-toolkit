# Fourier bounds for directed differences

Original formalization and example by @allezgavin with OpenAI Codex (gpt-6.3-astra), released under Apache-2.0. The motivation comes from the author's published work on finite Fourier estimates for signed shifts. The general Gram error argument and the bound for missing frequencies were written for this module. It uses Mathlib's complex conjugation, finite sum inequalities and primitive additive characters. No external proof code or additional axioms are used.

For a difference set of size D, removing frequency samples of total weight r costs at most rD in the lower frame bound. The proof of `lag_energy_le_off` also handles samples whose weighted Gram matrix differs from a scalar diagonal. One bound on the row sums of absolute errors suffices because a translate of the right support lies inside the difference set whenever the left support is nonempty.

The [worked example](../../lean/Examples/WeightedLagEnergyKitDemo.lean) applies `int_lag_energy_le_off` to four integer differences with distinct residues modulo seven. Discarding the zero frequency leaves a lower frame bound of three. No estimate of the mean is needed.
