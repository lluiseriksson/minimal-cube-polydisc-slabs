# Exact Minimal Central Slabs of the Real Cube and Complex Polydisc

Complete dimension-free exact-threshold resolution of **AIM Problem 1.48** (V. Milman; F. Barthe and A. Koldobsky, *Adv. Math.* 174 (2003), pp. 89 to 114; H. König), establishing:

1. **Universal Log-Concave Barrier Theorem (all $d \ge 1$)**: Among radially symmetric log-concave random vectors $X$ on $\mathbb{R}^d$ normalized to $\mathbb{E}\|X\|_2^2 = \frac{d}{d+2}$, the uniform law on $B_2^d$ minimizes $\mathbb{P}(\|X\|_2 \le t)$ if and only if $0 < t \le \frac{d+2}{d+3}$ (recovering $3/4$ for $d = 1$ and $4/5$ for $d = 2$ via a self-contained $\mathrm{Beta}(d+2, 1)$ Jensen proof, and proving strict first-order failure for every $t > \frac{d+2}{d+3}$).
2. **Real Cube $Q_n = [-1,1]^n$ (all $n \ge 1$, all $0 < t \le t_*^{\mathbb{R}} = 2(\sqrt{2}-1)$)**: $V_n^{\mathbb{R}}(a, t) \ge t$ with complete equality characterization ($a = \pm e_i$ for $t < t_*^{\mathbb{R}}$, and $a = \pm e_i$ or $\frac{1}{\sqrt{2}}(\pm e_i \pm e_j)$ for $t = t_*^{\mathbb{R}}$) and strict supercritical failure for every $t > t_*^{\mathbb{R}}$ ($n \ge 2$).
3. **Complex Polydisc $\mathbb{D}^n \subset \mathbb{C}^n$ (all $n \ge 1$, all $0 < t \le t_*^{\mathbb{C}} \approx 0.8671146218586029$)**: $V_n^{\mathbb{C}}(a, t) \ge t^2$ with complete equality characterization, strict supercritical failure for $t > t_*^{\mathbb{C}}$ ($n \ge 2$), and diagnosis/correction of the sign transcription typo $t(t^2-1)$ vs $t(t^2+1)$ in the AIM Problem 1.48 statement.
4. **Supercritical Transition Diagram ($t > t_*$)**: Arb-certified exact pairwise diagonal crossings $t_* < t_{2,3} < t_{2,\infty} < \sqrt{2}$ and large-$t$ reversal ($V_2(d_2, t) = 1 > V_k(d_k, t)$ for $t \in [\sqrt{2}, \sqrt{k})$, and $> V_\infty(t)$ for all $t \ge \sqrt{2}$).

## Four-Layer Verification Architecture

| Layer | Artifact | Scope & Guarantees |
| :--- | :--- | :--- |
| **Layer 1** | `verify/verify_zero_float.py` | AST-audited `(0, 0, 0)` zero-float certification using only Python `int`, `fractions.Fraction`, and outward-rounded `python-flint` Arb/Acb ball arithmetic (all regimes of Theorems 1 to 4); outputs `verify/certificates.json`. |
| **Layer 2** | `verify/hp_check.py` | Independent 50-digit `mpmath` cross-check (`HP_ALL_PASS`) of all thresholds, closed-form two-disc probabilities, exact partial derivatives, AIM typo residual, barrier witnesses, and supercritical crossings. |
| **Layer 3** | `tests/test_slabs.py` | `pytest -W error` suite (14 tests) including AST purity gate, certificate audit, finite-$k$ saturation check, exact extremizers, and adversarial negative controls. |
| **Layer 4** | `lean/MinimalSlabs.lean`, `lean/AuditAxioms.lean` | Pure `Init`-only Lean 4.36.0 formalization of the exact integer, rational, and $\mathbb{Z}[\sqrt{2}]$ algebraic core (`-DwarningAsError=true`, 35 exported theorems, zero `sorry`/`admit`/`native_decide`, axioms strictly subset of `{propext, Quot.sound}`, zero `Classical.choice`). |

The complete self-contained manuscript (`paper/main.tex` and `paper/main.pdf`, including Appendix A specifying all Layer 1 certificate safeguards and minimal-margin boxes) compiles with zero warnings.

## Reproducing All Verification Layers

```bash
# Layers 1 to 3 (Python 3.12+)
pip install python-flint mpmath pytest
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/test_slabs.py

# Layer 4 (Lean 4.36.0, Init-only)
cd lean
lake build
lake env lean -DwarningAsError=true AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
