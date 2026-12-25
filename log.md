# Development Log: PC-000476 (`cubicCanonicalYangPairBound`)

- **Problem**: Physics Commons `PC-476` / registered V1 Lean milestone `PC-000476` (`cubicCanonicalYangPairBound`).
- **Date**: 2026-12-25 (UTC).
- **Toolchain**: Lean `v4.35.0` with Mathlib (prebuilt environment from the task's Lean package), verified with `lake comparator` inside `bwrap` with kernel replay.

## Chronology

1. **Issue and task audit (~12:50Z)**:
   - Checked `OpenRSI-Foundation/physics-commons` issues for `PC-476`, `PC-000476`, and `cubicCanonicalYangPairBound`. No accepted Lean solution existed (`#155` was withdrawn; `#173` is an accepted no-checker written result whose `PC-476-update.tex` Sections 1–2 prove a stronger pair-density-matrix bound in this same setting, though our initial log entry mischaracterized it from its title as only a dispersive-phonon result — corrected in step 5 below).
   - Read `instruction.md`, `tests/verifier/statement.md`, `tests/verifier/problem.yaml`, `tests/verifier/check.py`, and `tests/verifier/lean/Challenge.lean`.
   - Verified `Challenge.lean` matches the mathematical specification cleanly (no formalization bug).

2. **Mathematical proof design**:
   - Analyzed why the single-site operator-norm cutoff in the withdrawn `#155` summary stops at $c = 2\sqrt{6} \approx 4.899$ ($2x e^{cx} = 256/3125 \Rightarrow 1/x \approx 28.9206 > 28$).
   - Tested and ruled out a naive monotonicity conjecture on the spinless 4-cycle numerically (`log Z(u) - log Z(1) = +0.0375 > 0` at `u = [1, 1, 1, 0]`, $\beta = 1.774$).
   - Replaced the single-site bound with the two-sided $c = 3$ Peierls–Bogoliubov + Weyl partition-function ratio bound comparing $H(w)$ to both $A_0 = V + H_K(\Lambda \setminus (X \cup Y))$ and $A_1 = V + H_K(\Lambda \setminus (X \cup Y)) + H_K(X) + H_K(Y)$ (using local site/subset parity to kill first-order boundary/internal expectations). Because $\min(\sum w_b, \sum (1 - w_b)) \le |E_{\mathrm{int}}|/2 \le \tfrac{3}{2}(|X| + |Y|)$ and $\|h_b\|_{\mathrm{op}} \le 2|t|$, the exponent drops from $2\sqrt{6}$ to $3$.
   - Checked the numerical margin at $\beta|t| \le 1/28$: $\alpha = 2\beta|t| e^{3\beta|t|} \le \frac{1}{14} e^{3/28}$, and $\frac{51}{50}\alpha \le \frac{51}{50}\cdot\frac{1}{14}\cdot\frac{1114}{1000} < \frac{256}{3125}$, giving the uniform constant $C = 10^{13}$.

3. **Lean 4 formalization and compilation passes (~13:00Z–14:17Z)**:
   - Built self-contained `Solution.lean` (5,892 lines, 339,126 bytes) across 7 sections in `namespace PC476Proof`: `OpNorm`, `Spectral`, `Duhamel`, `Fermions`, `StoppingTree`, `TreeCount`, and `MainProof`.
   - Key Lean 4 / Mathlib `v4.35.0` fixes across compilation passes:
     - Aligned `TopologicalSpace`, `AddCommGroup`, and `Module ℝ` on `Matrix m n ℂ` with `Matrix.Norms.Operator` inside `PC476Proof` (marked `noncomputable local instance (priority := 2000)`) and switched CLM helpers to `→L[ℝ]`, resolving all `HasDerivAt`, `intervalIntegral`, and `ENormedAddMonoid` diamonds.
     - Proved `exp_smul_hermitian` for diagonal matrices via entrywise `Tendsto` from `linfty_opNorm_def` (`‖M i j‖ ≤ ‖M‖`) to avoid any `Matrix.diagonal_tsum` topology diamond.
     - Replaced `intervalIntegral.integral_integral_swap` with `MeasureTheory.integral_integral_swap` via `intervalIntegral.integral_of_le` for `a ≤ b`.
     - Replaced nested `inductive BTree` (rejected by kernel) with recursive `def BTree : ℕ → Type | 0 => Unit | n + 1 => Fin 5 → Option (BTree n)`.
     - Fixed `Commute.sum_left` `.symm` placement in `partition_bound`, explicit `(N := N)` annotations on `bondOp`, `Fin.snoc (α := fun _ => ℝ)`, `DecidablePred` alignment in `stopSum_nil_le_treeSum` / `row_sum_pair_bound`, and `set_option maxHeartbeats 800000 in` on `row_sum_pair_bound`.
   - Final error trajectory: `163 -> 100 -> 60 -> 50 -> 31 -> 23 -> 15 -> 14 -> 17 -> 15 -> 3 -> 1 -> 0` (`EXIT=0` in 55s, zero `sorry`, zero custom `axiom`).

4. **Integrity audit and official verifier**:
   - Confirmed `namespace PC476 ... end PC476` and `theorem cubicCanonicalYangPairBound` signature match `Challenge.lean` verbatim.
   - Forbidden-token scan on comment-stripped code: 0 hits for `sorry`, `admit`, `axiom`, `native_decide`, `debug.skipKernelTC`, `implemented_by`, `extern`, `import Challenge`, `unsafe`, `implementedBy`, `Lean.Elab.Command`, `elab_rules`, `macro_rules`, `command_elab`.
   - SHA-256 of `submission/Solution.lean`: `2eefed53a55828c7a332ed4f71a08413b7631e75c0892d5718aefc20a6fbc128`.
   - Official local V1 Lean verifier (`lake comparator` in `bwrap` with kernel replay): output recorded in `check_output.txt`.

5. **Revision following review comment #8076725232 (2026-12-25 UTC)**:
   - Re-read issue `#173` and directly inspected `PC-476-update.tex` from `ziyu91364-web/physics-commons-pc476` (commit `6093aaa73f6913796265f9f893f66bd8bd2a1837`).
   - Corrected the earlier mischaracterization of `#173`: in addition to its separate dispersive-phonon and transverse-stiffness notes (`PC-476-phonons.tex`, `PC-476-nonlocal.tex`), Sections 1 and 2 of `PC-476-update.tex` bound the full pair density matrix in this same setting (fixed-number canonical trace, spin-independent nearest-neighbor hopping $t$ on the simple cubic lattice with $b = 2$ modes per site, $z = 6$, grouped bond norm $d = \sqrt{2}|t|$, outgoing hopping norm $J = 6\sqrt{2}|t|$, and arbitrary site-charge-conserving interactions $[V, n_x] = 0$).
   - Verified the formulas directly from `PC-476-update.tex`: Section 1 bounds every absolute row sum (and operator norm by Hermiticity) of the full $p$-particle density matrix in the increasing-tuple basis by $p! b^p / (1 - \beta J)^p$ for $\beta J < 1$, which for $p = 2$, $b = 2$, and $J = 6\sqrt{2}|t|$ evaluates at $\beta|t| = 1/28$ to $8 / (1 - 6\sqrt{2}/28)^2 \approx 16.47$ (about $16.5$). Section 2 counts immediate reversals via $k! \ge 2^{k-1}$, sharpening the walk sum per source to $1 + \beta zd / (1 - \beta(z - 1/2)d)$ for $k_B T > (z - 1/2)d = 11|t|/\sqrt{2} \approx 7.78|t|$.
   - Updated `log.md`, `README.md`, and issue `#7719` to cite `#173` as the stronger earlier written result and to state clearly that this submission adds an independent, machine-checked Lean 4 proof of the registered $28|t|$ statement (`cubicCanonicalYangPairBound`, $C = 10^{13}$), not a lower temperature threshold (or tighter constant) than `#173`.
   - `submission/Solution.lean` was left completely unmodified (SHA-256 `2eefed53a55828c7a332ed4f71a08413b7631e75c0892d5718aefc20a6fbc128`, identical to the `checker-passed` commit `fb362bf6b608`, whose automatic checker run accepted 1/1 in `452s`).
